module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, "On a theorem of Artin and
   the dimension of the space spanned by the rational valued characters of a group",
   arXiv:2601.12185 (v3), https://arxiv.org/abs/2601.12185. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Papers.arxiv_2601_12185.DimensionAndBasis
public import TauCeti.RepresentationTheory.BaseChange
public import Mathlib.Algebra.Group.Shrink
public import TauCeti.Algebra.Group.Conj.CoprimePow
public import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.Action
import TauCeti.RepresentationTheory.CharacterTable.Cyclotomic.FieldOfValues
import TauCeti.RepresentationTheory.CharacterTable.Galois
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The Galois Viewpoint on Artin's Theorem (Section 3)

This module formalizes Section 3 of `arXiv:2601.12185v3`:

- The cyclotomic splitting field $F = \mathbb{Q}(e^{2\pi i / \exp(G)})$ (`splittingField`),
  together with Brauer's splitting theorem (`exists_simple_fdRep_splittingField_iso_baseChange`)
  and the fact that every irreducible character takes values in $F$
  (`mem_splittingField_of_mem_irreducibleCharacters`).
- The action of $\mathcal{G} = \mathrm{Gal}(F/\mathbb{Q})$ on $\mathrm{Irr}(G)$ (`galIrrAction`),
  the field of values $\mathbb{Q}(\chi)$ (`characterValuesField`), and Isaacs' Lemma 9.17
  (`galOrbit_eq_galFieldOfValues_orbit`).
- The rationalization
  $\chi^{\mathrm{rat}} = \sum_{\sigma \in \mathrm{Gal}(\mathbb{Q}(\chi)/\mathbb{Q})} \chi^\sigma$
  (`rationalization`), proving that it is a rational-valued character, that every
  rational-valued character is a positive $\mathbb{N}$-linear combination of orbit-representative
  rationalizations (`rationalCharacter_eq_sum_rationalization`), and that the orbit rationalizations
  form a basis of `rationalCharacterSpan G` (`basisRationalization`).
- **Proposition 3.1** (`artinandncc_2026_Oct_2026.tex:179-181`): the number of conjugacy classes of
  cyclic subgroups of $G$ equals the number of orbits of $\mathrm{Gal}(F/\mathbb{Q})$ on
  $\mathrm{Irr}(G)$ (`card_cyclicOrbitType_eq_card_galOrbits_irreducibleCharacters`).
- The matching $\mathcal{G}$-action on conjugacy classes (`galConjAction`) from the closing remark
  of Section 3, showing the union of the $\mathcal{G}$-orbit of $g^G$ equals
  $\mathcal{C}_{[\langle g \rangle]}$ (`union_galConjAction_orbit_eq`) and constructing the
  canonical equivalence `galOrbitConjClassesEquivCyclicOrbitType`.

## Source correspondence

- `artinandncc_2026_Oct_2026.tex` (`arXiv:2601.12185v3`):
  - Section 3 (`artinandncc_2026_Oct_2026.tex:175-178`): `splittingField`,
    `exists_simple_fdRep_splittingField_iso_baseChange`, `galIrrAction`, `characterValuesField`,
    `galOrbit_eq_galFieldOfValues_orbit`, `rationalization`,
    `rationalCharacter_eq_sum_rationalization`.
  - Section 3, Proposition 3.1 (`artinandncc_2026_Oct_2026.tex:179-181`):
    `card_cyclicOrbitType_eq_card_galOrbits_irreducibleCharacters`.
  - Section 3, closing remark (`artinandncc_2026_Oct_2026.tex:183`): `galConjAction`,
    `union_galConjAction_orbit_eq`, `galOrbitConjClassesEquivCyclicOrbitType`.
-/

public section

namespace Papers.arxiv_2601_12185

open TauCeti

section SplittingField

variable (G : Type*) [Group G] [Finite G]

/-- The distinguished primitive $\exp(G)$-th root of unity $e^{2\pi i / \exp(G)}$ in
$\mathbb{C}$. -/
noncomputable def expPrimitiveRoot : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / Monoid.exponent G)

/-- `expPrimitiveRoot G` is a primitive $\exp(G)$-th root of unity in $\mathbb{C}$. -/
lemma isPrimitiveRoot_expPrimitiveRoot :
    IsPrimitiveRoot (expPrimitiveRoot G) (Monoid.exponent G) :=
  Complex.isPrimitiveRoot_exp (Monoid.exponent G) Monoid.exponent_ne_zero_of_finite

/-- The cyclotomic splitting field $F = \mathbb{Q}(e^{2\pi i / \exp(G)}) \subseteq \mathbb{C}$. -/
@[expose] noncomputable def splittingField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {expPrimitiveRoot G}

omit [Finite G] in
/-- Unfolding lemma for `splittingField`. -/
lemma splittingField_def :
    splittingField G = IntermediateField.adjoin ℚ {expPrimitiveRoot G} :=
  rfl

/-- `expPrimitiveRoot G` regarded as an element of `splittingField G`. -/
noncomputable def splittingFieldRoot : splittingField G :=
  ⟨expPrimitiveRoot G, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

/-- `splittingFieldRoot G` is a primitive $\exp(G)$-th root of unity in `splittingField G`. -/
lemma isPrimitiveRoot_splittingFieldRoot :
    IsPrimitiveRoot (splittingFieldRoot G) (Monoid.exponent G) := by
  have h := isPrimitiveRoot_expPrimitiveRoot G
  rw [IsPrimitiveRoot.iff_def] at h ⊢
  refine ⟨Subtype.ext h.1, fun l hl ↦ h.2 l (congrArg Subtype.val hl)⟩

/-- `splittingField G` is an $\exp(G)$-th cyclotomic extension of $\mathbb{Q}$. -/
noncomputable instance instIsCyclotomicExtensionSplittingField :
    IsCyclotomicExtension {Monoid.exponent G} ℚ (splittingField G) := by
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact (isPrimitiveRoot_expPrimitiveRoot G).isCyclotomicExtension_adjoin_singleton

/-- `splittingField G` is Galois over $\mathbb{Q}$. -/
noncomputable instance instIsGaloisSplittingField :
    IsGalois ℚ (splittingField G) := by
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact IsCyclotomicExtension.isGalois {Monoid.exponent G} ℚ (splittingField G)

/-- Group isomorphisms preserve `Monoid.exponent`. -/
lemma exponent_mulEquiv {H₁ H₂ : Type*} [Monoid H₁] [Monoid H₂] (e : H₁ ≃* H₂) :
    Monoid.exponent H₁ = Monoid.exponent H₂ := by
  apply Nat.dvd_antisymm <;> rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
  · intro x
    apply e.injective
    rw [map_pow, map_one, Monoid.pow_exponent_eq_one]
  · intro y
    apply e.symm.injective
    rw [map_pow, map_one, Monoid.pow_exponent_eq_one]

private lemma isIrreducible_comp_mulEquiv {K H₁ H₂ : Type*} [Field K] [Monoid H₁] [Monoid H₂]
    {V : Type*} [AddCommGroup V] [Module K V] {ρ : Representation K H₂ V}
    (hρ : Representation.IsIrreducible ρ) (e : H₁ ≃* H₂) :
    Representation.IsIrreducible (ρ.comp e.toMonoidHom) :=
  (MulEquiv.isIrreducible_comp_equiv_iff e ρ).mpr hρ

private lemma isIrreducible_comp_mulEquiv_inv {K H₁ H₂ : Type*} [Field K] [Monoid H₁] [Monoid H₂]
    {V : Type*} [AddCommGroup V] [Module K V] {ρ : Representation K H₁ V}
    (hρ : Representation.IsIrreducible ρ) (e : H₁ ≃* H₂) :
    Representation.IsIrreducible (ρ.comp e.symm.toMonoidHom) :=
  isIrreducible_comp_mulEquiv hρ e.symm

/-- **Brauer's splitting theorem**: every simple finite-dimensional complex representation of $G$
is isomorphic to the scalar extension of an absolutely irreducible representation over
$F = \mathbb{Q}(e^{2\pi i / \exp(G)})$. -/
theorem exists_simple_fdRep_splittingField_iso_baseChange (W : FDRep ℂ G)
    [CategoryTheory.Simple W] :
    ∃ V : FDRep (splittingField G) G,
      CategoryTheory.Simple V ∧
        Module.finrank (splittingField G) (V ⟶ V) = 1 ∧
        Nonempty (FDRep.of (Representation.baseChange ℂ V.ρ) ≅ W) := by
  classical
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let _ : Finite (Shrink.{0} G) := Finite.of_equiv G e.symm.toEquiv
  let W' : FDRep ℂ (Shrink.{0} G) := FDRep.of (W.ρ.comp e.toMonoidHom)
  have hirrW : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  have hirrW' : Representation.IsIrreducible W'.ρ := isIrreducible_comp_mulEquiv hirrW e
  let _ : CategoryTheory.Simple W' := FDRep.simple_of_isIrreducible W'
  obtain ⟨V', hV'_simp, hV'_end, ⟨φ⟩⟩ :=
    FDRep.exists_simple_nonempty_iso_baseChange_of_isPrimitiveRoot W'
      (isPrimitiveRoot_splittingFieldRoot G) (dvd_of_eq (exponent_mulEquiv e))
  let V : FDRep (splittingField G) G := FDRep.of (V'.ρ.comp e.symm.toMonoidHom)
  let _ : CategoryTheory.Simple V' := hV'_simp
  have hirrV' : Representation.IsIrreducible V'.ρ := FDRep.isIrreducible_of_simple V'
  have hirrV : Representation.IsIrreducible V.ρ := isIrreducible_comp_mulEquiv_inv hirrV' e
  have hV_simp : CategoryTheory.Simple V := FDRep.simple_of_isIrreducible V
  let endEquiv : (V ⟶ V) ≃ₗ[splittingField G] (V' ⟶ V') :=
    { toFun f :=
        { hom := f.hom
          comm g := FGModuleCat.hom_ext <| by
            rw [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FDRep.hom_hom_action_ρ]
            have h := FDRep.hom_hom_hom_comm f (e g)
            dsimp only [V] at h
            rw [FDRep.of_ρ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
              e.symm_apply_apply] at h
            exact h }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun f :=
        { hom := f.hom
          comm g := FGModuleCat.hom_ext <| by
            rw [FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_comp, FDRep.hom_hom_action_ρ]
            dsimp only [V]
            rw [FDRep.of_ρ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
            exact FDRep.hom_hom_hom_comm f (e.symm g) }
      left_inv _ := rfl
      right_inv _ := rfl }
  have hV_end : Module.finrank (splittingField G) (V ⟶ V) = 1 :=
    (LinearEquiv.finrank_eq endEquiv).trans hV'_end
  let eLin0 := FDRep.isoToLinearEquiv φ
  let eLin : FDRep.of (Representation.baseChange ℂ V.ρ) ≃ₗ[ℂ] W := eLin0
  have heLin : ∀ x, eLin x = φ.hom.hom.hom x := fun _ ↦ rfl
  let ψ : FDRep.of (Representation.baseChange ℂ V.ρ) ≅ W :=
    LinearEquiv.toFDRepIso eLin fun g x ↦ by
      have hcomm := LinearMap.congr_fun (FDRep.hom_hom_hom_comm φ.hom (e.symm g)) x
      rw [heLin, heLin]
      simpa [V, W', FDRep.of_ρ'] using hcomm
  exact ⟨V, hV_simp, hV_end, ⟨ψ⟩⟩

/-- Every irreducible complex character of $G$ takes values in `splittingField G`. -/
theorem mem_splittingField_of_mem_irreducibleCharacters {χ : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters ℂ G) (g : G) :
    χ g ∈ splittingField G := by
  obtain ⟨d, ρ, -, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  exact FDRep.characterField_le_adjoin_of_isPrimitiveRoot (FDRep.of ρ)
    (isPrimitiveRoot_expPrimitiveRoot G) ((FDRep.of ρ).character_mem_characterField ℚ g)

/-- Every virtual character of $G$ takes values in `splittingField G`. -/
theorem mem_splittingField_of_mem_virtualCharacters {χ : G → ℂ}
    (hχ : χ ∈ virtualCharacters ℂ G) (g : G) :
    χ g ∈ splittingField G := by
  rw [mem_virtualCharacters_iff] at hχ
  obtain ⟨m, hm⟩ := hχ
  rw [hm, Finset.sum_apply]
  refine sum_mem fun i _ ↦ ?_
  rw [Pi.smul_apply]
  simp only [smul_eq_mul]
  refine mul_mem (intCast_mem _ _) ?_
  exact mem_splittingField_of_mem_irreducibleCharacters G (irreducibleCharacter_mem ℂ i) g

/-- Every genuine character of $G$ takes values in `splittingField G`. -/
theorem mem_splittingField_of_isCharacter {χ : ClassFunction ℂ G} (hχ : IsCharacter χ) (g : G) :
    χ.1 g ∈ splittingField G :=
  mem_splittingField_of_mem_virtualCharacters G hχ.mem_virtualCharacters g

end SplittingField

section GaloisActionOnIrr

variable (G : Type*) [Group G] [Finite G]

/-- Transport of `irreducibleCharacters ℂ` along a group isomorphism. -/
def irreducibleCharactersEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (e : H₁ ≃* H₂) :
    irreducibleCharacters ℂ H₁ ≃ irreducibleCharacters ℂ H₂ where
  toFun χ := ⟨χ.1 ∘ e.symm, by
    obtain ⟨d, ρ, hρ, hχ⟩ := mem_irreducibleCharacters_iff.mp χ.2
    refine mem_irreducibleCharacters_iff.mpr ⟨d, ρ.comp e.symm.toMonoidHom, ?_, ?_⟩
    · exact isIrreducible_comp_mulEquiv_inv hρ e
    · ext x
      rw [← hχ]
      rfl⟩
  invFun χ := ⟨χ.1 ∘ e, by
    obtain ⟨d, ρ, hρ, hχ⟩ := mem_irreducibleCharacters_iff.mp χ.2
    refine mem_irreducibleCharacters_iff.mpr ⟨d, ρ.comp e.toMonoidHom, ?_, ?_⟩
    · exact isIrreducible_comp_mulEquiv hρ e
    · ext x
      rw [← hχ]
      rfl⟩
  left_inv χ := Subtype.ext (by ext x; simp)
  right_inv χ := Subtype.ext (by ext x; simp)

/-- The action of $\mathcal{G} = \mathrm{Gal}(F/\mathbb{Q})$ on $\mathrm{Irr}(G)$ obtained via
Brauer's splitting theorem (`IsPrimitiveRoot.cyclotomicIrreducibleCharacterAction`). -/
noncomputable def galIrrAction :
    Gal(splittingField G/ℚ) →* Equiv.Perm (irreducibleCharacters ℂ G) :=
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let _ : Finite (Shrink.{0} G) := Finite.of_equiv G e.symm.toEquiv
  let eqv := irreducibleCharactersEquiv e
  let act0 : Gal(splittingField G/ℚ) →* Equiv.Perm (irreducibleCharacters ℂ (Shrink.{0} G)) :=
    (isPrimitiveRoot_splittingFieldRoot G).cyclotomicIrreducibleCharacterAction
      (dvd_of_eq (exponent_mulEquiv e))
  { toFun σ := eqv.permCongr (act0 σ)
    map_one' := by
      ext χ x
      simp [act0]
    map_mul' σ₁ σ₂ := by
      ext χ x
      simp [act0] }

/-- Power-map formula for the Galois action on irreducible characters:
$(\sigma \cdot \chi)(g) = \chi(g^m)$ where $\sigma(\zeta) = \zeta^m$. -/
@[simp]
theorem galIrrAction_apply_pow (σ : Gal(splittingField G/ℚ))
    (χ : irreducibleCharacters ℂ G) (g : G) :
    (galIrrAction G σ χ).1 g =
      χ.1 (g ^ ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ :
        ZMod (Monoid.exponent G)).val) := by
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let _ : Finite (Shrink.{0} G) := Finite.of_equiv G e.symm.toEquiv
  dsimp only [galIrrAction, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply]
  change ((isPrimitiveRoot_splittingFieldRoot G).cyclotomicIrreducibleCharacterAction
    (dvd_of_eq (exponent_mulEquiv e)) σ ((irreducibleCharactersEquiv e).symm χ)).1 (e.symm g) = _
  rw [IsPrimitiveRoot.cyclotomicIrreducibleCharacterAction_apply]
  change χ.1 (e (e.symm g ^ ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ :
    ZMod (Monoid.exponent G)).val)) = _
  rw [map_pow, e.apply_symm_apply]

/-- Value-level formula for the Galois action on irreducible characters:
$(\sigma \cdot \chi)(g) = \sigma(\chi(g))$. -/
theorem galIrrAction_apply_eq_map (σ : Gal(splittingField G/ℚ))
    (χ : irreducibleCharacters ℂ G) (g : G) :
    (galIrrAction G σ χ).1 g =
      (σ ⟨χ.1 g, mem_splittingField_of_mem_irreducibleCharacters G χ.2 g⟩ : ℂ) := by
  rw [galIrrAction_apply_pow]
  obtain ⟨d, ρ, -, hχ⟩ := mem_irreducibleCharacters_iff.mp χ.2
  have hχpow : χ.1 (g ^ ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ :
      ZMod (Monoid.exponent G)).val) =
      ρ.character (g ^ ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ :
        ZMod (Monoid.exponent G)).val) := by rw [← hχ]
  rw [hχpow]
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let e : Shrink.{0} G ≃* G := Shrink.mulEquiv
  let _ : Finite (Shrink.{0} G) := Finite.of_equiv G e.symm.toEquiv
  let _ : Invertible (Nat.card (Shrink.{0} G) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hvirt : χ.1 ∘ e ∈ virtualCharacters ℂ (Shrink.{0} G) := by
    rw [virtualCharacters_eq_closure_irreducibleCharacters]
    exact AddSubgroup.subset_closure ((irreducibleCharactersEquiv e).symm χ).2
  let eqv := (isPrimitiveRoot_splittingFieldRoot G).cyclotomicVirtualCharacterEquiv
    (L := ℂ) (dvd_of_eq (exponent_mulEquiv e))
  obtain ⟨ψ, hψ⟩ := eqv.surjective ⟨χ.1 ∘ e, hvirt⟩
  have hψ_val : ψ.1 (e.symm g) =
      ⟨χ.1 g, mem_splittingField_of_mem_irreducibleCharacters G χ.2 g⟩ := by
    apply (algebraMap (splittingField G) ℂ).injective
    have h1 := congrFun (congrArg Subtype.val hψ) (e.symm g)
    simpa [eqv] using h1
  have hpow_eq := IsPrimitiveRoot.cyclotomicVirtualCharacterAction_apply (L := ℂ)
    (isPrimitiveRoot_splittingFieldRoot G) (dvd_of_eq (exponent_mulEquiv e)) σ ⟨χ.1 ∘ e, hvirt⟩
    (e.symm g)
  have heqv_eq := IsPrimitiveRoot.cyclotomicVirtualCharacterAction_equiv_apply (L := ℂ)
    (isPrimitiveRoot_splittingFieldRoot G) (dvd_of_eq (exponent_mulEquiv e)) σ ψ (e.symm g)
  change (Multiplicative.toAdd
      ((isPrimitiveRoot_splittingFieldRoot G).cyclotomicVirtualCharacterAction
        (dvd_of_eq (exponent_mulEquiv e)) σ) (eqv ψ)).1 (e.symm g) = _ at heqv_eq
  rw [hψ] at heqv_eq
  rw [← hψ_val]
  have hres := heqv_eq.symm.trans hpow_eq
  have hrhs : (χ.1 ∘ e) (e.symm g ^ ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ :
      ZMod (Monoid.exponent G)).val) =
      ρ.character (g ^ ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ :
        ZMod (Monoid.exponent G)).val) := by
    simp [Function.comp_apply, map_pow, e.apply_symm_apply, hχpow]
  rw [← hrhs]
  exact hres.symm

/-- The `MulAction` of $\mathrm{Gal}(F/\mathbb{Q})$ on `irreducibleCharacters ℂ G`. -/
noncomputable instance galIrrMulAction :
    MulAction Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G) :=
  MulAction.compHom (irreducibleCharacters ℂ G) (galIrrAction G)

end GaloisActionOnIrr

section FieldOfValuesAndLemma9_17

variable (G : Type*) [Group G] [Finite G]

/-- The field of character values $\mathbb{Q}(\chi) \subseteq \mathbb{C}$ generated by the
values of $\chi$. -/
noncomputable def characterValuesField (χ : G → ℂ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range χ)

/-- For any irreducible character $\chi \in \mathrm{Irr}(G)$, $\mathbb{Q}(\chi) \le F$. -/
lemma characterValuesField_le_splittingField {χ : G → ℂ} (hχ : χ ∈ irreducibleCharacters ℂ G) :
    characterValuesField G χ ≤ splittingField G := by
  rw [characterValuesField, IntermediateField.adjoin_le_iff]
  rintro - ⟨g, rfl⟩
  exact mem_splittingField_of_mem_irreducibleCharacters G hχ g

/-- For any irreducible character $\chi \in \mathrm{Irr}(G)$, $\mathbb{Q}(\chi)$ is finite
dimensional over $\mathbb{Q}$. -/
lemma finiteDimensional_characterValuesField {χ : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters ℂ G) :
    FiniteDimensional ℚ (characterValuesField G χ) := by
  let _ : FiniteDimensional ℚ (splittingField G) :=
    IsCyclotomicExtension.finiteDimensional {Monoid.exponent G} ℚ (splittingField G)
  exact Module.Finite.of_injective
    (IntermediateField.inclusion (characterValuesField_le_splittingField G hχ)).toLinearMap
    (IntermediateField.inclusion (characterValuesField_le_splittingField G hχ)).injective

private noncomputable def characterValuesSubfieldInSplitting {χ : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters ℂ G) : IntermediateField ℚ (splittingField G) :=
  IntermediateField.adjoin ℚ
    (Set.range (fun g : G ↦ (⟨χ g, mem_splittingField_of_mem_irreducibleCharacters G hχ g⟩ :
      splittingField G)))

private lemma lift_characterValuesSubfieldInSplitting {χ : G → ℂ}
    (hχ : χ ∈ irreducibleCharacters ℂ G) :
    IntermediateField.lift (characterValuesSubfieldInSplitting G hχ) =
      characterValuesField G χ := by
  rw [characterValuesSubfieldInSplitting, IntermediateField.lift_adjoin, characterValuesField,
    ← Set.range_comp]
  rfl

/-- Since $F/\mathbb{Q}$ is abelian Galois, $\mathbb{Q}(\chi)/\mathbb{Q}$ is Galois for every
$\chi \in \mathrm{Irr}(G)$. -/
theorem isGalois_characterValuesField {χ : G → ℂ} (hχ : χ ∈ irreducibleCharacters ℂ G) :
    IsGalois ℚ (characterValuesField G χ) := by
  let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ : FiniteDimensional ℚ (splittingField G) :=
    IsCyclotomicExtension.finiteDimensional {Monoid.exponent G} ℚ (splittingField G)
  let eqvAut : Gal(splittingField G/ℚ) ≃* (ZMod (Monoid.exponent G))ˣ :=
    IsCyclotomicExtension.autEquivPow (splittingField G)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos (Monoid.exponent G)))
  have hcomm : ∀ a b : Gal(splittingField G/ℚ), a * b = b * a := fun a b ↦
    eqvAut.injective (by rw [map_mul, map_mul, mul_comm])
  let E_F := characterValuesSubfieldInSplitting G hχ
  let H := E_F.fixingSubgroup
  let _ : Subgroup.Normal H :=
    ⟨fun x hx y ↦ by
      have hconj : y * x * y⁻¹ = x := by rw [hcomm y x, mul_assoc, mul_inv_cancel, mul_one]
      simpa [hconj] using hx⟩
  have hfix : IntermediateField.fixedField H = E_F := IsGalois.fixedField_fixingSubgroup E_F
  have hgal_fix : IsGalois ℚ (IntermediateField.fixedField H) :=
    IsGalois.of_fixedField_normal_subgroup H
  have hgal_EF : IsGalois ℚ E_F := hfix ▸ hgal_fix
  let eEF : E_F ≃ₐ[ℚ] characterValuesField G χ :=
    (IntermediateField.liftAlgEquiv E_F).trans
      (IntermediateField.equivOfEq (lift_characterValuesSubfieldInSplitting G hχ))
  exact IsGalois.of_algEquiv eEF

/-- The twist $\chi^\sigma$ of an irreducible character $\chi$ by $\sigma \in
\mathrm{Gal}(\mathbb{Q}(\chi)/\mathbb{Q})$. -/
noncomputable def galFieldOfValuesIrrMap (χ : irreducibleCharacters ℂ G)
    (σ : Gal(characterValuesField G χ.1/ℚ)) : G → ℂ :=
  fun g ↦ (σ ⟨χ.1 g, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self g)⟩ : ℂ)

/-- Orbit of an irreducible character $\chi \in \mathrm{Irr}(G)$ under
$\mathrm{Gal}(F/\mathbb{Q})$ equals
$\{\chi^\sigma \mid \sigma \in \mathrm{Gal}(\mathbb{Q}(\chi)/\mathbb{Q})\}$. -/
theorem galOrbit_eq_galFieldOfValues_orbit (χ : irreducibleCharacters ℂ G) :
    (fun ψ : irreducibleCharacters ℂ G ↦ ψ.1) ''
        MulAction.orbit Gal(splittingField G/ℚ) χ =
      Set.range (galFieldOfValuesIrrMap G χ) := by
  let _ : IsGalois ℚ (characterValuesField G χ.1) := isGalois_characterValuesField G χ.2
  let hle := characterValuesField_le_splittingField G χ.2
  let ι : characterValuesField G χ.1 →ₐ[ℚ] splittingField G := IntermediateField.inclusion hle
  let _ : Algebra (characterValuesField G χ.1) (splittingField G) := ι.toAlgebra
  let _ : IsScalarTower ℚ (characterValuesField G χ.1) (splittingField G) :=
    IsScalarTower.of_algebraMap_eq' rfl
  ext f
  constructor
  · rintro ⟨ψ, ⟨τ, rfl⟩, rfl⟩
    let σ : Gal(characterValuesField G χ.1/ℚ) :=
      AlgEquiv.restrictNormalHom (characterValuesField G χ.1) τ
    refine ⟨σ, funext fun g ↦ ?_⟩
    dsimp only
    change galFieldOfValuesIrrMap G χ σ g = (galIrrAction G τ χ).1 g
    rw [galIrrAction_apply_eq_map, galFieldOfValuesIrrMap]
    have hcomm := AlgEquiv.restrictNormal_commutes τ (characterValuesField G χ.1)
      ⟨χ.1 g, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self g)⟩
    have hval := congrArg (algebraMap (splittingField G) ℂ) hcomm
    exact hval
  · rintro ⟨σ, rfl⟩
    obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective (splittingField G) σ
    refine ⟨galIrrAction G τ χ, ⟨τ, rfl⟩, funext fun g ↦ ?_⟩
    dsimp only
    rw [galIrrAction_apply_eq_map, galFieldOfValuesIrrMap, ← hτ]
    have hcomm := AlgEquiv.restrictNormal_commutes τ (characterValuesField G χ.1)
      ⟨χ.1 g, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self g)⟩
    have hval := congrArg (algebraMap (splittingField G) ℂ) hcomm
    exact hval.symm

omit [Finite G] in
/-- Distinct elements of $\mathrm{Gal}(\mathbb{Q}(\chi)/\mathbb{Q})$ produce distinct characters
$\chi^\sigma$. -/
theorem galFieldOfValuesIrrMap_injective (χ : irreducibleCharacters ℂ G) :
    Function.Injective (galFieldOfValuesIrrMap G χ) := by
  intro σ₁ σ₂ h
  ext x
  have hx : (x : ℂ) ∈ IntermediateField.adjoin ℚ (Set.range χ.1) := x.2
  have hmatch : ∀ y : ℂ, ∀ hy : y ∈ IntermediateField.adjoin ℚ (Set.range χ.1),
      (σ₁ ⟨y, hy⟩ : ℂ) = (σ₂ ⟨y, hy⟩ : ℂ) := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨g, rfl⟩ := hz
      exact congrFun h g
    | algebraMap q =>
      change (σ₁ (algebraMap ℚ (characterValuesField G χ.1) q) : ℂ) =
        (σ₂ (algebraMap ℚ (characterValuesField G χ.1) q) : ℂ)
      simp
    | add a b ha hb iha ihb =>
      have ha1 : (⟨a + b, IntermediateField.add_mem _ ha hb⟩ : characterValuesField G χ.1) =
          ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
      simpa [ha1] using congrArg₂ (· + ·) iha ihb
    | mul a b ha hb iha ihb =>
      have hm1 : (⟨a * b, IntermediateField.mul_mem _ ha hb⟩ : characterValuesField G χ.1) =
          ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
      simpa [hm1] using congrArg₂ (· * ·) iha ihb
    | inv a ha iha =>
      have hi1 : (⟨a⁻¹, IntermediateField.inv_mem _ ha⟩ : characterValuesField G χ.1) =
          (⟨a, ha⟩)⁻¹ := rfl
      simpa [hi1] using congrArg Inv.inv iha
  exact hmatch x.1 hx

end FieldOfValuesAndLemma9_17

section Rationalization

variable (G : Type*) [Group G] [Finite G]

/-- An element in the $\mathrm{Gal}(F/\mathbb{Q})$-orbit of an irreducible character $\chi$,
considered as a `ClassFunction ℂ G`. -/
@[expose]
noncomputable def irrToClassFunction (χ : irreducibleCharacters ℂ G) : ClassFunction ℂ G :=
  ⟨χ.1, by
    have hvirt : χ.1 ∈ virtualCharacters ℂ G := by
      rw [virtualCharacters_eq_closure_irreducibleCharacters]
      exact AddSubgroup.subset_closure χ.2
    exact virtualCharacters_le_classFunction hvirt⟩

/-- Evaluating `irrToClassFunction G χ` at `g : G`. -/
@[simp]
lemma irrToClassFunction_apply (χ : irreducibleCharacters ℂ G) (g : G) :
    (irrToClassFunction G χ).1 g = χ.1 g :=
  rfl

/-- Viewing an element of `irreducibleCharacters ℂ G` as a `ClassFunction ℂ G` gives a character. -/
lemma irrToClassFunction_isCharacter (χ : irreducibleCharacters ℂ G) :
    IsCharacter (irrToClassFunction G χ) := by
  obtain ⟨i, hi⟩ := exists_irreducibleCharacter_eq ℂ χ.2
  have hmem := irreducibleCharacter_isCharacter (G := G) i
  have heq : ClassFunction.ofCharacter (irreducibleRepresentation ℂ i) =
      irrToClassFunction G χ := by
    ext g
    rw [ClassFunction.ofCharacter_apply, character_irreducibleRepresentation, hi,
      irrToClassFunction_apply]
  rwa [heq] at hmem

/-- The rationalization
$\chi^{\mathrm{rat}} = \sum_{\sigma \in \mathrm{Gal}(\mathbb{Q}(\chi)/\mathbb{Q})} \chi^\sigma$
of an irreducible character $\chi \in \mathrm{Irr}(G)$. -/
noncomputable def rationalization (χ : irreducibleCharacters ℂ G) : ClassFunction ℂ G :=
  let _ : FiniteDimensional ℚ (characterValuesField G χ.1) :=
    finiteDimensional_characterValuesField G χ.2
  let _ : IsGalois ℚ (characterValuesField G χ.1) := isGalois_characterValuesField G χ.2
  let _ : Fintype Gal(characterValuesField G χ.1/ℚ) := Fintype.ofFinite _
  ∑ σ : Gal(characterValuesField G χ.1/ℚ),
    ⟨galFieldOfValuesIrrMap G χ σ, by
      have hmem : galFieldOfValuesIrrMap G χ σ ∈
          (fun ψ : irreducibleCharacters ℂ G ↦ ψ.1) ''
            MulAction.orbit Gal(splittingField G/ℚ) χ := by
        rw [galOrbit_eq_galFieldOfValues_orbit]
        exact ⟨σ, rfl⟩
      obtain ⟨ψ, -, hψ⟩ := hmem
      rw [← hψ]
      exact (irrToClassFunction G ψ).2⟩

/-- Evaluation of `rationalization G χ` at `g : G`. -/
lemma rationalization_apply (χ : irreducibleCharacters ℂ G) (g : G) :
    let _ : FiniteDimensional ℚ (characterValuesField G χ.1) :=
      finiteDimensional_characterValuesField G χ.2
    let _ : Fintype Gal(characterValuesField G χ.1/ℚ) := Fintype.ofFinite _
    (rationalization G χ).1 g =
      ∑ σ : Gal(characterValuesField G χ.1/ℚ), galFieldOfValuesIrrMap G χ σ g := by
  classical
  let _ : FiniteDimensional ℚ (characterValuesField G χ.1) :=
    finiteDimensional_characterValuesField G χ.2
  let _ : IsGalois ℚ (characterValuesField G χ.1) := isGalois_characterValuesField G χ.2
  dsimp only [rationalization]
  rw [Submodule.coe_sum, Finset.sum_apply]

/-- `rationalization G χ` equals the sum over the $\mathrm{Gal}(F/\mathbb{Q})$-orbit of $\chi$. -/
theorem rationalization_eq_sum_orbit (χ : irreducibleCharacters ℂ G) :
    rationalization G χ =
      ∑ ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) χ)).toFinset,
        irrToClassFunction G ψ := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : FiniteDimensional ℚ (splittingField G) :=
    IsCyclotomicExtension.finiteDimensional {Monoid.exponent G} ℚ (splittingField G)
  let _ : FiniteDimensional ℚ (characterValuesField G χ.1) :=
    finiteDimensional_characterValuesField G χ.2
  let _ : IsGalois ℚ (characterValuesField G χ.1) := isGalois_characterValuesField G χ.2
  let _ : Fintype Gal(characterValuesField G χ.1/ℚ) := Fintype.ofFinite _
  let orb := (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) χ)).toFinset
  let f : Gal(characterValuesField G χ.1/ℚ) → irreducibleCharacters ℂ G := fun σ ↦
    ⟨galFieldOfValuesIrrMap G χ σ, by
      have hmem : galFieldOfValuesIrrMap G χ σ ∈
          (fun ψ : irreducibleCharacters ℂ G ↦ ψ.1) ''
            MulAction.orbit Gal(splittingField G/ℚ) χ := by
        rw [galOrbit_eq_galFieldOfValues_orbit]
        exact ⟨σ, rfl⟩
      obtain ⟨ψ, -, hψ⟩ := hmem
      exact hψ ▸ ψ.2⟩
  have hf_inj : Function.Injective f := fun σ₁ σ₂ h ↦
    galFieldOfValuesIrrMap_injective G χ (congrArg Subtype.val h)
  have hf_mem : ∀ σ, f σ ∈ orb := fun σ ↦ by
    rw [Set.Finite.mem_toFinset]
    have hmem : galFieldOfValuesIrrMap G χ σ ∈
        (fun ψ : irreducibleCharacters ℂ G ↦ ψ.1) ''
          MulAction.orbit Gal(splittingField G/ℚ) χ := by
      rw [galOrbit_eq_galFieldOfValues_orbit]
      exact ⟨σ, rfl⟩
    obtain ⟨ψ, hψ_orb, hψ_eq⟩ := hmem
    have hpsi : f σ = ψ := Subtype.ext hψ_eq.symm
    exact hpsi ▸ hψ_orb
  have hf_surj : ∀ ψ ∈ orb, ∃ σ, f σ = ψ := fun ψ hψ ↦ by
    rw [Set.Finite.mem_toFinset] at hψ
    have hmem : ψ.1 ∈ Set.range (galFieldOfValuesIrrMap G χ) := by
      rw [← galOrbit_eq_galFieldOfValues_orbit]
      exact ⟨ψ, hψ, rfl⟩
    obtain ⟨σ, hσ⟩ := hmem
    exact ⟨σ, Subtype.ext hσ⟩
  dsimp only [rationalization]
  rw [← Finset.sum_coe_sort orb]
  let e : Gal(characterValuesField G χ.1/ℚ) ≃ orb :=
    Equiv.ofBijective (fun σ ↦ ⟨f σ, hf_mem σ⟩)
      ⟨fun σ₁ σ₂ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨ψ, hψ⟩ ↦ by
        obtain ⟨σ, hσ⟩ := hf_surj ψ hψ
        exact ⟨σ, Subtype.ext hσ⟩⟩
  refine Fintype.sum_equiv e _ _ fun σ ↦ Subtype.ext rfl

/-- Every rationalization $\chi^{\mathrm{rat}}$ is a character of $G$. -/
theorem rationalization_isCharacter (χ : irreducibleCharacters ℂ G) :
    IsCharacter (rationalization G χ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [rationalization_eq_sum_orbit]
  let orb := (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) χ)).toFinset
  have hχ_mem : χ ∈ orb := (Set.Finite.mem_toFinset _).mpr (MulAction.mem_orbit_self χ)
  let s := orb.erase χ
  have hdecomp : (∑ ψ ∈ orb, irrToClassFunction G ψ) =
      irrToClassFunction G χ + ∑ ψ ∈ s, irrToClassFunction G ψ :=
    (Finset.add_sum_erase orb (fun ψ ↦ irrToClassFunction G ψ) hχ_mem).symm
  rw [hdecomp]
  clear hdecomp
  induction s using Finset.induction with
  | empty => simpa using irrToClassFunction_isCharacter G χ
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, add_left_comm]
    exact (irrToClassFunction_isCharacter G a).add ih

/-- Every rationalization $\chi^{\mathrm{rat}}$ is rational-valued. -/
theorem rationalization_isRationalValued (χ : irreducibleCharacters ℂ G) :
    IsRationalValued (rationalization G χ).1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : FiniteDimensional ℚ (splittingField G) :=
    IsCyclotomicExtension.finiteDimensional {Monoid.exponent G} ℚ (splittingField G)
  intro g
  have hfix : ∀ τ : Gal(splittingField G/ℚ),
      τ ⟨(rationalization G χ).1 g,
        mem_splittingField_of_isCharacter G (rationalization_isCharacter G χ) g⟩ =
        ⟨(rationalization G χ).1 g,
          mem_splittingField_of_isCharacter G (rationalization_isCharacter G χ) g⟩ := by
    intro τ
    apply Subtype.ext
    let orb := (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) χ)).toFinset
    have hcoe : ((τ ⟨(rationalization G χ).1 g,
        mem_splittingField_of_isCharacter G (rationalization_isCharacter G χ) g⟩ :
        splittingField G) : ℂ) =
        ∑ ψ ∈ orb,
          (τ ⟨ψ.1 g, mem_splittingField_of_mem_irreducibleCharacters G ψ.2 g⟩ : ℂ) := by
      have hsum : (⟨(rationalization G χ).1 g,
          mem_splittingField_of_isCharacter G (rationalization_isCharacter G χ) g⟩ :
          splittingField G) =
          ∑ ψ ∈ orb,
            ⟨ψ.1 g, mem_splittingField_of_mem_irreducibleCharacters G ψ.2 g⟩ := by
        apply Subtype.ext
        have hr := congrFun (congrArg Subtype.val (rationalization_eq_sum_orbit G χ)) g
        simpa [orb, Submodule.coe_sum, Finset.sum_apply, irrToClassFunction_apply] using hr
      rw [hsum, map_sum]
      change (algebraMap (splittingField G) ℂ)
        (∑ ψ ∈ orb,
          τ ⟨ψ.1 g, mem_splittingField_of_mem_irreducibleCharacters G ψ.2 g⟩) = _
      rw [map_sum]
      rfl
    rw [hcoe]
    have hterm : ∀ ψ ∈ orb,
        (τ ⟨ψ.1 g, mem_splittingField_of_mem_irreducibleCharacters G ψ.2 g⟩ : ℂ) =
          (galIrrAction G τ ψ).1 g := fun ψ _ ↦ (galIrrAction_apply_eq_map G τ ψ g).symm
    have hsum_act : (∑ ψ ∈ orb,
        (τ ⟨ψ.1 g, mem_splittingField_of_mem_irreducibleCharacters G ψ.2 g⟩ : ℂ)) =
        ∑ ψ ∈ orb,
          (galIrrAction G τ ψ).1 g := Finset.sum_congr rfl hterm
    rw [hsum_act]
    have hbij : (∑ ψ ∈ orb, (galIrrAction G τ ψ).1 g) = ∑ ψ ∈ orb, ψ.1 g := by
      refine Finset.sum_bij (fun ψ _ ↦ galIrrAction G τ ψ)
        (fun ψ hψ ↦ (Set.Finite.mem_toFinset _).mpr (by
          obtain ⟨σ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hψ
          exact ⟨τ * σ, mul_smul τ σ χ⟩))
        (fun ψ₁ _ ψ₂ _ h ↦ (galIrrAction G τ).injective h)
        (fun ψ hψ ↦ ⟨galIrrAction G τ⁻¹ ψ,
          (Set.Finite.mem_toFinset _).mpr (by
            obtain ⟨σ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hψ
            exact ⟨τ⁻¹ * σ, mul_smul τ⁻¹ σ χ⟩), by
          change (galIrrAction G τ * galIrrAction G τ⁻¹) ψ = ψ
          rw [← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]
    have hr := congrFun (congrArg Subtype.val (rationalization_eq_sum_orbit G χ)) g
    simpa [orb, Submodule.coe_sum, Finset.sum_apply, irrToClassFunction_apply] using hr.symm
  let val : splittingField G :=
    ⟨(rationalization G χ).1 g,
      mem_splittingField_of_isCharacter G (rationalization_isCharacter G χ) g⟩
  have hmem_fix : val ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(splittingField G/ℚ)) :=
    fun ⟨τ, _⟩ ↦ hfix τ
  rw [IsGalois.fixedField_top] at hmem_fix
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hmem_fix
  refine ⟨q, ?_⟩
  simpa using congrArg (algebraMap (splittingField G) ℂ) hq

/-- Every rational-valued character is a nonnegative integer linear combination (not all $0$) of
the rationalizations of orbit representatives of $\mathrm{Gal}(F/\mathbb{Q})$ on
$\mathrm{Irr}(G)$. -/
theorem rationalCharacter_eq_sum_rationalization
    {L : Type*} [Fintype L]
    (rep : L → irreducibleCharacters ℂ G)
    (hrep : Function.Bijective (fun l : L ↦
      Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G))
        (rep l)))
    {χ : ClassFunction ℂ G} (hχ : IsCharacter χ) (hrat : IsRationalValued χ.1) :
    ∃ c : L → ℕ, c ≠ 0 ∧ χ = ∑ l : L, c l • rationalization G (rep l) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Fintype (irreducibleCharacters ℂ G) := Fintype.ofFinite _
  obtain ⟨m, hm_ne, hm_eq⟩ := isCharacter_iff.mp hχ
  let eqvIdx : Fin (Nat.card (ConjClasses G)) ≃ irreducibleCharacters ℂ G :=
    { toFun i := ⟨irreducibleCharacter ℂ i, irreducibleCharacter_mem ℂ i⟩
      invFun ψ := (exists_irreducibleCharacter_eq ℂ ψ.2).choose
      left_inv i := by
        have h := (exists_irreducibleCharacter_eq ℂ (irreducibleCharacter_mem ℂ i)).choose_spec
        have hinj : Function.Injective (irreducibleCharacter (G := G) ℂ) := by
          intro a b hab
          have hlin := linearIndependent_irreducibleCharacter (G := G) (k := ℂ)
          by_contra hne
          have hzero : ((1 : ℂ) • irreducibleCharacter ℂ a -
              (1 : ℂ) • irreducibleCharacter ℂ b) = 0 := by simp [hab]
          have hc : (Finsupp.single a (1 : ℂ) - Finsupp.single b 1) = 0 :=
            linearIndependent_iff.mp hlin (Finsupp.single a 1 - Finsupp.single b 1) (by
              simpa [Finsupp.linearCombination_single] using hzero)
          have hca := congrFun (congrArg DFunLike.coe hc) a
          simp [hne] at hca
        exact hinj h
      right_inv ψ := Subtype.ext
        (exists_irreducibleCharacter_eq ℂ ψ.2).choose_spec }
  let cψ : irreducibleCharacters ℂ G → ℕ := fun ψ ↦ m (eqvIdx.symm ψ)
  have hχ_sum : χ = ∑ ψ : irreducibleCharacters ℂ G, cψ ψ • irrToClassFunction G ψ := by
    ext g
    rw [hm_eq, Finset.sum_apply, Submodule.coe_sum, Finset.sum_apply,
      ← eqvIdx.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [cψ, eqvIdx]
    rw [Equiv.symm_apply_apply]
    simp [nsmul_eq_mul]
  have hcψ_inv : ∀ (τ : Gal(splittingField G/ℚ)) (ψ : irreducibleCharacters ℂ G),
      cψ (galIrrAction G τ ψ) = cψ ψ := by
    intro τ ψ
    have hact_eq : (∑ η : irreducibleCharacters ℂ G,
        ((cψ η : ℂ) • (galIrrAction G τ η).1)) =
        ∑ η : irreducibleCharacters ℂ G, (cψ η : ℂ) • η.1 := by
      ext g
      have h1 : (∑ η : irreducibleCharacters ℂ G,
          ((cψ η : ℂ) • (galIrrAction G τ η).1)) g =
          (τ ⟨χ.1 g, mem_splittingField_of_isCharacter G hχ g⟩ : ℂ) := by
        rw [Finset.sum_apply]
        have hcoe : (⟨χ.1 g, mem_splittingField_of_isCharacter G hχ g⟩ : splittingField G) =
            ∑ η : irreducibleCharacters ℂ G, (cψ η : splittingField G) *
              ⟨η.1 g, mem_splittingField_of_mem_irreducibleCharacters G η.2 g⟩ := by
          apply Subtype.ext
          have hg := congrFun (congrArg Subtype.val hχ_sum) g
          simpa [Submodule.coe_sum, Finset.sum_apply, nsmul_eq_mul] using hg
        rw [hcoe, map_sum]
        change _ = (algebraMap (splittingField G) ℂ)
          (∑ η : irreducibleCharacters ℂ G, τ ((cψ η : splittingField G) *
            ⟨η.1 g, mem_splittingField_of_mem_irreducibleCharacters G η.2 g⟩))
        rw [map_sum]
        refine Finset.sum_congr rfl fun η _ ↦ ?_
        rw [map_mul, map_natCast, Pi.smul_apply, smul_eq_mul,
          map_mul (algebraMap (splittingField G) ℂ),
          map_natCast (algebraMap (splittingField G) ℂ),
          galIrrAction_apply_eq_map]
        rfl
      have h2 : (∑ η : irreducibleCharacters ℂ G, (cψ η : ℂ) • η.1) g = χ.1 g := by
        have hg := congrFun (congrArg Subtype.val hχ_sum) g
        simpa [Submodule.coe_sum, Finset.sum_apply, nsmul_eq_mul] using hg.symm
      obtain ⟨q, hq⟩ := hrat g
      have hτq : (τ ⟨χ.1 g, mem_splittingField_of_isCharacter G hχ g⟩ : ℂ) = χ.1 g := by
        have hsub : (⟨χ.1 g, mem_splittingField_of_isCharacter G hχ g⟩ : splittingField G) =
            algebraMap ℚ (splittingField G) q := by
          apply (algebraMap (splittingField G) ℂ).injective
          simpa using hq.symm
        rw [hsub, AlgEquiv.commutes]
        simpa using hq
      rw [h1, h2, hτq]
    have hreidx : (∑ η : irreducibleCharacters ℂ G, ((cψ η : ℂ) • (galIrrAction G τ η).1)) =
        ∑ η : irreducibleCharacters ℂ G, (cψ (galIrrAction G τ⁻¹ η) : ℂ) • η.1 := by
      refine Fintype.sum_equiv (galIrrAction G τ) _ _ fun η ↦ ?_
      change (cψ η : ℂ) • (galIrrAction G τ η).1 =
        (cψ (galIrrAction G τ⁻¹ (galIrrAction G τ η)) : ℂ) • (galIrrAction G τ η).1
      have hinv : galIrrAction G τ⁻¹ (galIrrAction G τ η) = η := by
        change (galIrrAction G τ⁻¹ * galIrrAction G τ) η = η
        rw [← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      rw [hinv]
    rw [hreidx] at hact_eq
    have hdiff : ∑ i : Fin (Nat.card (ConjClasses G)),
        (((cψ (galIrrAction G τ⁻¹ (eqvIdx i)) : ℂ) - (cψ (eqvIdx i) : ℂ)) •
          irreducibleCharacter ℂ i) = 0 := by
      have hsub := sub_eq_zero.mpr hact_eq
      rw [← Finset.sum_sub_distrib, ← eqvIdx.sum_comp] at hsub
      convert hsub using 2 with i _
      rw [sub_smul]
      rfl
    have hlin := Fintype.linearIndependent_iff.mp
      (linearIndependent_irreducibleCharacter (G := G) (k := ℂ))
      (fun i ↦ (cψ (galIrrAction G τ⁻¹ (eqvIdx i)) : ℂ) - (cψ (eqvIdx i) : ℂ)) hdiff
    have hlin_val := hlin (eqvIdx.symm (galIrrAction G τ ψ))
    rw [eqvIdx.apply_symm_apply] at hlin_val
    have hinv : galIrrAction G τ⁻¹ (galIrrAction G τ ψ) = ψ := by
      change (galIrrAction G τ⁻¹ * galIrrAction G τ) ψ = ψ
      rw [← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rw [hinv] at hlin_val
    have heq : (cψ ψ : ℂ) = cψ (galIrrAction G τ ψ) := sub_eq_zero.mp hlin_val
    exact (Nat.cast_injective heq).symm
  let c : L → ℕ := fun l ↦ cψ (rep l)
  refine ⟨c, ?_, ?_⟩
  · intro hc
    apply hm_ne
    funext i
    let q := Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ)
      (irreducibleCharacters ℂ G)) (eqvIdx i)
    obtain ⟨l, hl⟩ := hrep.2 q
    have horb : eqvIdx i ∈ MulAction.orbit Gal(splittingField G/ℚ) (rep l) :=
      Quotient.exact hl.symm
    obtain ⟨τ, hτ⟩ := horb
    have hci : m i = c l := by
      change m i = cψ (rep l)
      rw [← eqvIdx.symm_apply_apply i]
      change cψ (eqvIdx i) = cψ (rep l)
      rw [← hτ]
      exact hcψ_inv τ (rep l)
    have hcl0 : c l = 0 := congrFun hc l
    exact hci.trans hcl0
  · let qOf : irreducibleCharacters ℂ G → L := fun ψ ↦
      (Equiv.ofBijective _ hrep).symm
        (Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G)) ψ)
    have hqOf_mem : ∀ ψ : irreducibleCharacters ℂ G,
        ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep (qOf ψ)))).toFinset := by
      intro ψ
      rw [Set.Finite.mem_toFinset]
      have hq : Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ)
          (irreducibleCharacters ℂ G)) (rep (qOf ψ)) =
          Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ)
            (irreducibleCharacters ℂ G)) ψ :=
        (Equiv.ofBijective _ hrep).apply_symm_apply _
      exact Quotient.exact hq.symm
    have hqOf_unique : ∀ (ψ : irreducibleCharacters ℂ G) (l : L),
        ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l))).toFinset →
          qOf ψ = l := by
      intro ψ l hmem
      rw [Set.Finite.mem_toFinset] at hmem
      apply (Equiv.ofBijective _ hrep).injective
      have hq : Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ)
          (irreducibleCharacters ℂ G)) (rep l) =
          Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ)
            (irreducibleCharacters ℂ G)) ψ :=
        Quotient.sound ((MulAction.orbitRel Gal(splittingField G/ℚ)
          (irreducibleCharacters ℂ G)).symm hmem)
      rw [(Equiv.ofBijective _ hrep).apply_symm_apply]
      exact hq.symm
    have hsplit_sum : (∑ ψ : irreducibleCharacters ℂ G, cψ ψ • irrToClassFunction G ψ) =
        ∑ l : L, ∑ ψ ∈
          (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l))).toFinset,
          cψ ψ • irrToClassFunction G ψ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := qOf) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h ▸ hqOf_mem ψ, fun h ↦ hqOf_unique ψ l h⟩
    rw [hχ_sum, hsplit_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [rationalization_eq_sum_orbit, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
    obtain ⟨τ, hτ⟩ := (Set.Finite.mem_toFinset _).mp hψ
    have hcp : cψ ψ = c l := by
      rw [← hτ]
      exact hcψ_inv τ (rep l)
    rw [hcp]

/-- The rationalizations of a complete set of representatives of the
$\mathrm{Gal}(F/\mathbb{Q})$-orbits on $\mathrm{Irr}(G)$ are linearly independent over
$\mathbb{C}$. -/
theorem rationalization_linearIndependent
    {L : Type*} (rep : L → irreducibleCharacters ℂ G)
    (hinj : Function.Injective (fun l : L ↦
      Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G))
        (rep l))) :
    LinearIndependent ℂ (fun l : L ↦ rationalization G (rep l)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Fintype (irreducibleCharacters ℂ G) := Fintype.ofFinite _
  refine linearIndependent_iff'.mpr fun s c hc l hl ↦ ?_
  have hr : ∀ l' : L, rationalization G (rep l') =
      ∑ ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l'))).toFinset,
        irrToClassFunction G ψ := fun l' ↦ rationalization_eq_sum_orbit G (rep l')
  simp_rw [hr, Finset.smul_sum] at hc
  let idx : irreducibleCharacters ℂ G → Fin (Nat.card (ConjClasses G)) := fun ψ ↦
    (exists_irreducibleCharacter_eq ℂ ψ.2).choose
  let i₀ := idx (rep l)
  have hi₀_spec : irreducibleCharacter ℂ i₀ = (rep l).1 :=
    (exists_irreducibleCharacter_eq ℂ (rep l).2).choose_spec
  have hpair := congrArg (fun f : ClassFunction ℂ G ↦
    ClassFunction.characterPairing f
      (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i₀))) hc
  simp only [map_zero, LinearMap.zero_apply] at hpair
  have hpair_term : ∀ l' ∈ s,
      ClassFunction.characterPairing
        (∑ ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l'))).toFinset,
          c l' • irrToClassFunction G ψ)
        (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i₀)) =
        if l' = l then c l' else 0 := by
    intro l' _
    have hlin_sum : ClassFunction.characterPairing
        (∑ ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l'))).toFinset,
          c l' • irrToClassFunction G ψ)
        (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i₀)) =
        ∑ ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l'))).toFinset,
          c l' * ClassFunction.characterPairing (irrToClassFunction G ψ)
            (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i₀)) := by
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hlin_sum]
    have horth_ψ : ∀ ψ : irreducibleCharacters ℂ G,
        ClassFunction.characterPairing (irrToClassFunction G ψ)
          (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i₀)) =
          if ψ = rep l then 1 else 0 := by
      intro ψ
      have heq_ψ : irrToClassFunction G ψ =
          ClassFunction.ofCharacter (irreducibleRepresentation ℂ (idx ψ)) := by
        ext g
        rw [irrToClassFunction_apply, ClassFunction.ofCharacter_apply,
          character_irreducibleRepresentation, (exists_irreducibleCharacter_eq ℂ ψ.2).choose_spec]
      rw [heq_ψ, characterPairing_ofCharacter_irreducibleRepresentation_orthonormal]
      by_cases hψ : ψ = rep l
      · subst hψ
        simp [i₀]
      · have hne : idx ψ ≠ i₀ := by
          intro heq
          apply hψ
          apply Subtype.ext
          have hidx_ψ : irreducibleCharacter ℂ (idx ψ) = ψ.1 :=
            (exists_irreducibleCharacter_eq ℂ ψ.2).choose_spec
          rw [← hidx_ψ, heq, hi₀_spec]
        simp [hψ, hne]
    simp_rw [horth_ψ]
    by_cases hl' : l' = l
    · rw [hl', ite_eq_left rfl]
      have hmem : rep l ∈
          (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l))).toFinset :=
        (Set.Finite.mem_toFinset _).mpr (MulAction.mem_orbit_self _)
      rw [← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_left hmem, mul_one]
    · have hnotmem : rep l ∉
          (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l'))).toFinset := by
        rw [Set.Finite.mem_toFinset]
        intro hmem
        apply hl'
        apply hinj
        exact Quotient.sound ((MulAction.orbitRel Gal(splittingField G/ℚ)
          (irreducibleCharacters ℂ G)).symm hmem)
      rw [ite_eq_right hl', ← Finset.mul_sum, Finset.sum_ite_eq', ite_eq_right hnotmem, mul_zero]
  have hsum_pair : ClassFunction.characterPairing
      (∑ l' ∈ s,
        ∑ ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l'))).toFinset,
          c l' • irrToClassFunction G ψ)
      (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i₀)) = c l := by
    have hfold : ClassFunction.characterPairing
        (∑ l' ∈ s,
          ∑ ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l'))).toFinset,
            c l' • irrToClassFunction G ψ)
        (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i₀)) =
        ∑ l' ∈ s, ClassFunction.characterPairing
          (∑ ψ ∈ (Set.toFinite (MulAction.orbit Gal(splittingField G/ℚ) (rep l'))).toFinset,
            c l' • irrToClassFunction G ψ)
          (ClassFunction.ofCharacter (irreducibleRepresentation ℂ i₀)) := by
      simp [map_sum]
    rw [hfold]
    rw [Finset.sum_congr rfl fun l' hl' ↦ hpair_term l' hl']
    simp [hl]
  exact hsum_pair.symm.trans hpair

/-- The orbit rationalizations form a $\mathbb{C}$-basis of `rationalCharacterSpan G`. -/
noncomputable def basisRationalization :
    Module.Basis
      (Quotient (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G)))
      ℂ (rationalCharacterSpan G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Finite (Quotient (MulAction.orbitRel Gal(splittingField G/ℚ)
      (irreducibleCharacters ℂ G))) :=
    Finite.of_surjective
      (Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G)))
      Quotient.mk_surjective
  let _ : Fintype (Quotient (MulAction.orbitRel Gal(splittingField G/ℚ)
      (irreducibleCharacters ℂ G))) := Fintype.ofFinite _
  let Q := Quotient (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G))
  let rep : Q → irreducibleCharacters ℂ G := Quotient.out
  have hrep : Function.Bijective (fun q : Q ↦
      Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G))
        (rep q)) := by
    have hfun : (fun q : Q ↦
        Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G))
          (rep q)) = id := by
      ext q
      exact Quotient.out_eq q
    rw [hfun]
    exact Function.bijective_id
  let v : Q → rationalCharacterSpan G := fun q ↦
    ⟨rationalization G (rep q),
      mem_rationalCharacterSpan_of_isCharacter
        (rationalization_isCharacter G (rep q))
        (rationalization_isRationalValued G (rep q))⟩
  refine Module.Basis.mk
    (v := v)
    ((rationalization_linearIndependent G rep hrep.1).of_comp (rationalCharacterSpan G).subtype)
    (by
      rw [top_le_iff]
      have hle : rationalCharacterSpan G ≤
          Submodule.span ℂ (Set.range (fun q : Q ↦ rationalization G (rep q))) := by
        rw [rationalCharacterSpan_def, Submodule.span_le]
        rintro χ ⟨hχ, hrat⟩
        obtain ⟨c, -, hceq⟩ := rationalCharacter_eq_sum_rationalization G rep hrep hχ hrat
        rw [hceq]
        exact Submodule.sum_mem _ fun q _ ↦ by
          rw [← Nat.cast_smul_eq_nsmul ℂ]
          exact Submodule.smul_mem _ (c q : ℂ) (Submodule.subset_span ⟨q, rfl⟩)
      refine Submodule.eq_top_iff'.mpr fun ⟨f, hf⟩ ↦ ?_
      have hmem : f ∈ Submodule.span ℂ
          (Set.range (fun q : Q ↦ rationalization G (rep q))) := hle hf
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hsub : (⟨f, hf⟩ : rationalCharacterSpan G) = ∑ q : Q, c q • v q :=
        Subtype.ext (by simpa [v, Submodule.coe_sum] using hc.symm)
      rw [hsub]
      exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))

/-- The number of conjugacy classes of cyclic subgroups of $G$ equals the number of orbits of
$\mathrm{Gal}(F/\mathbb{Q})$ on $\mathrm{Irr}(G)$. -/
theorem card_cyclicOrbitType_eq_card_galOrbits_irreducibleCharacters :
    Nat.card (CyclicOrbitType G) =
      Nat.card (Quotient (MulAction.orbitRel Gal(splittingField G/ℚ)
        (irreducibleCharacters ℂ G))) := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Finite (Quotient (MulAction.orbitRel Gal(splittingField G/ℚ)
      (irreducibleCharacters ℂ G))) :=
    Finite.of_surjective
      (Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ) (irreducibleCharacters ℂ G)))
      Quotient.mk_surjective
  let _ : Fintype (Quotient (MulAction.orbitRel Gal(splittingField G/ℚ)
      (irreducibleCharacters ℂ G))) := Fintype.ofFinite _
  rw [← finrank_rationalCharacterSpan G, Module.finrank_eq_card_basis (basisRationalization G),
    Nat.card_eq_fintype_card]

end Rationalization

section ConjugacyClassAction

variable (G : Type*) [Group G] [Finite G]

/-- The action of $\mathcal{G} = \mathrm{Gal}(F/\mathbb{Q})$ on the conjugacy classes of $G$
defined by $(g^G)^\sigma = (g^m)^G$, where $\sigma(\zeta) = \zeta^m$. -/
noncomputable def galConjAction :
    Gal(splittingField G/ℚ) →* Equiv.Perm (ConjClasses G) where
  toFun σ :=
    let _ : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    let u := (isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ
    ConjClasses.powEquiv (ZMod.val_coe_unit_coprime u).symm
  map_one' := by
    ext C
    simp only [map_one, Units.val_one, ConjClasses.powEquiv_apply, Equiv.Perm.one_apply]
    by_cases h1 : Monoid.exponent G = 1
    · obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
      have hg1 : g = 1 := by
        have h := Monoid.pow_exponent_eq_one g
        simpa [h1] using h
      simp [hg1]
    · have : Fact (1 < Monoid.exponent G) :=
        ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Monoid.exponent_ne_zero_of_finite, h1⟩⟩
      rw [ZMod.val_one, ConjClasses.pow_one]
  map_mul' σ τ := by
    ext C
    simp only [Equiv.Perm.mul_apply, ConjClasses.powEquiv_apply, map_mul, Units.val_mul,
      ConjClasses.pow_mul]
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rw [ConjClasses.mk_pow, ConjClasses.mk_pow]
    congr 1
    let n := Monoid.exponent G
    let _ : NeZero n := ⟨Monoid.exponent_ne_zero_of_finite⟩
    let u := (isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ
    let v := (isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ τ
    have hmul : (u * v : ZMod n).val ≡ (v : ZMod n).val * (u : ZMod n).val [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simp [u, v, mul_comm]
    have hg : g ^ n = 1 := Monoid.pow_exponent_eq_one g
    have hord : orderOf g ∣ n := Monoid.order_dvd_exponent g
    exact pow_eq_pow_iff_modEq.mpr (hmul.of_dvd hord)

/-- `galConjAction` maps `ConjClasses.mk g` to `ConjClasses.mk (g ^ m)`. -/
@[simp]
theorem galConjAction_mk (σ : Gal(splittingField G/ℚ)) (g : G) :
    galConjAction G σ (ConjClasses.mk g) =
      ConjClasses.mk (g ^ ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ :
        ZMod (Monoid.exponent G)).val) := by
  simp [galConjAction]

/-- The `MulAction` of $\mathrm{Gal}(F/\mathbb{Q})$ on `ConjClasses G`. -/
noncomputable instance galConjMulAction :
    MulAction Gal(splittingField G/ℚ) (ConjClasses G) :=
  MulAction.compHom (ConjClasses G) (galConjAction G)

/-- Compatibility between the Galois action on $\mathrm{Irr}(G)$ and on `ConjClasses G`:
$(\sigma \cdot \chi)(g) = \chi((g^G)^\sigma)$. -/
theorem galIrrAction_apply_eq_galConjAction (σ : Gal(splittingField G/ℚ))
    (χ : irreducibleCharacters ℂ G) (g : G) :
    (galIrrAction G σ χ).1 g =
      (ClassFunction.toConjClasses (irrToClassFunction G χ))
        (galConjAction G σ (ConjClasses.mk g)) := by
  rw [galIrrAction_apply_pow, galConjAction_mk, ClassFunction.toConjClasses_mk,
    irrToClassFunction_apply]

private lemma exists_coprime_modEq_of_coprime_dvd {d n k : ℕ} (hn : n ≠ 0)
    (hdk : d.Coprime k) : ∃ m : ℕ, n.Coprime m ∧ m ≡ k [MOD d] := by
  classical
  let s : Finset ℕ := n.primeFactors.filter (fun p ↦ ¬ p ∣ d ∧ ¬ p ∣ k)
  let t : ℕ := ∏ p ∈ s, p
  refine ⟨k + d * t, ?_, ?_⟩
  · by_contra hncop
    have hne : Nat.gcd n (k + d * t) ≠ 1 := hncop
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpn : p ∣ n := hpdvd.trans (Nat.gcd_dvd_left _ _)
    have hpm : p ∣ k + d * t := hpdvd.trans (Nat.gcd_dvd_right _ _)
    by_cases hpd : p ∣ d
    · have hpk : p ∣ k := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd t)).mp hpm
      exact hp.not_dvd_one (Nat.dvd_gcd hpd hpk |>.trans (by rw [hdk]))
    · by_cases hpk : p ∣ k
      · have hpdt : p ∣ d * t := (Nat.dvd_add_right hpk).mp hpm
        have hpt : p ∣ t := (hp.dvd_mul.mp hpdt).resolve_left hpd
        obtain ⟨q, hqs, hpq⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp) (fun x ↦ x)).mp hpt
        have hqmem := Finset.mem_filter.mp hqs
        have hqprime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqmem.1
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
        exact hqmem.2.2 (heq ▸ hpk)
      · have hps : p ∈ s :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, hpd, hpk⟩
        have hpt : p ∣ t := Finset.dvd_prod_of_mem _ hps
        have hpk' : p ∣ k := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpt d)).mp hpm
        exact hpk hpk'
  · change (k + d * t) % d = k % d
    rw [Nat.add_mul_mod_self_left]

private lemma autToPow_surjective [NeZero (Monoid.exponent G)] :
    Function.Surjective ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ) := by
  let n := Monoid.exponent G
  have hcyc_irr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  let eqvAut : Gal(splittingField G/ℚ) ≃* (ZMod n)ˣ :=
    IsCyclotomicExtension.autEquivPow (splittingField G) hcyc_irr
  intro u
  let σ : Gal(splittingField G/ℚ) := eqvAut.symm u
  refine ⟨σ, ?_⟩
  have h1 : σ (splittingFieldRoot G) = (splittingFieldRoot G) ^ (u : ZMod n).val := by
    have h := IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one (splittingField G) hcyc_irr σ
      (isPrimitiveRoot_splittingFieldRoot G).pow_eq_one
    simpa [σ, eqvAut] using h
  have h2 : σ (splittingFieldRoot G) =
      (splittingFieldRoot G) ^ ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ : ZMod n).val :=
    ((isPrimitiveRoot_splittingFieldRoot G).autToPow_spec ℚ σ).symm
  have hinj := (isPrimitiveRoot_splittingFieldRoot G).pow_inj
    (ZMod.val_lt _) (ZMod.val_lt _) (h2.symm.trans h1)
  exact Units.ext (ZMod.val_injective n hinj)

private lemma zpowers_pow_eq_of_coprime (g : G) {m : ℕ} (hm : (orderOf g).Coprime m) :
    Subgroup.zpowers (g ^ m) = Subgroup.zpowers g := by
  refine le_antisymm
    (Subgroup.zpowers_le.mpr ((Subgroup.zpowers g).pow_mem (Subgroup.mem_zpowers g) m)) ?_
  rw [Subgroup.zpowers_le]
  by_cases h1 : orderOf g = 1
  · have hg1 : g = 1 := orderOf_eq_one_iff.mp h1
    rw [hg1]
    exact Subgroup.one_mem _
  · have hlt : 1 < orderOf g :=
      Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨(orderOf_pos g).ne', h1⟩
    obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hm.symm hlt
    have hk_mod : m * k ≡ 1 [MOD orderOf g] := by
      change (m * k) % orderOf g = 1 % orderOf g
      rw [hk, Nat.mod_eq_of_lt hlt]
    have hpow : (g ^ m) ^ k = g := by
      rw [← pow_mul]
      nth_rw 2 [← pow_one g]
      exact pow_eq_pow_iff_modEq.mpr hk_mod
    exact Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), by rw [zpow_natCast, hpow]⟩

/-- As $\sigma$ ranges over $\mathcal{G}$, the union of the classes $(g^G)^\sigma$ equals the
cyclic-orbit class $\mathcal{C}_{[\langle g \rangle]}$ (the union of the conjugates of all
generators of $\langle g \rangle$). -/
theorem union_galConjAction_orbit_eq (g : G) :
    ⋃ C ∈ MulAction.orbit Gal(splittingField G/ℚ) (ConjClasses.mk g), C.carrier =
      (conjZPowersClass (cyclicOrbitOf g) : Set G) := by
  let n := Monoid.exponent G
  let _ : NeZero n := ⟨Monoid.exponent_ne_zero_of_finite⟩
  ext x
  simp only [Set.mem_iUnion, exists_prop, mem_conjZPowersClass_iff,
    cyclicOrbitOf_def, cyclicOrbitTypeMk_eq_iff, Subgroup.isConjugate_iff]
  constructor
  · rintro ⟨C, ⟨σ, rfl⟩, hx⟩
    change x ∈ (galConjAction G σ (ConjClasses.mk g)).carrier at hx
    rw [galConjAction_mk, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx
    obtain ⟨c, hc⟩ := hx
    let m := ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ : ZMod n).val
    have hm_cop : n.Coprime m :=
      (ZMod.val_coe_unit_coprime ((isPrimitiveRoot_splittingFieldRoot G).autToPow ℚ σ)).symm
    have hzp_pow : Subgroup.zpowers (g ^ m) = Subgroup.zpowers g :=
      zpowers_pow_eq_of_coprime G g (hm_cop.coprime_dvd_left (Monoid.order_dvd_exponent g))
    refine ⟨c, ?_⟩
    rw [← hzp_pow]
    ext y
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : (MulAut.conj c)⁻¹ • y = c⁻¹ * y * c := by
      simp [MulAut.smul_def, mul_assoc]
    rw [hinv, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    refine exists_congr fun k ↦ ?_
    have hpow : c * x ^ k * c⁻¹ = (c * x * c⁻¹) ^ k := by
      rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply]
    rw [← hc, ← hpow]
    constructor
    · intro hk; rw [hk]; group
    · intro hk; rw [← hk]; group
  · rintro ⟨c, hc⟩
    have hzp : Subgroup.zpowers (c * x * c⁻¹) = Subgroup.zpowers g := by
      rw [← hc]
      ext y
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      have hinv : (MulAut.conj c)⁻¹ • y = c⁻¹ * y * c := by
        simp [MulAut.smul_def, mul_assoc]
      rw [hinv, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
      refine exists_congr fun k ↦ ?_
      have hpow : (c * x * c⁻¹) ^ k = c * x ^ k * c⁻¹ := by
        rw [← MulAut.conj_apply, ← map_zpow, MulAut.conj_apply]
      rw [hpow]
      constructor
      · intro hk; rw [← hk]; group
      · intro hk; rw [hk]; group
    have hx_mem : c * x * c⁻¹ ∈ Submonoid.powers g :=
      mem_powers_iff_mem_zpowers.mpr (hzp ▸ Subgroup.mem_zpowers (c * x * c⁻¹))
    obtain ⟨k, hk⟩ := hx_mem
    have hord : orderOf (g ^ k) = orderOf g := by
      dsimp only at hk
      rw [← Nat.card_zpowers, hk, hzp, Nat.card_zpowers]
    have hcop : (orderOf g).Coprime k := by
      rw [orderOf_pow] at hord
      exact Nat.coprime_iff_gcd_eq_one.mpr <|
        (Nat.div_eq_self.mp hord).resolve_left (orderOf_pos g).ne'
    obtain ⟨m, hm_cop, hm_mod⟩ := exists_coprime_modEq_of_coprime_dvd (n := n)
      (Monoid.exponent_ne_zero_of_finite (G := G)) hcop
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime m hm_cop.symm
    obtain ⟨σ, hσ⟩ := autToPow_surjective G u
    refine ⟨galConjAction G σ (ConjClasses.mk g), ⟨σ, rfl⟩, ?_⟩
    rw [galConjAction_mk, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj, hσ]
    have hval_mod : (u : ZMod n).val ≡ m [MOD orderOf g] := by
      have h1 : (u : ZMod n).val = m % n := by
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
      rw [h1]
      exact (Nat.mod_modEq m n).of_dvd (Monoid.order_dvd_exponent g)
    have hg_pow : g ^ (u : ZMod n).val = c * x * c⁻¹ := by
      rw [← hk]
      exact pow_eq_pow_iff_modEq.mpr (hval_mod.trans hm_mod)
    rw [hg_pow]
    exact isConj_iff.mpr ⟨c, by group⟩

/-- Canonical bijection between the $\mathrm{Gal}(F/\mathbb{Q})$-orbits on `ConjClasses G` and
the conjugacy classes of cyclic subgroups `CyclicOrbitType G`. -/
noncomputable def galOrbitConjClassesEquivCyclicOrbitType :
    Quotient (MulAction.orbitRel Gal(splittingField G/ℚ) (ConjClasses G)) ≃
      CyclicOrbitType G := by
  let toCyclic : ConjClasses G → CyclicOrbitType G :=
    Quotient.lift (fun g : G ↦ cyclicOrbitOf g)
      (fun g₁ g₂ hconj ↦ by
        obtain ⟨x, hx⟩ := isConj_iff.mp hconj
        rw [← hx, cyclicOrbitOf_conj])
  have htoCyclic_mk : ∀ g : G, toCyclic (ConjClasses.mk g) = cyclicOrbitOf g := fun _ ↦ rfl
  refine
    { toFun := Quotient.lift toCyclic (by
        intro C₁ C₂ horb
        obtain ⟨σ, hσ⟩ := horb
        obtain ⟨g₁, rfl⟩ := ConjClasses.exists_rep C₁
        obtain ⟨g₂, rfl⟩ := ConjClasses.exists_rep C₂
        change galConjAction G σ (ConjClasses.mk g₂) = ConjClasses.mk g₁ at hσ
        have hmem : g₁ ∈ (galConjAction G σ (ConjClasses.mk g₂)).carrier := by
          rw [hσ]
          exact ConjClasses.mem_carrier_mk
        have huni : g₁ ∈ (conjZPowersClass (cyclicOrbitOf g₂) : Set G) := by
          rw [← union_galConjAction_orbit_eq G g₂]
          exact Set.mem_iUnion.mpr ⟨galConjAction G σ (ConjClasses.mk g₂),
            Set.mem_iUnion.mpr ⟨⟨σ, rfl⟩, hmem⟩⟩
        rw [htoCyclic_mk, htoCyclic_mk]
        exact mem_conjZPowersClass_iff.mp huni)
      invFun := fun o ↦
        Quotient.mk (MulAction.orbitRel Gal(splittingField G/ℚ) (ConjClasses G))
          (ConjClasses.mk (cyclicOrbitOf_surjective o).choose)
      left_inv := fun q ↦ by
        obtain ⟨C, rfl⟩ := Quotient.exists_rep q
        obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
        dsimp only
        rw [Quotient.lift_mk, htoCyclic_mk]
        have hmem : (cyclicOrbitOf_surjective (cyclicOrbitOf g)).choose ∈
            (conjZPowersClass (cyclicOrbitOf g) : Set G) := by
          rw [mem_conjZPowersClass_iff]
          exact (cyclicOrbitOf_surjective (cyclicOrbitOf g)).choose_spec
        rw [← union_galConjAction_orbit_eq G g, Set.mem_iUnion] at hmem
        obtain ⟨C', hC'⟩ := hmem
        rw [Set.mem_iUnion] at hC'
        obtain ⟨⟨σ, rfl⟩, hmem'⟩ := hC'
        have heq : galConjAction G σ (ConjClasses.mk g) =
            ConjClasses.mk (cyclicOrbitOf_surjective (cyclicOrbitOf g)).choose :=
          (ConjClasses.mem_carrier_iff_mk_eq.mp hmem').symm
        exact Quotient.sound ⟨σ, heq⟩
      right_inv := fun o ↦ by
        dsimp only
        rw [Quotient.lift_mk, htoCyclic_mk]
        exact (cyclicOrbitOf_surjective o).choose_spec }

end ConjugacyClassAction

end Papers.arxiv_2601_12185
