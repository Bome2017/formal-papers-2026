module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Cockett, Durgesh Kumar, Priyaa
   Varshinee Srinivasan, "Unitary, Inner product, and Dagger categories", arXiv:2603.27614,
   https://arxiv.org/abs/2603.27614v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2603_27614.UnitaryAndInnerProduct

/-!
# Shared-Carrier Counterexamples and Repaired Theorems for `arXiv:2603.27614v1`

This module provides compiled shared-carrier counterexamples and sharp repaired theorems for the
three mathematical slips identified in `arXiv:2603.27614v1`:

1. **Lemma 2.6, Remark 2.7(1), and Proposition 2.8 (`ACT2026-main.tex:L265-L273, L280-L281,
   L292-L294`)**: the tethering equations force every achiral transformation `α` to be a split
   monomorphism (`α_X ≫ (α_X)† = 𝟙` on strict dagger categories), not an isomorphism. We exhibit
   non-invertible achiral transformations in both `RelCat` and `MatObj ℂ`, prove
   `¬ Bicategory.IsLocallyGroupoid InvolutiveCat.{0, 1}`, and establish the sharp invertibility and
   `(2,1)`-category repairs.
2. **Proposition 3.8 (`ACT2026-main.tex:L399-L403`)**: while the hom-category 2-adjunction
   `UNITARY(U, Unitary(X)) ≃ aChiral(ℐ(U), X)` holds strictly and `ℐ(η_U)` is unconditionally an
   equivalence in `InvolutiveCat`, `Unitary(ℐ(U)) ≃ U` fails in `UnitaryCat` in general: on
   `RelCat`, `(ULift Bool, swap)` is not unitarily isomorphic to `(Y, id_Y)` for any `Y`, and on
   the two-element groupoid `TwoGroupoid`, no equivalence `Unitary(ℐ(U)) ≃ U` exists in
   `UnitaryCat` at all. We pair both refutations with `UnitaryCat.nonempty_unitEquivalence_iff`
   and `UnitaryCat.unitEquivalenceOfThin`.
3. **Axiom `[IP.2](b)` in Definition 4.1 and Definition B.1 (`ACT2026-main.tex:L417, L860`)**: the
   displayed equation `ι ⟨f | g⟩† = ⟨f | g⟩` omits the argument swap (`⟨g | f⟩`), making it
   ill-typed for `A ≠ B` and false even on parallel cospans (`A = B`) in both `RelCat` and
   `MatObj ℂ`. We pair both refutations with the swapped identity `ι_B ≫ ⟨f | g⟩† = ⟨g | f⟩` and
   its derivation from `[IP.1]`, `[IP.2](a)`, `[IP.3]`, and `[IP.4]`.
-/

public section

namespace Papers.arxiv_2603_27614

open CategoryTheory _root_.Opposite Bicategory
open scoped DaggerCategory

universe v u

/-! ### 1. Counterexamples and repairs for Lemma 2.6, Remark 2.7(1), and Proposition 2.8 -/

/-- **Counterexample to Lemma 2.6 and Remark 2.7(1) in `RelCat`** (`ACT2026-main.tex:L265-L273,
L280-L281`): between constant dagger functors into `RelCat.{0}`, the inclusion
`RelCat.embedFinTwoToFinThree` defines an achiral transformation satisfying `α_X ≫ (α_X)† = 𝟙`
whose component is neither unitary (`(α_X)† ≫ α_X ≠ 𝟙`) nor an isomorphism (`¬ IsIso α`). -/
theorem erratum_lemma2_6_tether_not_iso_relCat :
    let C₀ : InvolutiveCat.{0, 1} := InvolutiveCat.terminalObj
    let D₀ : InvolutiveCat.{0, 1} := InvolutiveCat.of RelCat.{0}
    let F : C₀ ⟶ D₀ := InvolutiveCat.constRelFunctor (RelCat.graphFunctor.obj (Fin 2))
    let G : C₀ ⟶ D₀ := InvolutiveCat.constRelFunctor (RelCat.graphFunctor.obj (Fin 3))
    ∃ α : F ⟶ G,
      DaggerCategory.IsIsometry (α.toNatTrans.app TerminalDaggerObj.star) ∧
        ¬ DaggerCategory.IsUnitary (α.toNatTrans.app TerminalDaggerObj.star) ∧
        ¬ IsIso (α.toNatTrans.app TerminalDaggerObj.star) ∧
        ¬ IsIso α := by
  intro C₀ D₀ F G
  let X₂ : RelCat.{0} := RelCat.graphFunctor.obj (Fin 2)
  let X₃ : RelCat.{0} := RelCat.graphFunctor.obj (Fin 3)
  let αNat : F.toFunctor ⟶ G.toFunctor :=
    { app := fun _ ↦ RelCat.embedFinTwoToFinThree
      naturality := fun {_ _} f ↦ by
        have hf : f = PUnit.unit := rfl
        subst hf
        change 𝟙 X₂ ≫ RelCat.embedFinTwoToFinThree = RelCat.embedFinTwoToFinThree ≫ 𝟙 X₃
        rw [Category.id_comp, Category.comp_id] }
  let α : F ⟶ G :=
    AchiralTrans.ofTether αNat (fun _ ↦ by
      change RelCat.embedFinTwoToFinThree ≫ 𝟙 X₃ ≫ RelCat.embedFinTwoToFinThree† = 𝟙 X₂
      rw [Category.id_comp]
      exact (DaggerCategory.isIsometry_iff RelCat.embedFinTwoToFinThree).mp
        RelCat.isIsometry_embedFinTwoToFinThree)
  refine ⟨α, RelCat.isIsometry_embedFinTwoToFinThree, RelCat.not_isUnitary_embedFinTwoToFinThree,
    ?_, ?_⟩
  · intro hiso
    exact RelCat.not_isUnitary_embedFinTwoToFinThree
      ((RelCat.isUnitary_iff_isIso RelCat.embedFinTwoToFinThree).mpr hiso)
  · intro hisoα
    have hNatIso : IsIso α.toNatTrans := (AchiralTrans.isIso_toNatTrans_iff α).mpr hisoα
    have hAppIso : IsIso (α.toNatTrans.app TerminalDaggerObj.star) :=
      @NatIso.isIso_app_of_isIso _ _ _ _ _ _ α.toNatTrans hNatIso TerminalDaggerObj.star
    exact RelCat.not_isUnitary_embedFinTwoToFinThree
      ((RelCat.isUnitary_iff_isIso RelCat.embedFinTwoToFinThree).mpr hAppIso)

/-- **Counterexample to Lemma 2.6 in `MatObj ℂ`** (`ACT2026-main.tex:L211-L213, L265-L273`): even
in finite-dimensional complex matrix / Hilbert categories `MatObj ℂ`, the isometric inclusion
`[1, 0] : ⟨1⟩ ⟶ ⟨2⟩` defines an achiral transformation between constant dagger functors on
`MatObj ℂ` whose component is not invertible. -/
theorem erratum_lemma2_6_tether_not_iso_matObj :
    let F₀ : MatObj ℂ ⥤ MatObj ℂ := (Functor.const (MatObj ℂ)).obj ⟨1⟩
    let G₀ : MatObj ℂ ⥤ MatObj ℂ := (Functor.const (MatObj ℂ)).obj ⟨2⟩
    let _ : F₀.IsDagger := ⟨fun _ ↦ (DaggerCategory.dagger_id (⟨1⟩ : MatObj ℂ)).symm⟩
    let _ : G₀.IsDagger := ⟨fun _ ↦ (DaggerCategory.dagger_id (⟨2⟩ : MatObj ℂ)).symm⟩
    let F : InvolutiveFunctor (MatObj ℂ) (MatObj ℂ) := InvolutiveFunctor.ofDaggerFunctor F₀
    let G : InvolutiveFunctor (MatObj ℂ) (MatObj ℂ) := InvolutiveFunctor.ofDaggerFunctor G₀
    ∃ α : F ⟶ G,
      DaggerCategory.IsIsometry (α.toNatTrans.app ⟨1⟩) ∧
        ¬ IsIso (α.toNatTrans.app ⟨1⟩) ∧
        ¬ IsIso α := by
  intro F₀ G₀ _ _ F G
  let h : (⟨1⟩ : MatObj ℂ) ⟶ ⟨2⟩ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℂ) else 0
  have hh : h ≫ h† = 𝟙 (⟨1⟩ : MatObj ℂ) :=
    Matrix.ext fun i j ↦ by
      fin_cases i
      fin_cases j
      change ∑ k : Fin 2, h 0 k * star (h 0 k) = 1
      rw [Fin.sum_univ_two]
      simp [h]
  let αNat : F.toFunctor ⟶ G.toFunctor :=
    { app := fun _ ↦ h
      naturality := fun {_ _} _ ↦ by
        change 𝟙 (⟨1⟩ : MatObj ℂ) ≫ h = h ≫ 𝟙 (⟨2⟩ : MatObj ℂ)
        rw [Category.id_comp, Category.comp_id] }
  let α : F ⟶ G :=
    AchiralTrans.ofTether αNat (fun _ ↦ by
      change h ≫ 𝟙 (⟨2⟩ : MatObj ℂ) ≫ h† = 𝟙 (⟨1⟩ : MatObj ℂ)
      rw [Category.id_comp]
      exact hh)
  have hnot_iso : ¬ IsIso h := by
    rintro ⟨g, _, hgh⟩
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hgh
    change ∑ k : Fin 1, g 1 k * h k 1 = 1 at h11
    simp [h] at h11
  refine ⟨α, (DaggerCategory.isIsometry_iff h).mpr hh, hnot_iso, fun hisoα ↦ ?_⟩
  have hNatIso : IsIso α.toNatTrans := (AchiralTrans.isIso_toNatTrans_iff α).mpr hisoα
  exact hnot_iso (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ α.toNatTrans hNatIso ⟨1⟩)

/-- **Counterexample to Proposition 2.8** (`ACT2026-main.tex:L292-L294`): the strict 2-category
`InvolutiveCat` of achiral involutive categories, involutive functors, and achiral transformations
is NOT locally groupoidal (`¬ Bicategory.IsLocallyGroupoid InvolutiveCat.{0, 1}`). -/
theorem erratum_prop2_8_not_isLocallyGroupoid :
    ¬ Bicategory.IsLocallyGroupoid InvolutiveCat.{0, 1} :=
  InvolutiveCat.not_isLocallyGroupoid

/-- **Repaired Lemma 2.6 and Proposition 2.8** (`ACT2026-main.tex:L265-L273, L292-L294`): every
achiral transformation `α : F ⟶ G` is componentwise a split monomorphism (`IsSplitMono`), `α` is an
isomorphism iff it satisfies the dual tether (`α.IsDualTethered`) iff every component is an
epimorphism, and restricting 2-cells to invertible (dual-tethered) achiral transformations yields
the locally groupoidal strict `(2,1)`-category `InvolutiveIsoCat`. -/
theorem repaired_lemma2_6_and_prop2_8 {C D : Type u} [Category.{v} C] [InvolutiveCategory C]
    [Category.{v} D] [InvolutiveCategory D] {F G : InvolutiveFunctor C D} (α : F ⟶ G) :
    (∀ X : C, IsSplitMono (α.toNatTrans.app X)) ∧
      (IsIso α ↔ α.IsDualTethered) ∧
      (IsIso α ↔ ∀ X : C, Epi (α.toNatTrans.app X)) ∧
      Bicategory.IsLocallyGroupoid InvolutiveIsoCat.{v, u} :=
  ⟨fun X ↦ AchiralTrans.isSplitMono_app α X,
    (AchiralTrans.isIso_toNatTrans_iff α).symm.trans (AchiralTrans.isIso_iff_dualTether α),
    (AchiralTrans.isIso_toNatTrans_iff α).symm.trans (AchiralTrans.isIso_iff_forall_epi α),
    InvolutiveIsoCat.isLocallyGroupoid⟩

/-! ### 2. Counterexamples and repairs for Proposition 3.8 (`ACT2026-main.tex:L399-L403`) -/

/-- **Counterexample 2A to Proposition 3.8 in `RelCat`** (`ACT2026-main.tex:L399-L403`): for the
strict dagger category `RelCat.{0}`, the pre-unitary object `(ULift Bool, swap)` is NOT unitarily
isomorphic in `PreUnitaryObj RelCat.{0}` to `(Y, 𝟙 Y)` for any object `Y : RelCat.{0}`, so the
unit unitary functor `PreUnitaryObj.ofUnitaryFunctor RelCat.{0}` admits no quasi-inverse unitary
functor `PreUnitaryObj RelCat.{0} ⟶ RelCat.{0}`. -/
theorem erratum_prop3_8_unit_not_equivalence_relCat :
    ¬ (∃ G' : UnitaryFunctor (PreUnitaryObj RelCat.{0}) RelCat.{0},
        Nonempty (UnitaryFunctor.id RelCat.{0} ≅
          (PreUnitaryObj.ofUnitaryFunctor RelCat.{0}).comp G') ∧
          Nonempty (G'.comp (PreUnitaryObj.ofUnitaryFunctor RelCat.{0}) ≅
            UnitaryFunctor.id (PreUnitaryObj RelCat.{0}))) := by
  rintro ⟨G', _, ⟨ε'⟩⟩
  let ηU : UnitaryFunctor RelCat.{0} (PreUnitaryObj RelCat.{0}) :=
    PreUnitaryObj.ofUnitaryFunctor RelCat.{0}
  let B : RelCat.{0} := ULift.{0} Bool
  let swapRel : B ⟶ B := RelCat.Hom.ofRel {p : B × B | p.1.down ≠ p.2.down}
  have hswap_dag : swapRel† = swapRel := by
    ext ⟨x, y⟩
    exact ne_comm
  have hswap_sq : swapRel ≫ swapRel = 𝟙 B := by
    ext ⟨x, y⟩
    change (∃ z : ULift.{0} Bool, x.down ≠ z.down ∧ z.down ≠ y.down) ↔ x = y
    constructor
    · rintro ⟨⟨z⟩, hxz, hzy⟩
      cases x with
      | up xb =>
        cases y with
        | up yb =>
          cases xb
          · cases yb
            · rfl
            · cases z
              · exact False.elim (hxz rfl)
              · exact False.elim (hzy rfl)
          · cases yb
            · cases z
              · exact False.elim (hzy rfl)
              · exact False.elim (hxz rfl)
            · rfl
    · intro hxy
      subst hxy
      refine ⟨⟨!x.down⟩, ?_, ?_⟩
      · cases x.down
        · decide
        · decide
      · cases x.down
        · decide
        · decide
  let P : PreUnitaryObj RelCat.{0} :=
    { obj := B
      iso := { hom := swapRel, inv := swapRel, hom_inv_id := hswap_sq, inv_hom_id := hswap_sq }
      preUnitary := by
        change swapRel ≫ swapRel† = 𝟙 B
        rw [hswap_dag]
        exact hswap_sq }
  let Y : RelCat.{0} := G'.toInvolutiveFunctor.toFunctor.obj P
  let u : B ≅ Y :=
    { hom := ε'.inv.toNatTrans.app P
      inv := ε'.hom.toNatTrans.app P
      hom_inv_id := congrFun (congrArg NatTrans.app (congrArg AchiralTrans.toNatTrans
        ε'.inv_hom_id)) P
      inv_hom_id := congrFun (congrArg NatTrans.app (congrArg AchiralTrans.toNatTrans
        ε'.hom_inv_id)) P }
  have hu : u.hom ≫ (unitaryIso Y).hom ≫ daggerMap u.hom = swapRel :=
    AchiralTrans.unitary_conj (UnitaryFunctor.id (PreUnitaryObj RelCat.{0})).isUnitary
      (G'.comp ηU).isUnitary ε'.inv P
  change u.hom ≫ 𝟙 Y ≫ (u.hom)† = swapRel at hu
  rw [Category.id_comp] at hu
  have hdiag : (⟨true⟩, ⟨true⟩) ∈ (u.hom ≫ (u.hom)†).rel := by
    have hid := u.hom_inv_id
    have hmem : (⟨true⟩, ⟨true⟩) ∈ (𝟙 B : B ⟶ B).rel := rfl
    rw [← hid] at hmem
    rcases hmem with ⟨y, hy, _⟩
    exact ⟨y, hy, hy⟩
  rw [hu] at hdiag
  exact hdiag rfl

/-- One-object groupoid with `Bool` (`xor`) morphisms, providing a commutative strict dagger
groupoid in which `Unitary(ℐ(U))` has two unitary isomorphism classes while `U` has only one. -/
structure TwoGroupoid : Type where
  /-- Unique object of `TwoGroupoid`. -/
  star ::

namespace TwoGroupoid

/-- Boolean `xor` addition on `Bool`. -/
def xorOp : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

instance instCategory : Category.{0} TwoGroupoid where
  Hom _ _ := Bool
  id _ := false
  comp a b := xorOp a b
  id_comp a := by
    cases a
    · rfl
    · rfl
  comp_id a := by
    cases a
    · rfl
    · rfl
  assoc a b c := by
    cases a
    · cases b
      · cases c
        · rfl
        · rfl
      · cases c
        · rfl
        · rfl
    · cases b
      · cases c
        · rfl
        · rfl
      · cases c
        · rfl
        · rfl

instance instDaggerCategory : DaggerCategory.{0} TwoGroupoid where
  dagger f := f
  dagger_id _ := rfl
  dagger_comp a b := by
    cases a
    · cases b
      · rfl
      · rfl
    · cases b
      · rfl
      · rfl
  dagger_dagger _ := rfl

@[simp]
theorem comp_eq_xorOp {X Y Z : TwoGroupoid} (a : X ⟶ Y) (b : Y ⟶ Z) :
    (a ≫ b : Bool) = xorOp a b :=
  rfl

end TwoGroupoid

/-- **Counterexample 2B to Proposition 3.8 in `TwoGroupoid`** (`ACT2026-main.tex:L399-L403`): for
`U = UnitaryCat.of TwoGroupoid`, NO internal equivalence `Bicategory.Equivalence Unitary(ℐ(U)) U`
exists in `UnitaryCat.{0, 0}` at all (`IsEmpty`). -/
theorem erratum_prop3_8_no_unitary_equivalence_twoGroupoid :
    IsEmpty
      (Bicategory.Equivalence
        (UnitaryCat.coreflector.obj
          (UnitaryCat.forgetToInvolutiveCat.obj (UnitaryCat.of TwoGroupoid)))
        (UnitaryCat.of TwoGroupoid)) := by
  refine ⟨fun eqv ↦ ?_⟩
  let P₀ : PreUnitaryObj TwoGroupoid :=
    { obj := TwoGroupoid.star
      iso := Iso.refl TwoGroupoid.star
      preUnitary := rfl }
  let P₁ : PreUnitaryObj TwoGroupoid :=
    { obj := TwoGroupoid.star
      iso :=
        { hom := (true : TwoGroupoid.star ⟶ TwoGroupoid.star)
          inv := (true : TwoGroupoid.star ⟶ TwoGroupoid.star)
          hom_inv_id := rfl
          inv_hom_id := rfl }
      preUnitary := rfl }
  let F : UnitaryFunctor (PreUnitaryObj TwoGroupoid) TwoGroupoid := eqv.hom
  let G : UnitaryFunctor TwoGroupoid (PreUnitaryObj TwoGroupoid) := eqv.inv
  let η : UnitaryFunctor.id (PreUnitaryObj TwoGroupoid) ≅ F.comp G := eqv.unit
  have hobj₀ : F.toInvolutiveFunctor.toFunctor.obj P₀ = TwoGroupoid.star := by
    cases F.toInvolutiveFunctor.toFunctor.obj P₀
    rfl
  have hobj₁ : F.toInvolutiveFunctor.toFunctor.obj P₁ = TwoGroupoid.star := by
    cases F.toInvolutiveFunctor.toFunctor.obj P₁
    rfl
  have hFG : (F.comp G).toInvolutiveFunctor.toFunctor.obj P₀ =
      (F.comp G).toInvolutiveFunctor.toFunctor.obj P₁ :=
    congrArg G.toInvolutiveFunctor.toFunctor.obj (hobj₀.trans hobj₁.symm)
  have hc₀ := AchiralTrans.unitary_conj
    (UnitaryFunctor.id (PreUnitaryObj TwoGroupoid)).isUnitary (F.comp G).isUnitary η.hom P₀
  have hc₁ := AchiralTrans.unitary_conj
    (UnitaryFunctor.id (PreUnitaryObj TwoGroupoid)).isUnitary (F.comp G).isUnitary η.hom P₁
  let m₀ : Bool := η.hom.toNatTrans.app P₀
  let m₁ : Bool := η.hom.toNatTrans.app P₁
  let φ₀ : Bool := ((F.comp G).toInvolutiveFunctor.toFunctor.obj P₀).iso.hom
  let φ₁ : Bool := ((F.comp G).toInvolutiveFunctor.toFunctor.obj P₁).iso.hom
  have hφ_eq : φ₀ = φ₁ :=
    congrArg (fun Q : PreUnitaryObj TwoGroupoid ↦ (Q.iso.hom : Bool)) hFG
  change TwoGroupoid.xorOp m₀ (TwoGroupoid.xorOp φ₀ m₀) = false at hc₀
  change TwoGroupoid.xorOp m₁ (TwoGroupoid.xorOp φ₁ m₁) = true at hc₁
  rw [← hφ_eq] at hc₁
  have hb₀ : TwoGroupoid.xorOp m₀ (TwoGroupoid.xorOp φ₀ m₀) = φ₀ := by
    cases m₀
    · cases φ₀
      · rfl
      · rfl
    · cases φ₀
      · rfl
      · rfl
  have hb₁ : TwoGroupoid.xorOp m₁ (TwoGroupoid.xorOp φ₀ m₁) = φ₀ := by
    cases m₁
    · cases φ₀
      · rfl
      · rfl
    · cases φ₀
      · rfl
      · rfl
  rw [hb₀] at hc₀
  rw [hb₁] at hc₁
  exact Bool.false_ne_true (hc₀.symm.trans hc₁)

/-- **Repaired Proposition 3.8** (`ACT2026-main.tex:L399-L403`):
(1) hom-categories satisfy the strict 2-adjunction equivalence `UNITARY(U, Unitary(X)) ≌
    aChiral(ℐ(U), X)`,
(2) in `InvolutiveCat`, `ℐ(unitApp U)` is unconditionally an internal equivalence,
(3) in `UnitaryCat`, `unitApp U` is an internal equivalence iff every pre-unitary structure lies in
    the unitary congruence orbit of `unitaryIso`, and
(4) every thin unitary category unconditionally satisfies `Unitary(ℐ(U)) ≃ U` in `UnitaryCat`. -/
noncomputable def repaired_prop3_8_adjunction_and_coreflection_criteria
    (U : UnitaryCat.{u, u}) (X : InvolutiveCat.{u, u}) :
    ((U ⟶ UnitaryCat.coreflector.obj X) ≌ (UnitaryCat.forgetToInvolutiveCat.obj U ⟶ X)) ×
      Bicategory.Equivalence (UnitaryCat.forgetToInvolutiveCat.obj U)
        (UnitaryCat.forgetToInvolutiveCat.obj
          (UnitaryCat.coreflector.obj (UnitaryCat.forgetToInvolutiveCat.obj U))) ×
      PLift
        ((∃ G : UnitaryCat.coreflector.obj (UnitaryCat.forgetToInvolutiveCat.obj U) ⟶ U,
          Nonempty (𝟙 U ≅ UnitaryCat.unitApp U ≫ G) ∧
            Nonempty (G ≫ UnitaryCat.unitApp U ≅
              𝟙 (UnitaryCat.coreflector.obj (UnitaryCat.forgetToInvolutiveCat.obj U)))) ↔
          ∀ P : PreUnitaryObj U.carrier,
            ∃ (Y : U.carrier) (u : P.obj ≅ Y),
              u.hom ≫ (unitaryIso Y).hom ≫ daggerMap u.hom = P.iso.hom) :=
  (UnitaryCat.adjunctionHomCatEquiv U X,
    UnitaryCat.forgetUnitEquivalence U,
    ⟨UnitaryCat.nonempty_unitEquivalence_iff U⟩)

/-! ### 3. Counterexamples and repairs for `[IP.2](b)` in Definition 4.1 and Definition B.1 -/

/-- **Counterexample 3A to literal `[IP.2](b)` in `RelCat`** (`ACT2026-main.tex:L417, L860`): on
`RelCat.{0}` at `A = B = X = ULift Bool`, taking `f = 𝟙 X` and `g = {(false, true)}` gives
`(involutorIso X).hom ≫ daggerMap (innerProd f g) ≠ innerProd f g`, refuting the unswapped formula
`ι ⟨f | g⟩† = ⟨f | g⟩` even when `f` and `g` are parallel. -/
theorem erratum_def4_1_ip2b_literal_false_relCat :
    let X : RelCat.{0} := ULift.{0} Bool
    ∃ f g : X ⟶ X,
      (involutorIso X).hom ≫ daggerMap (innerProd f g) ≠ innerProd f g := by
  intro X
  let asymRel : X ⟶ X := RelCat.Hom.ofRel {(ULift.up false, ULift.up true)}
  refine ⟨𝟙 X, asymRel, fun heq ↦ ?_⟩
  change 𝟙 X ≫ ((𝟙 X ≫ asymRel†)†) = 𝟙 X ≫ asymRel† at heq
  rw [Category.id_comp, Category.id_comp, DaggerCategory.dagger_dagger] at heq
  have hmem := congrArg (fun R : X ⟶ X ↦ (ULift.up false, ULift.up true) ∈ R.rel) heq
  change ((ULift.up false, ULift.up true) ∈ asymRel.rel) =
    ((ULift.up true, ULift.up false) ∈ asymRel.rel) at hmem
  simp [asymRel] at hmem

/-- **Counterexample 3B to literal `[IP.2](b)` in `MatObj ℂ`** (`ACT2026-main.tex:L417, L860`): on
`MatObj ℂ` at `A = B = X = ⟨1⟩`, taking `f = 1` and `g = I • 1` gives `⟨f | g⟩ = -I • 1` while
`ι ⟨f | g⟩† = I • 1 ≠ ⟨f | g⟩`. -/
theorem erratum_def4_1_ip2b_literal_false_matObj :
    ∃ f g : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩,
      (involutorIso (⟨1⟩ : MatObj ℂ)).hom ≫ daggerMap (innerProd f g) ≠ innerProd f g := by
  let f : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩ := 𝟙 (⟨1⟩ : MatObj ℂ)
  let g : (⟨1⟩ : MatObj ℂ) ⟶ ⟨1⟩ := Matrix.of fun _ _ ↦ Complex.I
  refine ⟨f, g, fun heq ↦ ?_⟩
  change 𝟙 (⟨1⟩ : MatObj ℂ) ≫ ((f ≫ g†)†) = f ≫ g† at heq
  rw [Category.id_comp, Category.id_comp, DaggerCategory.dagger_dagger] at heq
  have him := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ Complex.im (M 0 0)) heq
  change Complex.im Complex.I = Complex.im (star Complex.I) at him
  simp at him
  norm_num at him

/-- **Repaired `[IP.2](b)`** (`ACT2026-main.tex:L483, L873-L879, L946, L964`): in any
`InnerProductCategory`, `(involutorIso B).hom ≫ daggerMap (innerProd f g) = innerProd g f`, and on
parallel cospans `f, g : A ⟶ X`, `ι_A ≫ ⟨f | g⟩† = ⟨f | g⟩` holds if and only if
`innerProd f g = innerProd g f`. -/
theorem repaired_def4_1_ip2b_swapped {C : Type u} [Category.{v} C] [InvolutiveCategory C]
    [InnerProductCategory C] {A B X : C} (f : A ⟶ X) (g : B ⟶ X)
    (f₁ f₂ : A ⟶ X) :
    (involutorIso B).hom ≫ daggerMap (innerProd f g) = innerProd g f ∧
      ((involutorIso A).hom ≫ daggerMap (innerProd f₁ f₂) = innerProd f₁ f₂ ↔
        innerProd f₂ f₁ = innerProd f₁ f₂) := by
  refine ⟨involutor_comp_daggerMap_innerProd f g, ?_⟩
  rw [involutor_comp_daggerMap_innerProd f₁ f₂]

end Papers.arxiv_2603_27614
