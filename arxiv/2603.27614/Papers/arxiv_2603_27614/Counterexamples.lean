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

universe v v₁ v₂ u u₁ u₂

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

private theorem prop3_8_adjunction_left_inv {U : UnitaryCat.{v₁, u₁}} {X : InvolutiveCat.{v₂, u₂}}
    (G : UnitaryFunctor U.carrier (PreUnitaryObj X.carrier)) :
    (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp
        (UnitaryFunctor.mapPreUnitary
          (G.toInvolutiveFunctor.comp (PreUnitaryObj.forgetFunctor X.carrier))) = G := by
  let L : UnitaryFunctor U.carrier (PreUnitaryObj X.carrier) :=
    (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp
      (UnitaryFunctor.mapPreUnitary
        (G.toInvolutiveFunctor.comp (PreUnitaryObj.forgetFunctor X.carrier)))
  have h_obj : ∀ A : U.carrier,
      L.toInvolutiveFunctor.toFunctor.obj A = G.toInvolutiveFunctor.toFunctor.obj A :=
    fun A ↦ PreUnitaryObj.ext_hom (by rfl) (by
      let P := G.toInvolutiveFunctor.toFunctor.obj A
      let f₁ : P.obj ⟶ (G.toInvolutiveFunctor.toFunctor.obj (daggerObj A)).obj :=
        G.toInvolutiveFunctor.toFunctor.map (unitaryIso A).hom
      let f₂ : (G.toInvolutiveFunctor.toFunctor.obj (daggerObj A)).obj ⟶ daggerObj P.obj :=
        (G.toInvolutiveFunctor.preservatorIso A).hom
      have hG : f₁ ≫ f₂ = P.iso.hom := G.isUnitary A
      exact ((Category.assoc f₁ f₂ (𝟙 (daggerObj P.obj))).symm.trans
        (congrArg (fun m ↦ m ≫ 𝟙 (daggerObj P.obj)) hG)).trans
        (Category.id_comp (P.iso.hom ≫ 𝟙 (daggerObj P.obj))).symm)
  exact UnitaryFunctor.ext_toFunctor (CategoryTheory.Functor.ext h_obj (fun A B f ↦
    ((Category.comp_id (G.toInvolutiveFunctor.toFunctor.map f :
        (G.toInvolutiveFunctor.toFunctor.obj A).obj ⟶
          (G.toInvolutiveFunctor.toFunctor.obj B).obj)).symm.trans
      (Category.id_comp _).symm).trans
      (congrArg₂ CategoryStruct.comp (PreUnitaryObj.eqToHom_eq (h_obj A) (by rfl)).symm
        (congrArg (CategoryStruct.comp (G.toInvolutiveFunctor.toFunctor.map f :
            (G.toInvolutiveFunctor.toFunctor.obj A).obj ⟶
              (G.toInvolutiveFunctor.toFunctor.obj B).obj))
          (PreUnitaryObj.eqToHom_eq (h_obj B).symm (by rfl)).symm))))

private theorem prop3_8_adjunction_right_inv {U : UnitaryCat.{v₁, u₁}} {X : InvolutiveCat.{v₂, u₂}}
    (F : InvolutiveFunctor U.carrier X.carrier) :
    ((PreUnitaryObj.ofUnitaryFunctor U.carrier).comp
        (UnitaryFunctor.mapPreUnitary F)).toInvolutiveFunctor.comp
      (PreUnitaryObj.forgetFunctor X.carrier) = F :=
  InvolutiveFunctor.ext rfl (heq_of_eq (Iso.ext (NatTrans.ext (funext fun ⟨A⟩ ↦ by
    change (F.toFunctor.map (𝟙 _) ≫ (F.preservatorIso A).hom) ≫ 𝟙 _ = (F.preservatorIso A).hom
    rw [F.toFunctor.map_id, Category.id_comp, Category.comp_id]))))

private def prop3_8_adjunctionHomCatEquiv (U : UnitaryCat.{v₁, u₁})
    (X : InvolutiveCat.{v₂, u₂}) :
    UnitaryFunctor U.carrier (PreUnitaryObj X.carrier) ≌
      InvolutiveFunctor U.carrier X.carrier where
  functor :=
    { obj := fun G ↦ G.toInvolutiveFunctor.comp (PreUnitaryObj.forgetFunctor X.carrier)
      map := fun α ↦ AchiralTrans.whiskerRight α (PreUnitaryObj.forgetFunctor X.carrier)
      map_id := fun _ ↦ AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ rfl))
      map_comp := fun _ _ ↦ AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ rfl)) }
  inverse :=
    { obj := fun F ↦
        (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp (UnitaryFunctor.mapPreUnitary F)
      map := fun {F₁ F₂} β ↦
        AchiralTrans.whiskerLeft (PreUnitaryObj.ofUnitaryFunctor U.carrier).toInvolutiveFunctor
          (AchiralTrans.ofTether
            { app := fun P ↦ β.toNatTrans.app P.obj
              naturality := fun {_ _} f ↦ β.toNatTrans.naturality f }
            (fun P ↦ β.tether P.obj) :
            (UnitaryFunctor.mapPreUnitary F₁).toInvolutiveFunctor ⟶
              (UnitaryFunctor.mapPreUnitary F₂).toInvolutiveFunctor)
      map_id := fun _ ↦ AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ rfl))
      map_comp := fun _ _ ↦ AchiralTrans.ext (NatTrans.ext (funext fun _ ↦ rfl)) }
  unitIso := NatIso.ofComponents
    (fun G ↦ eqToIso (prop3_8_adjunction_left_inv G).symm)
    (fun {G₁ G₂} α ↦ AchiralTrans.ext (NatTrans.ext (funext fun A ↦ by
      let e₁ : G₁ = (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp
          (UnitaryFunctor.mapPreUnitary
            (G₁.toInvolutiveFunctor.comp (PreUnitaryObj.forgetFunctor X.carrier))) :=
        (prop3_8_adjunction_left_inv G₁).symm
      let e₂ : G₂ = (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp
          (UnitaryFunctor.mapPreUnitary
            (G₂.toInvolutiveFunctor.comp (PreUnitaryObj.forgetFunctor X.carrier))) :=
        (prop3_8_adjunction_left_inv G₂).symm
      have he₁ : ((eqToHom e₁ : G₁ ⟶ _).toNatTrans.app A :
          (G₁.toInvolutiveFunctor.toFunctor.obj A).obj ⟶ _) = 𝟙 _ :=
        (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e₁ A
          (Functor.congr_obj (congrArg (fun H ↦ H.toInvolutiveFunctor.toFunctor) e₁) A)).trans
          (PreUnitaryObj.eqToHom_eq _ (by rfl))
      have he₂ : ((eqToHom e₂ : G₂ ⟶ _).toNatTrans.app A :
          (G₂.toInvolutiveFunctor.toFunctor.obj A).obj ⟶ _) = 𝟙 _ :=
        (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e₂ A
          (Functor.congr_obj (congrArg (fun H ↦ H.toInvolutiveFunctor.toFunctor) e₂) A)).trans
          (PreUnitaryObj.eqToHom_eq _ (by rfl))
      exact ((congrArg (CategoryStruct.comp (α.toNatTrans.app A :
          (G₁.toInvolutiveFunctor.toFunctor.obj A).obj ⟶
            (G₂.toInvolutiveFunctor.toFunctor.obj A).obj)) he₂).trans
        (Category.comp_id _)).trans
        (((congrArg (fun m ↦ m ≫ (α.toNatTrans.app A :
            (G₁.toInvolutiveFunctor.toFunctor.obj A).obj ⟶
              (G₂.toInvolutiveFunctor.toFunctor.obj A).obj)) he₁).trans
          (Category.id_comp _)).symm))))
  counitIso := NatIso.ofComponents
    (fun F ↦ eqToIso (prop3_8_adjunction_right_inv F))
    (fun {F₁ F₂} β ↦ AchiralTrans.ext (NatTrans.ext (funext fun A ↦ by
      let e₁ := prop3_8_adjunction_right_inv F₁
      let e₂ := prop3_8_adjunction_right_inv F₂
      have he₁ : (eqToHom e₁ : _ ⟶ F₁).toNatTrans.app A = 𝟙 _ :=
        InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq e₁ A (by rfl)
      have he₂ : (eqToHom e₂ : _ ⟶ F₂).toNatTrans.app A = 𝟙 _ :=
        InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq e₂ A (by rfl)
      exact ((congrArg (CategoryStruct.comp (β.toNatTrans.app A)) he₂).trans
        (Category.comp_id _)).trans
        (((congrArg (fun m ↦ m ≫ β.toNatTrans.app A) he₁).trans (Category.id_comp _)).symm))))
  functor_unitIso_comp G := AchiralTrans.ext (NatTrans.ext (funext fun A ↦ by
    let e₁ : G = (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp
        (UnitaryFunctor.mapPreUnitary
          (G.toInvolutiveFunctor.comp (PreUnitaryObj.forgetFunctor X.carrier))) :=
      (prop3_8_adjunction_left_inv G).symm
    let e₂ := prop3_8_adjunction_right_inv
      (G.toInvolutiveFunctor.comp (PreUnitaryObj.forgetFunctor X.carrier))
    have he₁ : ((eqToHom e₁ : G ⟶ _).toNatTrans.app A :
        (G.toInvolutiveFunctor.toFunctor.obj A).obj ⟶ _) = 𝟙 _ :=
      (UnitaryFunctor.eqToHom_toNatTrans_app_of_eq e₁ A
        (Functor.congr_obj (congrArg (fun H ↦ H.toInvolutiveFunctor.toFunctor) e₁) A)).trans
        (PreUnitaryObj.eqToHom_eq _ (by rfl))
    have he₂ : (eqToHom e₂ : _ ⟶
        G.toInvolutiveFunctor.comp (PreUnitaryObj.forgetFunctor X.carrier)).toNatTrans.app A =
        𝟙 _ :=
      InvolutiveFunctor.eqToHom_toNatTrans_app_of_eq e₂ A (by rfl)
    exact (congrArg₂ CategoryStruct.comp he₁ he₂).trans (Category.comp_id _)))

private theorem prop3_8_forgetUnitEquivalence (U : UnitaryCat.{v₁, u₁}) :
    (PreUnitaryObj.ofUnitaryFunctor U.carrier).toInvolutiveFunctor.comp
        (PreUnitaryObj.forgetFunctor U.carrier) =
      InvolutiveFunctor.id U.carrier ∧
    Nonempty
      ((PreUnitaryObj.forgetFunctor U.carrier).comp
          (PreUnitaryObj.ofUnitaryFunctor U.carrier).toInvolutiveFunctor ≅
        InvolutiveFunctor.id (PreUnitaryObj U.carrier)) :=
  ⟨InvolutiveFunctor.ext rfl (heq_of_eq (Iso.ext (NatTrans.ext (funext fun ⟨X⟩ ↦
      Category.id_comp (𝟙 (daggerObj X)))))),
    ⟨(InvertibleAchiralTrans.mk
      (F := (PreUnitaryObj.forgetFunctor U.carrier).comp
        (PreUnitaryObj.ofUnitaryFunctor U.carrier).toInvolutiveFunctor)
      (G := InvolutiveFunctor.id (PreUnitaryObj U.carrier))
      { hom :=
          { app := fun P ↦ (𝟙 P.obj : P.obj ⟶ P.obj)
            naturality := fun {_ _} f ↦ by
              change f ≫ 𝟙 _ = 𝟙 _ ≫ f
              rw [Category.comp_id, Category.id_comp] }
        inv :=
          { app := fun P ↦ (𝟙 P.obj : P.obj ⟶ P.obj)
            naturality := fun {_ _} f ↦ by
              change f ≫ 𝟙 _ = 𝟙 _ ≫ f
              rw [Category.comp_id, Category.id_comp] }
        hom_inv_id := NatTrans.ext (funext fun P ↦ Category.comp_id (𝟙 P.obj))
        inv_hom_id := NatTrans.ext (funext fun P ↦ Category.comp_id (𝟙 P.obj)) }
      (fun P ↦
        (congrArg (fun m ↦ 𝟙 (daggerObj P.obj) ≫ 𝟙 (daggerObj P.obj) ≫ m)
          (daggerMap_id P.obj)).trans
          (congrArg (CategoryStruct.comp (𝟙 (daggerObj P.obj)))
            (Category.comp_id (𝟙 (daggerObj P.obj)))))).toIso⟩⟩

private theorem prop3_8_nonempty_unitEquivalence_iff (U : UnitaryCat.{v₁, u₁}) :
    (∃ G : UnitaryFunctor (PreUnitaryObj U.carrier) U.carrier,
      Nonempty (UnitaryFunctor.id U.carrier ≅
        (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp G) ∧
        Nonempty (G.comp (PreUnitaryObj.ofUnitaryFunctor U.carrier) ≅
          UnitaryFunctor.id (PreUnitaryObj U.carrier))) ↔
      ∀ P : PreUnitaryObj U.carrier,
        ∃ (Y : U.carrier) (u : P.obj ≅ Y),
          u.hom ≫ (unitaryIso Y).hom ≫ daggerMap u.hom = P.iso.hom := by
  constructor
  · rintro ⟨G, _, ⟨ε⟩⟩ P
    let ηU : UnitaryFunctor U.carrier (PreUnitaryObj U.carrier) :=
      PreUnitaryObj.ofUnitaryFunctor U.carrier
    let ε' : G.comp ηU ≅ UnitaryFunctor.id (PreUnitaryObj U.carrier) := ε
    let α : UnitaryFunctor.id (PreUnitaryObj U.carrier) ⟶ G.comp ηU := ε'.inv
    let u : P.obj ≅ G.toInvolutiveFunctor.toFunctor.obj P :=
      { hom := ε'.inv.toNatTrans.app P
        inv := ε'.hom.toNatTrans.app P
        hom_inv_id := congrFun (congrArg NatTrans.app (congrArg AchiralTrans.toNatTrans
          ε'.inv_hom_id)) P
        inv_hom_id := congrFun (congrArg NatTrans.app (congrArg AchiralTrans.toNatTrans
          ε'.hom_inv_id)) P }
    refine ⟨G.toInvolutiveFunctor.toFunctor.obj P, u, ?_⟩
    exact AchiralTrans.unitary_conj (UnitaryFunctor.id _).isUnitary
      (G.comp ηU).isUnitary α P
  · intro horb
    choose Y u hu using horb
    let G₀ : PreUnitaryObj U.carrier ⥤ U.carrier :=
      { obj := Y
        map := fun {P Q} f ↦ (u P).inv ≫ f ≫ (u Q).hom
        map_id := fun P ↦ by
          change (u P).inv ≫ 𝟙 P.obj ≫ (u P).hom = 𝟙 (Y P)
          rw [Category.id_comp, (u P).inv_hom_id]
        map_comp := fun {P Q R} f g ↦ by
          change (u P).inv ≫ (f ≫ g) ≫ (u R).hom =
            ((u P).inv ≫ f ≫ (u Q).hom) ≫ ((u Q).inv ≫ g ≫ (u R).hom)
          simp only [Category.assoc]
          rw [← Category.assoc (u Q).hom, (u Q).hom_inv_id, Category.id_comp] }
    have hconj_nat : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : U.carrier}
        (v₁ : A₁ ≅ B₁) (v₂ : A₂ ≅ B₂) (c₁ : A₁ ⟶ C₁) (d₁ : C₁ ⟶ A₁) (c₂ : A₂ ⟶ C₂)
        (g : A₁ ⟶ A₂) (rhs : C₁ ⟶ C₂),
        c₁ ≫ d₁ = 𝟙 A₁ → rhs = d₁ ≫ g ≫ c₂ →
        (v₁.inv ≫ g ≫ v₂.hom) ≫ (v₂.inv ≫ c₂) = (v₁.inv ≫ c₁) ≫ rhs := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ v₁ v₂ c₁ d₁ c₂ g rhs hcd hrhs
      subst hrhs
      simp only [Category.assoc]
      rw [← Category.assoc v₂.hom, v₂.hom_inv_id, Category.id_comp,
        ← Category.assoc c₁, hcd, Category.id_comp]
    let γ : (InvolutiveCategory.dagger (C := PreUnitaryObj U.carrier)) ⋙ G₀ ≅
        G₀.op ⋙ (InvolutiveCategory.dagger (C := U.carrier)) :=
      NatIso.ofComponents
        (fun P ↦ (u (PreUnitaryObj.dual P.unop)).symm ≪≫ (daggerMapIso (u P.unop)).symm)
        (fun {P Q} f ↦
          hconj_nat (u (PreUnitaryObj.dual P.unop)) (u (PreUnitaryObj.dual Q.unop))
            (daggerMap (u P.unop).inv) (daggerMap (u P.unop).hom)
            (daggerMap (u Q.unop).inv) (daggerMap f.unop)
            (daggerMap ((u Q.unop).inv ≫ f.unop ≫ (u P.unop).hom))
            (daggerMapIso (u P.unop)).symm.hom_inv_id
            ((daggerMap_comp _ _).trans (by rw [daggerMap_comp, Category.assoc])))
    let Ginv : InvolutiveFunctor (PreUnitaryObj U.carrier) U.carrier :=
      { toFunctor := G₀
        preservator := γ
        coherence := fun P ↦ by
          change ((u P).inv ≫ (involutorIso P.obj).hom ≫
              (u (PreUnitaryObj.dual (PreUnitaryObj.dual P))).hom) ≫
              ((u (PreUnitaryObj.dual (PreUnitaryObj.dual P))).inv ≫
                daggerMap (u (PreUnitaryObj.dual P)).inv) =
            (involutorIso (Y P)).hom ≫
              daggerMap ((u (PreUnitaryObj.dual P)).inv ≫ daggerMap (u P).inv)
          simp only [daggerMap_comp, Category.assoc]
          rw [← Category.assoc (u (PreUnitaryObj.dual (PreUnitaryObj.dual P))).hom,
            Iso.hom_inv_id, Category.id_comp, involutorIso_hom_naturality_assoc (u P).inv] }
    have hGu : Ginv.IsUnitary := by
      intro P
      change ((u P).inv ≫ P.iso.hom ≫ (u (PreUnitaryObj.dual P)).hom) ≫
          ((u (PreUnitaryObj.dual P)).inv ≫ daggerMap (u P).inv) =
        (unitaryIso (Y P)).hom
      simp only [Category.assoc]
      rw [← Category.assoc (u (PreUnitaryObj.dual P)).hom, Iso.hom_inv_id, Category.id_comp,
        ← hu P]
      simp only [Category.assoc]
      rw [← Category.assoc (u P).inv, (u P).inv_hom_id, Category.id_comp,
        ← daggerMap_comp, (u P).inv_hom_id, daggerMap_id, Category.comp_id]
    let G : UnitaryFunctor (PreUnitaryObj U.carrier) U.carrier := ⟨Ginv, hGu⟩
    let ηU : UnitaryFunctor U.carrier (PreUnitaryObj U.carrier) :=
      PreUnitaryObj.ofUnitaryFunctor U.carrier
    have hUnit : Nonempty (UnitaryFunctor.id U.carrier ≅ ηU.comp G) := by
      refine ⟨UnitaryFunctor.isoOfInvertible (InvertibleAchiralTrans.mk
        (F := (UnitaryFunctor.id U.carrier).toInvolutiveFunctor)
        (G := (ηU.comp G).toInvolutiveFunctor)
        (@NatIso.ofComponents U.carrier _ U.carrier _ (𝟭 U.carrier)
          (ηU.toInvolutiveFunctor.toFunctor ⋙ G₀)
          (fun X ↦ u (ηU.toInvolutiveFunctor.toFunctor.obj X))
          (fun {X₁ X₂} f ↦ by
            let Q₁ := ηU.toInvolutiveFunctor.toFunctor.obj X₁
            let Q₂ := ηU.toInvolutiveFunctor.toFunctor.obj X₂
            change f ≫ (u Q₂).hom = (u Q₁).hom ≫ (u Q₁).inv ≫ f ≫ (u Q₂).hom
            rw [← Category.assoc (u Q₁).hom, (u Q₁).hom_inv_id, Category.id_comp]))
        (fun X ↦ by
          let P₀ := ηU.toInvolutiveFunctor.toFunctor.obj (daggerObj X)
          let P₁ := PreUnitaryObj.dual (ηU.toInvolutiveFunctor.toFunctor.obj X)
          have hid : (𝟙 (daggerObj X) : daggerObj X ⟶ daggerObj X) ≫ (u P₁).hom = (u P₁).hom :=
            Category.id_comp (u P₁).hom
          change (u P₀).hom ≫ (((u P₀).inv ≫ 𝟙 (daggerObj X) ≫ (u P₁).hom) ≫
              ((u P₁).inv ≫ daggerMap (u _).inv)) ≫ daggerMap (u _).hom = 𝟙 (daggerObj X)
          rw [hid]
          simp only [Category.assoc]
          rw [← Category.assoc (u P₁).hom, Iso.hom_inv_id, Category.id_comp,
            ← Category.assoc (u P₀).hom, Iso.hom_inv_id, Category.id_comp,
            ← daggerMap_comp, Iso.hom_inv_id, daggerMap_id]
          rfl))⟩
    have hCounit : Nonempty (G.comp ηU ≅ UnitaryFunctor.id (PreUnitaryObj U.carrier)) := by
      refine ⟨UnitaryFunctor.isoOfInvertible (InvertibleAchiralTrans.mk
        (F := (G.comp ηU).toInvolutiveFunctor)
        (G := (UnitaryFunctor.id (PreUnitaryObj U.carrier)).toInvolutiveFunctor)
        (NatIso.ofComponents
          (fun P ↦
            { hom := (u P).inv
              inv := (u P).hom
              hom_inv_id := (u P).inv_hom_id
              inv_hom_id := (u P).hom_inv_id })
          (fun {P₁ P₂} f ↦ by
            change ((u P₁).inv ≫ f ≫ (u P₂).hom) ≫ (u P₂).inv = (u P₁).inv ≫ f
            rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
        (fun P ↦ by
          have hid : (𝟙 (daggerObj P.obj) : daggerObj P.obj ⟶ daggerObj P.obj) ≫
              daggerMap (u P).inv = daggerMap (u P).inv :=
            Category.id_comp (daggerMap (u P).inv)
          change (u (PreUnitaryObj.dual P)).inv ≫ 𝟙 (daggerObj P.obj) ≫
              daggerMap (u P).inv =
            ((u (PreUnitaryObj.dual P)).inv ≫ daggerMap (u P).inv) ≫ 𝟙 _
          rw [hid, Category.comp_id]))⟩
    exact ⟨G, hUnit, hCounit⟩

/-- **Repaired Proposition 3.8 (general object/morphism universes)** (`ACT2026-main.tex:L399-L403`):
for arbitrary universes `v₁, u₁, v₂, u₂`, `(U : UnitaryCat.{v₁, u₁})`, and
`(X : InvolutiveCat.{v₂, u₂})`:
(1) hom-categories satisfy the strict 2-adjunction equivalence
    `UnitaryFunctor U (PreUnitaryObj X) ≌ InvolutiveFunctor U X`,
(2) on underlying involutive categories, `ℐ(η_U)` has strict left inverse `ε_{ℐ U}` and
    achiral natural isomorphism `ε_{ℐ U} ∘ ℐ(η_U) ≅ Id`,
(3) in unitary functors, `η_U = PreUnitaryObj.ofUnitaryFunctor U` admits a quasi-inverse iff every
    pre-unitary structure lies in the unitary congruence orbit of `unitaryIso`, and
(4) every thin unitary category `[Quiver.IsThin U.carrier]` unconditionally admits such a
    quasi-inverse equivalence. -/
noncomputable def repairedProp38AdjunctionAndCoreflectionCriteria
    (U : UnitaryCat.{v₁, u₁}) (X : InvolutiveCat.{v₂, u₂}) :
    (UnitaryFunctor U.carrier (PreUnitaryObj X.carrier) ≌
        InvolutiveFunctor U.carrier X.carrier) ×
      PLift
        ((PreUnitaryObj.ofUnitaryFunctor U.carrier).toInvolutiveFunctor.comp
            (PreUnitaryObj.forgetFunctor U.carrier) = InvolutiveFunctor.id U.carrier ∧
          Nonempty
            ((PreUnitaryObj.forgetFunctor U.carrier).comp
                (PreUnitaryObj.ofUnitaryFunctor U.carrier).toInvolutiveFunctor ≅
              InvolutiveFunctor.id (PreUnitaryObj U.carrier))) ×
      PLift
        ((∃ G : UnitaryFunctor (PreUnitaryObj U.carrier) U.carrier,
          Nonempty (UnitaryFunctor.id U.carrier ≅
            (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp G) ∧
            Nonempty (G.comp (PreUnitaryObj.ofUnitaryFunctor U.carrier) ≅
              UnitaryFunctor.id (PreUnitaryObj U.carrier))) ↔
          ∀ P : PreUnitaryObj U.carrier,
            ∃ (Y : U.carrier) (u : P.obj ≅ Y),
              u.hom ≫ (unitaryIso Y).hom ≫ daggerMap u.hom = P.iso.hom) ×
      PLift
        (Quiver.IsThin U.carrier →
          ∃ G : UnitaryFunctor (PreUnitaryObj U.carrier) U.carrier,
            Nonempty (UnitaryFunctor.id U.carrier ≅
              (PreUnitaryObj.ofUnitaryFunctor U.carrier).comp G) ∧
              Nonempty (G.comp (PreUnitaryObj.ofUnitaryFunctor U.carrier) ≅
                UnitaryFunctor.id (PreUnitaryObj U.carrier))) :=
  (prop3_8_adjunctionHomCatEquiv U X,
    ⟨prop3_8_forgetUnitEquivalence U⟩,
    ⟨prop3_8_nonempty_unitEquivalence_iff U⟩,
    ⟨fun _ ↦ (prop3_8_nonempty_unitEquivalence_iff U).mpr
      (fun P ↦ ⟨P.obj, Iso.refl P.obj, Subsingleton.elim _ _⟩)⟩)

/-- **Repaired Proposition 3.8 in `UnitaryCat.{u, u}`** (`ACT2026-main.tex:L399-L403`):
uniform-universe specialization bundling `UnitaryCat.adjunctionHomCatEquiv`,
`UnitaryCat.forgetUnitEquivalence`, `UnitaryCat.nonempty_unitEquivalence_iff`, and
`UnitaryCat.unitEquivalenceOfThin`. -/
noncomputable def repairedProp38UnitaryCat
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
              u.hom ≫ (unitaryIso Y).hom ≫ daggerMap u.hom = P.iso.hom) ×
      (∀ [Quiver.IsThin U.carrier],
        Bicategory.Equivalence U
          (UnitaryCat.coreflector.obj (UnitaryCat.forgetToInvolutiveCat.obj U))) :=
  (UnitaryCat.adjunctionHomCatEquiv U X,
    UnitaryCat.forgetUnitEquivalence U,
    ⟨UnitaryCat.nonempty_unitEquivalence_iff U⟩,
    fun {_} ↦ UnitaryCat.unitEquivalenceOfThin U)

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
