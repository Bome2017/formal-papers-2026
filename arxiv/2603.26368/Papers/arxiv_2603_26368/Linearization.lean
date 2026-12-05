module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Invariants
public import Papers.arxiv_2603_26368.Presentations
public import TauCeti.RepresentationTheory.FDRep.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# Subquotient Order, Linearization `KF(M)`, and Spanning Hom-Operators `T_H`

Subquotient order on `AddFunctorCat M_fam`, linearized permutation representations `KF(M)`, and
spanning operators `T_H` on representation hom-spaces:
1. `IsSubquotient` (`≼`) and `IsStrictSubquotient` (`≺`): subquotient preorder, transitivity,
   cardinality invariant `functorCard`, antisymmetry up to isomorphism, well-foundedness, and
   strict subquotient lemmas for proper subfunctors and non-trivial quotients.
2. `linearizeRep` and `autFunctorHom`: finite-dimensional permutation representation `KF(M)` of
   `Aut M` over an arbitrary field `K`, standard basis `{u_v}`, functoriality `linearizeMap`, and
   commuting `Aut F`-action `autFunctorAutHom`.
3. `homSpanOp` (`T_H`), `subfunctorVec`, `homOneBiprodEquiv`, and `relComp`: spanning operators on
   hom-spaces, tensor-hom reduction to `Aut M`-invariants, and the fiber-product composition
   formula `T_{H₁} ≫ T_{H₂} = |relCompKer(M)| • T_{relComp}`.

## Source correspondence
* `arXiv:2603.26368v1`, Sections 2.1–2.2 (subquotient relation `≼`/`≺`, linearization `KF(M)`,
  Definition 2.4 `T_H`, Equation (2.1), Remark 2.6, and fiber-product composition).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits Opposite ZeroObject MonoidalCategory

universe w u v

/-! ### 1. Subquotient preorder `≼` and strict subquotient relation `≺` -/

section SubquotientOrder

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

/-- Canonical isomorphism `(⊤ : AddSubfunctor F).toFunctor ≅ F`. -/
noncomputable def AddSubfunctor.topToFunctorIso (F : AddFunctorCat M_fam) :
    (⊤ : AddSubfunctor F).toFunctor ≅ F := by
  have : Epi (⊤ : AddSubfunctor F).ι :=
    (AddSubfunctor.range_eq_top_iff _).mp (AddSubfunctor.range_ι ⊤)
  have := isIso_of_mono_of_epi (⊤ : AddSubfunctor F).ι
  exact asIso (⊤ : AddSubfunctor F).ι

@[simp] theorem AddSubfunctor.topToFunctorIso_hom (F : AddFunctorCat M_fam) :
    (AddSubfunctor.topToFunctorIso F).hom = (⊤ : AddSubfunctor F).ι := by
  rfl

/-- Canonical isomorphism `F ≅ (⊥ : AddSubfunctor F).quotient`. -/
noncomputable def AddSubfunctor.botQuotientIso (F : AddFunctorCat M_fam) :
    F ≅ (⊥ : AddSubfunctor F).quotient := by
  have : Mono (⊥ : AddSubfunctor F).π :=
    (AddSubfunctor.ker_eq_bot_iff _).mp (AddSubfunctor.ker_π ⊥)
  have := isIso_of_mono_of_epi (⊥ : AddSubfunctor F).π
  exact asIso (⊥ : AddSubfunctor F).π

@[simp] theorem AddSubfunctor.botQuotientIso_hom (F : AddFunctorCat M_fam) :
    (AddSubfunctor.botQuotientIso F).hom = (⊥ : AddSubfunctor F).π := by
  rfl

@[simp] theorem AddSubfunctor.map_iso_top {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂) :
    AddSubfunctor.map e.hom ⊤ = ⊤ :=
  (AddSubfunctor.range_eq_top_iff e.hom).mpr inferInstance

@[simp] theorem AddSubfunctor.map_iso_bot {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂) :
    AddSubfunctor.map e.hom ⊥ = ⊥ := by
  ext X y
  simp only [AddSubfunctor.mem_map, AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hx; simpa using hxy.symm,
    fun hy ↦ ⟨0, rfl, by simpa using hy.symm⟩⟩

theorem AddSubfunctor.map_iso_le_iff {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂)
    {H₁ H₂ : AddSubfunctor F₁} :
    AddSubfunctor.map e.hom H₁ ≤ AddSubfunctor.map e.hom H₂ ↔ H₁ ≤ H₂ :=
  ⟨fun h ↦ by
    have h' := (AddSubfunctor.gc_map_comap e.inv).monotone_l h
    rwa [← AddSubfunctor.map_comp, ← AddSubfunctor.map_comp, e.hom_inv_id,
      AddSubfunctor.map_id, AddSubfunctor.map_id] at h',
    fun h ↦ (AddSubfunctor.gc_map_comap e.hom).monotone_l h⟩

theorem AddSubfunctor.map_iso_lt_iff {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂)
    {H₁ H₂ : AddSubfunctor F₁} :
    AddSubfunctor.map e.hom H₁ < AddSubfunctor.map e.hom H₂ ↔ H₁ < H₂ := by
  simp only [lt_iff_le_not_ge, AddSubfunctor.map_iso_le_iff]

theorem AddSubfunctor.map_iso_injective {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂) :
    Function.Injective (AddSubfunctor.map e.hom) := fun _ _ h ↦
  le_antisymm ((AddSubfunctor.map_iso_le_iff e).mp h.le)
    ((AddSubfunctor.map_iso_le_iff e).mp h.ge)

@[simp] theorem AddSubfunctor.map_iso_inf {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂)
    (H₁ H₂ : AddSubfunctor F₁) :
    AddSubfunctor.map e.hom (H₁ ⊓ H₂) =
      AddSubfunctor.map e.hom H₁ ⊓ AddSubfunctor.map e.hom H₂ := by
  ext X y
  simp only [AddSubfunctor.mem_map, AddSubfunctor.inf_obj, AddSubgroup.mem_inf]
  refine ⟨fun ⟨x, ⟨hx₁, hx₂⟩, hxy⟩ ↦ ⟨⟨x, hx₁, hxy⟩, ⟨x, hx₂, hxy⟩⟩,
    fun ⟨⟨x₁, hx₁, hx₁y⟩, ⟨x₂, hx₂, hx₂y⟩⟩ ↦ ⟨x₁, ⟨hx₁, ?_⟩, hx₁y⟩⟩
  have hinj := ((AddFunctorCat.isIso_iff_bijective_app e.hom).mp inferInstance X).1
  exact hinj (hx₁y.trans hx₂y.symm) ▸ hx₂

@[simp] theorem AddSubfunctor.comap_top {F₁ F₂ : AddFunctorCat M_fam} (η : F₁ ⟶ F₂) :
    AddSubfunctor.comap η ⊤ = ⊤ := by
  ext X x; simp

@[simp] theorem AddSubfunctor.comap_inf {F₁ F₂ : AddFunctorCat M_fam} (η : F₁ ⟶ F₂)
    (H₁ H₂ : AddSubfunctor F₂) :
    AddSubfunctor.comap η (H₁ ⊓ H₂) = AddSubfunctor.comap η H₁ ⊓ AddSubfunctor.comap η H₂ := by
  ext X x; simp

/-- Isomorphism `H.toFunctor ≅ (AddSubfunctor.map e.hom H).toFunctor` induced by `e : F₁ ≅ F₂`. -/
noncomputable def AddSubfunctor.toFunctorMapIso {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂)
    (H : AddSubfunctor F₁) : H.toFunctor ≅ (AddSubfunctor.map e.hom H).toFunctor := by
  have hRange : AddSubfunctor.range (H.ι ≫ e.hom) = AddSubfunctor.map e.hom H := by
    ext X y
    simp only [AddSubfunctor.mem_range, AddSubfunctor.mem_map, AddFunctorCat.hom_comp_app_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩⟩
  exact AddSubfunctor.rangeIsoOfMono (H.ι ≫ e.hom) ≪≫
    eqToIso (congrArg AddSubfunctor.toFunctor hRange)

/-- Isomorphism `H.quotient ≅ (AddSubfunctor.map e.hom H).quotient` induced by `e : F₁ ≅ F₂`. -/
noncomputable def AddSubfunctor.quotientMapIso {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂)
    (H : AddSubfunctor F₁) : H.quotient ≅ (AddSubfunctor.map e.hom H).quotient := by
  let H' := AddSubfunctor.map e.hom H
  let q : F₁ ⟶ H'.quotient := e.hom ≫ H'.π
  have hker : H = AddSubfunctor.ker q := by
    ext X x
    rw [AddSubfunctor.mem_ker, AddFunctorCat.hom_comp_app_apply, ← AddSubfunctor.mem_ker,
      H'.ker_π, AddSubfunctor.mem_map]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    have hinj := ((AddFunctorCat.isIso_iff_bijective_app e.hom).mp inferInstance X).1
    exact hinj hxy ▸ hy
  exact eqToIso (congrArg AddSubfunctor.quotient hker) ≪≫ AddSubfunctor.quotientKerIsoOfEpi q

/-- `G` is a **subquotient** of `F` (`G ≼ F`) if `G` is isomorphic to a quotient of a subfunctor
of `F`. -/
def IsSubquotient (G F : AddFunctorCat M_fam) : Prop :=
  ∃ (H : AddSubfunctor F) (K : AddSubfunctor H.toFunctor), Nonempty (G ≅ K.quotient)

theorem isSubquotient_def (G F : AddFunctorCat M_fam) :
    IsSubquotient G F ↔
      ∃ (H : AddSubfunctor F) (K : AddSubfunctor H.toFunctor), Nonempty (G ≅ K.quotient) :=
  Iff.rfl

/-- `G` is a **strict subquotient** of `F` (`G ≺ F`) if `G ≼ F` and `G` is not isomorphic to `F`.
-/
def IsStrictSubquotient (G F : AddFunctorCat M_fam) : Prop :=
  IsSubquotient G F ∧ IsEmpty (G ≅ F)

theorem isStrictSubquotient_def (G F : AddFunctorCat M_fam) :
    IsStrictSubquotient G F ↔ IsSubquotient G F ∧ IsEmpty (G ≅ F) :=
  Iff.rfl

@[simp] theorem not_isStrictSubquotient_self (F : AddFunctorCat M_fam) :
    ¬ IsStrictSubquotient F F :=
  fun h ↦ h.2.false (Iso.refl F)

theorem IsSubquotient.refl (F : AddFunctorCat M_fam) : IsSubquotient F F :=
  ⟨⊤, ⊥, ⟨(AddSubfunctor.topToFunctorIso F).symm ≪≫
    AddSubfunctor.botQuotientIso (⊤ : AddSubfunctor F).toFunctor⟩⟩

theorem IsSubquotient.subfunctor {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    IsSubquotient H.toFunctor F :=
  ⟨H, ⊥, ⟨AddSubfunctor.botQuotientIso H.toFunctor⟩⟩

theorem IsSubquotient.quotient {F : AddFunctorCat M_fam} (K : AddSubfunctor F) :
    IsSubquotient K.quotient F := by
  let e := (AddSubfunctor.topToFunctorIso F).symm
  let L := AddSubfunctor.map e.hom K
  have hmap : AddSubfunctor.map e.inv L = K := by
    dsimp [L]; rw [← AddSubfunctor.map_comp, e.hom_inv_id, AddSubfunctor.map_id]
  exact ⟨⊤, L, ⟨(AddSubfunctor.quotientMapIso e.symm L ≪≫
    eqToIso (congrArg AddSubfunctor.quotient hmap)).symm⟩⟩

theorem IsSubquotient.of_iso {G₁ G₂ F₁ F₂ : AddFunctorCat M_fam} (eG : G₁ ≅ G₂) (eF : F₁ ≅ F₂)
    (h : IsSubquotient G₁ F₁) : IsSubquotient G₂ F₂ := by
  obtain ⟨H, K, ⟨i⟩⟩ := h
  let iH := AddSubfunctor.toFunctorMapIso eF H
  exact ⟨AddSubfunctor.map eF.hom H, AddSubfunctor.map iH.hom K,
    ⟨eG.symm ≪≫ i ≪≫ AddSubfunctor.quotientMapIso iH K⟩⟩

theorem IsStrictSubquotient.of_iso {G₁ G₂ F₁ F₂ : AddFunctorCat M_fam} (eG : G₁ ≅ G₂)
    (eF : F₁ ≅ F₂) (h : IsStrictSubquotient G₁ F₁) : IsStrictSubquotient G₂ F₂ :=
  ⟨h.1.of_iso eG eF, ⟨fun e ↦ h.2.false (eG ≪≫ e ≪≫ eF.symm)⟩⟩

theorem IsSubquotient.trans {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (h₁₂ : IsSubquotient F₁ F₂) (h₂₃ : IsSubquotient F₂ F₃) : IsSubquotient F₁ F₃ := by
  obtain ⟨H₂, K₂, ⟨e₂⟩⟩ := h₂₃
  obtain ⟨A, B, ⟨e₁⟩⟩ := h₁₂.of_iso (Iso.refl F₁) e₂
  let A' : AddSubfunctor H₂.toFunctor := AddSubfunctor.comap K₂.π A
  have hrange : AddSubfunctor.range (A'.ι ≫ K₂.π) ≤ A := by
    intro X y hy
    obtain ⟨z, rfl⟩ := AddSubfunctor.mem_range.mp hy
    change K₂.π.hom.app X z.1 ∈ A.obj X
    exact AddSubfunctor.mem_comap.mp z.2
  let q : A'.toFunctor ⟶ A.toFunctor := A.lift (A'.ι ≫ K₂.π) hrange
  have hqEpi : Epi q := (AddFunctorCat.epi_iff_surjective_app q).mpr fun X y ↦ by
    obtain ⟨x, hx⟩ := (AddFunctorCat.epi_iff_surjective_app K₂.π).mp inferInstance X y.1
    refine ⟨⟨x, AddSubfunctor.mem_comap.mpr (hx ▸ y.2)⟩, Subtype.ext ?_⟩
    change K₂.π.hom.app X x = y.1
    exact hx
  let B' : AddSubfunctor A'.toFunctor := AddSubfunctor.comap q B
  have hker : B' = AddSubfunctor.ker (q ≫ B.π) := by
    ext X x
    rw [AddSubfunctor.mem_ker, AddFunctorCat.hom_comp_app_apply, ← AddSubfunctor.mem_ker,
      B.ker_π, AddSubfunctor.mem_comap]
  let isoBB' : B.quotient ≅ B'.quotient :=
    (eqToIso (congrArg AddSubfunctor.quotient hker) ≪≫
      AddSubfunctor.quotientKerIsoOfEpi (q ≫ B.π)).symm
  let H₃ : AddSubfunctor F₃ := AddSubfunctor.map H₂.ι A'
  have hrH₃ : AddSubfunctor.range (A'.ι ≫ H₂.ι) = H₃ := by
    ext X y
    simp only [H₃, AddSubfunctor.mem_range, AddSubfunctor.mem_map, AddFunctorCat.hom_comp_app_apply]
    exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.1, z.2, hz⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, hxy⟩⟩
  let iA : A'.toFunctor ≅ H₃.toFunctor :=
    AddSubfunctor.rangeIsoOfMono (A'.ι ≫ H₂.ι) ≪≫
      eqToIso (congrArg AddSubfunctor.toFunctor hrH₃)
  exact ⟨H₃, AddSubfunctor.map iA.hom B',
    ⟨e₁ ≪≫ isoBB' ≪≫ AddSubfunctor.quotientMapIso iA B'⟩⟩

/-- Cardinality invariant `|F(basicGen M_fam)|` of a functor `F : AddFunctorCat M_fam`. -/
noncomputable def functorCard (F : AddFunctorCat M_fam) : ℕ :=
  Nat.card (F.1.obj (basicGen M_fam))

theorem functorCard_def (F : AddFunctorCat M_fam) :
    functorCard F = Nat.card (F.1.obj (basicGen M_fam)) := by rfl

theorem functorCard_pos (F : AddFunctorCat M_fam) : 1 ≤ functorCard F :=
  Nat.card_pos

theorem functorCard_congr {F G : AddFunctorCat M_fam} (e : F ≅ G) :
    functorCard F = functorCard G :=
  Nat.card_congr (Equiv.ofBijective _
    ((AddFunctorCat.isIso_iff_bijective_app e.hom).mp inferInstance (basicGen M_fam)))

theorem functorCard_eq_mul_quotient {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    functorCard F = functorCard H.toFunctor * functorCard H.quotient := by
  rw [functorCard_def, functorCard_def, functorCard_def, Nat.mul_comm]
  exact AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (H.obj (basicGen M_fam))

theorem IsSubquotient.functorCard_le {G F : AddFunctorCat M_fam} (h : IsSubquotient G F) :
    functorCard G ≤ functorCard F := by
  obtain ⟨H, K, ⟨e⟩⟩ := h
  rw [functorCard_congr e, functorCard_eq_mul_quotient H, functorCard_eq_mul_quotient K]
  exact le_trans (Nat.le_mul_of_pos_left _ (functorCard_pos K.toFunctor))
    (Nat.le_mul_of_pos_right _ (functorCard_pos H.quotient))

section FiniteIndex
variable [Finite ι]

private lemma eq_top_of_functorCard_quotient_eq_one {F : AddFunctorCat M_fam}
    {H : AddSubfunctor F} (h : functorCard H.quotient = 1) : H = ⊤ := by
  apply AddSubfunctor.ext_basicGen
  have : Subsingleton (F.1.obj (basicGen M_fam) ⧸ H.obj (basicGen M_fam)) :=
    (Nat.card_eq_one_iff_unique.mp h).1
  ext x
  simp only [AddSubfunctor.top_obj, AddSubgroup.mem_top, iff_true]
  exact (QuotientAddGroup.eq_zero_iff x).mp (Subsingleton.elim _ _)

private lemma eq_bot_of_functorCard_toFunctor_eq_one {F : AddFunctorCat M_fam}
    {K : AddSubfunctor F} (h : functorCard K.toFunctor = 1) : K = ⊥ := by
  apply AddSubfunctor.ext_basicGen
  have : Subsingleton (K.obj (basicGen M_fam)) :=
    (Nat.card_eq_one_iff_unique.mp h).1
  ext x
  simp only [AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
  exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K.obj _) 0),
    fun hx ↦ hx ▸ (K.obj _).zero_mem⟩

theorem IsSubquotient.nonempty_iso_of_functorCard_eq {G F : AddFunctorCat M_fam}
    (h : IsSubquotient G F) (hcard : functorCard G = functorCard F) : Nonempty (G ≅ F) := by
  obtain ⟨H, K, ⟨e⟩⟩ := h
  have hG : functorCard G = functorCard K.quotient := functorCard_congr e
  have hmul : functorCard K.quotient =
      (functorCard K.toFunctor * functorCard H.quotient) * functorCard K.quotient := by
    calc functorCard K.quotient = functorCard F := hG.symm.trans hcard
      _ = (functorCard K.toFunctor * functorCard K.quotient) * functorCard H.quotient := by
          rw [functorCard_eq_mul_quotient H, functorCard_eq_mul_quotient K]
      _ = (functorCard K.toFunctor * functorCard H.quotient) * functorCard K.quotient := by ring
  have hposQ : 0 < functorCard K.quotient := functorCard_pos K.quotient
  have hprod1 : functorCard K.toFunctor * functorCard H.quotient = 1 :=
    Nat.eq_of_mul_eq_mul_right hposQ (by simpa using hmul.symm)
  have hKbot : K = ⊥ :=
    eq_bot_of_functorCard_toFunctor_eq_one (Nat.eq_one_of_mul_eq_one_right hprod1)
  have hHtop : H = ⊤ :=
    eq_top_of_functorCard_quotient_eq_one (Nat.eq_one_of_mul_eq_one_left hprod1)
  subst hKbot; subst hHtop
  exact ⟨e ≪≫ (AddSubfunctor.botQuotientIso _).symm ≪≫ AddSubfunctor.topToFunctorIso F⟩

theorem IsStrictSubquotient.functorCard_lt {G F : AddFunctorCat M_fam}
    (h : IsStrictSubquotient G F) : functorCard G < functorCard F :=
  lt_of_le_of_ne h.1.functorCard_le fun heq ↦
    let ⟨e⟩ := h.1.nonempty_iso_of_functorCard_eq heq
    h.2.false e

theorem IsSubquotient.antisymm_iso {G F : AddFunctorCat M_fam}
    (hGF : IsSubquotient G F) (hFG : IsSubquotient F G) : Nonempty (G ≅ F) :=
  hGF.nonempty_iso_of_functorCard_eq (le_antisymm hGF.functorCard_le hFG.functorCard_le)

theorem IsStrictSubquotient.trans_of_isSubquotient_left {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (h₁₂ : IsSubquotient F₁ F₂) (h₂₃ : IsStrictSubquotient F₂ F₃) :
    IsStrictSubquotient F₁ F₃ :=
  ⟨h₁₂.trans h₂₃.1, ⟨fun e ↦
    Nat.lt_irrefl _ (lt_of_le_of_lt h₁₂.functorCard_le
      (functorCard_congr e ▸ h₂₃.functorCard_lt))⟩⟩

theorem IsStrictSubquotient.trans_of_isSubquotient_right {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (h₁₂ : IsStrictSubquotient F₁ F₂) (h₂₃ : IsSubquotient F₂ F₃) :
    IsStrictSubquotient F₁ F₃ :=
  ⟨h₁₂.1.trans h₂₃, ⟨fun e ↦
    Nat.lt_irrefl _ (lt_of_lt_of_le h₁₂.functorCard_lt
      (functorCard_congr e ▸ h₂₃.functorCard_le))⟩⟩

theorem IsStrictSubquotient.trans {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (h₁₂ : IsStrictSubquotient F₁ F₂) (h₂₃ : IsStrictSubquotient F₂ F₃) :
    IsStrictSubquotient F₁ F₃ :=
  h₁₂.trans_of_isSubquotient_right h₂₃.1

theorem wellFounded_isStrictSubquotient :
    WellFounded (IsStrictSubquotient (M_fam := M_fam)) :=
  Subrelation.wf (fun {_ _} h ↦ h.functorCard_lt) (InvImage.wf functorCard Nat.lt_wfRel.wf)

theorem AddSubfunctor.isStrictSubquotient_toFunctor_of_lt_top {F : AddFunctorCat M_fam}
    {H : AddSubfunctor F} (hH : H < ⊤) : IsStrictSubquotient H.toFunctor F := by
  refine ⟨IsSubquotient.subfunctor H, ⟨fun e ↦ hH.ne ?_⟩⟩
  have hcard := functorCard_congr e
  have hmul := functorCard_eq_mul_quotient H
  have hpos : 0 < functorCard H.toFunctor := functorCard_pos H.toFunctor
  exact eq_top_of_functorCard_quotient_eq_one
    (Nat.eq_of_mul_eq_mul_left hpos (by simpa [hcard] using hmul.symm))

theorem AddSubfunctor.isStrictSubquotient_quotient_of_ne_bot {F : AddFunctorCat M_fam}
    {K : AddSubfunctor F} (hK : K ≠ ⊥) : IsStrictSubquotient K.quotient F := by
  refine ⟨IsSubquotient.quotient K, ⟨fun e ↦ hK ?_⟩⟩
  have hcard := functorCard_congr e
  have hmul := functorCard_eq_mul_quotient K
  have hpos : 0 < functorCard K.quotient := functorCard_pos K.quotient
  exact eq_bot_of_functorCard_toFunctor_eq_one
    (Nat.eq_of_mul_eq_mul_right hpos (by simpa [hcard] using hmul.symm))

end FiniteIndex
end SubquotientOrder

/-! ### 2. Linearization `KF(M)` and commuting `Aut F × Aut M` actions -/

section Linearization

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

@[simp] theorem aut_mul_asIso_hom {C : Type*} [Category* C] {X : C} (x y : Aut X) :
    (x * y).asIso.hom = y.asIso.hom ≫ x.asIso.hom := by rfl

@[simp] theorem aut_one_asIso_hom {C : Type*} [Category* C] {X : C} :
    (1 : Aut X).asIso.hom = 𝟙 X := by rfl

@[simp] theorem aut_inv_asIso_hom {C : Type*} [Category* C] {X : C} (x : Aut X) :
    x⁻¹.asIso.hom = x.asIso.inv := by rfl

@[simp] theorem map_asIso_inv_hom {F : AddFunctorCat M_fam} {M : AddSpan M_fam}
    (g : Aut M) (v : F.1.obj M) :
    F.1.map g.asIso.inv (F.1.map g.asIso.hom v) = v := by
  have h : (F.1.map g.asIso.hom ≫ F.1.map g.asIso.inv) v = (𝟙 (F.1.obj M) : _ ⟶ _) v := by
    rw [← CategoryTheory.Functor.map_comp, g.asIso.hom_inv_id, CategoryTheory.Functor.map_id]
  exact h

@[simp] theorem map_asIso_hom_inv {F : AddFunctorCat M_fam} {M : AddSpan M_fam}
    (g : Aut M) (v : F.1.obj M) :
    F.1.map g.asIso.hom (F.1.map g.asIso.inv v) = v := by
  have h : (F.1.map g.asIso.inv ≫ F.1.map g.asIso.hom) v = (𝟙 (F.1.obj M) : _ ⟶ _) v := by
    rw [← CategoryTheory.Functor.map_comp, g.asIso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact h

/-- Unbundled permutation `K`-representation of `Aut M` on `F.1.obj M →₀ K` via `g • u_v = u_{g v}`.
-/
noncomputable def linearizeRepresentation (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) : Representation K (Aut M) (F.1.obj M →₀ K) where
  toFun g := Finsupp.lmapDomain K K (F.1.map g.asIso.hom)
  map_one' := by
    ext v
    simp [CategoryTheory.Functor.map_id]
  map_mul' x y := by
    ext v
    simp [CategoryTheory.Functor.map_comp]

@[simp, grind =] theorem linearizeRepresentation_single (K : Type v) [Field K]
    (F : AddFunctorCat M_fam) (M : AddSpan M_fam) (g : Aut M) (v : F.1.obj M) (c : K) :
    linearizeRepresentation K F M g (Finsupp.single v c) =
      Finsupp.single (F.1.map g.asIso.hom v) c := by
  simp [linearizeRepresentation]

/-- Finite-dimensional linearized `Aut M`-representation `KF(M) : FDRep K (Aut M)` of `F` at `M`.
-/
noncomputable def linearizeRep (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) : FDRep K (Aut M) :=
  FDRep.ofShrink (linearizeRepresentation K F M)

/-- Canonical `Aut M`-equivariant `K`-linear equivalence `linearizeRep K F M ≃ F.1.obj M →₀ K`. -/
noncomputable def linearizeEquiv (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) :
    Representation.Equiv (linearizeRep K F M).ρ (linearizeRepresentation K F M) :=
  FDRep.ofShrinkEquiv (linearizeRepresentation K F M)

/-- Standard basis vector `u_v : linearizeRep K F M` associated to `v : F.1.obj M`. -/
noncomputable def basisVec (K : Type v) [Field K] (F : AddFunctorCat M_fam) (M : AddSpan M_fam)
    (v : F.1.obj M) : linearizeRep K F M :=
  (linearizeEquiv K F M).toLinearEquiv.symm (Finsupp.single v 1)

@[simp, grind =] theorem linearizeEquiv_basisVec (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (v : F.1.obj M) :
    linearizeEquiv K F M (basisVec K F M v) = Finsupp.single v 1 :=
  (linearizeEquiv K F M).toLinearEquiv.apply_symm_apply _

/-- Canonical `K`-basis `{u_v}_{v : F.1.obj M}` of `linearizeRep K F M`. -/
noncomputable def linearizeBasis (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) : Module.Basis (F.1.obj M) K (linearizeRep K F M) :=
  (Finsupp.basisSingleOne (ι := F.1.obj M) (R := K)).map
    (linearizeEquiv K F M).toLinearEquiv.symm

@[simp, grind =] theorem linearizeBasis_apply (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (v : F.1.obj M) :
    linearizeBasis K F M v = basisVec K F M v := by
  simp [linearizeBasis, basisVec]

@[simp, grind =] theorem linearizeBasis_repr (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (x : linearizeRep K F M) :
    (linearizeBasis K F M).repr x = linearizeEquiv K F M x := by
  ext v
  simp [linearizeBasis]

theorem basisVec_injective (K : Type v) [Field K] (F : AddFunctorCat M_fam) (M : AddSpan M_fam) :
    Function.Injective (basisVec K F M) := by
  simpa [← funext (linearizeBasis_apply K F M)] using (linearizeBasis K F M).injective

private lemma linearizeEquiv_map_ρ (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (g : Aut M) (x : linearizeRep K F M) :
    linearizeEquiv K F M ((linearizeRep K F M).ρ g x) =
      linearizeRepresentation K F M g (linearizeEquiv K F M x) :=
  LinearMap.congr_fun ((linearizeEquiv K F M).toIntertwiningMap.isIntertwining' g) x

@[simp, grind =] theorem linearizeRep_ρ_basisVec (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (g : Aut M) (v : F.1.obj M) :
    (linearizeRep K F M).ρ g (basisVec K F M v) = basisVec K F M (F.1.map g.asIso.hom v) := by
  apply EquivLike.injective (linearizeEquiv K F M)
  rw [linearizeEquiv_map_ρ, linearizeEquiv_basisVec, linearizeRepresentation_single,
    linearizeEquiv_basisVec]

/-- `v`-coordinate functional on `linearizeRep K F M` with respect to `{basisVec K F M v}`. -/
noncomputable def basisCoord (K : Type v) [Field K] (F : AddFunctorCat M_fam) (M : AddSpan M_fam)
    (v : F.1.obj M) : linearizeRep K F M →ₗ[K] K :=
  (Finsupp.lapply v).comp (linearizeEquiv K F M).toLinearMap

@[grind =] theorem basisCoord_apply (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (v : F.1.obj M) (x : linearizeRep K F M) :
    basisCoord K F M v x = linearizeEquiv K F M x v := by rfl

@[simp] theorem basisCoord_basisVec_same (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (v : F.1.obj M) :
    basisCoord K F M v (basisVec K F M v) = 1 := by
  simp [basisCoord_apply]

theorem basisCoord_basisVec_of_ne (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) {v v' : F.1.obj M} (h : v' ≠ v) :
    basisCoord K F M v (basisVec K F M v') = 0 := by
  classical
  rw [basisCoord_apply, linearizeEquiv_basisVec, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun hv ↦ absurd hv h

theorem basisCoord_sum_basisVec_of_mem (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) {s : Finset (F.1.obj M)} {w : F.1.obj M} (hw : w ∈ s) :
    basisCoord K F M w (∑ v ∈ s, basisVec K F M v) = 1 := by
  rw [map_sum, Finset.sum_eq_single w]
  · exact basisCoord_basisVec_same K F M w
  · intro v _ hvw; exact basisCoord_basisVec_of_ne K F M hvw
  · intro hnot; exact absurd hw hnot

theorem basisCoord_sum_basisVec_of_notMem (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) {s : Finset (F.1.obj M)} {w : F.1.obj M} (hw : w ∉ s) :
    basisCoord K F M w (∑ v ∈ s, basisVec K F M v) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun v hv ↦
    basisCoord_basisVec_of_ne K F M (fun heq ↦ hw (heq ▸ hv))

theorem eq_of_basisCoord_eq {K : Type v} [Field K] {F : AddFunctorCat M_fam} {M : AddSpan M_fam}
    {x y : linearizeRep K F M}
    (h : ∀ v : F.1.obj M, basisCoord K F M v x = basisCoord K F M v y) : x = y := by
  apply EquivLike.injective (linearizeEquiv K F M)
  ext v
  exact h v

theorem eq_sum_basisCoord (K : Type v) [Field K] (F : AddFunctorCat M_fam) (M : AddSpan M_fam)
    (x : linearizeRep K F M) :
    x = ∑ v ∈ (Set.univ : Set (F.1.obj M)).toFinite.toFinset,
      basisCoord K F M v x • basisVec K F M v := by
  apply eq_of_basisCoord_eq; intro w
  rw [map_sum, Finset.sum_eq_single w]
  · simp
  · intro v _ hvw
    rw [map_smul, basisCoord_basisVec_of_ne K F M hvw, smul_eq_mul, mul_zero]
  · intro hw; exact absurd ((Set.Finite.mem_toFinset _).mpr (Set.mem_univ w)) hw

theorem basisCoord_ρ (K : Type v) [Field K] (F : AddFunctorCat M_fam) (M : AddSpan M_fam)
    (g : Aut M) (v : F.1.obj M) (x : linearizeRep K F M) :
    basisCoord K F M (F.1.map g.asIso.hom v) ((linearizeRep K F M).ρ g x) =
      basisCoord K F M v x := by
  let lhs : linearizeRep K F M →ₗ[K] K :=
    (basisCoord K F M (F.1.map g.asIso.hom v)).comp ((linearizeRep K F M).ρ g)
  have heq : lhs = basisCoord K F M v := (linearizeBasis K F M).ext fun w ↦ by
    change basisCoord K F M (F.1.map g.asIso.hom v)
      ((linearizeRep K F M).ρ g (linearizeBasis K F M w)) =
      basisCoord K F M v (linearizeBasis K F M w)
    rw [linearizeBasis_apply, linearizeRep_ρ_basisVec]
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [basisCoord_basisVec_of_ne K F M
          (fun h ↦ hwv (by rw [← map_asIso_inv_hom g w, ← map_asIso_inv_hom g v, h])),
        basisCoord_basisVec_of_ne K F M hwv]
  exact LinearMap.congr_fun heq x

@[simp] theorem finrank_linearizeRep (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) :
    Module.finrank K (linearizeRep K F M) = Nat.card (F.1.obj M) := by
  classical
  cases nonempty_fintype (F.1.obj M)
  rw [Module.finrank_eq_card_basis (linearizeBasis K F M), Nat.card_eq_fintype_card]

/-- Underlying `K`-linear map of a morphism `V ⟶ W` in `FDRep K G`. -/
def fdRepHomLinearMap {K : Type v} [Field K] {G : Type*} [Monoid G] {V W : FDRep K G}
    (φ : V ⟶ W) : V →ₗ[K] W :=
  φ.hom.hom.hom

@[simp, grind =] theorem fdRepHomLinearMap_id {K : Type v} [Field K] {G : Type*} [Monoid G]
    (V : FDRep K G) : fdRepHomLinearMap (𝟙 V) = LinearMap.id := by rfl

@[simp, grind =] theorem fdRepHomLinearMap_comp {K : Type v} [Field K] {G : Type*} [Monoid G]
    {U V W : FDRep K G} (φ : U ⟶ V) (ψ : V ⟶ W) :
    fdRepHomLinearMap (φ ≫ ψ) = (fdRepHomLinearMap ψ).comp (fdRepHomLinearMap φ) := by rfl

@[simp, grind =] theorem fdRepHomLinearMap_zero {K : Type v} [Field K] {G : Type*} [Monoid G]
    (V W : FDRep K G) : fdRepHomLinearMap (0 : V ⟶ W) = 0 := by rfl

@[simp, grind =] theorem fdRepHomLinearMap_add {K : Type v} [Field K] {G : Type*} [Monoid G]
    {V W : FDRep K G} (φ ψ : V ⟶ W) :
    fdRepHomLinearMap (φ + ψ) = fdRepHomLinearMap φ + fdRepHomLinearMap ψ := by rfl

@[simp, grind =] theorem fdRepHomLinearMap_neg {K : Type v} [Field K] {G : Type*} [Monoid G]
    {V W : FDRep K G} (φ : V ⟶ W) :
    fdRepHomLinearMap (-φ) = -fdRepHomLinearMap φ := by rfl

@[simp, grind =] theorem fdRepHomLinearMap_sub {K : Type v} [Field K] {G : Type*} [Monoid G]
    {V W : FDRep K G} (φ ψ : V ⟶ W) :
    fdRepHomLinearMap (φ - ψ) = fdRepHomLinearMap φ - fdRepHomLinearMap ψ := by rfl

@[simp, grind =] theorem fdRepHomLinearMap_smul {K : Type v} [Field K] {G : Type*} [Monoid G]
    {V W : FDRep K G} (c : K) (φ : V ⟶ W) :
    fdRepHomLinearMap (c • φ) = c • fdRepHomLinearMap φ := by rfl

theorem fdRepHomLinearMap_sum {K : Type v} [Field K] {G : Type*} [Monoid G] {V W : FDRep K G}
    {α : Type*} (s : Finset α) (f : α → (V ⟶ W)) :
    fdRepHomLinearMap (∑ a ∈ s, f a) = ∑ a ∈ s, fdRepHomLinearMap (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem fdRepHomLinearMap_comm {K : Type v} [Field K] {G : Type*} [Monoid G] {V W : FDRep K G}
    (φ : V ⟶ W) (g : G) (x : V) :
    fdRepHomLinearMap φ (V.ρ g x) = W.ρ g (fdRepHomLinearMap φ x) :=
  LinearMap.congr_fun (FDRep.hom_hom_hom_comm φ g) x

/-- Construct a morphism `V ⟶ W` in `FDRep K G` from an intertwining `K`-linear map. -/
def fdRepOfLinearMap {K : Type v} [Field K] {G : Type*} [Monoid G] {V W : FDRep K G}
    (l : V →ₗ[K] W) (hl : ∀ (g : G) (x : V), l (V.ρ g x) = W.ρ g (l x)) : V ⟶ W :=
  ⟨InducedCategory.homMk (ModuleCat.ofHom l), fun g ↦
    FGModuleCat.hom_ext (LinearMap.ext fun x ↦ hl g x)⟩

@[simp, grind =] theorem fdRepHomLinearMap_fdRepOfLinearMap {K : Type v} [Field K] {G : Type*}
    [Monoid G] {V W : FDRep K G} (l : V →ₗ[K] W)
    (hl : ∀ (g : G) (x : V), l (V.ρ g x) = W.ρ g (l x)) :
    fdRepHomLinearMap (fdRepOfLinearMap l hl) = l := by rfl

theorem fdRep_hom_ext {K : Type v} [Field K] {G : Type*} [Monoid G] {V W : FDRep K G}
    {φ ψ : V ⟶ W} (h : fdRepHomLinearMap φ = fdRepHomLinearMap ψ) : φ = ψ :=
  Action.Hom.ext (FGModuleCat.hom_ext h)

theorem linearizeRep_hom_ext {K : Type v} [Field K] {F : AddFunctorCat M_fam} {M : AddSpan M_fam}
    {W : FDRep K (Aut M)} {φ ψ : linearizeRep K F M ⟶ W}
    (h : ∀ v : F.1.obj M, fdRepHomLinearMap φ (basisVec K F M v) =
      fdRepHomLinearMap ψ (basisVec K F M v)) : φ = ψ :=
  fdRep_hom_ext ((linearizeBasis K F M).ext fun v ↦ by simpa using h v)

/-- Construct a morphism `linearizeRep K F M ⟶ W` by specifying images of `basisVec K F M v`
equivariantly with respect to `Aut M`. -/
noncomputable def linearizeRepDesc {K : Type v} [Field K] {F : AddFunctorCat M_fam}
    {M : AddSpan M_fam} {W : FDRep K (Aut M)} (f : F.1.obj M → W)
    (hf : ∀ (g : Aut M) (v : F.1.obj M), f (F.1.map g.asIso.hom v) = W.ρ g (f v)) :
    linearizeRep K F M ⟶ W :=
  let l : linearizeRep K F M →ₗ[K] W := (linearizeBasis K F M).constr K f
  have hρ : ∀ (g : Aut M) (v : F.1.obj M),
      (linearizeRep K F M).ρ g (linearizeBasis K F M v) =
        linearizeBasis K F M (F.1.map g.asIso.hom v) := fun g v ↦ by
    simp
  have hcomm : ∀ g : Aut M, l.comp ((linearizeRep K F M).ρ g) = (W.ρ g).comp l := fun g ↦
    (linearizeBasis K F M).ext fun v ↦ by
      change ((linearizeBasis K F M).constr K f)
          ((linearizeRep K F M).ρ g (linearizeBasis K F M v)) =
        W.ρ g (((linearizeBasis K F M).constr K f) (linearizeBasis K F M v))
      rw [hρ g v, Module.Basis.constr_basis, Module.Basis.constr_basis, hf g v]
  fdRepOfLinearMap l fun g x ↦ LinearMap.congr_fun (hcomm g) x

@[simp, grind =] theorem linearizeRepDesc_basisVec {K : Type v} [Field K]
    {F : AddFunctorCat M_fam} {M : AddSpan M_fam} {W : FDRep K (Aut M)} (f : F.1.obj M → W)
    (hf : ∀ (g : Aut M) (v : F.1.obj M), f (F.1.map g.asIso.hom v) = W.ρ g (f v))
    (v : F.1.obj M) :
    fdRepHomLinearMap (linearizeRepDesc f hf) (basisVec K F M v) = f v := by
  unfold linearizeRepDesc
  rw [fdRepHomLinearMap_fdRepOfLinearMap, ← linearizeBasis_apply, Module.Basis.constr_basis]

/-- Functoriality of `linearizeRep` in `F`: any `η : F₁ ⟶ F₂` induces an `Aut M`-morphism
`linearizeRep K F₁ M ⟶ linearizeRep K F₂ M` sending `u_v ↦ u_{η_M(v)}`. -/
noncomputable def linearizeMap (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (η : F₁ ⟶ F₂) :
    linearizeRep K F₁ M ⟶ linearizeRep K F₂ M :=
  linearizeRepDesc (fun v ↦ basisVec K F₂ M (η.hom.app M v)) fun g v ↦ by
    rw [linearizeRep_ρ_basisVec]
    exact congrArg (basisVec K F₂ M) (congrArg (fun θ ↦ θ v) (η.hom.naturality g.asIso.hom))

@[simp, grind =] theorem linearizeMap_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (η : F₁ ⟶ F₂) (v : F₁.1.obj M) :
    fdRepHomLinearMap (linearizeMap K M η) (basisVec K F₁ M v) =
      basisVec K F₂ M (η.hom.app M v) :=
  linearizeRepDesc_basisVec _ _ v

@[simp] theorem linearizeMap_id (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) :
    linearizeMap K M (𝟙 F) = 𝟙 (linearizeRep K F M) :=
  linearizeRep_hom_ext fun v ↦ by simp

@[simp] theorem linearizeMap_comp (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ F₃ : AddFunctorCat M_fam} (η₁ : F₁ ⟶ F₂) (η₂ : F₂ ⟶ F₃) :
    linearizeMap K M (η₁ ≫ η₂) = linearizeMap K M η₁ ≫ linearizeMap K M η₂ :=
  linearizeRep_hom_ext fun v ↦ by simp

/-- Isomorphism `linearizeRep K F₁ M ≅ linearizeRep K F₂ M` induced by `e : F₁ ≅ F₂`. -/
noncomputable def linearizeIso (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂) :
    linearizeRep K F₁ M ≅ linearizeRep K F₂ M where
  hom := linearizeMap K M e.hom
  inv := linearizeMap K M e.inv
  hom_inv_id := by rw [← linearizeMap_comp, e.hom_inv_id, linearizeMap_id]
  inv_hom_id := by rw [← linearizeMap_comp, e.inv_hom_id, linearizeMap_id]

@[simp] theorem linearizeIso_hom (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂) :
    (linearizeIso K M e).hom = linearizeMap K M e.hom := by rfl

@[simp] theorem linearizeIso_inv (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂) :
    (linearizeIso K M e).inv = linearizeMap K M e.inv := by rfl

/-- Commuting `Aut F`-endomorphism `autFunctorHom K F M α : linearizeRep K F M ⟶ linearizeRep K F M`
sending `u_v ↦ u_{α_M(v)}`. -/
noncomputable def autFunctorHom (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (α : Aut F) :
    linearizeRep K F M ⟶ linearizeRep K F M :=
  linearizeMap K M α.asIso.hom

theorem autFunctorHom_def (K : Type v) [Field K] (F : AddFunctorCat M_fam) (M : AddSpan M_fam)
    (α : Aut F) :
    autFunctorHom K F M α = linearizeMap K M α.asIso.hom := by rfl

@[simp, grind =] theorem autFunctorHom_basisVec (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (α : Aut F) (v : F.1.obj M) :
    fdRepHomLinearMap (autFunctorHom K F M α) (basisVec K F M v) =
      basisVec K F M (α.asIso.hom.hom.app M v) := by
  simp [autFunctorHom]

@[simp] theorem autFunctorHom_one (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) :
    autFunctorHom K F M 1 = 𝟙 (linearizeRep K F M) := by
  simp [autFunctorHom]

theorem autFunctorHom_mul (K : Type v) [Field K] (F : AddFunctorCat M_fam) (M : AddSpan M_fam)
    (α β : Aut F) :
    autFunctorHom K F M (α * β) = autFunctorHom K F M β ≫ autFunctorHom K F M α := by
  simp [autFunctorHom]

/-- Group action of `Aut F` as automorphisms of `linearizeRep K F M` in `FDRep K (Aut M)`. -/
noncomputable def autFunctorAutHom (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) : Aut F →* Aut (linearizeRep K F M) where
  toFun α := Aut.of
    { hom := autFunctorHom K F M α
      inv := autFunctorHom K F M α⁻¹
      hom_inv_id := by rw [← autFunctorHom_mul, inv_mul_cancel, autFunctorHom_one]
      inv_hom_id := by rw [← autFunctorHom_mul, mul_inv_cancel, autFunctorHom_one] }
  map_one' := Aut.ext (Iso.ext (autFunctorHom_one K F M))
  map_mul' α β := Aut.ext (Iso.ext (autFunctorHom_mul K F M α β))

@[simp] theorem autFunctorAutHom_asIso_hom (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (α : Aut F) :
    (autFunctorAutHom K F M α).asIso.hom = autFunctorHom K F M α := by rfl

@[simp] theorem autFunctorAutHom_asIso_inv (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (α : Aut F) :
    (autFunctorAutHom K F M α).asIso.inv = autFunctorHom K F M α⁻¹ := by rfl

end Linearization

/-! ### 3. Spanning operators `T_H`, tensor-hom equivalence, and fiber-product composition -/

section HomSpanOperators

variable {R : Type u} [Ring R] {ι : Type w} {M_fam : ι → ModuleCat.{u} R}

/-- `K`-linear equivalence `(𝟙_ (FDRep K G) ⟶ W) ≃ₗ[K] Representation.invariants W.ρ` via
evaluation at `(1 : K)`. -/
noncomputable def fdRepHomOneEquivInvariants {K : Type v} [Field K] {G : Type*} [Group G]
    (W : FDRep K G) : (𝟙_ (FDRep K G) ⟶ W) ≃ₗ[K] Representation.invariants W.ρ where
  toFun φ := ⟨fdRepHomLinearMap φ (1 : K), fun g ↦ by
    rw [← fdRepHomLinearMap_comm φ g (1 : K), FDRep.tensorUnit_ρ, LinearMap.id_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := fdRepOfLinearMap (LinearMap.toSpanSingleton K W w.1) fun g c ↦ by
    change c • w.1 = W.ρ g (c • w.1)
    rw [map_smul, w.2 g]
  left_inv φ := fdRep_hom_ext <| LinearMap.ext fun (c : K) ↦ by
    change c • fdRepHomLinearMap φ (1 : K) = fdRepHomLinearMap φ c
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv w := Subtype.ext <| by
    change (1 : K) • w.1 = w.1
    exact one_smul K w.1

@[simp, grind =] theorem fdRepHomOneEquivInvariants_apply_coe {K : Type v} [Field K]
    {G : Type*} [Group G] (W : FDRep K G) (φ : 𝟙_ (FDRep K G) ⟶ W) :
    (fdRepHomOneEquivInvariants W φ : W) = fdRepHomLinearMap φ (1 : K) := by rfl

@[grind =] theorem fdRepHomOneEquivInvariants_symm_one {K : Type v} [Field K]
    {G : Type*} [Group G] (W : FDRep K G) (w : Representation.invariants W.ρ) :
    fdRepHomLinearMap ((fdRepHomOneEquivInvariants W).symm w) (1 : K) = w.1 :=
  one_smul K w.1

theorem fdRep_hom_one_ext {K : Type v} [Field K] {G : Type*} [Group G] {W : FDRep K G}
    {φ ψ : 𝟙_ (FDRep K G) ⟶ W}
    (h : fdRepHomLinearMap φ (1 : K) = fdRepHomLinearMap ψ (1 : K)) : φ = ψ :=
  (fdRepHomOneEquivInvariants W).injective (Subtype.ext h)

theorem mem_invariants_linearizeRep_iff {K : Type v} [Field K] {F : AddFunctorCat M_fam}
    {M : AddSpan M_fam} {x : linearizeRep K F M} :
    x ∈ Representation.invariants (linearizeRep K F M).ρ ↔
      ∀ (g : Aut M) (v : F.1.obj M),
        basisCoord K F M (F.1.map g.asIso.hom v) x = basisCoord K F M v x := by
  rw [Representation.mem_invariants]
  refine ⟨fun hx g v ↦ ?_, fun h g ↦ eq_of_basisCoord_eq fun w ↦ ?_⟩
  · conv_lhs => rw [← hx g]
    exact basisCoord_ρ K F M g v x
  · rw [← map_asIso_hom_inv g w, basisCoord_ρ K F M g (F.1.map g.asIso.inv w) x]
    exact (h g (F.1.map g.asIso.inv w)).symm

theorem basisCoord_invariant_map {K : Type v} [Field K] {F : AddFunctorCat M_fam}
    {M : AddSpan M_fam} (η : 𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M) (g : Aut M)
    (v : F.1.obj M) :
    basisCoord K F M (F.1.map g.asIso.hom v) (fdRepHomLinearMap η (1 : K)) =
      basisCoord K F M v (fdRepHomLinearMap η (1 : K)) :=
  mem_invariants_linearizeRep_iff.mp (fdRepHomOneEquivInvariants _ η).2 g v

private lemma zero_obj_subsingleton (M : AddSpan M_fam) :
    ∀ x : (0 : AddFunctorCat M_fam).1.obj M, x = 0 := fun x ↦ by
  have hid0 : (𝟙 (0 : AddFunctorCat M_fam) : (0 : AddFunctorCat M_fam) ⟶ 0) = 0 :=
    (Limits.isZero_zero _).eq_of_src _ _
  have hx := congrArg (fun η : (0 : AddFunctorCat M_fam) ⟶ 0 ↦ η.hom.app M x) hid0
  rwa [AddFunctorCat.hom_id_app_apply, AddFunctorCat.hom_zero_app_apply] at hx

private noncomputable def zeroFunctorLinearizeHom (K : Type v) [Field K] (M : AddSpan M_fam) :
    𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K (0 : AddFunctorCat M_fam) M :=
  (fdRepHomOneEquivInvariants _).symm ⟨basisVec K (0 : AddFunctorCat M_fam) M 0, fun g ↦ by
    simp [zero_obj_subsingleton M ((0 : AddFunctorCat M_fam).1.map g.asIso.hom 0)]⟩

private noncomputable def zeroFunctorLinearizeInv (K : Type v) [Field K] (M : AddSpan M_fam) :
    linearizeRep K (0 : AddFunctorCat M_fam) M ⟶ 𝟙_ (FDRep K (Aut M)) :=
  linearizeRepDesc (fun _ ↦ (1 : K)) fun _ _ ↦ by
    rw [FDRep.tensorUnit_ρ, LinearMap.id_apply]

/-- Remark 2.6: `𝟙_ (FDRep K (Aut M)) ≅ linearizeRep K 0 M` (`1 ≅ K0(M)`). -/
noncomputable def zeroFunctorLinearizeIso (K : Type v) [Field K] (M : AddSpan M_fam) :
    𝟙_ (FDRep K (Aut M)) ≅ linearizeRep K (0 : AddFunctorCat M_fam) M where
  hom := zeroFunctorLinearizeHom K M
  inv := zeroFunctorLinearizeInv K M
  hom_inv_id := fdRep_hom_one_ext <| by
    simp only [zeroFunctorLinearizeHom, zeroFunctorLinearizeInv, fdRepHomLinearMap_comp,
      LinearMap.comp_apply, fdRepHomOneEquivInvariants_symm_one, linearizeRepDesc_basisVec,
      fdRepHomLinearMap_id, LinearMap.id_apply]
  inv_hom_id := linearizeRep_hom_ext fun v ↦ by
    rw [zero_obj_subsingleton M v]
    simp only [zeroFunctorLinearizeHom, zeroFunctorLinearizeInv, fdRepHomLinearMap_comp,
      LinearMap.comp_apply, fdRepHomOneEquivInvariants_symm_one, linearizeRepDesc_basisVec,
      fdRepHomLinearMap_id, LinearMap.id_apply]

theorem zeroFunctorLinearizeIso_hom_one (K : Type v) [Field K] (M : AddSpan M_fam) :
    fdRepHomLinearMap (zeroFunctorLinearizeIso K M).hom (1 : K) =
      basisVec K (0 : AddFunctorCat M_fam) M 0 := by
  change fdRepHomLinearMap (zeroFunctorLinearizeHom K M) (1 : K) = _
  unfold zeroFunctorLinearizeHom
  exact fdRepHomOneEquivInvariants_symm_one _ _

theorem zeroFunctorLinearizeIso_inv_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    (v : (0 : AddFunctorCat M_fam).1.obj M) :
    fdRepHomLinearMap (zeroFunctorLinearizeIso K M).inv
      (basisVec K (0 : AddFunctorCat M_fam) M v) = (1 : K) := by
  change fdRepHomLinearMap (zeroFunctorLinearizeInv K M) _ = (1 : K)
  unfold zeroFunctorLinearizeInv
  exact linearizeRepDesc_basisVec _ _ v

/-- Natural additive equivalence `(F ⊞ G).1.obj N ≃+ F.1.obj N × G.1.obj N` induced by
`biprod.fst` and `biprod.snd`. -/
noncomputable def biprodObjAddEquiv (F G : AddFunctorCat M_fam) (N : AddSpan M_fam) :
    (F ⊞ G).1.obj N ≃+ F.1.obj N × G.1.obj N where
  toFun w := ((biprod.fst : F ⊞ G ⟶ F).hom.app N w, (biprod.snd : F ⊞ G ⟶ G).hom.app N w)
  invFun p := (biprod.inl : F ⟶ F ⊞ G).hom.app N p.1 + (biprod.inr : G ⟶ F ⊞ G).hom.app N p.2
  left_inv w := by
    have htot := congrArg (fun η : F ⊞ G ⟶ F ⊞ G ↦ η.hom.app N w)
      (biprod.total (X := F) (Y := G))
    simpa only [AddFunctorCat.hom_add_app_apply, AddFunctorCat.hom_comp_app_apply,
      AddFunctorCat.hom_id_app_apply] using htot
  right_inv p := by
    rcases p with ⟨x, y⟩
    have h11 := congrArg (fun η : F ⟶ F ↦ η.hom.app N x) (biprod.inl_fst (X := F) (Y := G))
    have h21 := congrArg (fun η : G ⟶ F ↦ η.hom.app N y) (biprod.inr_fst (X := F) (Y := G))
    have h12 := congrArg (fun η : F ⟶ G ↦ η.hom.app N x) (biprod.inl_snd (X := F) (Y := G))
    have h22 := congrArg (fun η : G ⟶ G ↦ η.hom.app N y) (biprod.inr_snd (X := F) (Y := G))
    simp only [AddFunctorCat.hom_comp_app_apply, AddFunctorCat.hom_id_app_apply,
      AddFunctorCat.hom_zero_app_apply] at h11 h21 h12 h22
    ext <;> simp [map_add, h11, h21, h12, h22]
  map_add' w₁ w₂ := by ext <;> simp [map_add]

theorem biprodObjAddEquiv_apply (F G : AddFunctorCat M_fam) (N : AddSpan M_fam)
    (w : (F ⊞ G).1.obj N) :
    biprodObjAddEquiv F G N w =
      ((biprod.fst : F ⊞ G ⟶ F).hom.app N w, (biprod.snd : F ⊞ G ⟶ G).hom.app N w) := by rfl

theorem biprodObjAddEquiv_symm_apply (F G : AddFunctorCat M_fam)
    (N : AddSpan M_fam) (p : F.1.obj N × G.1.obj N) :
    (biprodObjAddEquiv F G N).symm p =
      (biprod.inl : F ⟶ F ⊞ G).hom.app N p.1 + (biprod.inr : G ⟶ F ⊞ G).hom.app N p.2 := by rfl

@[simp] theorem biprodObjAddEquiv_inl (F G : AddFunctorCat M_fam) (N : AddSpan M_fam)
    (x : F.1.obj N) :
    biprodObjAddEquiv F G N ((biprod.inl : F ⟶ F ⊞ G).hom.app N x) = (x, 0) := by
  apply (biprodObjAddEquiv F G N).symm.injective
  simp [biprodObjAddEquiv_symm_apply]

@[simp] theorem biprodObjAddEquiv_inr (F G : AddFunctorCat M_fam) (N : AddSpan M_fam)
    (y : G.1.obj N) :
    biprodObjAddEquiv F G N ((biprod.inr : G ⟶ F ⊞ G).hom.app N y) = (0, y) := by
  apply (biprodObjAddEquiv F G N).symm.injective
  simp [biprodObjAddEquiv_symm_apply]

theorem biprodObjAddEquiv_map (F G : AddFunctorCat M_fam) {N₁ N₂ : AddSpan M_fam}
    (f : N₁ ⟶ N₂) (w : (F ⊞ G).1.obj N₁) :
    biprodObjAddEquiv F G N₂ ((F ⊞ G).1.map f w) =
      (F.1.map f (biprodObjAddEquiv F G N₁ w).1, G.1.map f (biprodObjAddEquiv F G N₁ w).2) := by
  refine Prod.ext ?_ ?_
  · rw [biprodObjAddEquiv_apply, biprodObjAddEquiv_apply]
    have hnat := congrArg (fun θ ↦ θ w) ((biprod.fst : F ⊞ G ⟶ F).hom.naturality f)
    simp only [ConcreteCategory.comp_apply] at hnat
    dsimp only
    exact hnat
  · rw [biprodObjAddEquiv_apply, biprodObjAddEquiv_apply]
    have hnat := congrArg (fun θ ↦ θ w) ((biprod.snd : F ⊞ G ⟶ G).hom.naturality f)
    simp only [ConcreteCategory.comp_apply] at hnat
    dsimp only
    exact hnat

theorem biprodObjAddEquiv_symm_map (F G : AddFunctorCat M_fam) {N₁ N₂ : AddSpan M_fam}
    (f : N₁ ⟶ N₂) (x : F.1.obj N₁) (y : G.1.obj N₁) :
    (F ⊞ G).1.map f ((biprodObjAddEquiv F G N₁).symm (x, y)) =
      (biprodObjAddEquiv F G N₂).symm (F.1.map f x, G.1.map f y) := by
  apply (biprodObjAddEquiv F G N₂).injective
  rw [biprodObjAddEquiv_map, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- Morphism `𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M` sending `(1 : K)` to the indicator sum
`∑_{v ∈ S} u_v` of an `Aut M`-invariant subset `S ⊆ F(M)`. -/
noncomputable def invariantSetHom (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (S : Set (F.1.obj M))
    (hS : ∀ (g : Aut M) {v : F.1.obj M}, v ∈ S → F.1.map g.asIso.hom v ∈ S) :
    𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M :=
  (fdRepHomOneEquivInvariants _).symm
    ⟨∑ v ∈ S.toFinite.toFinset, basisVec K F M v,
      mem_invariants_linearizeRep_iff.mpr fun g v ↦ by
        by_cases hv : v ∈ S
        · rw [basisCoord_sum_basisVec_of_mem K F M (S.toFinite.mem_toFinset.mpr (hS g hv)),
            basisCoord_sum_basisVec_of_mem K F M (S.toFinite.mem_toFinset.mpr hv)]
        · have hv' : F.1.map g.asIso.hom v ∉ S := fun hm ↦
            hv (by simpa [map_asIso_inv_hom] using hS g⁻¹ hm)
          rw [basisCoord_sum_basisVec_of_notMem K F M
              (fun h ↦ hv' (S.toFinite.mem_toFinset.mp h)),
            basisCoord_sum_basisVec_of_notMem K F M
              (fun h ↦ hv (S.toFinite.mem_toFinset.mp h))]⟩

@[grind =] theorem invariantSetHom_one (K : Type v) [Field K] (F : AddFunctorCat M_fam)
    (M : AddSpan M_fam) (S : Set (F.1.obj M))
    (hS : ∀ (g : Aut M) {v : F.1.obj M}, v ∈ S → F.1.map g.asIso.hom v ∈ S) :
    fdRepHomLinearMap (invariantSetHom K F M S hS) (1 : K) =
      ∑ v ∈ S.toFinite.toFinset, basisVec K F M v := by
  unfold invariantSetHom
  exact fdRepHomOneEquivInvariants_symm_one _ _

/-- One-argument subfunctor operator `subfunctorVec K M H` in `1 ⟶ linearizeRep K F M` sending
`(1 : K)` to `∑_{v ∈ H(M)} u_v`. -/
noncomputable def subfunctorVec (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K F M :=
  invariantSetHom K F M (H.obj M : Set (F.1.obj M)) fun g _ hv ↦ H.map_mem g.asIso.hom hv

@[grind =] theorem subfunctorVec_one (K : Type v) [Field K] (M : AddSpan M_fam)
    {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    fdRepHomLinearMap (subfunctorVec K M H) (1 : K) =
      ∑ v ∈ (H.obj M : Set (F.1.obj M)).toFinite.toFinset, basisVec K F M v := by
  unfold subfunctorVec
  exact invariantSetHom_one _ _ _ _ _

theorem subfunctorVec_comp_linearizeMap_iso (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ : AddFunctorCat M_fam} (e : F₁ ≅ F₂) (H : AddSubfunctor F₁) :
    subfunctorVec K M H ≫ linearizeMap K M e.hom =
      subfunctorVec K M (AddSubfunctor.map e.hom H) := by
  apply fdRep_hom_one_ext
  rw [fdRepHomLinearMap_comp, LinearMap.comp_apply, subfunctorVec_one, subfunctorVec_one, map_sum]
  simp only [linearizeMap_basisVec]
  apply eq_of_basisCoord_eq; intro w
  have he : Function.Bijective (e.hom.hom.app M) :=
    (AddFunctorCat.isIso_iff_bijective_app e.hom).mp inferInstance M
  let w₀ : F₁.1.obj M := e.inv.hom.app M w
  have hw₀ : e.hom.hom.app M w₀ = w :=
    congrArg (fun η : F₂ ⟶ F₂ ↦ η.hom.app M w) e.inv_hom_id
  let S₁ : Set (F₁.1.obj M) := H.obj M
  let S₂ : Set (F₂.1.obj M) := (AddSubfunctor.map e.hom H).obj M
  by_cases hm : w ∈ S₂
  · have hw₀H : w₀ ∈ S₁ := by
      obtain ⟨x, hx, hxw⟩ := AddSubfunctor.mem_map.mp hm
      exact he.1 (hw₀.trans hxw.symm) ▸ hx
    rw [basisCoord_sum_basisVec_of_mem K F₂ M (S₂.toFinite.mem_toFinset.mpr hm), map_sum,
      Finset.sum_eq_single w₀]
    · rw [hw₀, basisCoord_basisVec_same]
    · intro v _ hvw₀
      exact basisCoord_basisVec_of_ne K F₂ M (fun h ↦ hvw₀ (he.1 (h.trans hw₀.symm)))
    · intro hnot; exact absurd (S₁.toFinite.mem_toFinset.mpr hw₀H) hnot
  · rw [basisCoord_sum_basisVec_of_notMem K F₂ M (fun h ↦ hm (S₂.toFinite.mem_toFinset.mp h)),
      map_sum]
    refine Finset.sum_eq_zero fun v hv ↦ basisCoord_basisVec_of_ne K F₂ M fun h ↦ hm ?_
    exact AddSubfunctor.mem_map.mpr ⟨v, S₁.toFinite.mem_toFinset.mp hv, h⟩

/-- **Definition 2.4 (`T_H`)**: for `H : AddSubfunctor (F ⊞ G)`, the `Aut M`-intertwining operator
`homSpanOp K M H : linearizeRep K F M ⟶ linearizeRep K G M` sending `u_v` to
`∑_{v' : (v, v') ∈ H(M)} u_{v'}`. -/
noncomputable def homSpanOp (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) :
    linearizeRep K F M ⟶ linearizeRep K G M :=
  linearizeRepDesc
    (fun v ↦ ∑ v' ∈ {v' : G.1.obj M |
      (biprodObjAddEquiv F G M).symm (v, v') ∈ H.obj M}.toFinite.toFinset, basisVec K G M v')
    fun g v ↦ by
      rw [map_sum]
      simp only [linearizeRep_ρ_basisVec]
      apply eq_of_basisCoord_eq; intro w'
      let Sv : Set (G.1.obj M) :=
        {v' | (biprodObjAddEquiv F G M).symm (v, v') ∈ H.obj M}
      let Sgv : Set (G.1.obj M) :=
        {v' | (biprodObjAddEquiv F G M).symm (F.1.map g.asIso.hom v, v') ∈ H.obj M}
      let v₀' : G.1.obj M := G.1.map g.asIso.inv w'
      have hv₀' : G.1.map g.asIso.hom v₀' = w' := map_asIso_hom_inv g w'
      have hiff : w' ∈ Sgv ↔ v₀' ∈ Sv := by
        refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
        · have hm' := H.map_mem g.asIso.inv hm
          rwa [biprodObjAddEquiv_symm_map, map_asIso_inv_hom] at hm'
        · have hm' := H.map_mem g.asIso.hom hm
          rwa [biprodObjAddEquiv_symm_map, hv₀'] at hm'
      by_cases hm : w' ∈ Sgv
      · rw [basisCoord_sum_basisVec_of_mem K G M (Sgv.toFinite.mem_toFinset.mpr hm), map_sum,
          Finset.sum_eq_single v₀']
        · rw [hv₀', basisCoord_basisVec_same]
        · intro u' _ hu'
          refine basisCoord_basisVec_of_ne K G M fun h ↦ hu' ?_
          rw [← map_asIso_inv_hom g u', h]
        · intro hnot; exact absurd (Sv.toFinite.mem_toFinset.mpr (hiff.mp hm)) hnot
      · rw [basisCoord_sum_basisVec_of_notMem K G M
          (fun h ↦ hm (Sgv.toFinite.mem_toFinset.mp h)), map_sum]
        symm
        refine Finset.sum_eq_zero fun u' hu' ↦ basisCoord_basisVec_of_ne K G M fun h ↦ hm ?_
        have hu'H : u' ∈ Sv := Sv.toFinite.mem_toFinset.mp hu'
        have hm' := H.map_mem g.asIso.hom hu'H
        rwa [biprodObjAddEquiv_symm_map, h] at hm'

@[simp, grind =] theorem homSpanOp_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) (v : F.1.obj M) :
    fdRepHomLinearMap (homSpanOp K M H) (basisVec K F M v) =
      ∑ v' ∈ {v' : G.1.obj M |
        (biprodObjAddEquiv F G M).symm (v, v') ∈ H.obj M}.toFinite.toFinset,
        basisVec K G M v' := by
  unfold homSpanOp
  exact linearizeRepDesc_basisVec _ _ v

theorem homSpanOp_basisVec_finset (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} [Fintype (G.1.obj M)] (H : AddSubfunctor (F ⊞ G))
    (v : F.1.obj M)
    [DecidablePred (fun v' : G.1.obj M ↦ (biprodObjAddEquiv F G M).symm (v, v') ∈ H.obj M)] :
    fdRepHomLinearMap (homSpanOp K M H) (basisVec K F M v) =
      ∑ v' ∈ (@Finset.univ (G.1.obj M) _).filter
        (fun v' : G.1.obj M ↦ (biprodObjAddEquiv F G M).symm (v, v') ∈ H.obj M),
        basisVec K G M v' := by
  rw [homSpanOp_basisVec]
  congr 1; ext v'; simp

theorem basisCoord_homSpanOp_basisVec (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) (v : F.1.obj M) (v' : G.1.obj M)
    [Decidable ((biprodObjAddEquiv F G M).symm (v, v') ∈ H.obj M)] :
    basisCoord K G M v' (fdRepHomLinearMap (homSpanOp K M H) (basisVec K F M v)) =
      if (biprodObjAddEquiv F G M).symm (v, v') ∈ H.obj M then 1 else 0 := by
  rw [homSpanOp_basisVec]
  let Sv : Set (G.1.obj M) := {u' | (biprodObjAddEquiv F G M).symm (v, u') ∈ H.obj M}
  split_ifs with hm
  · exact basisCoord_sum_basisVec_of_mem K G M (Sv.toFinite.mem_toFinset.mpr hm)
  · exact basisCoord_sum_basisVec_of_notMem K G M (fun h ↦ hm (Sv.toFinite.mem_toFinset.mp h))

private noncomputable def homOneBiprodToFun (K : Type v) [Field K] (M : AddSpan M_fam)
    (F G : AddFunctorCat M_fam) (η : 𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K (F ⊞ G) M) :
    linearizeRep K F M ⟶ linearizeRep K G M :=
  linearizeRepDesc
    (fun v ↦ ∑ v' ∈ (Set.univ : Set (G.1.obj M)).toFinite.toFinset,
      basisCoord K (F ⊞ G) M ((biprodObjAddEquiv F G M).symm (v, v'))
        (fdRepHomLinearMap η (1 : K)) • basisVec K G M v')
    fun g v ↦ by
      let UG : Set (G.1.obj M) := Set.univ
      apply eq_of_basisCoord_eq; intro w'
      let v₀' : G.1.obj M := G.1.map g.asIso.inv w'
      have hv₀' : G.1.map g.asIso.hom v₀' = w' := map_asIso_hom_inv g w'
      have hlhs : basisCoord K G M w'
            (∑ v' ∈ UG.toFinite.toFinset,
              basisCoord K (F ⊞ G) M
                ((biprodObjAddEquiv F G M).symm (F.1.map g.asIso.hom v, v'))
                (fdRepHomLinearMap η (1 : K)) • basisVec K G M v') =
          basisCoord K (F ⊞ G) M ((biprodObjAddEquiv F G M).symm (F.1.map g.asIso.hom v, w'))
            (fdRepHomLinearMap η (1 : K)) := by
        rw [map_sum, Finset.sum_eq_single w']
        · rw [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one]
        · intro u' _ hu'
          rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu', smul_eq_mul, mul_zero]
        · intro h; exact absurd (UG.toFinite.mem_toFinset.mpr (Set.mem_univ w')) h
      have hrhs : basisCoord K G M w'
            ((linearizeRep K G M).ρ g
              (∑ v' ∈ UG.toFinite.toFinset,
                basisCoord K (F ⊞ G) M ((biprodObjAddEquiv F G M).symm (v, v'))
                  (fdRepHomLinearMap η (1 : K)) • basisVec K G M v')) =
          basisCoord K (F ⊞ G) M ((biprodObjAddEquiv F G M).symm (v, v₀'))
            (fdRepHomLinearMap η (1 : K)) := by
        rw [← hv₀', basisCoord_ρ, map_sum, Finset.sum_eq_single v₀']
        · rw [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one]
        · intro u' _ hu'
          rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu', smul_eq_mul, mul_zero]
        · intro h; exact absurd (UG.toFinite.mem_toFinset.mpr (Set.mem_univ v₀')) h
      rw [hlhs, hrhs, ← hv₀', ← biprodObjAddEquiv_symm_map]
      exact basisCoord_invariant_map η g _

private noncomputable def homOneBiprodInvFun (K : Type v) [Field K] (M : AddSpan M_fam)
    (F G : AddFunctorCat M_fam) (T : linearizeRep K F M ⟶ linearizeRep K G M) :
    𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K (F ⊞ G) M :=
  (fdRepHomOneEquivInvariants _).symm
    ⟨∑ w ∈ (Set.univ : Set ((F ⊞ G).1.obj M)).toFinite.toFinset,
      basisCoord K G M (biprodObjAddEquiv F G M w).2
        (fdRepHomLinearMap T (basisVec K F M (biprodObjAddEquiv F G M w).1)) •
        basisVec K (F ⊞ G) M w,
      mem_invariants_linearizeRep_iff.mpr fun g w ↦ by
        let UFG : Set ((F ⊞ G).1.obj M) := Set.univ
        rw [map_sum, Finset.sum_eq_single ((F ⊞ G).1.map g.asIso.hom w), map_sum,
          Finset.sum_eq_single w]
        · simp only [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one,
            biprodObjAddEquiv_map]
          rw [← linearizeRep_ρ_basisVec, fdRepHomLinearMap_comm T g _, basisCoord_ρ]
        · intro u _ hu; rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu, smul_eq_mul, mul_zero]
        · intro h; exact absurd (UFG.toFinite.mem_toFinset.mpr (Set.mem_univ w)) h
        · intro u _ hu; rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu, smul_eq_mul, mul_zero]
        · intro h; exact absurd (UFG.toFinite.mem_toFinset.mpr (Set.mem_univ _)) h⟩

/-- **Equation (2.1) & Remark 2.6**: natural `K`-linear equivalence
`(𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K (F ⊞ G) M) ≃ₗ[K] (linearizeRep K F M ⟶ linearizeRep K G M)`
sending `subfunctorVec K M H` to `homSpanOp K M H`. -/
noncomputable def homOneBiprodEquiv (K : Type v) [Field K] (M : AddSpan M_fam)
    (F G : AddFunctorCat M_fam) :
    (𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K (F ⊞ G) M) ≃ₗ[K]
      (linearizeRep K F M ⟶ linearizeRep K G M) where
  toFun := homOneBiprodToFun K M F G
  map_add' η₁ η₂ := linearizeRep_hom_ext fun v ↦ by
    simp only [homOneBiprodToFun, fdRepHomLinearMap_add, LinearMap.add_apply,
      linearizeRepDesc_basisVec, ← Finset.sum_add_distrib, map_add, add_smul]
  map_smul' c η := linearizeRep_hom_ext fun v ↦ by
    simp only [homOneBiprodToFun, fdRepHomLinearMap_smul, LinearMap.smul_apply,
      RingHom.id_apply, linearizeRepDesc_basisVec, Finset.smul_sum, map_smul, smul_eq_mul,
      mul_smul]
  invFun := homOneBiprodInvFun K M F G
  left_inv η := fdRep_hom_one_ext <| by
    let UG : Set (G.1.obj M) := Set.univ
    let UFG : Set ((F ⊞ G).1.obj M) := Set.univ
    change fdRepHomLinearMap
      (homOneBiprodInvFun K M F G (homOneBiprodToFun K M F G η)) (1 : K) = _
    unfold homOneBiprodInvFun homOneBiprodToFun
    rw [fdRepHomOneEquivInvariants_symm_one]
    apply eq_of_basisCoord_eq; intro w
    rw [map_sum, Finset.sum_eq_single w]
    · rw [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one, linearizeRepDesc_basisVec,
        map_sum, Finset.sum_eq_single (biprodObjAddEquiv F G M w).2]
      · rw [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one, Prod.mk.eta,
          AddEquiv.symm_apply_apply]
      · intro u' _ hu'; rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu', smul_eq_mul, mul_zero]
      · intro h; exact absurd (UG.toFinite.mem_toFinset.mpr (Set.mem_univ _)) h
    · intro u _ hu; rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu, smul_eq_mul, mul_zero]
    · intro h; exact absurd (UFG.toFinite.mem_toFinset.mpr (Set.mem_univ w)) h
  right_inv T := linearizeRep_hom_ext fun v ↦ by
    let UG : Set (G.1.obj M) := Set.univ
    let UFG : Set ((F ⊞ G).1.obj M) := Set.univ
    change fdRepHomLinearMap (homOneBiprodToFun K M F G (homOneBiprodInvFun K M F G T)) _ = _
    unfold homOneBiprodToFun homOneBiprodInvFun
    rw [linearizeRepDesc_basisVec]
    apply eq_of_basisCoord_eq; intro v'
    rw [map_sum, Finset.sum_eq_single v']
    · rw [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one,
        fdRepHomOneEquivInvariants_symm_one, map_sum,
        Finset.sum_eq_single ((biprodObjAddEquiv F G M).symm (v, v'))]
      · rw [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one,
          AddEquiv.apply_symm_apply]
      · intro u _ hu; rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu, smul_eq_mul, mul_zero]
      · intro h; exact absurd (UFG.toFinite.mem_toFinset.mpr (Set.mem_univ _)) h
    · intro u' _ hu'; rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu', smul_eq_mul, mul_zero]
    · intro h; exact absurd (UG.toFinite.mem_toFinset.mpr (Set.mem_univ v')) h

theorem basisCoord_homOneBiprodEquiv (K : Type v) [Field K] (M : AddSpan M_fam)
    (F G : AddFunctorCat M_fam) (η : 𝟙_ (FDRep K (Aut M)) ⟶ linearizeRep K (F ⊞ G) M)
    (v : F.1.obj M) (v' : G.1.obj M) :
    basisCoord K G M v' (fdRepHomLinearMap (homOneBiprodEquiv K M F G η) (basisVec K F M v)) =
      basisCoord K (F ⊞ G) M ((biprodObjAddEquiv F G M).symm (v, v'))
        (fdRepHomLinearMap η (1 : K)) := by
  let UG : Set (G.1.obj M) := Set.univ
  change basisCoord K G M v'
    (fdRepHomLinearMap (homOneBiprodToFun K M F G η) (basisVec K F M v)) = _
  unfold homOneBiprodToFun
  rw [linearizeRepDesc_basisVec, map_sum, Finset.sum_eq_single v']
  · rw [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one]
  · intro u' _ hu'; rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu', smul_eq_mul, mul_zero]
  · intro h; exact absurd (UG.toFinite.mem_toFinset.mpr (Set.mem_univ v')) h

theorem basisCoord_homOneBiprodEquiv_symm (K : Type v) [Field K] (M : AddSpan M_fam)
    (F G : AddFunctorCat M_fam) (T : linearizeRep K F M ⟶ linearizeRep K G M)
    (w : (F ⊞ G).1.obj M) :
    basisCoord K (F ⊞ G) M w (fdRepHomLinearMap ((homOneBiprodEquiv K M F G).symm T) (1 : K)) =
      basisCoord K G M (biprodObjAddEquiv F G M w).2
        (fdRepHomLinearMap T (basisVec K F M (biprodObjAddEquiv F G M w).1)) := by
  let UFG : Set ((F ⊞ G).1.obj M) := Set.univ
  change basisCoord K (F ⊞ G) M w
    (fdRepHomLinearMap (homOneBiprodInvFun K M F G T) (1 : K)) = _
  unfold homOneBiprodInvFun
  rw [fdRepHomOneEquivInvariants_symm_one, map_sum, Finset.sum_eq_single w]
  · rw [map_smul, basisCoord_basisVec_same, smul_eq_mul, mul_one]
  · intro u _ hu; rw [map_smul, basisCoord_basisVec_of_ne _ _ _ hu, smul_eq_mul, mul_zero]
  · intro h; exact absurd (UFG.toFinite.mem_toFinset.mpr (Set.mem_univ w)) h

@[simp, grind =] theorem homOneBiprodEquiv_subfunctorVec (K : Type v) [Field K] (M : AddSpan M_fam)
    {F G : AddFunctorCat M_fam} (H : AddSubfunctor (F ⊞ G)) :
    homOneBiprodEquiv K M F G (subfunctorVec K M H) = homSpanOp K M H := by
  classical
  let SH : Set ((F ⊞ G).1.obj M) := H.obj M
  apply linearizeRep_hom_ext; intro v
  apply eq_of_basisCoord_eq; intro v'
  rw [basisCoord_homOneBiprodEquiv, basisCoord_homSpanOp_basisVec, subfunctorVec_one]
  split_ifs with hm
  · exact basisCoord_sum_basisVec_of_mem K (F ⊞ G) M (SH.toFinite.mem_toFinset.mpr hm)
  · exact basisCoord_sum_basisVec_of_notMem K (F ⊞ G) M (fun h ↦ hm (SH.toFinite.mem_toFinset.mp h))

/-- Relational / fiber-product composition `relComp H₁ H₂ : AddSubfunctor (F₁ ⊞ F₃)` of
`H₁ : AddSubfunctor (F₁ ⊞ F₂)` and `H₂ : AddSubfunctor (F₂ ⊞ F₃)`. -/
noncomputable def relComp {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (H₁ : AddSubfunctor (F₁ ⊞ F₂)) (H₂ : AddSubfunctor (F₂ ⊞ F₃)) :
    AddSubfunctor (F₁ ⊞ F₃) where
  obj N :=
    { carrier := { w | ∃ x₂ : F₂.1.obj N,
        (biprodObjAddEquiv F₁ F₂ N).symm ((biprodObjAddEquiv F₁ F₃ N w).1, x₂) ∈ H₁.obj N ∧
          (biprodObjAddEquiv F₂ F₃ N).symm (x₂, (biprodObjAddEquiv F₁ F₃ N w).2) ∈ H₂.obj N }
      zero_mem' := ⟨0, by
        rw [map_zero, Prod.fst_zero, show ((0 : F₁.1.obj N), (0 : F₂.1.obj N)) = 0 from rfl,
          map_zero]
        exact (H₁.obj N).zero_mem, by
        rw [map_zero, Prod.snd_zero, show ((0 : F₂.1.obj N), (0 : F₃.1.obj N)) = 0 from rfl,
          map_zero]
        exact (H₂.obj N).zero_mem⟩
      add_mem' := fun {a b} ⟨x₂, hx₁, hx₂⟩ ⟨y₂, hy₁, hy₂⟩ ↦ ⟨x₂ + y₂, by
        have hadd := (H₁.obj N).add_mem hx₁ hy₁
        rw [← map_add] at hadd
        simpa [map_add] using hadd, by
        have hadd := (H₂.obj N).add_mem hx₂ hy₂
        rw [← map_add] at hadd
        simpa [map_add] using hadd⟩
      neg_mem' := fun {a} ⟨x₂, hx₁, hx₂⟩ ↦ ⟨-x₂, by
        have hneg := (H₁.obj N).neg_mem hx₁
        rw [← map_neg] at hneg
        simpa [map_neg] using hneg, by
        have hneg := (H₂.obj N).neg_mem hx₂
        rw [← map_neg] at hneg
        simpa [map_neg] using hneg⟩ }
  map_mem {_ _ w} f := fun ⟨x₂, hx₁, hx₂⟩ ↦
    ⟨F₂.1.map f x₂, by
      rw [biprodObjAddEquiv_map, ← biprodObjAddEquiv_symm_map]
      exact H₁.map_mem f hx₁, by
      rw [biprodObjAddEquiv_map, ← biprodObjAddEquiv_symm_map]
      exact H₂.map_mem f hx₂⟩

@[simp, grind =] theorem mem_relComp {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (H₁ : AddSubfunctor (F₁ ⊞ F₂)) (H₂ : AddSubfunctor (F₂ ⊞ F₃))
    (N : AddSpan M_fam) (w : (F₁ ⊞ F₃).1.obj N) :
    w ∈ (relComp H₁ H₂).obj N ↔
      ∃ x₂ : F₂.1.obj N,
        (biprodObjAddEquiv F₁ F₂ N).symm ((biprodObjAddEquiv F₁ F₃ N w).1, x₂) ∈ H₁.obj N ∧
          (biprodObjAddEquiv F₂ F₃ N).symm (x₂, (biprodObjAddEquiv F₁ F₃ N w).2) ∈ H₂.obj N :=
  Iff.rfl

/-- Fiber kernel `relCompKer H₁ H₂ : AddSubfunctor F₂` (`{x₂ | (0, x₂) ∈ H₁ ∧ (x₂, 0) ∈ H₂}`). -/
@[expose] noncomputable def relCompKer {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (H₁ : AddSubfunctor (F₁ ⊞ F₂)) (H₂ : AddSubfunctor (F₂ ⊞ F₃)) : AddSubfunctor F₂ :=
  AddSubfunctor.comap biprod.inr H₁ ⊓ AddSubfunctor.comap biprod.inl H₂

theorem relCompKer_def {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (H₁ : AddSubfunctor (F₁ ⊞ F₂)) (H₂ : AddSubfunctor (F₂ ⊞ F₃)) :
    relCompKer H₁ H₂ = AddSubfunctor.comap biprod.inr H₁ ⊓ AddSubfunctor.comap biprod.inl H₂ :=
  rfl

@[simp, grind =] theorem mem_relCompKer {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (H₁ : AddSubfunctor (F₁ ⊞ F₂)) (H₂ : AddSubfunctor (F₂ ⊞ F₃))
    (N : AddSpan M_fam) (x₂ : F₂.1.obj N) :
    x₂ ∈ (relCompKer H₁ H₂).obj N ↔
      (biprodObjAddEquiv F₁ F₂ N).symm (0, x₂) ∈ H₁.obj N ∧
        (biprodObjAddEquiv F₂ F₃ N).symm (x₂, 0) ∈ H₂.obj N := by
  simp [relCompKer, biprodObjAddEquiv_symm_apply, AddSubfunctor.inf_obj]

/-- **Fiber-product composition formula**: `T_{H₁} ≫ T_{H₂} = |relCompKer(M)| • T_{relComp}`. -/
theorem homSpanOp_comp (K : Type v) [Field K] (M : AddSpan M_fam)
    {F₁ F₂ F₃ : AddFunctorCat M_fam}
    (H₁ : AddSubfunctor (F₁ ⊞ F₂)) (H₂ : AddSubfunctor (F₂ ⊞ F₃)) :
    homSpanOp K M H₁ ≫ homSpanOp K M H₂ =
      (Nat.card ((relCompKer H₁ H₂).toFunctor.1.obj M) : K) •
        homSpanOp K M (relComp H₁ H₂) := by
  classical
  apply linearizeRep_hom_ext; intro v₁
  apply eq_of_basisCoord_eq; intro v₃
  rw [fdRepHomLinearMap_comp, LinearMap.comp_apply, homSpanOp_basisVec, map_sum, map_sum,
    fdRepHomLinearMap_smul, LinearMap.smul_apply, map_smul, smul_eq_mul,
    basisCoord_homSpanOp_basisVec K M (relComp H₁ H₂) v₁ v₃]
  let S₁ : Set (F₂.1.obj M) :=
    {v₂ | (biprodObjAddEquiv F₁ F₂ M).symm (v₁, v₂) ∈ H₁.obj M}
  let Fib : Set (F₂.1.obj M) :=
    {v₂ | (biprodObjAddEquiv F₁ F₂ M).symm (v₁, v₂) ∈ H₁.obj M ∧
      (biprodObjAddEquiv F₂ F₃ M).symm (v₂, v₃) ∈ H₂.obj M}
  have hlhs : (∑ x ∈ S₁.toFinite.toFinset,
        basisCoord K F₃ M v₃ (fdRepHomLinearMap (homSpanOp K M H₂) (basisVec K F₂ M x))) =
      (Fib.toFinite.toFinset.card : K) := by
    have hcongr : (∑ x ∈ S₁.toFinite.toFinset,
          basisCoord K F₃ M v₃ (fdRepHomLinearMap (homSpanOp K M H₂) (basisVec K F₂ M x))) =
        ∑ x ∈ S₁.toFinite.toFinset,
          (if (biprodObjAddEquiv F₂ F₃ M).symm (x, v₃) ∈ H₂.obj M then (1 : K) else 0) :=
      Finset.sum_congr rfl fun x _ ↦ basisCoord_homSpanOp_basisVec K M H₂ x v₃
    have hfilt : S₁.toFinite.toFinset.filter
        (fun x ↦ (biprodObjAddEquiv F₂ F₃ M).symm (x, v₃) ∈ H₂.obj M) = Fib.toFinite.toFinset := by
      ext x; simp [S₁, Fib]
    rw [hcongr, Finset.sum_boole, hfilt]
  rw [hlhs]
  split_ifs with hm
  · rw [mul_one]
    have hm' := (mem_relComp H₁ H₂ M _).mp hm
    rw [AddEquiv.apply_symm_apply] at hm'
    obtain ⟨v₂₀, hv₁₀, hv₂₀⟩ := hm'
    let eFib : (relCompKer H₁ H₂).obj M ≃ Fib :=
      { toFun := fun w ↦ ⟨v₂₀ + w.1, by
          obtain ⟨hw₁, hw₂⟩ := (mem_relCompKer H₁ H₂ M w.1).mp w.2
          refine ⟨?_, ?_⟩
          · simpa [← map_add, Prod.mk_add_mk] using (H₁.obj M).add_mem hv₁₀ hw₁
          · simpa [← map_add, Prod.mk_add_mk] using (H₂.obj M).add_mem hv₂₀ hw₂⟩
        invFun := fun y ↦ ⟨y.1 - v₂₀, (mem_relCompKer H₁ H₂ M _).mpr ⟨by
          simpa [← map_sub, Prod.mk_sub_mk] using (H₁.obj M).sub_mem y.2.1 hv₁₀, by
          simpa [← map_sub, Prod.mk_sub_mk] using (H₂.obj M).sub_mem y.2.2 hv₂₀⟩⟩
        left_inv := fun w ↦ Subtype.ext (add_sub_cancel_left v₂₀ w.1)
        right_inv := fun y ↦ Subtype.ext (add_sub_cancel v₂₀ y.1) }
    have hcard : Nat.card ((relCompKer H₁ H₂).toFunctor.1.obj M) =
        Fib.toFinite.toFinset.card := by
      let fFib : Fintype Fib := Fintype.ofFinite Fib
      calc Nat.card ((relCompKer H₁ H₂).toFunctor.1.obj M)
          = Nat.card Fib := Nat.card_congr eFib
        _ = @Fintype.card Fib fFib := Nat.card_eq_fintype_card
        _ = Fib.toFinite.toFinset.card := by
            rw [← @Set.toFinset_card _ Fib fFib]
            congr!
    rw [hcard]
  · rw [mul_zero]
    have hempty : Fib.toFinite.toFinset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v₂ hv₂
      obtain ⟨h₁, h₂⟩ := Fib.toFinite.mem_toFinset.mp hv₂
      exact hm ((mem_relComp H₁ H₂ M _).mpr ⟨v₂, by simpa using h₁, by simpa using h₂⟩)
    rw [hempty, Finset.card_empty, Nat.cast_zero]

end HomSpanOperators

end Papers.arxiv_2603_26368
