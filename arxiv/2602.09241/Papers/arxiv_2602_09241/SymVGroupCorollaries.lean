module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manuel Clementino, Andrea Montoli,
   "Algebraic exponentiation and action representability for V-groups", arXiv:2602.09241,
   https://arxiv.org/abs/2602.09241v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09241.RightKanSLACC
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Symmetric $V$-Groups: Protomodularity, Action Representability, and LACC

This module formalizes the symmetric $V$-group ($\mathsf{VGrp}_{\mathrm{sym}}$) observations at
the end of Section 4 (`VGp_SLacc_submitted.tex`, L311) and Section 5 (`VGp_SLacc_submitted.tex`,
L356) of Clementino--Montoli, *Algebraic exponentiation and action representability for
$V$-groups* (`arXiv:2602.09241v1`):

- Over any quantale `V`, `symVGroupProperty V` is the isomorphism-closed object property on
  `VGroupCat V` selecting symmetric $V$-groups (`IsSymmetricVCat V X`), and
  `SymVGroupCat V := (symVGroupProperty V).FullSubcategory` is the full subcategory
  $\mathsf{VGrp}_{\mathrm{sym}}$.
- Over any integral quantale `V`, `symVGroupProperty V` is closed under finite limits and zero
  objects, so `SymVGroupCat V` is pointed and finitely complete, with inclusion
  `(symVGroupProperty V).ι` preserving finite limits and zero morphisms.
- Over any cartesian quantale `V`, every point in `SymVGroupCat V` maps into
  `SPtCat (productPointClass V)` (since symmetric points have the product $V$-category structure),
  yielding:
  1. `isProtomodular_SymVGroupCat` and `isBournProtomodular_SymVGroupCat`:
     $\mathsf{VGrp}_{\mathrm{sym}}$ is pointed- and Bourn-protomodular;
  2. `symVAutObj`, `symVAutActorRep`, and `isActionRepresentable_SymVGroupCat`:
     $\mathsf{VGrp}_{\mathrm{sym}}$ is action representable with actor $\mathsf{VAut}(X)$
     (Section 4, L311);
  3. `symPtRightAdjoint`, `symPtPullbackAdj`, and `isLACC_SymVGroupCat`:
     $\mathsf{VGrp}_{\mathrm{sym}}$ is locally algebraically cartesian closed (LACC)
     (Section 5, L356).
- `symNonAbelianWitness`: concrete non-abelian symmetric $V$-group on
  $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ over `OfFrame Bool` whose $V$-category structure is
  neither discrete nor indiscrete.

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 4 (L311) and Section 5 (L356).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory CategoryTheory.Limits MultiplicativeLattice ZeroObject
open scoped Papers.arxiv_2602_09241.QuantaleMonoidal

universe w u

section SymVGroupCategory

variable (V : Type w) [CommMonoid V] [CompleteLattice V] [IsQuantale V]

/-- Object property on `VGroupCat V` selecting symmetric $V$-groups, i.e. $V$-groups `X`
satisfying `(x ⟶[V] x') = (x' ⟶[V] x)` for all `x, x' : X`. -/
@[expose]
def symVGroupProperty : ObjectProperty (VGroupCat.{w, u} V) :=
  fun X ↦ IsSymmetricVCat V X

@[simp, grind =]
lemma symVGroupProperty_iff (X : VGroupCat.{w, u} V) :
    symVGroupProperty V X ↔ IsSymmetricVCat V X :=
  Iff.rfl

instance instIsClosedUnderIsomorphismsSymVGroupProperty :
    (symVGroupProperty.{w, u} V).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := by
    rw [symVGroupProperty_iff, isSymmetricVCat_iff] at hX ⊢
    intro x y
    have hiso (u v : Y) : (u ⟶[V] v) = (e.inv u ⟶[V] e.inv v) := by
      refine le_antisymm (VGroupCat.map_le e.inv u v) ?_
      have h := VGroupCat.map_le e.hom (e.inv u) (e.inv v)
      have hu : e.hom (e.inv u) = u := congrArg (fun m : Y ⟶ Y ↦ m u) e.inv_hom_id
      have hv : e.hom (e.inv v) = v := congrArg (fun m : Y ⟶ Y ↦ m v) e.inv_hom_id
      rwa [hu, hv] at h
    rw [hiso x y, hiso y x, hX]

/-- The category $\mathsf{VGrp}_{\mathrm{sym}}$ of symmetric $V$-groups and $V$-homomorphisms over
`V`, defined as the full subcategory `(symVGroupProperty V).FullSubcategory`. -/
abbrev SymVGroupCat : Type (max w (u + 1)) :=
  (symVGroupProperty.{w, u} V).FullSubcategory

variable {V}

/-- Construct an object of `SymVGroupCat V` from `X : VGroupCat V` and `IsSymmetricVCat V X`. -/
@[expose, simps]
def SymVGroupCat.mk {X : VGroupCat.{w, u} V} (h : IsSymmetricVCat V X) :
    SymVGroupCat.{w, u} V :=
  ⟨X, h⟩

/-- Every object `X : SymVGroupCat V` has a symmetric underlying $V$-group `X.obj`. -/
lemma SymVGroupCat.isSymmetricVCat (X : SymVGroupCat.{w, u} V) :
    IsSymmetricVCat V X.obj :=
  X.property

end SymVGroupCategory

section SymVGroupLimitsAndZero

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V]

lemma isSymmetricVCat_subgroupObj {X : VGroupCat.{w, u} V} (hX : IsSymmetricVCat V X)
    (H : Subgroup X) : IsSymmetricVCat V (VGroupCat.subgroupObj X H) := by
  rw [isSymmetricVCat_iff] at hX ⊢
  exact fun x y ↦ hX x.1 y.1

private lemma isSymmetricVCat_prodObj {X Y : VGroupCat.{w, u} V} (hX : IsSymmetricVCat V X)
    (hY : IsSymmetricVCat V Y) : IsSymmetricVCat V (VGroupCat.prodObj X Y) := by
  rw [isSymmetricVCat_iff] at hX hY ⊢
  exact fun p q ↦ congrArg₂ (· ⊓ ·) (hX p.fst q.fst) (hY p.snd q.snd)

private lemma isSymmetricVCat_unitObj :
    IsSymmetricVCat V (VGroupCat.unitObj.{w, u} (V := V)) := by
  rw [isSymmetricVCat_iff]
  intro _ _
  rfl

private lemma pt_sec_apply {B A : VGroupCat.{w, u} V} (f : A ⟶ B) (s : B ⟶ A)
    (hsec : s ≫ f = 𝟙 B) (b : B) : f (s b) = b :=
  congrArg (fun m : B ⟶ B ↦ m b) hsec

variable [IsIntegral V]

private lemma kernelFork_w_apply {K A B : VGroupCat.{w, u} V} {k : K ⟶ A} {f : A ⟶ B}
    (hw : k ≫ f = 0) (x : K) : f (k x) = 1 := by
  have h := congrArg (fun m : K ⟶ B ↦ m x) hw
  rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at h

instance symVGroupProperty_isClosedUnderFiniteLimits :
    (symVGroupProperty.{w, u} V).IsClosedUnderFiniteLimits := by
  refine isClosedUnderFiniteLimits_of_terminal_prod_equalizer (symVGroupProperty.{w, u} V)
    ?_ ?_ ?_
  · have e : ⊤_ VGroupCat.{w, u} V ≅ VGroupCat.unitObj :=
      IsLimit.conePointUniqueUpToIso terminalIsTerminal VGroupCat.unitObjIsTerminal
    exact (symVGroupProperty.{w, u} V).prop_of_iso e.symm isSymmetricVCat_unitObj
  · intro X Y hX hY
    have e : X ⨯ Y ≅ VGroupCat.prodObj X Y :=
      IsLimit.conePointUniqueUpToIso (limit.isLimit (pair X Y)) (VGroupCat.prodIsLimit X Y)
    exact (symVGroupProperty.{w, u} V).prop_of_iso e.symm (isSymmetricVCat_prodObj hX hY)
  · intro X Y f g hX _
    have e : equalizer f g ≅ VGroupCat.equalizerObj f g :=
      IsLimit.conePointUniqueUpToIso (limit.isLimit (parallelPair f g))
        (VGroupCat.equalizerIsLimit f g)
    exact (symVGroupProperty.{w, u} V).prop_of_iso e.symm
      (isSymmetricVCat_subgroupObj hX (VGroupCat.eqSubgroup f g))

instance symVGroupProperty_isClosedUnderPullbacks :
    (symVGroupProperty.{w, u} V).IsClosedUnderLimitsOfShape WalkingCospan :=
  ObjectProperty.IsClosedUnderFiniteLimits.isClosedUnderLimitsOfShape WalkingCospan

instance instHasFiniteLimitsSymVGroupCat : HasFiniteLimits (SymVGroupCat.{w, u} V) :=
  inferInstance

noncomputable instance instPreservesFiniteLimitsSymVGroupInclusion :
    PreservesFiniteLimits (symVGroupProperty.{w, u} V).ι :=
  inferInstance

instance symVGroupProperty_containsZero :
    (symVGroupProperty.{w, u} V).ContainsZero where
  exists_zero :=
    ⟨VGroupCat.unitObj, IsTerminal.isZero VGroupCat.unitObjIsTerminal, isSymmetricVCat_unitObj⟩

instance instHasZeroObjectSymVGroupCat : HasZeroObject (SymVGroupCat.{w, u} V) :=
  inferInstance

/-- Zero morphisms on `SymVGroupCat V` inherited via `(symVGroupProperty V).fullyFaithfulι`. -/
@[instance_reducible]
instance instHasZeroMorphismsSymVGroupCat : HasZeroMorphisms (SymVGroupCat.{w, u} V) :=
  (symVGroupProperty.{w, u} V).fullyFaithfulι.hasZeroMorphisms

instance preservesZeroMorphisms_symVGroupInclusion :
    (symVGroupProperty.{w, u} V).ι.PreservesZeroMorphisms :=
  (symVGroupProperty.{w, u} V).fullyFaithfulι.preservesZeroMorphisms

@[simp]
lemma SymVGroupCat.zero_hom {X Y : SymVGroupCat.{w, u} V} :
    (0 : X ⟶ Y).hom = (0 : X.obj ⟶ Y.obj) := by
  change (symVGroupProperty.{w, u} V).ι.map (0 : X ⟶ Y) = 0
  exact Functor.map_zero _ _ _

private noncomputable def symPullbackIso {A B C : SymVGroupCat.{w, u} V}
    (g : A ⟶ C) (h : B ⟶ C) :
    (symVGroupProperty.{w, u} V).ι.obj (pullback g h) ≅
      pullback ((symVGroupProperty.{w, u} V).ι.map g) ((symVGroupProperty.{w, u} V).ι.map h) :=
  let ι := (symVGroupProperty.{w, u} V).ι
  let sq₁ := (IsPullback.of_hasPullback g h).map ι
  let sq₂ := IsPullback.of_hasPullback (ι.map g) (ι.map h)
  { hom := sq₂.lift (ι.map (pullback.fst g h)) (ι.map (pullback.snd g h)) sq₁.w
    inv := sq₁.lift (pullback.fst (ι.map g) (ι.map h))
      (pullback.snd (ι.map g) (ι.map h)) sq₂.w
    hom_inv_id := sq₁.hom_ext
      (by rw [Category.assoc, sq₁.lift_fst, sq₂.lift_fst, Category.id_comp])
      (by rw [Category.assoc, sq₁.lift_snd, sq₂.lift_snd, Category.id_comp])
    inv_hom_id := sq₂.hom_ext
      (by rw [Category.assoc, sq₂.lift_fst, sq₁.lift_fst, Category.id_comp])
      (by rw [Category.assoc, sq₂.lift_snd, sq₁.lift_snd, Category.id_comp]) }

private lemma symPullbackIso_hom_fst {A B C : SymVGroupCat.{w, u} V}
    (g : A ⟶ C) (h : B ⟶ C) :
    (symPullbackIso g h).hom ≫ pullback.fst g.hom h.hom =
      (symVGroupProperty.{w, u} V).ι.map (pullback.fst g h) :=
  IsPullback.lift_fst _ _ _ _

private lemma symPullbackIso_hom_snd {A B C : SymVGroupCat.{w, u} V}
    (g : A ⟶ C) (h : B ⟶ C) :
    (symPullbackIso g h).hom ≫ pullback.snd g.hom h.hom =
      (symVGroupProperty.{w, u} V).ι.map (pullback.snd g h) :=
  IsPullback.lift_snd _ _ _ _

end SymVGroupLimitsAndZero

section Section4SymVGroupCorollaries

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V] [IsCartesianQuantale V]

/-- Map a point `P : PtCat B` in `SymVGroupCat V` to `SPtCat (productPointClass V) B.obj`:
every point in $\mathsf{VGrp}_{\mathrm{sym}}$ carries the product $V$-category structure
(`VGp_SLacc_submitted.tex`, Section 4, L311). -/
@[expose]
noncomputable def symPtToSPtObj {B : SymVGroupCat.{w, u} V} (P : PtCat B) :
    SPtCat (productPointClass V) B.obj :=
  let P' : PtCat B.obj := ⟨P.obj.obj, P.p.hom, P.s.hom, congrArg InducedCategory.Hom.hom P.sec⟩
  SPtCat.mk (productPointClass V) P'
    (productPointClass_mem_of_isSymmetricVCat P' P.obj.isSymmetricVCat)

/-- Map a morphism of points in `SymVGroupCat V` to `SPtCat (productPointClass V) B.obj`. -/
@[expose]
noncomputable def symPtToSPtMap {B : SymVGroupCat.{w, u} V} {P Q : PtCat B} (u : P ⟶ Q) :
    symPtToSPtObj P ⟶ symPtToSPtObj Q :=
  ObjectProperty.homMk ⟨u.hom.hom, congrArg InducedCategory.Hom.hom u.w_p,
    congrArg InducedCategory.Hom.hom u.w_s⟩

private noncomputable def mapKernelForkSym {K A B : SymVGroupCat.{w, u} V}
    (k : K ⟶ A) (f : A ⟶ B) (w : k ≫ f = 0) (hk : IsLimit (KernelFork.ofι k w)) :
    let hw : k.hom ≫ f.hom = 0 := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, w, SymVGroupCat.zero_hom]
    IsLimit (KernelFork.ofι k.hom hw) := by
  intro hw
  let ι := (symVGroupProperty.{w, u} V).ι
  let hc := isLimitOfPreserves ι hk
  let eDiag : parallelPair f 0 ⋙ ι ≅ parallelPair f.hom (0 : A.obj ⟶ B.obj) :=
    NatIso.ofComponents
      (fun j ↦ match j with | .zero => Iso.refl _ | .one => Iso.refl _)
      (fun {i j} φ ↦ by
        cases φ with
        | id _ => cases i <;> simp
        | left => simp; rfl
        | right => simp)
  let hc' := (IsLimit.postcomposeHomEquiv eDiag (ι.mapCone (KernelFork.ofι k w))).symm hc
  exact IsLimit.ofIsoLimit hc' (Fork.ext (Iso.refl _) rfl)

private noncomputable def mapSplitShortExactSym (S : SplitShortExact (SymVGroupCat.{w, u} V)) :
    SplitShortExact (VGroupCat.{w, u} V) :=
  let hw : S.k.hom ≫ S.f.hom = 0 := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, S.w, SymVGroupCat.zero_hom]
  { K := S.K.obj, A := S.A.obj, B := S.B.obj, k := S.k.hom, f := S.f.hom, s := S.s.hom,
    w := hw, isKernel := mapKernelForkSym S.k S.f S.w S.isKernel,
    sec := congrArg InducedCategory.Hom.hom S.sec }

/-- Over a cartesian quantale `V`, `SymVGroupCat V` is pointed-protomodular (`IsProtomodular`). -/
theorem isProtomodular_SymVGroupCat :
    IsProtomodular (SymVGroupCat.{w, u} V) := by
  refine SplitShortExact.isProtomodular_of_forall_hom fun {S₁ S₂} φ _ _ ↦ ?_
  let ι := (symVGroupProperty.{w, u} V).ι
  let S₁' := mapSplitShortExactSym S₁
  let S₂' := mapSplitShortExactSym S₂
  let P₂ : PtCat S₂'.B := ⟨S₂'.A, S₂'.f, S₂'.s, S₂'.sec⟩
  have hS₂ := productPointClass_mem_of_isSymmetricVCat P₂ S₂.A.isSymmetricVCat
  have hk₂_inj := (VGroupCat.mono_iff_injective S₂'.k).mp S₂'.mono_k
  let τK' : S₁'.K ⟶ S₂'.K := φ.τK.hom
  let τA' : S₁'.A ⟶ S₂'.A := φ.τA.hom
  let τB' : S₁'.B ⟶ S₂'.B := φ.τB.hom
  have hτK := (VGroupCat.isIso_iff_bijective_and_reflects τK').mp (ι.map_isIso φ.τK)
  have hτB := (VGroupCat.isIso_iff_bijective_and_reflects τB').mp (ι.map_isIso φ.τB)
  have hcomm_k : τK' ≫ S₂'.k = S₁'.k ≫ τA' := by
    change (φ.τK ≫ S₂.k).hom = (S₁.k ≫ φ.τA).hom
    rw [φ.comm_k]
  have hcomm_f : τA' ≫ S₂'.f = S₁'.f ≫ τB' := by
    change (φ.τA ≫ S₂.f).hom = (S₁.f ≫ φ.τB).hom
    rw [φ.comm_f]
  have hcomm_s : τB' ≫ S₂'.s = S₁'.s ≫ τA' := by
    change (φ.τB ≫ S₂.s).hom = (S₁.s ≫ φ.τA).hom
    rw [φ.comm_s]
  have hbijA : Function.Bijective τA' := by
    refine ⟨(MonoidHom.ker_eq_bot_iff τA'.toMonoidHom).mp
        (eq_bot_iff.mpr fun a (ha : τA' a = 1) ↦ ?_), fun y ↦ ?_⟩
    · have h1 : τB' (S₁'.f a) = 1 :=
        (congrArg (fun m ↦ m a) hcomm_f).symm.trans (by rw [VGroupCat.comp_apply, ha, map_one])
      have hfa : S₁'.f a = 1 := hτB.1.1 (h1.trans (map_one τB').symm)
      obtain ⟨x, rfl⟩ := VGroupCat.exists_kernel_lift S₁'.isKernel hfa
      have hkx : S₂'.k (τK' x) = 1 := (congrArg (fun m ↦ m x) hcomm_k).trans ha
      have hτKx : τK' x = 1 := hk₂_inj (hkx.trans (map_one S₂'.k).symm)
      have hx : x = 1 := hτK.1.1 (hτKx.trans (map_one τK').symm)
      simp [hx]
    · obtain ⟨b₁, hb₁⟩ := hτB.1.2 (S₂'.f y)
      have hy' : S₂'.f (y * (S₂'.s (S₂'.f y))⁻¹) = 1 := by
        rw [map_mul, map_inv, pt_sec_apply S₂'.f S₂'.s S₂'.sec, mul_inv_cancel]
      obtain ⟨x₂, hx₂⟩ := VGroupCat.exists_kernel_lift S₂'.isKernel hy'
      obtain ⟨x₁, hx₁⟩ := hτK.1.2 x₂
      refine ⟨S₁'.k x₁ * S₁'.s b₁, ?_⟩
      calc τA' (S₁'.k x₁ * S₁'.s b₁)
        _ = (S₁'.k ≫ τA') x₁ * (S₁'.s ≫ τA') b₁ := map_mul _ _ _
        _ = (τK' ≫ S₂'.k) x₁ * (τB' ≫ S₂'.s) b₁ := by rw [← hcomm_k, ← hcomm_s]
        _ = S₂'.k (τK' x₁) * S₂'.s (τB' b₁) := rfl
        _ = y := by rw [hx₁, hx₂, hb₁, inv_mul_cancel_right]
  have hrefA : ∀ a a' : S₁'.A, (τA' a ⟶[V] τA' a') ≤ (a ⟶[V] a') := by
    intro a a'
    let d := a * (S₁'.s (S₁'.f a))⁻¹
    let d' := a' * (S₁'.s (S₁'.f a'))⁻¹
    have hd_ker : S₁'.f d = 1 := by
      rw [map_mul, map_inv, pt_sec_apply S₁'.f S₁'.s S₁'.sec, mul_inv_cancel]
    have hd'_ker : S₁'.f d' = 1 := by
      rw [map_mul, map_inv, pt_sec_apply S₁'.f S₁'.s S₁'.sec, mul_inv_cancel]
    obtain ⟨x, hx⟩ := VGroupCat.exists_kernel_lift S₁'.isKernel hd_ker
    obtain ⟨x', hx'⟩ := VGroupCat.exists_kernel_lift S₁'.isKernel hd'_ker
    have hφd (z : S₁'.A) (w : S₁'.K) (hw : S₁'.k w = z * (S₁'.s (S₁'.f z))⁻¹) :
        τA' z * (S₂'.s (S₂'.f (τA' z)))⁻¹ = S₂'.k (τK' w) := by
      have hf1 : S₂'.f (τA' z) = τB' (S₁'.f z) := congrArg (fun m ↦ m z) hcomm_f
      have hs1 : S₂'.s (τB' (S₁'.f z)) = τA' (S₁'.s (S₁'.f z)) :=
        congrArg (fun m ↦ m (S₁'.f z)) hcomm_s
      have hk1 : S₂'.k (τK' w) = τA' (S₁'.k w) := congrArg (fun m ↦ m w) hcomm_k
      rw [hf1, hs1, ← map_inv, ← map_mul, hk1, hw]
    have hKer : (τA' a ⟶[V] τA' a') ≤ (d ⟶[V] d') := by
      calc (τA' a ⟶[V] τA' a')
        _ ≤ ((τA' a * (S₂'.s (S₂'.f (τA' a)))⁻¹) ⟶[V]
              (τA' a' * (S₂'.s (S₂'.f (τA' a')))⁻¹)) :=
            (productPointClass_mem_iff P₂).mp hS₂ (τA' a) (τA' a')
        _ = (S₂'.k (τK' x) ⟶[V] S₂'.k (τK' x')) := by rw [hφd a x hx, hφd a' x' hx']
        _ = (τK' x ⟶[V] τK' x') := VGroupCat.kernel_reflects_eHom S₂'.isKernel _ _
        _ ≤ (x ⟶[V] x') := hτK.2 x x'
        _ = (S₁'.k x ⟶[V] S₁'.k x') := (VGroupCat.kernel_reflects_eHom S₁'.isKernel x x').symm
        _ = (d ⟶[V] d') := by rw [hx, hx']
    have hBase : (τA' a ⟶[V] τA' a') ≤ (S₁'.f a ⟶[V] S₁'.f a') := by
      have hf1 : S₂'.f (τA' a) = τB' (S₁'.f a) := congrArg (fun m ↦ m a) hcomm_f
      have hf1' : S₂'.f (τA' a') = τB' (S₁'.f a') := congrArg (fun m ↦ m a') hcomm_f
      calc (τA' a ⟶[V] τA' a')
        _ ≤ (S₂'.f (τA' a) ⟶[V] S₂'.f (τA' a')) := VGroupCat.map_le S₂'.f (τA' a) (τA' a')
        _ = (τB' (S₁'.f a) ⟶[V] τB' (S₁'.f a')) := by rw [hf1, hf1']
        _ ≤ (S₁'.f a ⟶[V] S₁'.f a') := hτB.2 (S₁'.f a) (S₁'.f a')
    calc (τA' a ⟶[V] τA' a')
      _ = (τA' a ⟶[V] τA' a') * (τA' a ⟶[V] τA' a') :=
          (IsCartesianQuantale.mul_idem _).symm
      _ ≤ (d ⟶[V] d') * (S₁'.f a ⟶[V] S₁'.f a') := mul_le_mul' hKer hBase
      _ ≤ (a ⟶[V] a') := cm_prop_7_6_kerProj S₁'.f S₁'.s a a'
  exact ((symVGroupProperty.{w, u} V).isIso_hom_iff φ.τA).mp
    ((VGroupCat.isIso_iff_bijective_and_reflects τA').mpr ⟨hbijA, hrefA⟩)

/-- Over a cartesian quantale `V`, `SymVGroupCat V` is Bourn-protomodular. -/
theorem isBournProtomodular_SymVGroupCat :
    IsBournProtomodular (SymVGroupCat.{w, u} V) :=
  isBournProtomodular_iff_isProtomodular.mpr isProtomodular_SymVGroupCat

/-- The symmetric $V$-group of automorphisms `symVAutObj X` of `X : SymVGroupCat V`. -/
@[expose]
def symVAutObj (X : SymVGroupCat.{w, u} V) : SymVGroupCat.{w, u} V :=
  ⟨VAutObj X.obj, isSymmetricVCat_vAutObj X.obj X.isSymmetricVCat⟩

omit [IsCartesianQuantale V] in
@[simp]
lemma symVAutObj_obj (X : SymVGroupCat.{w, u} V) :
    (symVAutObj X).obj = VAutObj X.obj := rfl

private lemma isSymmetricVCat_of_sSplitExt {B X : SymVGroupCat.{w, u} V}
    (E : SSplitExtOverCat (productPointClass V) B.obj X.obj) :
    IsSymmetricVCat V E.toSplitExtOverCat.A := by
  let e := E.toSplitExtOverCat
  have hX := (isSymmetricVCat_iff V X.obj).mp X.isSymmetricVCat
  have hB := (isSymmetricVCat_iff V B.obj).mp B.isSymmetricVCat
  have hprod := (productPointClass_mem_iff_eq_prod e.toPtCat).mp E.mem_S
  rw [isSymmetricVCat_iff]
  intro a a'
  have hker (z : e.A) : e.α (z * (e.β (e.α z))⁻¹) = 1 := by
    rw [map_mul, map_inv, pt_sec_apply e.α e.β e.sec, mul_inv_cancel]
  obtain ⟨x, hx⟩ := VGroupCat.exists_kernel_lift e.isKernel (hker a)
  obtain ⟨x', hx'⟩ := VGroupCat.exists_kernel_lift e.isKernel (hker a')
  have h1 : ((a * (e.β (e.α a))⁻¹) ⟶[V] (a' * (e.β (e.α a'))⁻¹)) =
      ((a' * (e.β (e.α a'))⁻¹) ⟶[V] (a * (e.β (e.α a))⁻¹)) := by
    rw [← hx, ← hx', VGroupCat.kernel_reflects_eHom e.isKernel,
      VGroupCat.kernel_reflects_eHom e.isKernel, hX x x']
  rw [hprod a a', hprod a' a, h1, hB (e.α a) (e.α a')]

private noncomputable def symSplitExtToSSplitExt {B X : SymVGroupCat.{w, u} V}
    (E : SplitExtOverCat B X) :
    SSplitExtOverCat (productPointClass V) B.obj X.obj :=
  let hw : E.k.hom ≫ E.α.hom = 0 := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, E.w, SymVGroupCat.zero_hom]
  let E' : SplitExtOverCat B.obj X.obj :=
    { A := E.A.obj, k := E.k.hom, α := E.α.hom, β := E.β.hom, w := hw,
      isKernel := mapKernelForkSym E.k E.α E.w E.isKernel,
      sec := congrArg InducedCategory.Hom.hom E.sec }
  { toSplitExtOverCat := E'
    mem_S := productPointClass_mem_of_isSymmetricVCat E'.toPtCat E.A.isSymmetricVCat }

private noncomputable def sSplitExtToSymSplitExt {B X : SymVGroupCat.{w, u} V}
    (E : SSplitExtOverCat (productPointClass V) B.obj X.obj) :
    SplitExtOverCat B X :=
  let e := E.toSplitExtOverCat
  let Asym : SymVGroupCat.{w, u} V := ⟨e.A, isSymmetricVCat_of_sSplitExt E⟩
  let kSym : X ⟶ Asym := ObjectProperty.homMk e.k
  let αSym : Asym ⟶ B := ObjectProperty.homMk e.α
  let βSym : B ⟶ Asym := ObjectProperty.homMk e.β
  have hwSym : kSym ≫ αSym = 0 := by
    refine ObjectProperty.hom_ext _ ?_
    change e.k ≫ e.α = (0 : X ⟶ B).hom
    rw [e.w, SymVGroupCat.zero_hom]
  { A := Asym, k := kSym, α := αSym, β := βSym, w := hwSym
    isKernel := KernelFork.IsLimit.ofι kSym hwSym
      (fun {W} u hu ↦
        let hu' : u.hom ≫ e.α = 0 := by
          have h := congrArg InducedCategory.Hom.hom hu
          rwa [ObjectProperty.FullSubcategory.comp_hom, SymVGroupCat.zero_hom] at h
        ObjectProperty.homMk (KernelFork.IsLimit.lift' e.isKernel u.hom hu').1)
      (fun {W} u hu ↦
        let hu' : u.hom ≫ e.α = 0 := by
          have h := congrArg InducedCategory.Hom.hom hu
          rwa [ObjectProperty.FullSubcategory.comp_hom, SymVGroupCat.zero_hom] at h
        ObjectProperty.hom_ext _ (KernelFork.IsLimit.lift' e.isKernel u.hom hu').2)
      (fun {W} u hu m hm ↦
        let hu' : u.hom ≫ e.α = 0 := by
          have h := congrArg InducedCategory.Hom.hom hu
          rwa [ObjectProperty.FullSubcategory.comp_hom, SymVGroupCat.zero_hom] at h
        ObjectProperty.hom_ext _ (Fork.IsLimit.hom_ext e.isKernel
          ((congrArg InducedCategory.Hom.hom hm).trans
            (KernelFork.IsLimit.lift' e.isKernel u.hom hu').2.symm)))
    sec := ObjectProperty.hom_ext _ e.sec }

private noncomputable def symSplExtEquivSSplExt (B X : SymVGroupCat.{w, u} V) :
    SplExtObj B X ≃ SSplExtObj (productPointClass V) B.obj X.obj where
  toFun := Quotient.lift (fun E ↦ SSplExtObj.mk (symSplitExtToSSplitExt E)) fun _ _ ⟨e⟩ ↦
    SSplExtObj.mk_eq_mk_iff.mpr ⟨SplitExtOverCat.isoMk
      ((symVGroupProperty.{w, u} V).ι.mapIso
        ⟨e.hom.θ, e.inv.θ, congrArg SplitExtOverCat.Hom.θ e.hom_inv_id,
          congrArg SplitExtOverCat.Hom.θ e.inv_hom_id⟩)
      (congrArg InducedCategory.Hom.hom e.hom.comm_k)
      (congrArg InducedCategory.Hom.hom e.hom.comm_α)
      (congrArg InducedCategory.Hom.hom e.hom.comm_β)⟩
  invFun := Quotient.lift (fun E ↦ SplExtObj.mk (sSplitExtToSymSplitExt E)) fun _ _ ⟨e⟩ ↦
    SplExtObj.mk_eq_mk_iff.mpr ⟨SplitExtOverCat.isoMk
      ((symVGroupProperty.{w, u} V).isoMk
        ⟨e.hom.θ, e.inv.θ, congrArg SplitExtOverCat.Hom.θ e.hom_inv_id,
          congrArg SplitExtOverCat.Hom.θ e.inv_hom_id⟩)
      (ObjectProperty.hom_ext _ e.hom.comm_k)
      (ObjectProperty.hom_ext _ e.hom.comm_α)
      (ObjectProperty.hom_ext _ e.hom.comm_β)⟩
  left_inv x := by
    induction x using SplExtObj.ind with | h E =>
    exact SplExtObj.mk_eq_mk_iff.mpr ⟨SplitExtOverCat.isoMk (Iso.refl _) rfl rfl rfl⟩
  right_inv x := by
    induction x using SSplExtObj.ind with | h E =>
    exact SSplExtObj.mk_eq_mk_iff.mpr ⟨SplitExtOverCat.isoMk (Iso.refl _) rfl rfl rfl⟩

private noncomputable def pullbackSymSplitExtIso {B' B X : SymVGroupCat.{w, u} V}
    (f : B' ⟶ B) (E : SplitExtOverCat B X) :
    (symSplitExtToSSplitExt (SplitExtOverCat.pullbackObj f E)).toSplitExtOverCat ≅
      (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat := by
  let ι := (symVGroupProperty.{w, u} V).ι
  let eA : ι.obj (pullback E.α f) ≅ pullback (ι.map E.α) (ι.map f) :=
    symPullbackIso E.α f
  have hfst : eA.hom ≫ pullback.fst (ι.map E.α) (ι.map f) = ι.map (pullback.fst E.α f) :=
    symPullbackIso_hom_fst E.α f
  have hsnd : eA.hom ≫ pullback.snd (ι.map E.α) (ι.map f) = ι.map (pullback.snd E.α f) :=
    symPullbackIso_hom_snd E.α f
  have hk_fst : (ι.map (SplitExtOverCat.pullbackObj f E).k ≫ eA.hom) ≫
      pullback.fst (ι.map E.α) (ι.map f) =
      (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat.k ≫
        pullback.fst (ι.map E.α) (ι.map f) := by
    have hk1 : (SplitExtOverCat.pullbackObj f E).k ≫ pullback.fst E.α f = E.k :=
      pullback.lift_fst _ _ _
    have hk2 : (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat.k ≫
        pullback.fst (ι.map E.α) (ι.map f) = ι.map E.k :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, hfst, ← ι.map_comp, hk1, hk2]
  have hk_snd : (ι.map (SplitExtOverCat.pullbackObj f E).k ≫ eA.hom) ≫
      pullback.snd (ι.map E.α) (ι.map f) =
      (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat.k ≫
        pullback.snd (ι.map E.α) (ι.map f) := by
    have hk1 : (SplitExtOverCat.pullbackObj f E).k ≫ pullback.snd E.α f = 0 :=
      pullback.lift_snd _ _ _
    have hk2 : (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat.k ≫
        pullback.snd (ι.map E.α) (ι.map f) = 0 :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, hsnd, ← ι.map_comp, hk1, ι.map_zero, hk2]
  have hβ_fst : (ι.map (SplitExtOverCat.pullbackObj f E).β ≫ eA.hom) ≫
      pullback.fst (ι.map E.α) (ι.map f) =
      (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat.β ≫
        pullback.fst (ι.map E.α) (ι.map f) := by
    have hβ1 : (SplitExtOverCat.pullbackObj f E).β ≫ pullback.fst E.α f = f ≫ E.β :=
      pullback.lift_fst _ _ _
    have hβ2 : (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat.β ≫
        pullback.fst (ι.map E.α) (ι.map f) = ι.map f ≫ ι.map E.β :=
      pullback.lift_fst _ _ _
    rw [Category.assoc, hfst, ← ι.map_comp, hβ1, ι.map_comp, hβ2]
  have hβ_snd : (ι.map (SplitExtOverCat.pullbackObj f E).β ≫ eA.hom) ≫
      pullback.snd (ι.map E.α) (ι.map f) =
      (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat.β ≫
        pullback.snd (ι.map E.α) (ι.map f) := by
    have hβ1 : (SplitExtOverCat.pullbackObj f E).β ≫ pullback.snd E.α f = 𝟙 B' :=
      pullback.lift_snd _ _ _
    have hβ2 : (SSplitExtOverCat.pullbackObj f.hom (symSplitExtToSSplitExt E)).toSplitExtOverCat.β ≫
        pullback.snd (ι.map E.α) (ι.map f) = 𝟙 B'.obj :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, hsnd, ← ι.map_comp, hβ1, ι.map_id, hβ2]
    rfl
  exact SplitExtOverCat.isoMk eA
    (pullback.hom_ext hk_fst hk_snd)
    hsnd
    (pullback.hom_ext hβ_fst hβ_snd)

private noncomputable def actorIsoSymVAut (X : SymVGroupCat.{w, u} V) :
    (vAutSActorRep X.obj).actor ≅ (symVAutObj X).obj :=
  eqToIso (by rw [vAutSActorRep_actor, symVAutObj_obj])

/-- Explicit actor representation of `X : SymVGroupCat V` by `symVAutObj X` when `V` is cartesian
(`VGp_SLacc_submitted.tex`, Section 4, L311). -/
noncomputable def symVAutActorRep (X : SymVGroupCat.{w, u} V) : ActorRep X where
  actor := symVAutObj X
  equiv B :=
    (symSplExtEquivSSplExt B X).trans
      ((vAutSActorRep X.obj).equiv B.obj |>.trans
        { toFun := fun g ↦ ObjectProperty.homMk (g ≫ (actorIsoSymVAut X).hom)
          invFun := fun g ↦ g.hom ≫ (actorIsoSymVAut X).inv
          left_inv g := by
            change (g ≫ (actorIsoSymVAut X).hom) ≫ (actorIsoSymVAut X).inv = g
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
          right_inv g := by
            refine ObjectProperty.hom_ext _ ?_
            change (g.hom ≫ (actorIsoSymVAut X).inv) ≫ (actorIsoSymVAut X).hom = g.hom
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] })
  equiv_pullback {B' B} f x := by
    induction x using SplExtObj.ind with | h E =>
    refine ObjectProperty.hom_ext _ ?_
    have hnat := (vAutSActorRep X.obj).equiv_pullback f.hom
      (SSplExtObj.mk (symSplitExtToSSplitExt E))
    have hpb : SSplExtObj.mk (symSplitExtToSSplitExt (SplitExtOverCat.pullbackObj f E)) =
        SSplExtObj.pullbackMap (productPointClass V) f.hom X.obj
          (SSplExtObj.mk (symSplitExtToSSplitExt E)) := by
      rw [SSplExtObj.pullbackMap_mk, SSplExtObj.mk_eq_mk_iff]
      exact ⟨pullbackSymSplitExtIso f E⟩
    change ((vAutSActorRep X.obj).equiv B'.obj
        (SSplExtObj.mk (symSplitExtToSSplitExt (SplitExtOverCat.pullbackObj f E))) ≫
        (actorIsoSymVAut X).hom) =
      f.hom ≫ (((vAutSActorRep X.obj).equiv B.obj
        (SSplExtObj.mk (symSplitExtToSSplitExt E))) ≫ (actorIsoSymVAut X).hom)
    rw [hpb, hnat, Category.assoc]

@[simp]
lemma symVAutActorRep_actor (X : SymVGroupCat.{w, u} V) :
    (symVAutActorRep X).actor = symVAutObj X := by
  unfold symVAutActorRep
  rfl

/-- Over a cartesian quantale `V`, `SymVGroupCat V` is Borceux--Janelidze--Kelly action
representable (`IsActionRepresentable`), with actor `symVAutObj X` for each symmetric $V$-group
`X` (`VGp_SLacc_submitted.tex`, Section 4, L311). -/
theorem isActionRepresentable_SymVGroupCat :
    IsActionRepresentable (SymVGroupCat.{w, u} V) :=
  fun X ↦ (hasActorObj_iff X).mpr ⟨symVAutActorRep X⟩

end Section4SymVGroupCorollaries

section Section5SymVGroupLACC

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V] [IsCartesianQuantale V]

private def symVGrpPowProperty (Y : SymVGroupCat.{w, u} V) : ObjectProperty (VGrpPow V Y.obj) :=
  fun Φ ↦ IsSymmetricVCat V (VGrpPow.carrierObj Φ)

private instance instIsClosedUnderIsomorphismsSymVGrpPowProperty
    (Y : SymVGroupCat.{w, u} V) :
    (symVGrpPowProperty Y).IsClosedUnderIsomorphisms where
  of_iso {Φ Ψ} e hΦ := by
    let eCar : VGrpPow.carrierObj Φ ≅ VGrpPow.carrierObj Ψ :=
      { hom := VGrpPow.homApp e.hom
        inv := VGrpPow.homApp e.inv
        hom_inv_id := by rw [← VGrpPow.homApp_comp, e.hom_inv_id, VGrpPow.homApp_id]
        inv_hom_id := by rw [← VGrpPow.homApp_comp, e.inv_hom_id, VGrpPow.homApp_id] }
    exact (symVGroupProperty.{w, u} V).prop_of_iso eCar hΦ

private abbrev SymVGrpPow (Y : SymVGroupCat.{w, u} V) : Type (max w (u + 1)) :=
  (symVGrpPowProperty Y).FullSubcategory

private noncomputable def symPrecompVGrpPow {X Y : SymVGroupCat.{w, u} V} (h : X ⟶ Y) :
    SymVGrpPow Y ⥤ SymVGrpPow X where
  obj Φ := ⟨(precompVGrpPow h.hom).obj Φ.obj, Φ.property⟩
  map α := ObjectProperty.homMk ((precompVGrpPow h.hom).map α.hom)
  map_id Φ := ObjectProperty.hom_ext _ ((precompVGrpPow h.hom).map_id Φ.obj)
  map_comp α β := ObjectProperty.hom_ext _ ((precompVGrpPow h.hom).map_comp α.hom β.hom)

private noncomputable def symRightKanVGrpPow {X Y : SymVGroupCat.{w, u} V} (h : X ⟶ Y) :
    SymVGrpPow X ⥤ SymVGrpPow Y where
  obj Ψ := ⟨(rightKanVGrpPow h.hom).obj Ψ.obj,
    isSymmetricVCat_rightKanObj h.hom Ψ.obj Ψ.property⟩
  map γ := ObjectProperty.homMk ((rightKanVGrpPow h.hom).map γ.hom)
  map_id Ψ := ObjectProperty.hom_ext _ ((rightKanVGrpPow h.hom).map_id Ψ.obj)
  map_comp γ δ := ObjectProperty.hom_ext _ ((rightKanVGrpPow h.hom).map_comp γ.hom δ.hom)

private noncomputable def symPrecompRightKanAdj {X Y : SymVGroupCat.{w, u} V} (h : X ⟶ Y) :
    symPrecompVGrpPow h ⊣ symRightKanVGrpPow h :=
  Adjunction.mkOfHomEquiv
    { homEquiv Φ Ψ :=
        { toFun α := ObjectProperty.homMk
            ((precompRightKanAdj h.hom).homEquiv Φ.obj Ψ.obj α.hom)
          invFun β := ObjectProperty.homMk
            (((precompRightKanAdj h.hom).homEquiv Φ.obj Ψ.obj).symm β.hom)
          left_inv α := ObjectProperty.hom_ext _
            (((precompRightKanAdj h.hom).homEquiv Φ.obj Ψ.obj).left_inv α.hom)
          right_inv β := ObjectProperty.hom_ext _
            (((precompRightKanAdj h.hom).homEquiv Φ.obj Ψ.obj).right_inv β.hom) }
      homEquiv_naturality_left_symm u g := ObjectProperty.hom_ext _
        ((precompRightKanAdj h.hom).homEquiv_naturality_left_symm u.hom g.hom)
      homEquiv_naturality_right f v := ObjectProperty.hom_ext _
        ((precompRightKanAdj h.hom).homEquiv_naturality_right f.hom v.hom) }

omit [IsCartesianQuantale V] in
private lemma symPtConj_mem_ker {Y : SymVGroupCat.{w, u} V} (P : PtCat Y)
    (y : Y.obj) (x : VGroupCat.kernelObj P.p.hom) :
    P.s.hom y * x.1 * (P.s.hom y)⁻¹ ∈ P.p.hom.toMonoidHom.ker := by
  have hy := pt_sec_apply P.p.hom P.s.hom (congrArg InducedCategory.Hom.hom P.sec) y
  have hx : P.p.hom x.1 = 1 := x.2
  change P.p.hom (P.s.hom y * x.1 * (P.s.hom y)⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hy, hx, mul_one, mul_inv_cancel]

private def symPtConjVAut {Y : SymVGroupCat.{w, u} V} (P : PtCat Y) (y : Y.obj) :
    VAut V (VGroupCat.kernelObj P.p.hom) where
  toMulAut :=
    { toFun x := ⟨P.s.hom y * x.1 * (P.s.hom y)⁻¹, symPtConj_mem_ker P y x⟩
      invFun x := ⟨P.s.hom y⁻¹ * x.1 * (P.s.hom y⁻¹)⁻¹, symPtConj_mem_ker P y⁻¹ x⟩
      left_inv x := Subtype.ext (by
        change P.s.hom y⁻¹ * (P.s.hom y * x.1 * (P.s.hom y)⁻¹) * (P.s.hom y⁻¹)⁻¹ = x.1
        rw [map_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
          inv_mul_cancel_right])
      right_inv x := Subtype.ext (by
        change P.s.hom y * (P.s.hom y⁻¹ * x.1 * (P.s.hom y⁻¹)⁻¹) * (P.s.hom y)⁻¹ = x.1
        rw [map_inv, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
          mul_inv_cancel_right])
      map_mul' a b := Subtype.ext (by
        change P.s.hom y * (a.1 * b.1) * (P.s.hom y)⁻¹ =
          (P.s.hom y * a.1 * (P.s.hom y)⁻¹) * (P.s.hom y * b.1 * (P.s.hom y)⁻¹)
        simp only [mul_assoc, inv_mul_cancel_left]) }
  map_eHom_eq' x x' := IsVGroup.conj_eq (V := V) (P.s.hom y) x.1 x'.1

private def symPtConjHom {Y : SymVGroupCat.{w, u} V} (P : PtCat Y) :
    Y.obj ⟶ VAutObj (VGroupCat.kernelObj P.p.hom) where
  toMonoidHom :=
    { toFun y := (VAutObj.equiv (VGroupCat.kernelObj P.p.hom)).symm (symPtConjVAut P y)
      map_one' := VAutObj.ext fun x ↦ Subtype.ext (by
        change P.s.hom 1 * x.1 * (P.s.hom 1)⁻¹ = x.1
        rw [map_one, one_mul, inv_one, mul_one])
      map_mul' y₁ y₂ := VAutObj.ext fun x ↦ Subtype.ext (by
        change P.s.hom (y₁ * y₂) * x.1 * (P.s.hom (y₁ * y₂))⁻¹ =
          P.s.hom y₁ * (P.s.hom y₂ * x.1 * (P.s.hom y₂)⁻¹) * (P.s.hom y₁)⁻¹
        rw [map_mul, mul_inv_rev]
        simp only [mul_assoc]) }
  map_le' y₁ y₂ := by
    rw [vAutObj_eHom]
    refine le_iInf fun x ↦ ?_
    let a := P.s.hom y₁ * x.1
    let a' := P.s.hom y₂ * x.1
    have hsec := congrArg InducedCategory.Hom.hom P.sec
    have hx : P.p.hom x.1 = 1 := x.2
    have hpa : P.p.hom a = y₁ := by
      rw [map_mul, pt_sec_apply P.p.hom P.s.hom hsec y₁, hx, mul_one]
    have hpa' : P.p.hom a' = y₂ := by
      rw [map_mul, pt_sec_apply P.p.hom P.s.hom hsec y₂, hx, mul_one]
    have hmem := (symPtToSPtObj P).property a a'
    change (a ⟶[V] a') ≤
      ((a * (P.s.hom (P.p.hom a))⁻¹) ⟶[V] (a' * (P.s.hom (P.p.hom a'))⁻¹)) at hmem
    rw [hpa, hpa'] at hmem
    calc (y₁ ⟶[V] y₂)
      _ = (y₁ ⟶[V] y₂) * 1 := (mul_one _).symm
      _ ≤ (P.s.hom y₁ ⟶[V] P.s.hom y₂) * (x.1 ⟶[V] x.1) :=
          mul_le_mul' (VGroupCat.map_le P.s.hom y₁ y₂) (eHom_refl x.1)
      _ ≤ (a ⟶[V] a') := IsVGroup.mul_functor _ _ _ _
      _ ≤ ((P.s.hom y₁ * x.1 * (P.s.hom y₁)⁻¹) ⟶[V] (P.s.hom y₂ * x.1 * (P.s.hom y₂)⁻¹)) :=
          hmem

private def symPtKerMap {Y : SymVGroupCat.{w, u} V} {P Q : PtCat Y} (f : P ⟶ Q) :
    VGroupCat.kernelObj P.p.hom ⟶ VGroupCat.kernelObj Q.p.hom where
  toMonoidHom :=
    { toFun x := ⟨f.hom.hom x.1, by
        have hwp : Q.p.hom (f.hom.hom x.1) = P.p.hom x.1 :=
          congrArg (fun m ↦ m x.1) (congrArg InducedCategory.Hom.hom f.w_p)
        exact hwp.trans x.2⟩
      map_one' := Subtype.ext (map_one f.hom.hom)
      map_mul' a b := Subtype.ext (map_mul f.hom.hom a.1 b.1) }
  map_le' x x' := VGroupCat.map_le f.hom.hom x.1 x'.1

private noncomputable def symPtToSymVGrpPow (Y : SymVGroupCat.{w, u} V) :
    PtCat Y ⥤ SymVGrpPow Y where
  obj P := ⟨VGrpPow.ofVAutHom (symPtConjHom P),
    isSymmetricVCat_subgroupObj P.obj.isSymmetricVCat _⟩
  map {P Q} f := ObjectProperty.homMk (VGrpPow.homMk (symPtKerMap f) fun y ↦
    VGroupCat.hom_ext fun x ↦ Subtype.ext (by
      have hws : f.hom.hom (P.s.hom y) = Q.s.hom y :=
        congrArg (fun m ↦ m y) (congrArg InducedCategory.Hom.hom f.w_s)
      change f.hom.hom (P.s.hom y * x.1 * (P.s.hom y)⁻¹) =
        Q.s.hom y * f.hom.hom x.1 * (Q.s.hom y)⁻¹
      rw [map_mul, map_mul, map_inv, hws]))
  map_id _ :=
    ObjectProperty.hom_ext _ (VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ Subtype.ext rfl))
  map_comp _ _ :=
    ObjectProperty.hom_ext _ (VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ Subtype.ext rfl))

private def symVGrpPowMulAutHom {Y : SymVGroupCat.{w, u} V} (Φ : VGrpPow V Y.obj) :
    Y.obj →* MulAut (VGrpPow.carrierObj Φ) :=
  (VAut.toMulAutHom V (VGrpPow.carrierObj Φ)).comp
    ((VAutObj.equiv (VGrpPow.carrierObj Φ)).toMonoidHom.comp (VGrpPow.toVAutHom Φ).toMonoidHom)

private noncomputable def symVGrpPowPt (Y : SymVGroupCat.{w, u} V) (Φ : SymVGrpPow Y) :
    PtCat Y :=
  let φ := symVGrpPowMulAutHom Φ.obj
  let hbar : ∀ x₁ x₂ : VGrpPow.carrierObj Φ.obj, ∀ y₁ y₂ : Y.obj,
      (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤ (φ y₁ x₁ ⟶[V] φ y₂ x₂) * (y₁ ⟶[V] y₂) :=
    ((prop_action_rep (VGrpPow.carrierObj Φ.obj) Y.obj
      (isIdempotentVCat_of_isCartesianQuantale Y.obj) φ).2).mpr
      ⟨VGrpPow.toVAutHom Φ.obj, fun _ ↦ rfl⟩
  let E := tensorSemidirectSplitExt (VGrpPow.carrierObj Φ.obj) Y.obj φ hbar
  have hsym : IsSymmetricVCat V E.A := by
    rw [isSymmetricVCat_iff]
    have hΦ := (isSymmetricVCat_iff V (VGrpPow.carrierObj Φ.obj)).mp Φ.property
    have hY := (isSymmetricVCat_iff V Y.obj).mp Y.isSymmetricVCat
    intro p q
    let p0 : VGrpPow.carrierObj Φ.obj ⋊[φ] Y.obj := p
    let q0 : VGrpPow.carrierObj Φ.obj ⋊[φ] Y.obj := q
    change (p0.left ⟶[V] q0.left) * (p0.right ⟶[V] q0.right) =
      (q0.left ⟶[V] p0.left) * (q0.right ⟶[V] p0.right)
    exact congrArg₂ (· * ·) (hΦ p0.left q0.left) (hY p0.right q0.right)
  { obj := ⟨E.A, hsym⟩
    p := ObjectProperty.homMk E.α
    s := ObjectProperty.homMk E.β
    sec := ObjectProperty.hom_ext _ E.sec }

private noncomputable def symVGrpPowSemiMap {Y : SymVGroupCat.{w, u} V} {Φ Ψ : SymVGrpPow Y}
    (α : Φ ⟶ Ψ) : (symVGrpPowPt Y Φ).obj.obj ⟶ (symVGrpPowPt Y Ψ).obj.obj where
  toMonoidHom := SemidirectProduct.map (VGrpPow.homApp α.hom).toMonoidHom (MonoidHom.id Y.obj)
    fun y ↦ MonoidHom.ext fun x ↦ VGrpPow.homApp_comm_apply α.hom y x
  map_le' p q := mul_le_mul_right' (VGroupCat.map_le (VGrpPow.homApp α.hom) p.left q.left) _

private noncomputable def symVGrpPowToSymPt (Y : SymVGroupCat.{w, u} V) :
    SymVGrpPow Y ⥤ PtCat Y where
  obj := symVGrpPowPt Y
  map α :=
    { hom := ObjectProperty.homMk (symVGrpPowSemiMap α)
      w_p := ObjectProperty.hom_ext _ (VGroupCat.hom_ext fun _ ↦ rfl)
      w_s := ObjectProperty.hom_ext _ (VGroupCat.hom_ext fun _ ↦
        SemidirectProduct.ext (map_one (VGrpPow.homApp α.hom)) rfl) }
  map_id Φ := PtCat.hom_ext (ObjectProperty.hom_ext _ (VGroupCat.hom_ext fun p ↦
    @SemidirectProduct.ext (VGrpPow.carrierObj Φ.obj) Y.obj _ _ (symVGrpPowMulAutHom Φ.obj)
      (symVGrpPowSemiMap (𝟙 Φ) p) p rfl rfl))
  map_comp {_ _ Θ} α β := PtCat.hom_ext (ObjectProperty.hom_ext _ (VGroupCat.hom_ext fun p ↦
    @SemidirectProduct.ext (VGrpPow.carrierObj Θ.obj) Y.obj _ _ (symVGrpPowMulAutHom Θ.obj)
      (symVGrpPowSemiMap (α ≫ β) p) (symVGrpPowSemiMap β (symVGrpPowSemiMap α p)) rfl rfl))

omit [IsCartesianQuantale V] in
private lemma symPtUnitKer {Y : SymVGroupCat.{w, u} V} (P : PtCat Y) (a : P.obj.obj) :
    a * (P.s.hom (P.p.hom a))⁻¹ ∈ P.p.hom.toMonoidHom.ker := by
  have hps := pt_sec_apply P.p.hom P.s.hom (congrArg InducedCategory.Hom.hom P.sec) (P.p.hom a)
  change P.p.hom (a * (P.s.hom (P.p.hom a))⁻¹) = 1
  rw [map_mul, map_inv, hps, mul_inv_cancel]

private noncomputable def symPtEquivUnitComp {Y : SymVGroupCat.{w, u} V} (P : PtCat Y) :
    P ≅ (symPtToSymVGrpPow Y ⋙ symVGrpPowToSymPt Y).obj P :=
  let Φ := (symPtToSymVGrpPow Y).obj P
  let Q := symVGrpPowPt Y Φ
  let toSemi : P.obj.obj ⟶ Q.obj.obj :=
    { toMonoidHom :=
        { toFun a := SemidirectProduct.mk
            (G := Y.obj) (N := VGroupCat.kernelObj P.p.hom)
            (φ := symVGrpPowMulAutHom Φ.obj)
            ⟨a * (P.s.hom (P.p.hom a))⁻¹, symPtUnitKer P a⟩ (P.p.hom a)
          map_one' := SemidirectProduct.ext
            (Subtype.ext (by
              change (1 : P.obj.obj) * (P.s.hom (P.p.hom 1))⁻¹ = 1
              rw [map_one, map_one, inv_one, mul_one]))
            (map_one P.p.hom)
          map_mul' a b := SemidirectProduct.ext
            (Subtype.ext (by
              change (a * b) * (P.s.hom (P.p.hom (a * b)))⁻¹ =
                (a * (P.s.hom (P.p.hom a))⁻¹) *
                  (P.s.hom (P.p.hom a) * (b * (P.s.hom (P.p.hom b))⁻¹) *
                    (P.s.hom (P.p.hom a))⁻¹)
              rw [map_mul, map_mul, mul_inv_rev]
              simp only [mul_assoc, inv_mul_cancel_left]))
            (map_mul P.p.hom a b) }
      map_le' a b := by
        change (a ⟶[V] b) ≤
          ((a * (P.s.hom (P.p.hom a))⁻¹) ⟶[V] (b * (P.s.hom (P.p.hom b))⁻¹)) *
            (P.p.hom a ⟶[V] P.p.hom b)
        rw [IsCartesianQuantale.mul_eq_inf]
        exact le_inf ((symPtToSPtObj P).property a b) (VGroupCat.map_le P.p.hom a b) }
  let fromSemi : Q.obj.obj ⟶ P.obj.obj :=
    { toMonoidHom := SemidirectProduct.lift (VGroupCat.kernelι P.p.hom).toMonoidHom
        P.s.hom.toMonoidHom fun _ ↦ MonoidHom.ext fun _ ↦ rfl
      map_le' p q :=
        (mul_le_mul_left' (VGroupCat.map_le P.s.hom p.right q.right) _).trans
          (IsVGroup.mul_functor p.left.1 q.left.1 (P.s.hom p.right) (P.s.hom q.right)) }
  let eDom : P.obj ≅ Q.obj := (symVGroupProperty.{w, u} V).isoMk
    { hom := toSemi
      inv := fromSemi
      hom_inv_id := VGroupCat.hom_ext fun a ↦ inv_mul_cancel_right a _
      inv_hom_id := VGroupCat.hom_ext fun q ↦ by
        have hq : P.p.hom (q.left.1 * P.s.hom q.right) = q.right := by
          have hx : P.p.hom q.left.1 = 1 := q.left.2
          have hy := pt_sec_apply P.p.hom P.s.hom (congrArg InducedCategory.Hom.hom P.sec) q.right
          rw [map_mul, hx, one_mul, hy]
        refine SemidirectProduct.ext (Subtype.ext ?_) hq
        change (q.left.1 * P.s.hom q.right) *
            (P.s.hom (P.p.hom (q.left.1 * P.s.hom q.right)))⁻¹ = q.left.1
        rw [hq, mul_inv_cancel_right] }
  PtCat.isoMk eDom
    (ObjectProperty.hom_ext _ (VGroupCat.hom_ext fun _ ↦ rfl))
    (ObjectProperty.hom_ext _ (VGroupCat.hom_ext fun y ↦ by
      have hy := pt_sec_apply P.p.hom P.s.hom (congrArg InducedCategory.Hom.hom P.sec) y
      refine @SemidirectProduct.ext (VGroupCat.kernelObj P.p.hom) Y.obj _ _
        (symVGrpPowMulAutHom Φ.obj) (toSemi (P.s.hom y)) (SemidirectProduct.inr y)
        (Subtype.ext ?_) hy
      change P.s.hom y * (P.s.hom (P.p.hom (P.s.hom y)))⁻¹ = 1
      rw [hy, mul_inv_cancel]))

private noncomputable def symPtEquivCounitComp {Y : SymVGroupCat.{w, u} V} (Φ : SymVGrpPow Y) :
    (symVGrpPowToSymPt Y ⋙ symPtToSymVGrpPow Y).obj Φ ≅ Φ :=
  let P := symVGrpPowPt Y Φ
  let eCar : VGroupCat.kernelObj P.p.hom ≅ VGrpPow.carrierObj Φ.obj :=
    { hom :=
        { toMonoidHom :=
            { toFun q := (q.1 : VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj).left
              map_one' := rfl
              map_mul' a b := by
                let a0 : VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj := a.1
                let b0 : VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj := b.1
                have ha : a0.right = 1 := a.2
                change (a0 * b0).left = a0.left * b0.left
                rw [SemidirectProduct.mul_left, ha, map_one, MulAut.one_apply] }
          map_le' a b := by
            let a0 : VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj := a.1
            let b0 : VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj := b.1
            have hle : (a ⟶[V] b) = (a0.left ⟶[V] b0.left) * (a0.right ⟶[V] b0.right) := rfl
            rw [hle]
            exact mul_le_left _ _ }
      inv :=
        { toMonoidHom :=
            { toFun x := ⟨(SemidirectProduct.inl x :
                VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj), rfl⟩
              map_one' := Subtype.ext
                (@SemidirectProduct.ext (VGrpPow.carrierObj Φ.obj) Y.obj _ _
                  (symVGrpPowMulAutHom Φ.obj) (SemidirectProduct.inl 1) 1 (by simp) (by simp))
              map_mul' a b := Subtype.ext (map_mul SemidirectProduct.inl a b) }
          map_le' x x' := by
            change (x ⟶[V] x') ≤ (x ⟶[V] x') * (1 ⟶[V] (1 : Y.obj))
            calc (x ⟶[V] x') = (x ⟶[V] x') * 1 := (mul_one _).symm
              _ ≤ (x ⟶[V] x') * (1 ⟶[V] (1 : Y.obj)) :=
                  mul_le_mul_left' (eHom_refl (1 : Y.obj)) _ }
      hom_inv_id := VGroupCat.hom_ext fun q ↦ Subtype.ext (by
        let q0 : VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj := q.1
        have hq : q0.right = 1 := q.2
        exact @SemidirectProduct.ext (VGrpPow.carrierObj Φ.obj) Y.obj _ _
          (symVGrpPowMulAutHom Φ.obj) _ _ rfl hq.symm)
      inv_hom_id := VGroupCat.hom_ext fun _ ↦ rfl }
  ObjectProperty.isoMk _ (VGrpPow.isoMk eCar fun y ↦ VGroupCat.hom_ext fun q ↦ by
    let q0 : VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj := q.1
    have hq : q0.right = 1 := q.2
    have hq_inl : q0 = SemidirectProduct.inl q0.left := SemidirectProduct.ext rfl hq
    have hsemi : (SemidirectProduct.inr y :
        VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj) * q0 *
        (SemidirectProduct.inr y :
          VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj)⁻¹ =
        SemidirectProduct.inl (symVGrpPowMulAutHom Φ.obj y q0.left) := by
      rw [hq_inl]
      ext <;> simp
    change ((SemidirectProduct.inr y :
        VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj) * q0 *
        (SemidirectProduct.inr y :
          VGrpPow.carrierObj Φ.obj ⋊[symVGrpPowMulAutHom Φ.obj] Y.obj)⁻¹).left =
      VGrpPow.actHom Φ.obj y q0.left
    rw [hsemi]
    rfl)

private noncomputable def symPtEquivSymVGrpPow (Y : SymVGroupCat.{w, u} V) :
    PtCat Y ≌ SymVGrpPow Y :=
  CategoryTheory.Equivalence.mk (symPtToSymVGrpPow Y) (symVGrpPowToSymPt Y)
    (NatIso.ofComponents symPtEquivUnitComp fun {P Q} f ↦
      PtCat.hom_ext (ObjectProperty.hom_ext _ (VGroupCat.hom_ext fun a ↦ by
        let a0 : P.obj.obj := a
        have hwp : Q.p.hom (f.hom.hom a0) = P.p.hom a0 :=
          congrArg (fun m ↦ m a0) (congrArg InducedCategory.Hom.hom f.w_p)
        have hws : f.hom.hom (P.s.hom (P.p.hom a0)) = Q.s.hom (P.p.hom a0) :=
          congrArg (fun m ↦ m (P.p.hom a0)) (congrArg InducedCategory.Hom.hom f.w_s)
        refine @SemidirectProduct.ext (VGroupCat.kernelObj Q.p.hom) Y.obj _ _
          (symVGrpPowMulAutHom ((symPtToSymVGrpPow Y).obj Q).obj)
          _ _ (Subtype.ext ?_) hwp
        change f.hom.hom a0 * (Q.s.hom (Q.p.hom (f.hom.hom a0)))⁻¹ =
          f.hom.hom (a0 * (P.s.hom (P.p.hom a0))⁻¹)
        rw [map_mul, map_inv, hwp, hws])))
    (NatIso.ofComponents symPtEquivCounitComp fun {_ _} _ ↦
      ObjectProperty.hom_ext _ (VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ rfl)))

private noncomputable def symPtPullbackCommPrecomp {X Y : SymVGroupCat.{w, u} V} (h : X ⟶ Y) :
    PtCat.pullback h ⋙ symPtToSymVGrpPow X ≅
      symPtToSymVGrpPow Y ⋙ symPrecompVGrpPow h :=
  NatIso.ofComponents
    (fun P ↦ by
      let Q := (PtCat.pullback h).obj P
      let π₁ : Q.obj.obj ⟶ P.obj.obj := (Limits.pullback.fst P.p h).hom
      let π₂ : Q.obj.obj ⟶ X.obj := Q.p.hom
      let K₀ : SymVGroupCat.{w, u} V :=
        ⟨VGroupCat.kernelObj P.p.hom, isSymmetricVCat_subgroupObj P.obj.isSymmetricVCat _⟩
      let k₀ : K₀ ⟶ P.obj := ObjectProperty.homMk (VGroupCat.kernelι P.p.hom)
      have hlift_w : k₀ ≫ P.p = (0 : K₀ ⟶ X) ≫ h := by
        refine ObjectProperty.hom_ext _ ?_
        rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
          SymVGroupCat.zero_hom, zero_comp]
        exact VGroupCat.kernel_w P.p.hom
      let liftKer : VGroupCat.kernelObj P.p.hom ⟶ Q.obj.obj :=
        (Limits.pullback.lift k₀ (0 : K₀ ⟶ X) hlift_w).hom
      have hlift_fst : liftKer ≫ π₁ = VGroupCat.kernelι P.p.hom :=
        congrArg InducedCategory.Hom.hom (Limits.pullback.lift_fst k₀ (0 : K₀ ⟶ X) hlift_w)
      have hlift_snd : liftKer ≫ π₂ = 0 := by
        have h1 := congrArg InducedCategory.Hom.hom
          (Limits.pullback.lift_snd k₀ (0 : K₀ ⟶ X) hlift_w)
        rwa [SymVGroupCat.zero_hom] at h1
      let toKerP : VGroupCat.kernelObj Q.p.hom ⟶ VGroupCat.kernelObj P.p.hom :=
        { toMonoidHom :=
            { toFun q := ⟨π₁ q.1, by
                have hcond : P.p.hom (π₁ q.1) = h.hom (π₂ q.1) :=
                  congrArg (fun m ↦ m q.1) (congrArg InducedCategory.Hom.hom
                    (Limits.pullback.condition (f := P.p) (g := h)))
                have hq : π₂ q.1 = 1 := q.2
                change P.p.hom (π₁ q.1) = 1
                rw [hcond, hq, map_one]⟩
              map_one' := Subtype.ext (map_one π₁)
              map_mul' a b := Subtype.ext (map_mul π₁ a.1 b.1) }
          map_le' a b := VGroupCat.map_le π₁ a.1 b.1 }
      let fromKerP : VGroupCat.kernelObj P.p.hom ⟶ VGroupCat.kernelObj Q.p.hom :=
        { toMonoidHom :=
            { toFun z := ⟨liftKer z, kernelFork_w_apply hlift_snd z⟩
              map_one' := Subtype.ext (map_one liftKer)
              map_mul' a b := Subtype.ext (map_mul liftKer a b) }
          map_le' a b := VGroupCat.map_le liftKer a b }
      have hjoint_inj {q₁ q₂ : Q.obj.obj} (h₁ : π₁ q₁ = π₁ q₂) (h₂ : π₂ q₁ = π₂ q₂) : q₁ = q₂ := by
        let ePb := symPullbackIso P.p h
        let iso := VGroupCat.pullbackIsoPullbackObj P.p.hom h.hom
        let φ := ePb.hom ≫ iso.hom
        have hinj : Function.Injective φ :=
          Function.HasLeftInverse.injective ⟨iso.inv ≫ ePb.inv, fun z ↦ by
            change ePb.inv (iso.inv (iso.hom (ePb.hom z))) = z
            have h1 : iso.inv (iso.hom (ePb.hom z)) = ePb.hom z :=
              congrArg (fun m ↦ m (ePb.hom z)) iso.hom_inv_id
            rw [h1]
            exact congrArg (fun m ↦ m z) ePb.hom_inv_id⟩
        apply hinj
        have hfst (z : Q.obj.obj) : VGroupCat.pullbackFst P.p.hom h.hom (φ z) = π₁ z := by
          have a1 := congrArg (fun m ↦ m (ePb.hom z))
            (VGroupCat.pullbackIsoPullbackObj_hom_fst P.p.hom h.hom)
          have a2 := congrArg (fun m ↦ m z) (symPullbackIso_hom_fst P.p h)
          exact a1.symm.trans a2
        have hsnd (z : Q.obj.obj) : VGroupCat.pullbackSnd P.p.hom h.hom (φ z) = π₂ z := by
          have a1 := congrArg (fun m ↦ m (ePb.hom z))
            (VGroupCat.pullbackIsoPullbackObj_hom_snd P.p.hom h.hom)
          have a2 := congrArg (fun m ↦ m z) (symPullbackIso_hom_snd P.p h)
          exact a1.symm.trans a2
        exact VGroupCat.pullbackObj_ext ((hfst q₁).trans (h₁.trans (hfst q₂).symm))
          ((hsnd q₁).trans (h₂.trans (hsnd q₂).symm))
      let eKer : VGroupCat.kernelObj Q.p.hom ≅ VGroupCat.kernelObj P.p.hom :=
        { hom := toKerP
          inv := fromKerP
          hom_inv_id := VGroupCat.hom_ext fun q ↦ Subtype.ext (hjoint_inj
            (congrArg (fun m ↦ m (toKerP q)) hlift_fst)
            ((kernelFork_w_apply hlift_snd (toKerP q)).trans q.2.symm))
          inv_hom_id := VGroupCat.hom_ext fun z ↦ Subtype.ext
            (congrArg (fun m ↦ m z) hlift_fst) }
      exact ObjectProperty.isoMk _ (VGrpPow.isoMk eKer fun x ↦ VGroupCat.hom_ext fun q ↦
        Subtype.ext (by
          have hQs : π₁ (Q.s.hom x) = P.s.hom (h.hom x) :=
            congrArg (fun m ↦ m x) (congrArg InducedCategory.Hom.hom
              (Limits.pullback.lift_fst (h ≫ P.s) (𝟙 X) _))
          change π₁ (Q.s.hom x * q.1 * (Q.s.hom x)⁻¹) =
            P.s.hom (h.hom x) * π₁ q.1 * (P.s.hom (h.hom x))⁻¹
          rw [map_mul, map_mul, map_inv, hQs])))
    (fun {P P'} f ↦ ObjectProperty.hom_ext _ (VGrpPow.hom_ext (by
      refine VGroupCat.hom_ext fun q ↦ Subtype.ext ?_
      have hmap_fst : ((PtCat.pullback h).map f).hom ≫ Limits.pullback.fst P'.p h =
          Limits.pullback.fst P.p h ≫ f.hom := by
        simp only [PtCat.pullback_map_hom]
        exact Limits.pullback.lift_fst _ _ _
      exact congrArg (fun m ↦ m q.1) (congrArg InducedCategory.Hom.hom hmap_fst))))

/-- Right adjoint `PtCat X ⥤ PtCat Y` to pullback change of base `PtCat.pullback h` in
`SymVGroupCat V` along `h : X ⟶ Y` (`VGp_SLacc_submitted.tex`, Section 5, L356). -/
noncomputable def symPtRightAdjoint {X Y : SymVGroupCat.{w, u} V} (h : X ⟶ Y) :
    PtCat X ⥤ PtCat Y :=
  (symPtEquivSymVGrpPow X).functor ⋙ symRightKanVGrpPow h ⋙ (symPtEquivSymVGrpPow Y).inverse

/-- Adjunction `PtCat.pullback h ⊣ symPtRightAdjoint h` in `SymVGroupCat V` over a cartesian
quantale `V` (`VGp_SLacc_submitted.tex`, Section 5, L356). -/
noncomputable def symPtPullbackAdj {X Y : SymVGroupCat.{w, u} V} (h : X ⟶ Y) :
    PtCat.pullback h ⊣ symPtRightAdjoint h := by
  let eX := symPtEquivSymVGrpPow X
  let eY := symPtEquivSymVGrpPow Y
  let adjComp :
      (eY.functor ⋙ symPrecompVGrpPow h) ⋙ eX.inverse ⊣
        eX.functor ⋙ symRightKanVGrpPow h ⋙ eY.inverse :=
    ((eY.toAdjunction.comp (symPrecompRightKanAdj h)).comp eX.symm.toAdjunction).ofNatIsoRight
      (Functor.associator _ _ _).symm
  let isoLeft : (eY.functor ⋙ symPrecompVGrpPow h) ⋙ eX.inverse ≅ PtCat.pullback h :=
    Functor.isoWhiskerRight (symPtPullbackCommPrecomp h).symm eX.inverse ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (PtCat.pullback h) eX.unitIso.symm ≪≫
      Functor.rightUnitor _
  exact adjComp.ofNatIsoLeft isoLeft

/-- If `V` is a cartesian quantale, then `SymVGroupCat V` is locally algebraically cartesian closed
(`IsLACC`) (`VGp_SLacc_submitted.tex`, Section 5, L356). -/
theorem isLACC_SymVGroupCat :
    IsLACC (SymVGroupCat.{w, u} V) :=
  (isLACC_iff _).mpr fun _ _ h ↦ ⟨symPtRightAdjoint h, ⟨symPtPullbackAdj h⟩⟩

end Section5SymVGroupLACC

section SymVGroupWitness

@[instance_reducible]
private noncomputable def permSignEnrichedCat (n : ℕ) :
    EnrichedCategory (OfFrame Bool) (Equiv.Perm (Fin n)) :=
  let d : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → OfFrame Bool :=
    fun a b ↦ if Equiv.Perm.sign a = Equiv.Perm.sign b then ⊤ else ⊥
  enrichedCategoryOfQuantaleRel d
    (fun a ↦ by rw [one_eq_top]; simp [d])
    (fun a b c ↦ by
      change (if Equiv.Perm.sign a = Equiv.Perm.sign b then (⊤ : OfFrame Bool) else ⊥) *
          (if Equiv.Perm.sign b = Equiv.Perm.sign c then (⊤ : OfFrame Bool) else ⊥) ≤
        if Equiv.Perm.sign a = Equiv.Perm.sign c then (⊤ : OfFrame Bool) else ⊥
      by_cases hab : Equiv.Perm.sign a = Equiv.Perm.sign b
      · by_cases hbc : Equiv.Perm.sign b = Equiv.Perm.sign c
        · simp only [hab, hbc, ↓reduceIte, top_mul, le_refl]
        · simp only [hab, hbc, ↓reduceIte, OfFrame.mul_eq_inf, top_inf_eq, bot_le]
      · simp only [hab, ↓reduceIte, OfFrame.mul_eq_inf, bot_inf_eq, bot_le])

private lemma permSign_isVGroup (n : ℕ) :
    @IsVGroup (OfFrame Bool) _ _ _ (Equiv.Perm (Fin n)) _ (permSignEnrichedCat n) := by
  let _ : EnrichedCategory (OfFrame Bool) (Equiv.Perm (Fin n)) := permSignEnrichedCat n
  refine ⟨fun a₁ a₂ b₁ b₂ ↦ ?_⟩
  change (if Equiv.Perm.sign a₁ = Equiv.Perm.sign a₂ then (⊤ : OfFrame Bool) else ⊥) *
      (if Equiv.Perm.sign b₁ = Equiv.Perm.sign b₂ then (⊤ : OfFrame Bool) else ⊥) ≤
    if Equiv.Perm.sign (a₁ * b₁) = Equiv.Perm.sign (a₂ * b₂) then (⊤ : OfFrame Bool) else ⊥
  by_cases ha : Equiv.Perm.sign a₁ = Equiv.Perm.sign a₂
  · by_cases hb : Equiv.Perm.sign b₁ = Equiv.Perm.sign b₂
    · have hab : Equiv.Perm.sign (a₁ * b₁) = Equiv.Perm.sign (a₂ * b₂) := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, ha, hb]
      simp only [ha, hb, hab, ↓reduceIte, top_mul, le_refl]
    · simp only [ha, hb, ↓reduceIte, OfFrame.mul_eq_inf, top_inf_eq, bot_le]
  · simp only [ha, ↓reduceIte, OfFrame.mul_eq_inf, bot_inf_eq, bot_le]

/-- Auxiliary `VGroupCat` on `Equiv.Perm (Fin n)` over `OfFrame Bool` ordered by
permutation sign. -/
noncomputable def permSignSymVGroupObj (n : ℕ) : VGroupCat.{0, 0} (OfFrame Bool) :=
  @VGroupCat.mk (OfFrame Bool) _ _ _ (Equiv.Perm (Fin n)) inferInstance
    (permSignEnrichedCat n) (permSign_isVGroup n)

private lemma permSignSymVGroupObj_isSymmetric (n : ℕ) :
    IsSymmetricVCat (OfFrame Bool) (permSignSymVGroupObj n) := by
  rw [isSymmetricVCat_iff]
  intro a b
  change (if Equiv.Perm.sign a = Equiv.Perm.sign b then (⊤ : OfFrame Bool) else ⊥) =
    if Equiv.Perm.sign b = Equiv.Perm.sign a then (⊤ : OfFrame Bool) else ⊥
  simp only [eq_comm]

/-- Non-abelian symmetric $V$-group on $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$ over `OfFrame Bool`,
with hom `(a ⟶[OfFrame Bool] b) = ⊤` when `sign a = sign b` and `⊥` otherwise. -/
noncomputable def symNonAbelianWitness : SymVGroupCat.{0, 0} (OfFrame Bool) :=
  SymVGroupCat.mk (permSignSymVGroupObj_isSymmetric 3)

/-- `symNonAbelianWitness` is genuinely non-abelian (`S₃`). -/
theorem symNonAbelianWitness_noncomm :
    ∃ a b : symNonAbelianWitness.obj, a * b ≠ b * a := by
  let p01 : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let p12 : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  refine ⟨(p01 : symNonAbelianWitness.obj), (p12 : symNonAbelianWitness.obj), fun h ↦ ?_⟩
  have h' : p01 * p12 = p12 * p01 := h
  have h0 : (p01 * p12) (0 : Fin 3) = (p12 * p01) (0 : Fin 3) :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h'
  revert h0
  decide

/-- The $V$-category structure on `symNonAbelianWitness` is neither discrete nor indiscrete: there
exist distinct elements `a ≠ b` with `(a ⟶[OfFrame Bool] b) = ⊤` and elements `c, d` with
`(c ⟶[OfFrame Bool] d) = ⊥`. -/
theorem symNonAbelianWitness_nontrivial_eHom :
    (∃ a b : symNonAbelianWitness.obj, a ≠ b ∧ (a ⟶[OfFrame Bool] b) = ⊤) ∧
      (∃ c d : symNonAbelianWitness.obj, (c ⟶[OfFrame Bool] d) = ⊥) := by
  let p01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let a : symNonAbelianWitness.obj := p01
  let b : symNonAbelianWitness.obj := p12
  let e : symNonAbelianWitness.obj := 1
  have h01 : Equiv.Perm.sign p01 = -1 := Equiv.Perm.sign_swap (by decide)
  have h12 : Equiv.Perm.sign p12 = -1 := Equiv.Perm.sign_swap (by decide)
  have hne : a ≠ b := fun h ↦ by
    have h0 : p01 (0 : Fin 3) = p12 (0 : Fin 3) := congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) h
    revert h0
    decide
  have heq : (a ⟶[OfFrame Bool] b) = ⊤ := by
    change (if Equiv.Perm.sign p01 = Equiv.Perm.sign p12 then (⊤ : OfFrame Bool) else ⊥) = ⊤
    have hs : Equiv.Perm.sign p01 = Equiv.Perm.sign p12 := h01.trans h12.symm
    simp only [hs, ↓reduceIte]
  have hbot : (e ⟶[OfFrame Bool] a) = ⊥ := by
    change (if Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = Equiv.Perm.sign p01
      then (⊤ : OfFrame Bool) else ⊥) = ⊥
    have hs : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) ≠ Equiv.Perm.sign p01 := by
      rw [map_one, h01]
      decide
    simp only [hs, ↓reduceIte]
  exact ⟨⟨a, b, hne, heq⟩, ⟨e, a, hbot⟩⟩

end SymVGroupWitness

end Papers.arxiv_2602_09241
