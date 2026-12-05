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

public import Papers.arxiv_2602_09241.SPtEquivalence

/-!
# Enriched Right Kan Extension and $S$-LACC for $V$-Groups

This module completes Section 5 of Clementino--Montoli, *Algebraic exponentiation and action
representability for $V$-groups* (`arXiv:2602.09241v1`). Over any cartesian quantale `V` and for any
morphism `h : X ⟶ Y` in `VGroupCat V`, we construct the `(EnrichedCat V)`-enriched right Kan
extension functor `rightKanVGrpPow h : VGrpPow V X ⥤ VGrpPow V Y`, prove its universal property
and adjunction `precompRightKanAdj h : precompVGrpPow h ⊣ rightKanVGrpPow h`, transport the right
adjoint across `sPtEquivVGrpPow` to obtain `sPtPullbackAdj h`, and deduce the main theorem
`isSLACC_VGroupCat : IsSLACC (VGroupCat V) (productPointClass V)`.

We also formalize the symmetric-$V$-group observations from the end of Section 4 (L311) and
Section 5 (L356) (`productPointClass_mem_of_isSymmetricVCat`, `isSymmetricVCat_vAutObj`,
`isSymmetricVCat_rightKanObj`), as well as a concrete non-abelian, non-symmetric intended-domain
point in `SPtCat (productPointClass (OfFrame Bool))` (`nonAbelianNonSymSPt`).

## Main declarations

- `Papers.arxiv_2602_09241.RightKanCarrier`, `Papers.arxiv_2602_09241.RightKanObj`: the
  `(EnrichedCat V)`-enriched right Kan extension carrier `W` and bundled `V`-group `R_h(Ψ)(*)`.
- `Papers.arxiv_2602_09241.rightKanVGrpPow`, `Papers.arxiv_2602_09241.rightKanCounit`,
  `Papers.arxiv_2602_09241.rightKanLift`, `Papers.arxiv_2602_09241.rightKanUniversal`:
  right Kan extension functor `R_h`, counit `ε : L_h R_h ⟶ 𝟭`, universal lift `ᾱ`, and
  existence/uniqueness theorem (Section 5, L338--354).
- `Papers.arxiv_2602_09241.precompRightKanAdj`, `Papers.arxiv_2602_09241.sPtPullbackAdj`:
  adjunctions `L_h ⊣ R_h` and `h* ⊣ sPtRightAdjoint h`.
- `Papers.arxiv_2602_09241.isSLACC_VGroupCat`: main Section 5 theorem (L327--329) proving that
  `VGroupCat V` is $S$-LACC with respect to `productPointClass V` whenever `V` is cartesian.
- `Papers.arxiv_2602_09241.productPointClass_mem_of_isSymmetricVCat`,
  `Papers.arxiv_2602_09241.isSymmetricVCat_vAutObj`,
  `Papers.arxiv_2602_09241.isSymmetricVCat_rightKanObj`: Section 4 (L311) and Section 5 (L356)
  symmetric $V$-group results.
- `Papers.arxiv_2602_09241.nonAbelianNonSymSPt`,
  `Papers.arxiv_2602_09241.nonAbelianNonSymSPt_noncomm`,
  `Papers.arxiv_2602_09241.nonAbelianNonSymSPt_not_isSymmetricVCat`: concrete non-abelian,
  non-symmetric intended-domain witness in `SPtCat (productPointClass (OfFrame Bool))`.

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 4 (L311) and Section 5 (L327--356).

## Formalization notes

- In `VGp_SLacc_submitted.tex`, Section 5, L339--344, the explicit display for
  $W = \widetilde{\psi}(*)$ writes $W$ as the set of bare maps $u : Y \to Z$ satisfying
  $\psi_x(u(y)) = u(h(x) + y)$. On bare maps, $y_0 \mapsto \widetilde{\psi}_{y_0}$ fails to be a
  $V$-functor $Y \to \mathsf{VAut}(W)$ (and restricting only to one-sided $V$-functors fails
  closure under pointwise group inversion). The true $(\mathsf{V\text{-}Cat})$-enriched right Kan
  extension (`RightKanCarrier`) consists of the $X$-equivariant maps $u : Y \to Z$ for which both
  $u$ and $u^{-1}$ are $V$-functors, i.e. $(y_1 \longrightarrow_V y_2) \le
  (u(y_1) \longrightarrow_V u(y_2))$ and $(y_1 \longrightarrow_V y_2) \le
  (u(y_2) \longrightarrow_V u(y_1))$. With this carrier, every step of the proof and the main
  theorem `isSLACC_VGroupCat` hold unconditionally; see `ErrataCounterexamples.lean` and
  `Papers/arxiv_2602_09241/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory CategoryTheory.Limits MonoidalCategory MultiplicativeLattice ZeroObject
open scoped Papers.arxiv_2602_09241.QuantaleMonoidal
open scoped Papers.arxiv_2602_09241.VCatCartesianMonoidal

universe w u

section RightKanAndSLACC

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V] [IsCartesianQuantale V]

/-- Carrier of the `(EnrichedCat V)`-enriched right Kan extension `(R_h Ψ)(*)` along a morphism
`h : X ⟶ Y` in `VGroupCat V` for `Ψ : VGrpPow V X`, consisting of `X`-equivariant maps
`u : Y → Ψ(*)` for which both `u` and `u⁻¹` are `V`-functors `Y → Ψ(*)`. -/
structure RightKanCarrier {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Ψ : VGrpPow V X) where
  /-- Underlying map `Y → Ψ(*)`. -/
  toFun : Y → VGrpPow.carrierObj Ψ
  /-- `X`-equivariance `Ψ_x (u y) = u (h x * y)` for all `x : X` and `y : Y`. -/
  equivariant' : ∀ (x : X) (y : Y), VGrpPow.actHom Ψ x (toFun y) = toFun (h x * y)
  /-- `V`-functoriality `(y₁ ⟶[V] y₂) ≤ (u y₁ ⟶[V] u y₂)` of `u`. -/
  map_le' : ∀ y₁ y₂ : Y, (y₁ ⟶[V] y₂) ≤ (toFun y₁ ⟶[V] toFun y₂)
  /-- `V`-functoriality `(y₁ ⟶[V] y₂) ≤ (u y₂ ⟶[V] u y₁)` of `y ↦ (u y)⁻¹`. -/
  inv_map_le' : ∀ y₁ y₂ : Y, (y₁ ⟶[V] y₂) ≤ (toFun y₂ ⟶[V] toFun y₁)

namespace RightKanCarrier

variable {X Y : VGroupCat.{w, u} V} {h : X ⟶ Y} {Ψ : VGrpPow V X}

instance : FunLike (RightKanCarrier h Ψ) Y (VGrpPow.carrierObj Ψ) where
  coe := toFun
  coe_injective u v huv := by
    cases u
    cases v
    congr

@[ext]
lemma ext {u v : RightKanCarrier h Ψ} (huv : ∀ y : Y, u y = v y) : u = v :=
  DFunLike.ext u v huv

@[simp]
lemma coe_mk (f : Y → VGrpPow.carrierObj Ψ) (heq h₁ h₂) (y : Y) :
    (mk f heq h₁ h₂ : RightKanCarrier h Ψ) y = f y := rfl

lemma equivariant (u : RightKanCarrier h Ψ) (x : X) (y : Y) :
    VGrpPow.actHom Ψ x (u y) = u (h x * y) :=
  u.equivariant' x y

lemma map_le (u : RightKanCarrier h Ψ) (y₁ y₂ : Y) :
    (y₁ ⟶[V] y₂) ≤ (u y₁ ⟶[V] u y₂) :=
  u.map_le' y₁ y₂

lemma inv_map_le (u : RightKanCarrier h Ψ) (y₁ y₂ : Y) :
    (y₁ ⟶[V] y₂) ≤ (u y₂ ⟶[V] u y₁) :=
  u.inv_map_le' y₁ y₂

instance instGroup : Group (RightKanCarrier h Ψ) where
  mul u v :=
    { toFun y := u y * v y
      equivariant' x y := by rw [map_mul, u.equivariant, v.equivariant]
      map_le' y₁ y₂ := by
        calc (y₁ ⟶[V] y₂)
          _ = (y₁ ⟶[V] y₂) * (y₁ ⟶[V] y₂) := (IsCartesianQuantale.mul_idem _).symm
          _ ≤ (u y₁ ⟶[V] u y₂) * (v y₁ ⟶[V] v y₂) :=
              mul_le_mul' (u.map_le y₁ y₂) (v.map_le y₁ y₂)
          _ ≤ ((u y₁ * v y₁) ⟶[V] (u y₂ * v y₂)) := IsVGroup.mul_functor _ _ _ _
      inv_map_le' y₁ y₂ := by
        calc (y₁ ⟶[V] y₂)
          _ = (y₁ ⟶[V] y₂) * (y₁ ⟶[V] y₂) := (IsCartesianQuantale.mul_idem _).symm
          _ ≤ (u y₂ ⟶[V] u y₁) * (v y₂ ⟶[V] v y₁) :=
              mul_le_mul' (u.inv_map_le y₁ y₂) (v.inv_map_le y₁ y₂)
          _ ≤ ((u y₂ * v y₂) ⟶[V] (u y₁ * v y₁)) := IsVGroup.mul_functor _ _ _ _ }
  one :=
    { toFun _ := 1
      equivariant' x _ := map_one (VGrpPow.actHom Ψ x)
      map_le' _ _ := le_top.trans (by rw [← one_eq_top]; exact eHom_refl (1 : VGrpPow.carrierObj Ψ))
      inv_map_le' _ _ :=
        le_top.trans (by rw [← one_eq_top]; exact eHom_refl (1 : VGrpPow.carrierObj Ψ)) }
  inv u :=
    { toFun y := (u y)⁻¹
      equivariant' x y := by rw [map_inv, u.equivariant]
      map_le' y₁ y₂ := by
        rw [IsVGroup.inv_eHom_inv]
        exact u.inv_map_le y₁ y₂
      inv_map_le' y₁ y₂ := by
        rw [IsVGroup.inv_eHom_inv]
        exact u.map_le y₁ y₂ }
  mul_assoc _ _ _ := ext fun y ↦ mul_assoc _ _ _
  one_mul _ := ext fun y ↦ one_mul _
  mul_one _ := ext fun y ↦ mul_one _
  inv_mul_cancel _ := ext fun y ↦ inv_mul_cancel _

@[simp]
lemma mul_apply (u v : RightKanCarrier h Ψ) (y : Y) : (u * v) y = u y * v y := rfl

@[simp]
lemma one_apply (y : Y) : (1 : RightKanCarrier h Ψ) y = 1 := rfl

@[simp]
lemma inv_apply (u : RightKanCarrier h Ψ) (y : Y) : u⁻¹ y = (u y)⁻¹ := rfl

/-- Pointwise infimum `V`-category structure `ω(u, v) = ⨅ y : Y, (u y ⟶[V] v y)` on
`RightKanCarrier h Ψ`. -/
@[expose, instance_reducible]
def instEnrichedCategory : EnrichedCategory V (RightKanCarrier h Ψ) :=
  enrichedCategoryOfQuantaleRel
    (fun u v : RightKanCarrier h Ψ ↦ ⨅ y : Y, (u y ⟶[V] v y))
    (fun u ↦ le_iInf fun y ↦ eHom_refl (u y))
    (fun u v w ↦ le_iInf fun y ↦
      (mul_le_mul' (iInf_le _ y) (iInf_le _ y)).trans (eHom_trans (u y) (v y) (w y)))

attribute [local instance] instEnrichedCategory

lemma eHom_def (u v : RightKanCarrier h Ψ) :
    (u ⟶[V] v) = ⨅ y : Y, (u y ⟶[V] v y) := rfl

lemma isVGroup : IsVGroup V (RightKanCarrier h Ψ) :=
  ⟨fun u₁ u₂ v₁ v₂ ↦ le_iInf fun y ↦
    (mul_le_mul' (iInf_le _ y) (iInf_le _ y)).trans
      (IsVGroup.mul_functor (u₁ y) (u₂ y) (v₁ y) (v₂ y))⟩

/-- Right-shift action `(shift y₀ u)(y) = u (y * y₀)` on `RightKanCarrier h Ψ`. -/
@[expose]
def shift (y₀ : Y) (u : RightKanCarrier h Ψ) : RightKanCarrier h Ψ where
  toFun y := u (y * y₀)
  equivariant' x y := by rw [u.equivariant, mul_assoc]
  map_le' y₁ y₂ := by
    calc (y₁ ⟶[V] y₂)
      _ = ((y₁ * y₀) ⟶[V] (y₂ * y₀)) := (IsVGroup.right_mul_eq y₀ y₁ y₂).symm
      _ ≤ (u (y₁ * y₀) ⟶[V] u (y₂ * y₀)) := u.map_le _ _
  inv_map_le' y₁ y₂ := by
    calc (y₁ ⟶[V] y₂)
      _ = ((y₁ * y₀) ⟶[V] (y₂ * y₀)) := (IsVGroup.right_mul_eq y₀ y₁ y₂).symm
      _ ≤ (u (y₂ * y₀) ⟶[V] u (y₁ * y₀)) := u.inv_map_le _ _

@[simp]
lemma shift_apply (y₀ : Y) (u : RightKanCarrier h Ψ) (y : Y) :
    shift y₀ u y = u (y * y₀) := rfl

/-- Right-shift `shift y₀` as an element of `VAut V (RightKanCarrier h Ψ)` via right-multiplication
bijection on the group `Y`. -/
@[expose]
def shiftVAut (y₀ : Y) : VAut V (RightKanCarrier h Ψ) where
  toMulAut :=
    { toFun := shift y₀
      invFun := shift y₀⁻¹
      left_inv u := ext fun y ↦ by simp [mul_assoc]
      right_inv u := ext fun y ↦ by simp [mul_assoc]
      map_mul' _ _ := ext fun _ ↦ rfl }
  map_eHom_eq' u v :=
    Equiv.iInf_comp (g := fun y : Y ↦ (u y ⟶[V] v y)) (Equiv.mulRight y₀)

end RightKanCarrier

/-- Bundled `V`-group `W = (R_h Ψ)(*)` in `VGroupCat V`. -/
@[expose]
def RightKanObj {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Ψ : VGrpPow V X) : VGroupCat.{w, u} V :=
  @VGroupCat.mk V _ _ _ (RightKanCarrier h Ψ) inferInstance
    RightKanCarrier.instEnrichedCategory RightKanCarrier.isVGroup

@[simp]
lemma rightKanObj_eHom {X Y : VGroupCat.{w, u} V} {h : X ⟶ Y} {Ψ : VGrpPow V X}
    (u v : RightKanObj h Ψ) :
    (u ⟶[V] v) = ⨅ y : Y, (u.toFun y ⟶[V] v.toFun y) := rfl

/-- `V`-group homomorphism `Y ⟶ VAutObj (RightKanObj h Ψ)` sending `y₀` to `shiftVAut y₀`. -/
@[expose]
def rightKanActHom {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Ψ : VGrpPow V X) :
    Y ⟶ VAutObj (RightKanObj h Ψ) where
  toMonoidHom :=
    { toFun y₀ := (VAutObj.equiv (RightKanObj h Ψ)).symm (RightKanCarrier.shiftVAut y₀)
      map_one' := VAutObj.ext fun u ↦ RightKanCarrier.ext fun y ↦ by
        change u.toFun (y * 1) = u.toFun y
        rw [mul_one]
      map_mul' y₁ y₂ := VAutObj.ext fun u ↦ RightKanCarrier.ext fun y ↦ by
        change u.toFun (y * (y₁ * y₂)) = u.toFun (y * y₁ * y₂)
        rw [mul_assoc] }
  map_le' y₁ y₂ := by
    rw [vAutObj_eHom]
    refine le_iInf fun u ↦ ?_
    rw [rightKanObj_eHom]
    refine le_iInf fun y ↦ ?_
    calc (y₁ ⟶[V] y₂)
      _ = ((y * y₁) ⟶[V] (y * y₂)) := (IsVGroup.left_mul_eq y y₁ y₂).symm
      _ ≤ (u.toFun (y * y₁) ⟶[V] u.toFun (y * y₂)) := u.map_le _ _

/-- Postcomposition map `RightKanObj h Ψ₁ ⟶ RightKanObj h Ψ₂` induced by `γ : Ψ₁ ⟶ Ψ₂` in
`VGrpPow V X`. -/
@[expose]
noncomputable def rightKanMapCarrier {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y)
    {Ψ₁ Ψ₂ : VGrpPow V X} (γ : Ψ₁ ⟶ Ψ₂) : RightKanObj h Ψ₁ ⟶ RightKanObj h Ψ₂ where
  toMonoidHom :=
    { toFun u :=
        let u0 : RightKanCarrier h Ψ₁ := u
        { toFun y := VGrpPow.homApp γ (u0 y)
          equivariant' x y := by
            rw [← VGrpPow.homApp_comm_apply γ x (u0 y), u0.equivariant]
          map_le' y₁ y₂ := (u0.map_le y₁ y₂).trans (VGroupCat.map_le (VGrpPow.homApp γ) _ _)
          inv_map_le' y₁ y₂ :=
            (u0.inv_map_le y₁ y₂).trans (VGroupCat.map_le (VGrpPow.homApp γ) _ _) }
      map_one' := RightKanCarrier.ext fun _ ↦ map_one (VGrpPow.homApp γ)
      map_mul' u v :=
        RightKanCarrier.ext fun y ↦ map_mul (VGrpPow.homApp γ) (u.toFun y) (v.toFun y) }
  map_le' u v := le_iInf fun y ↦
    (iInf_le (fun y' : Y ↦ (u.toFun y' ⟶[V] v.toFun y')) y).trans
      (VGroupCat.map_le (VGrpPow.homApp γ) _ _)

/-- The `(EnrichedCat V)`-enriched right Kan extension functor `R_h : VGrpPow V X ⥤ VGrpPow V Y`
along `h : X ⟶ Y`. -/
@[expose]
noncomputable def rightKanVGrpPow {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    VGrpPow V X ⥤ VGrpPow V Y where
  obj Ψ := VGrpPow.ofVAutHom (rightKanActHom h Ψ)
  map {Ψ₁ Ψ₂} γ := VGrpPow.homMk
    (Φ := VGrpPow.ofVAutHom (rightKanActHom h Ψ₁))
    (Ψ := VGrpPow.ofVAutHom (rightKanActHom h Ψ₂))
    (rightKanMapCarrier h γ)
    fun _ ↦ VGroupCat.hom_ext fun _ ↦ RightKanCarrier.ext fun _ ↦ rfl
  map_id _ := VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ RightKanCarrier.ext fun _ ↦ rfl)
  map_comp _ _ := VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ RightKanCarrier.ext fun _ ↦ rfl)

@[simp]
lemma rightKanVGrpPow_carrierObj {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Ψ : VGrpPow V X) :
    VGrpPow.carrierObj ((rightKanVGrpPow h).obj Ψ) = RightKanObj h Ψ := rfl

lemma rightKanVGrpPow_actHom_apply {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Ψ : VGrpPow V X)
    (y₀ : Y) (u : RightKanObj h Ψ) (y : Y) :
    (VGrpPow.actHom ((rightKanVGrpPow h).obj Ψ) y₀ u).toFun y = u.toFun (y * y₀) := rfl

/-- Underlying evaluation-at-`1` morphism `ε_* : RightKanObj h Ψ ⟶ Ψ(*)` sending `u` to `u 1`. -/
@[expose]
def rightKanCounitCarrier {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Ψ : VGrpPow V X) :
    RightKanObj h Ψ ⟶ VGrpPow.carrierObj Ψ where
  toMonoidHom :=
    { toFun u := u.toFun 1
      map_one' := rfl
      map_mul' _ _ := rfl }
  map_le' u v := iInf_le (fun y : Y ↦ (u.toFun y ⟶[V] v.toFun y)) 1

/-- Counit natural transformation `ε : rightKanVGrpPow h ⋙ precompVGrpPow h ⟶ 𝟭 (VGrpPow V X)`
with component `ε_*(u) = u(1)`. -/
@[expose]
noncomputable def rightKanCounit {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    rightKanVGrpPow h ⋙ precompVGrpPow h ⟶ 𝟭 (VGrpPow V X) where
  app Ψ := VGrpPow.homMk
    (Φ := (precompVGrpPow h).obj ((rightKanVGrpPow h).obj Ψ))
    (Ψ := Ψ)
    (rightKanCounitCarrier h Ψ)
    fun x ↦ VGroupCat.hom_ext fun u ↦ by
      let u0 : RightKanCarrier h Ψ := u
      change u0 (1 * h x) = VGrpPow.actHom Ψ x (u0 1)
      rw [u0.equivariant x 1, one_mul, mul_one]
  naturality _ _ _ := VGrpPow.hom_ext (by
    rw [VGrpPow.homApp_comp, VGrpPow.homApp_comp]
    exact VGroupCat.hom_ext fun _ ↦ rfl)

/-- Key two-sided `V`-functoriality of orbit maps `y ↦ Φ_y s` for any `Φ : VGrpPow V Y` and
`s : Φ(*)` (derived by applying `VGrpPow.map_eHom_le_apply` at `s` and `s⁻¹` together with
`IsVGroup.inv_eHom_inv`). -/
lemma orbit_inv_map_le {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) (s : VGrpPow.carrierObj Φ)
    (y₁ y₂ : Y) :
    (y₁ ⟶[V] y₂) ≤ (VGrpPow.actHom Φ y₂ s ⟶[V] VGrpPow.actHom Φ y₁ s) := by
  calc (y₁ ⟶[V] y₂)
    _ ≤ (VGrpPow.actHom Φ y₁ s⁻¹ ⟶[V] VGrpPow.actHom Φ y₂ s⁻¹) :=
        VGrpPow.map_eHom_le_apply Φ y₁ y₂ s⁻¹
    _ = ((VGrpPow.actHom Φ y₁ s)⁻¹ ⟶[V] (VGrpPow.actHom Φ y₂ s)⁻¹) := by
        rw [map_inv, map_inv]
    _ = (VGrpPow.actHom Φ y₂ s ⟶[V] VGrpPow.actHom Φ y₁ s) :=
        IsVGroup.inv_eHom_inv _ _

/-- Underlying morphism `S ⟶ RightKanObj h ((precompVGrpPow h).obj Φ)` of the adjunction unit
sending `s : Φ(*)` to `y ↦ Φ_y s`. -/
@[expose]
noncomputable def rightKanUnitCarrier {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Φ : VGrpPow V Y) :
    VGrpPow.carrierObj Φ ⟶ RightKanObj h ((precompVGrpPow h).obj Φ) where
  toMonoidHom :=
    { toFun s :=
        { toFun y := VGrpPow.actHom Φ y s
          equivariant' x y := (VGrpPow.actHom_mul_apply Φ (h x) y s).symm
          map_le' y₁ y₂ := VGrpPow.map_eHom_le_apply Φ y₁ y₂ s
          inv_map_le' y₁ y₂ := orbit_inv_map_le Φ s y₁ y₂ }
      map_one' := RightKanCarrier.ext fun y ↦ map_one (VGrpPow.actHom Φ y)
      map_mul' s t := RightKanCarrier.ext fun y ↦ map_mul (VGrpPow.actHom Φ y) s t }
  map_le' s t := le_iInf fun y ↦ VGroupCat.map_le (VGrpPow.actHom Φ y) s t

/-- Unit natural transformation `η : 𝟭 (VGrpPow V Y) ⟶ precompVGrpPow h ⋙ rightKanVGrpPow h`. -/
@[expose]
noncomputable def rightKanUnit {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    𝟭 (VGrpPow V Y) ⟶ precompVGrpPow h ⋙ rightKanVGrpPow h where
  app Φ := VGrpPow.homMk
    (Φ := Φ)
    (Ψ := (rightKanVGrpPow h).obj ((precompVGrpPow h).obj Φ))
    (rightKanUnitCarrier h Φ)
    fun y₀ ↦ VGroupCat.hom_ext fun s ↦ RightKanCarrier.ext fun y ↦ by
      change VGrpPow.actHom Φ y (VGrpPow.actHom Φ y₀ s) = VGrpPow.actHom Φ (y * y₀) s
      exact (VGrpPow.actHom_mul_apply Φ y y₀ s).symm
  naturality {Φ₁ Φ₂} α := VGrpPow.hom_ext (by
    rw [VGrpPow.homApp_comp, VGrpPow.homApp_comp]
    exact VGroupCat.hom_ext fun s ↦ RightKanCarrier.ext fun y ↦
      (VGrpPow.homApp_comm_apply α y s).symm)

/-- Explicit universal lift `ᾱ : Φ ⟶ (rightKanVGrpPow h).obj Ψ` defined by
`u_s(y) = α_*(Φ_y s)`. -/
@[expose]
noncomputable def rightKanLift {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) {Φ : VGrpPow V Y}
    {Ψ : VGrpPow V X} (α : (precompVGrpPow h).obj Φ ⟶ Ψ) :
    Φ ⟶ (rightKanVGrpPow h).obj Ψ :=
  (rightKanUnit h).app Φ ≫ (rightKanVGrpPow h).map α

lemma rightKanLift_apply {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) {Φ : VGrpPow V Y}
    {Ψ : VGrpPow V X} (α : (precompVGrpPow h).obj Φ ⟶ Ψ) (s : VGrpPow.carrierObj Φ) (y : Y) :
    (VGrpPow.homApp (rightKanLift h α) s).toFun y =
      VGrpPow.homApp α (VGrpPow.actHom Φ y s) := rfl

/-- Universal property of `(rightKanVGrpPow h, rightKanCounit h)`: for every `Φ : VGrpPow V Y` and
`α : (precompVGrpPow h).obj Φ ⟶ Ψ`, `rightKanLift h α` is the unique morphism
`β : Φ ⟶ (rightKanVGrpPow h).obj Ψ` satisfying
`(precompVGrpPow h).map β ≫ (rightKanCounit h).app Ψ = α`. -/
theorem rightKanUniversal {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Φ : VGrpPow V Y)
    (Ψ : VGrpPow V X) (α : (precompVGrpPow h).obj Φ ⟶ Ψ) :
    ((precompVGrpPow h).map (rightKanLift h α) ≫ (rightKanCounit h).app Ψ = α) ∧
      ∀ β : Φ ⟶ (rightKanVGrpPow h).obj Ψ,
        (precompVGrpPow h).map β ≫ (rightKanCounit h).app Ψ = α → β = rightKanLift h α := by
  refine ⟨?_, fun β hβ ↦ ?_⟩
  · refine VGrpPow.hom_ext ?_
    rw [VGrpPow.homApp_comp]
    refine VGroupCat.hom_ext fun s ↦ ?_
    let s0 : VGrpPow.carrierObj Φ := s
    change VGrpPow.homApp α (VGrpPow.actHom Φ 1 s0) = VGrpPow.homApp α s0
    exact congrArg (VGrpPow.homApp α) (VGrpPow.actHom_one_apply Φ s0)
  · refine VGrpPow.hom_ext (VGroupCat.hom_ext fun s ↦ RightKanCarrier.ext fun y ↦ ?_)
    have hcomm := VGrpPow.homApp_comm_apply β y s
    have heval1 := congrArg (fun u : RightKanObj h Ψ ↦ u.toFun 1) hcomm
    have hβ1 (t : VGrpPow.carrierObj Φ) :
        (VGrpPow.homApp β t).toFun 1 = VGrpPow.homApp α t :=
      congrArg (fun m : (precompVGrpPow h).obj Φ ⟶ Ψ ↦ VGrpPow.homApp m t) hβ
    change (VGrpPow.homApp β s).toFun y = VGrpPow.homApp α (VGrpPow.actHom Φ y s)
    have hrhs : (VGrpPow.actHom ((rightKanVGrpPow h).obj Ψ) y (VGrpPow.homApp β s)).toFun 1 =
        (VGrpPow.homApp β s).toFun y := by
      change (VGrpPow.homApp β s).toFun (1 * y) = (VGrpPow.homApp β s).toFun y
      rw [one_mul]
    rw [← hrhs, ← heval1, hβ1]

/-- Adjunction `L_h ⊣ R_h` between enriched precomposition `precompVGrpPow h` and right Kan
extension `rightKanVGrpPow h`. -/
noncomputable def precompRightKanAdj {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    precompVGrpPow h ⊣ rightKanVGrpPow h :=
  Adjunction.mkOfUnitCounit
    { unit := rightKanUnit h
      counit := rightKanCounit h
      left_triangle := NatTrans.ext (funext fun Φ ↦ VGrpPow.hom_ext (by
        change VGrpPow.homApp ((precompVGrpPow h).map ((rightKanUnit h).app Φ) ≫
            𝟙 _ ≫ (rightKanCounit h).app ((precompVGrpPow h).obj Φ)) =
          𝟙 (VGrpPow.carrierObj ((precompVGrpPow h).obj Φ))
        rw [Category.id_comp, VGrpPow.homApp_comp]
        exact VGroupCat.hom_ext fun s ↦ VGrpPow.actHom_one_apply Φ s))
      right_triangle := NatTrans.ext (funext fun Ψ ↦ VGrpPow.hom_ext (by
        change VGrpPow.homApp ((rightKanUnit h).app ((rightKanVGrpPow h).obj Ψ) ≫
            𝟙 _ ≫ (rightKanVGrpPow h).map ((rightKanCounit h).app Ψ)) =
          𝟙 (VGrpPow.carrierObj ((rightKanVGrpPow h).obj Ψ))
        rw [Category.id_comp, VGrpPow.homApp_comp]
        exact VGroupCat.hom_ext fun u ↦ RightKanCarrier.ext fun y ↦ by
          let u0 : RightKanCarrier h Ψ := u
          change u0 (1 * y) = u0 y
          rw [one_mul])) }

/-- Explicit right adjoint `S-Pt_X(VGrp) ⥤ S-Pt_Y(VGrp)` to pullback change of base
`SPtCat.pullback (productPointClass V) h` transported across `sPtEquivVGrpPow`. -/
noncomputable def sPtRightAdjoint {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    SPtCat (productPointClass V) X ⥤ SPtCat (productPointClass V) Y :=
  (sPtEquivVGrpPow X).functor ⋙ rightKanVGrpPow h ⋙ (sPtEquivVGrpPow Y).inverse

/-- Adjunction `SPtCat.pullback (productPointClass V) h ⊣ sPtRightAdjoint h` in `VGroupCat V`
over a cartesian quantale `V`. -/
noncomputable def sPtPullbackAdj {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    SPtCat.pullback (productPointClass V) h ⊣ sPtRightAdjoint h := by
  let eX := sPtEquivVGrpPow X
  let eY := sPtEquivVGrpPow Y
  let adjComp :
      (eY.functor ⋙ precompVGrpPow h) ⋙ eX.inverse ⊣
        eX.functor ⋙ rightKanVGrpPow h ⋙ eY.inverse :=
    ((eY.toAdjunction.comp (precompRightKanAdj h)).comp eX.symm.toAdjunction).ofNatIsoRight
      (Functor.associator _ _ _).symm
  let isoLeft : (eY.functor ⋙ precompVGrpPow h) ⋙ eX.inverse ≅
      SPtCat.pullback (productPointClass V) h :=
    Functor.isoWhiskerRight (sPtPullbackCommPrecomp h).symm eX.inverse ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (SPtCat.pullback (productPointClass V) h) eX.unitIso.symm ≪≫
      Functor.rightUnitor _
  exact adjComp.ofNatIsoLeft isoLeft

/-- If the quantale `V` is cartesian, then `VGroupCat V` is $S$-locally algebraically cartesian
closed ($S$-LACC) with respect to the class `S = productPointClass V` of points underlying the
product `V`-category structure. -/
theorem isSLACC_VGroupCat :
    IsSLACC (VGroupCat.{w, u} V) (productPointClass V) :=
  (isSLACC_iff _ _).mpr
    ⟨isSProtomodular_VGroupCat, fun _ _ h ↦ ⟨sPtRightAdjoint h, ⟨sPtPullbackAdj h⟩⟩⟩

/-! ### Symmetric `V`-Groups (`VGp_SLacc_submitted.tex`, Section 4 L311 & Section 5 L356) -/

/-- Over a cartesian quantale `V`, every point `P : PtCat B` in `VGroupCat V` whose total object
`P.obj` is symmetric (`IsSymmetricVCat V P.obj`) belongs to `productPointClass V`. -/
theorem productPointClass_mem_of_isSymmetricVCat {B : VGroupCat.{w, u} V} (P : PtCat B)
    (hsym : IsSymmetricVCat V P.obj) :
    (productPointClass V).mem P := by
  have hsym' := (isSymmetricVCat_iff V P.obj).mp hsym
  rw [productPointClass_mem_iff]
  intro a a'
  have hsec : (a ⟶[V] a') ≤ ((P.s (P.p a))⁻¹ ⟶[V] (P.s (P.p a'))⁻¹) := by
    rw [IsVGroup.inv_eHom_inv, hsym' (P.s (P.p a')) (P.s (P.p a))]
    exact (VGroupCat.map_le P.p a a').trans (VGroupCat.map_le P.s _ _)
  calc (a ⟶[V] a')
    _ = (a ⟶[V] a') * (a ⟶[V] a') := (IsCartesianQuantale.mul_idem _).symm
    _ ≤ (a ⟶[V] a') * ((P.s (P.p a))⁻¹ ⟶[V] (P.s (P.p a'))⁻¹) :=
        mul_le_mul_left' hsec _
    _ ≤ ((a * (P.s (P.p a))⁻¹) ⟶[V] (a' * (P.s (P.p a'))⁻¹)) :=
        IsVGroup.mul_functor _ _ _ _

/-- If `X : VGroupCat V'` is symmetric, then its actor `VAutObj X` is also symmetric. -/
lemma isSymmetricVCat_vAutObj {V' : Type w} [CommMonoid V'] [CompleteLattice V'] [IsQuantale V']
    (X : VGroupCat.{w, u} V') (hsym : IsSymmetricVCat V' X) :
    IsSymmetricVCat V' (VAutObj X) := by
  have hsym' := (isSymmetricVCat_iff V' X).mp hsym
  rw [isSymmetricVCat_iff]
  intro f g
  rw [vAutObj_eHom, vAutObj_eHom]
  exact iInf_congr fun _ ↦ hsym' _ _

/-- If `Ψ(*)` is a symmetric `V`-group, then `(R_h Ψ)(*) = RightKanObj h Ψ` is also symmetric. -/
lemma isSymmetricVCat_rightKanObj {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) (Ψ : VGrpPow V X)
    (hsym : IsSymmetricVCat V (VGrpPow.carrierObj Ψ)) :
    IsSymmetricVCat V (RightKanObj h Ψ) := by
  have hsym' := (isSymmetricVCat_iff V (VGrpPow.carrierObj Ψ)).mp hsym
  rw [isSymmetricVCat_iff]
  intro u v
  rw [rightKanObj_eHom, rightKanObj_eHom]
  exact iInf_congr fun _ ↦ hsym' _ _

end RightKanAndSLACC

/-! ### Non-Abelian, Non-Symmetric Intended-Domain Witness (`V = OfFrame Bool`) -/

section IntendedDomainWitness

private lemma ofFrameBool_nontrivial : Nontrivial (OfFrame Bool) :=
  OfFrame.equiv.nontrivial

/-- Characterization `(x ⟶[OfFrame Bool] y) = ⊤ ↔ x ≤ y` on `vGroupCatBoolInt = (ℤ, +, ≤)`. -/
lemma vGroupCatBoolInt_eHom_eq_top_iff (x y : vGroupCatBoolInt) :
    (x ⟶[OfFrame Bool] y) = ⊤ ↔
      (Multiplicative.toAdd (α := ℤ) x : ℤ) ≤ (Multiplicative.toAdd (α := ℤ) y : ℤ) := by
  have := ofFrameBool_nontrivial
  let x0 : Multiplicative ℤ := x
  let y0 : Multiplicative ℤ := y
  let hdec := Classical.propDecidable (x0 ≤ y0)
  have hdef : (x ⟶[OfFrame Bool] y) = @ite (OfFrame Bool) (x0 ≤ y0) hdec ⊤ ⊥ := rfl
  rw [hdef]
  split_ifs with hxy
  · exact iff_of_true rfl hxy
  · exact iff_of_false top_ne_bot.symm hxy

/-- Characterization `(x ⟶[OfFrame Bool] y) = ⊥ ↔ y < x` on `vGroupCatBoolInt = (ℤ, +, ≤)`. -/
lemma vGroupCatBoolInt_eHom_eq_bot_iff (x y : vGroupCatBoolInt) :
    (x ⟶[OfFrame Bool] y) = ⊥ ↔
      (Multiplicative.toAdd (α := ℤ) y : ℤ) < (Multiplicative.toAdd (α := ℤ) x : ℤ) := by
  have := ofFrameBool_nontrivial
  let x0 : Multiplicative ℤ := x
  let y0 : Multiplicative ℤ := y
  let hdec := Classical.propDecidable (x0 ≤ y0)
  have hdef : (x ⟶[OfFrame Bool] y) = @ite (OfFrame Bool) (x0 ≤ y0) hdec ⊤ ⊥ := rfl
  rw [hdef]
  split_ifs with hxy
  · exact iff_of_false top_ne_bot (not_lt.mpr hxy)
  · exact iff_of_true rfl (lt_of_not_ge hxy)

/-- `vGroupCatBoolInt` is a non-symmetric `V`-group over `OfFrame Bool`. -/
lemma not_isSymmetricVCat_vGroupCatBoolInt :
    ¬ IsSymmetricVCat (OfFrame Bool) vGroupCatBoolInt := by
  have := ofFrameBool_nontrivial
  intro hsym
  have hsym' := (isSymmetricVCat_iff (OfFrame Bool) vGroupCatBoolInt).mp hsym
  let z₀ : vGroupCatBoolInt := (1 : Multiplicative ℤ)
  let z₁ : vGroupCatBoolInt := Multiplicative.ofAdd (1 : ℤ)
  have h01 : (z₀ ⟶[OfFrame Bool] z₁) = ⊤ :=
    (vGroupCatBoolInt_eHom_eq_top_iff z₀ z₁).mpr (by decide)
  have h10 : (z₁ ⟶[OfFrame Bool] z₀) = ⊥ :=
    (vGroupCatBoolInt_eHom_eq_bot_iff z₁ z₀).mpr (by decide)
  have heq := hsym' z₀ z₁
  rw [h01, h10] at heq
  exact top_ne_bot heq

/-- Two-dimensional preordered group `ℤ × ℤ` in `VGroupCat (OfFrame Bool)` with componentwise
order. -/
noncomputable abbrev boolIntPairObj : VGroupCat (OfFrame Bool) :=
  VGroupCat.prodObj vGroupCatBoolInt vGroupCatBoolInt

/-- Coordinate-swapping `VAut` automorphism `(a, b) ↦ (b, a)` of `boolIntPairObj`. -/
@[expose]
noncomputable def boolIntPairSwapVAut : VAut (OfFrame Bool) boolIntPairObj where
  toMulAut :=
    { toFun p := ⟨p.snd, p.fst⟩
      invFun p := ⟨p.snd, p.fst⟩
      left_inv _ := VGroupCat.ProdCarrier.ext rfl rfl
      right_inv _ := VGroupCat.ProdCarrier.ext rfl rfl
      map_mul' _ _ := VGroupCat.ProdCarrier.ext rfl rfl }
  map_eHom_eq' _ _ := inf_comm _ _

private noncomputable def boolIntPairAction : VAutObj boolIntPairObj →* MulAut boolIntPairObj :=
  (VAut.toMulAutHom (OfFrame Bool) boolIntPairObj).comp
    (VAutObj.equiv boolIntPairObj).toMonoidHom

private lemma boolIntPairAction_bar :
    ∀ x₁ x₂ : boolIntPairObj, ∀ y₁ y₂ : VAutObj boolIntPairObj,
      (x₁ ⟶[OfFrame Bool] x₂) * (y₁ ⟶[OfFrame Bool] y₂) ≤
        (boolIntPairAction y₁ x₁ ⟶[OfFrame Bool] boolIntPairAction y₂ x₂) *
          (y₁ ⟶[OfFrame Bool] y₂) :=
  ((prop_action_rep boolIntPairObj (VAutObj boolIntPairObj)
    (isIdempotentVCat_of_isCartesianQuantale (VAutObj boolIntPairObj))
    boolIntPairAction).2).mpr ⟨𝟙 (VAutObj boolIntPairObj), fun _ ↦ rfl⟩

/-- Universal product-structure split-extension point
`boolIntPairObj ⋊ VAutObj boolIntPairObj ⟶ VAutObj boolIntPairObj` in
`SPtCat (productPointClass (OfFrame Bool)) (VAutObj boolIntPairObj)`. -/
noncomputable def nonAbelianNonSymSPt :
    SPtCat (productPointClass (OfFrame Bool)) (VAutObj boolIntPairObj) :=
  let E := tensorSemidirectSplitExt boolIntPairObj (VAutObj boolIntPairObj)
    boolIntPairAction boolIntPairAction_bar
  SPtCat.mk (productPointClass (OfFrame Bool)) E.toPtCat (by
    rw [productPointClass_mem_iff]
    intro p q
    let p0 : boolIntPairObj ⋊[boolIntPairAction] VAutObj boolIntPairObj := p
    let q0 : boolIntPairObj ⋊[boolIntPairAction] VAutObj boolIntPairObj := q
    have hdecomp (r : boolIntPairObj ⋊[boolIntPairAction] VAutObj boolIntPairObj) :
        r * (SemidirectProduct.inr r.right)⁻¹ = SemidirectProduct.inl r.left := by
      have hr : SemidirectProduct.inl r.left * SemidirectProduct.inr r.right = r := by
        ext <;> simp
      calc r * (SemidirectProduct.inr r.right)⁻¹
        _ = (SemidirectProduct.inl r.left * SemidirectProduct.inr r.right) *
            (SemidirectProduct.inr r.right)⁻¹ := by rw [hr]
        _ = SemidirectProduct.inl r.left := mul_inv_cancel_right _ _
    have hp : (p * (E.β (E.α p))⁻¹ : E.A) = SemidirectProduct.inl p0.left := hdecomp p0
    have hq : (q * (E.β (E.α q))⁻¹ : E.A) = SemidirectProduct.inl q0.left := hdecomp q0
    rw [hp, hq]
    change (p0.left ⟶[OfFrame Bool] q0.left) * (p0.right ⟶[OfFrame Bool] q0.right) ≤
      (p0.left ⟶[OfFrame Bool] q0.left) *
        ((1 : VAutObj boolIntPairObj) ⟶[OfFrame Bool] 1)
    calc (p0.left ⟶[OfFrame Bool] q0.left) * (p0.right ⟶[OfFrame Bool] q0.right)
      _ ≤ (p0.left ⟶[OfFrame Bool] q0.left) := mul_le_left _ _
      _ = (p0.left ⟶[OfFrame Bool] q0.left) * 1 := (mul_one _).symm
      _ ≤ (p0.left ⟶[OfFrame Bool] q0.left) *
            ((1 : VAutObj boolIntPairObj) ⟶[OfFrame Bool] 1) :=
          mul_le_mul_left' (eHom_refl _) _)

/-- The total `V`-group of `nonAbelianNonSymSPt` is genuinely non-abelian. -/
theorem nonAbelianNonSymSPt_noncomm :
    ∃ p q : nonAbelianNonSymSPt.obj.obj, p * q ≠ q * p := by
  let x₀ : boolIntPairObj := ⟨Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)⟩
  let σ : VAutObj boolIntPairObj :=
    (VAutObj.equiv boolIntPairObj).symm boolIntPairSwapVAut
  let p0 : boolIntPairObj ⋊[boolIntPairAction] VAutObj boolIntPairObj :=
    SemidirectProduct.inr σ
  let q0 : boolIntPairObj ⋊[boolIntPairAction] VAutObj boolIntPairObj :=
    SemidirectProduct.inl x₀
  refine ⟨p0, q0, fun hcomm ↦ ?_⟩
  have hleft : (p0 * q0).left = (q0 * p0).left :=
    congrArg SemidirectProduct.left hcomm
  have hpq : (p0 * q0).left = ⟨(1 : vGroupCatBoolInt), Multiplicative.ofAdd (1 : ℤ)⟩ := by
    rw [SemidirectProduct.mul_left]
    exact one_mul _
  have hqp : (q0 * p0).left = x₀ := by
    rw [SemidirectProduct.mul_left]
    change x₀ * boolIntPairAction 1 1 = x₀
    rw [map_one, mul_one]
  rw [hpq, hqp] at hleft
  have hfst : (1 : Multiplicative ℤ) = Multiplicative.ofAdd (1 : ℤ) :=
    congrArg VGroupCat.ProdCarrier.fst hleft
  have h01 : (0 : ℤ) = 1 := congrArg (Multiplicative.toAdd (α := ℤ)) hfst
  omega

/-- The total `V`-group of `nonAbelianNonSymSPt` is genuinely non-symmetric, confirming that all
main theorems (`isSProtomodular_VGroupCat`, `isSActionRepresentable_VGroupCat`,
`isSLACC_VGroupCat`) inhabit non-abelian, non-symmetric `V`-groups outside `VGrp_sym`. -/
theorem nonAbelianNonSymSPt_not_isSymmetricVCat :
    ¬ IsSymmetricVCat (OfFrame Bool) nonAbelianNonSymSPt.obj.obj := by
  have := ofFrameBool_nontrivial
  intro hsym
  have hsym' := (isSymmetricVCat_iff (OfFrame Bool) nonAbelianNonSymSPt.obj.obj).mp hsym
  let x₀ : boolIntPairObj := ⟨(1 : Multiplicative ℤ), (1 : Multiplicative ℤ)⟩
  let x₁ : boolIntPairObj := ⟨Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)⟩
  let p₀ : nonAbelianNonSymSPt.obj.obj :=
    (SemidirectProduct.inl x₀ : boolIntPairObj ⋊[boolIntPairAction] VAutObj boolIntPairObj)
  let p₁ : nonAbelianNonSymSPt.obj.obj :=
    (SemidirectProduct.inl x₁ : boolIntPairObj ⋊[boolIntPairAction] VAutObj boolIntPairObj)
  have h01 : (p₀ ⟶[OfFrame Bool] p₁) = ⊤ := by
    change (x₀ ⟶[OfFrame Bool] x₁) *
        ((1 : VAutObj boolIntPairObj) ⟶[OfFrame Bool] (1 : VAutObj boolIntPairObj)) = ⊤
    have hx : (x₀ ⟶[OfFrame Bool] x₁) = ⊤ := by
      rw [VGroupCat.prodObj_eHom]
      have h1 : (VGroupCat.prodFst vGroupCatBoolInt vGroupCatBoolInt x₀ ⟶[OfFrame Bool]
          VGroupCat.prodFst vGroupCatBoolInt vGroupCatBoolInt x₁) = ⊤ :=
        (vGroupCatBoolInt_eHom_eq_top_iff _ _).mpr (by decide)
      have h2 : (VGroupCat.prodSnd vGroupCatBoolInt vGroupCatBoolInt x₀ ⟶[OfFrame Bool]
          VGroupCat.prodSnd vGroupCatBoolInt vGroupCatBoolInt x₁) = ⊤ :=
        (vGroupCatBoolInt_eHom_eq_top_iff _ _).mpr (by decide)
      rw [h1, h2, top_inf_eq]
    have hy : ((1 : VAutObj boolIntPairObj) ⟶[OfFrame Bool] (1 : VAutObj boolIntPairObj)) = ⊤ :=
      top_unique (by rw [← one_eq_top]; exact eHom_refl _)
    rw [hx, hy, top_mul]
  have h10 : (p₁ ⟶[OfFrame Bool] p₀) = ⊥ := by
    change (x₁ ⟶[OfFrame Bool] x₀) *
        ((1 : VAutObj boolIntPairObj) ⟶[OfFrame Bool] (1 : VAutObj boolIntPairObj)) = ⊥
    have hx : (x₁ ⟶[OfFrame Bool] x₀) = ⊥ := by
      rw [VGroupCat.prodObj_eHom]
      have h1 : (VGroupCat.prodFst vGroupCatBoolInt vGroupCatBoolInt x₁ ⟶[OfFrame Bool]
          VGroupCat.prodFst vGroupCatBoolInt vGroupCatBoolInt x₀) = ⊥ :=
        (vGroupCatBoolInt_eHom_eq_bot_iff _ _).mpr (by decide)
      rw [h1, bot_inf_eq]
    rw [hx]
    exact le_bot_iff.mp (mul_le_left _ _)
  have heq := hsym' p₀ p₁
  rw [h01, h10] at heq
  exact top_ne_bot heq

end IntendedDomainWitness

end Papers.arxiv_2602_09241
