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

public import Papers.arxiv_2602_09241.EnrichedFunctors

/-!
# Equivalence Between `S-Pt_Y(VGrp)` and `VGrp^Y`

This module establishes the categorical equivalence
`sPtEquivVGrpPow Y : SPtCat (productPointClass V) Y ≌ VGrpPow V Y` (Section 5, L332 of
Clementino--Montoli, *Algebraic exponentiation and action representability for $V$-groups*,
`arXiv:2602.09241v1`) over any cartesian quantale `V`, together with the natural isomorphism
`sPtPullbackCommPrecomp h` intertwining pullback change of base
`SPtCat.pullback (productPointClass V) h` with enriched precomposition `precompVGrpPow h`
(Section 5, L332--336).

## Main declarations

- `Papers.arxiv_2602_09241.sPtToVGrpPow`, `Papers.arxiv_2602_09241.vGrpPowToSPt`,
  `Papers.arxiv_2602_09241.sPtEquivVGrpPow`: mutually quasi-inverse functors and equivalence
  between `S-Pt_Y(VGrp)` and `VGrp^Y`.
- `Papers.arxiv_2602_09241.sPtPullbackCommPrecomp`: natural isomorphism intertwining `h*` and
  `L_h`.

## Source correspondence

- `VGp_SLacc_submitted.tex`, Section 5, L319--324 and L332--336.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_09241

open CategoryTheory CategoryTheory.Limits MonoidalCategory MultiplicativeLattice ZeroObject
open scoped Papers.arxiv_2602_09241.QuantaleMonoidal
open scoped Papers.arxiv_2602_09241.VCatCartesianMonoidal

universe w u

section SPtEquivalence

variable {V : Type w} [CommMonoid V] [CompleteLattice V] [IsQuantale V] [IsCartesianQuantale V]

private lemma sPtConj_mem_ker {Y : VGroupCat.{w, u} V} (P : SPtCat (productPointClass V) Y)
    (y : Y) (x : VGroupCat.kernelObj P.obj.p) :
    P.obj.s y * x.1 * (P.obj.s y)⁻¹ ∈ P.obj.p.toMonoidHom.ker := by
  have hy : P.obj.p (P.obj.s y) = y := congrArg (fun m : Y ⟶ Y ↦ m y) P.obj.sec
  have hx : P.obj.p x.1 = 1 := x.2
  change P.obj.p (P.obj.s y * x.1 * (P.obj.s y)⁻¹) = 1
  rw [map_mul, map_mul, map_inv, hy, hx, mul_one, mul_inv_cancel]

/-- Conjugation `x ↦ P.s y * x * (P.s y)⁻¹` on `kernelObj P.p` as a `VAut` automorphism. -/
private def sPtConjVAut {Y : VGroupCat.{w, u} V} (P : SPtCat (productPointClass V) Y) (y : Y) :
    VAut V (VGroupCat.kernelObj P.obj.p) where
  toMulAut :=
    { toFun x := ⟨P.obj.s y * x.1 * (P.obj.s y)⁻¹, sPtConj_mem_ker P y x⟩
      invFun x := ⟨P.obj.s y⁻¹ * x.1 * (P.obj.s y⁻¹)⁻¹, sPtConj_mem_ker P y⁻¹ x⟩
      left_inv x := Subtype.ext (by
        change P.obj.s y⁻¹ * (P.obj.s y * x.1 * (P.obj.s y)⁻¹) * (P.obj.s y⁻¹)⁻¹ = x.1
        rw [map_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul,
          inv_mul_cancel_right])
      right_inv x := Subtype.ext (by
        change P.obj.s y * (P.obj.s y⁻¹ * x.1 * (P.obj.s y⁻¹)⁻¹) * (P.obj.s y)⁻¹ = x.1
        rw [map_inv, inv_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
          mul_inv_cancel_right])
      map_mul' a b := Subtype.ext (by
        change P.obj.s y * (a.1 * b.1) * (P.obj.s y)⁻¹ =
          (P.obj.s y * a.1 * (P.obj.s y)⁻¹) * (P.obj.s y * b.1 * (P.obj.s y)⁻¹)
        simp only [mul_assoc, inv_mul_cancel_left]) }
  map_eHom_eq' x x' := IsVGroup.conj_eq (V := V) (P.obj.s y) x.1 x'.1

/-- Conjugation action `Y ⟶ VAutObj (kernelObj P.p)` induced by
`P : SPtCat (productPointClass V) Y`. -/
private def sPtConjHom {Y : VGroupCat.{w, u} V} (P : SPtCat (productPointClass V) Y) :
    Y ⟶ VAutObj (VGroupCat.kernelObj P.obj.p) where
  toMonoidHom :=
    { toFun y := (VAutObj.equiv (VGroupCat.kernelObj P.obj.p)).symm (sPtConjVAut P y)
      map_one' := VAutObj.ext fun x ↦ Subtype.ext (by
        change P.obj.s 1 * x.1 * (P.obj.s 1)⁻¹ = x.1
        rw [map_one, one_mul, inv_one, mul_one])
      map_mul' y₁ y₂ := VAutObj.ext fun x ↦ Subtype.ext (by
        change P.obj.s (y₁ * y₂) * x.1 * (P.obj.s (y₁ * y₂))⁻¹ =
          P.obj.s y₁ * (P.obj.s y₂ * x.1 * (P.obj.s y₂)⁻¹) * (P.obj.s y₁)⁻¹
        rw [map_mul, mul_inv_rev]
        simp only [mul_assoc]) }
  map_le' y₁ y₂ := by
    rw [vAutObj_eHom]
    refine le_iInf fun x ↦ ?_
    let a := P.obj.s y₁ * x.1
    let a' := P.obj.s y₂ * x.1
    have hx : P.obj.p x.1 = 1 := x.2
    have hpa : P.obj.p a = y₁ := by
      have hy₁ : P.obj.p (P.obj.s y₁) = y₁ := congrArg (fun m : Y ⟶ Y ↦ m y₁) P.obj.sec
      rw [map_mul, hy₁, hx, mul_one]
    have hpa' : P.obj.p a' = y₂ := by
      have hy₂ : P.obj.p (P.obj.s y₂) = y₂ := congrArg (fun m : Y ⟶ Y ↦ m y₂) P.obj.sec
      rw [map_mul, hy₂, hx, mul_one]
    have hmem : (a ⟶[V] a') ≤
        ((a * (P.obj.s (P.obj.p a))⁻¹) ⟶[V] (a' * (P.obj.s (P.obj.p a'))⁻¹)) :=
      (productPointClass_mem_iff P.obj).mp P.property a a'
    rw [hpa, hpa'] at hmem
    calc (y₁ ⟶[V] y₂)
      _ = (y₁ ⟶[V] y₂) * 1 := (mul_one _).symm
      _ ≤ (P.obj.s y₁ ⟶[V] P.obj.s y₂) * (x.1 ⟶[V] x.1) :=
          mul_le_mul' (VGroupCat.map_le P.obj.s y₁ y₂) (eHom_refl x.1)
      _ ≤ (a ⟶[V] a') := IsVGroup.mul_functor _ _ _ _
      _ ≤ ((P.obj.s y₁ * x.1 * (P.obj.s y₁)⁻¹) ⟶[V] (P.obj.s y₂ * x.1 * (P.obj.s y₂)⁻¹)) := hmem

private def sPtKerMap {Y : VGroupCat.{w, u} V} {P Q : SPtCat (productPointClass V) Y}
    (f : P ⟶ Q) : VGroupCat.kernelObj P.obj.p ⟶ VGroupCat.kernelObj Q.obj.p where
  toMonoidHom :=
    { toFun x := ⟨f.hom.hom x.1, by
        have hwp : Q.obj.p (f.hom.hom x.1) = P.obj.p x.1 :=
          congrArg (fun m ↦ m x.1) f.hom.w_p
        change Q.obj.p (f.hom.hom x.1) = 1
        exact hwp.trans x.2⟩
      map_one' := Subtype.ext (map_one f.hom.hom)
      map_mul' a b := Subtype.ext (map_mul f.hom.hom a.1 b.1) }
  map_le' x x' := VGroupCat.map_le f.hom.hom x.1 x'.1

/-- Forward functor `S-Pt_Y(VGrp) ⥤ VGrp^Y` sending a product-structure point `P` to its kernel
equipped with the conjugation `Y`-action. -/
noncomputable def sPtToVGrpPow (Y : VGroupCat.{w, u} V) :
    SPtCat (productPointClass V) Y ⥤ VGrpPow V Y where
  obj P := VGrpPow.ofVAutHom (sPtConjHom P)
  map {P Q} f := VGrpPow.homMk
    (Φ := VGrpPow.ofVAutHom (sPtConjHom P))
    (Ψ := VGrpPow.ofVAutHom (sPtConjHom Q))
    (sPtKerMap f) fun y ↦ VGroupCat.hom_ext fun x ↦ Subtype.ext (by
      have hws : f.hom.hom (P.obj.s y) = Q.obj.s y :=
        congrArg (fun m : Y ⟶ Q.obj.obj ↦ m y) f.hom.w_s
      change f.hom.hom (P.obj.s y * x.1 * (P.obj.s y)⁻¹) =
        Q.obj.s y * f.hom.hom x.1 * (Q.obj.s y)⁻¹
      rw [map_mul, map_mul, map_inv, hws])
  map_id _ := VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ Subtype.ext rfl)
  map_comp _ _ := VGrpPow.hom_ext (VGroupCat.hom_ext fun _ ↦ Subtype.ext rfl)

private def vGrpPowMulAutHom {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    Y →* MulAut (VGrpPow.carrierObj Φ) :=
  (VAut.toMulAutHom V (VGrpPow.carrierObj Φ)).comp
    ((VAutObj.equiv (VGrpPow.carrierObj Φ)).toMonoidHom.comp (VGrpPow.toVAutHom Φ).toMonoidHom)

private lemma vGrpPowSemidirect_isVGroup {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    @IsVGroup V _ _ _ ((VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y) _
      (tensorSemidirectEnrichedCategory (V := V) (vGrpPowMulAutHom Φ)) := by
  have hbar : ∀ x₁ x₂ : VGrpPow.carrierObj Φ, ∀ y₁ y₂ : Y,
      (x₁ ⟶[V] x₂) * (y₁ ⟶[V] y₂) ≤
        (vGrpPowMulAutHom Φ y₁ x₁ ⟶[V] vGrpPowMulAutHom Φ y₂ x₂) * (y₁ ⟶[V] y₂) :=
    ((prop_action_rep (VGrpPow.carrierObj Φ) Y (isIdempotentVCat_of_isCartesianQuantale Y)
      (vGrpPowMulAutHom Φ)).2).mpr ⟨VGrpPow.toVAutHom Φ, fun _ ↦ rfl⟩
  exact (cm_theorem_7_2 (VGrpPow.carrierObj Φ) Y (vGrpPowMulAutHom Φ)).mpr hbar

private def vGrpPowSemidirectObj {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    VGroupCat.{w, u} V :=
  @VGroupCat.mk V _ _ _ ((VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y) inferInstance
    (tensorSemidirectEnrichedCategory (V := V) (vGrpPowMulAutHom Φ))
    (vGrpPowSemidirect_isVGroup Φ)

private def vGrpPowPtCat {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) : PtCat Y where
  obj := vGrpPowSemidirectObj Φ
  p := ⟨SemidirectProduct.rightHom, fun p₁ p₂ ↦ mul_le_right (p₁.left ⟶[V] p₂.left) _⟩
  s := ⟨SemidirectProduct.inr, fun y₁ y₂ ↦ by
    change (y₁ ⟶[V] y₂) ≤ (1 ⟶[V] (1 : VGrpPow.carrierObj Φ)) * (y₁ ⟶[V] y₂)
    calc (y₁ ⟶[V] y₂) = 1 * (y₁ ⟶[V] y₂) := (one_mul _).symm
      _ ≤ (1 ⟶[V] (1 : VGrpPow.carrierObj Φ)) * (y₁ ⟶[V] y₂) :=
          mul_le_mul_right' (eHom_refl (1 : VGrpPow.carrierObj Φ)) _⟩
  sec := VGroupCat.hom_ext fun _ ↦ rfl

private lemma vGrpPowPtCat_mem {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    (productPointClass V).mem (vGrpPowPtCat Φ) := by
  intro p q
  let p0 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y := p
  let q0 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y := q
  have hdecomp (r : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y) :
      r * (SemidirectProduct.inr r.right)⁻¹ = SemidirectProduct.inl r.left := by
    have hr : SemidirectProduct.inl r.left * SemidirectProduct.inr r.right = r := by
      ext <;> simp
    calc r * (SemidirectProduct.inr r.right)⁻¹
      _ = (SemidirectProduct.inl r.left * SemidirectProduct.inr r.right) *
          (SemidirectProduct.inr r.right)⁻¹ := by rw [hr]
      _ = SemidirectProduct.inl r.left := mul_inv_cancel_right _ _
  have hp : (p * ((vGrpPowPtCat Φ).s ((vGrpPowPtCat Φ).p p))⁻¹ : vGrpPowSemidirectObj Φ) =
      (SemidirectProduct.inl p0.left : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y) :=
    hdecomp p0
  have hq : (q * ((vGrpPowPtCat Φ).s ((vGrpPowPtCat Φ).p q))⁻¹ : vGrpPowSemidirectObj Φ) =
      (SemidirectProduct.inl q0.left : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y) :=
    hdecomp q0
  rw [hp, hq]
  change (p0.left ⟶[V] q0.left) * (p0.right ⟶[V] q0.right) ≤
    (p0.left ⟶[V] q0.left) * (1 ⟶[V] (1 : Y))
  calc (p0.left ⟶[V] q0.left) * (p0.right ⟶[V] q0.right)
    _ ≤ (p0.left ⟶[V] q0.left) := mul_le_left _ _
    _ = (p0.left ⟶[V] q0.left) * 1 := (mul_one _).symm
    _ ≤ (p0.left ⟶[V] q0.left) * (1 ⟶[V] (1 : Y)) := mul_le_mul_left' (eHom_refl (1 : Y)) _

private noncomputable def vGrpPowSemiMap {Y : VGroupCat.{w, u} V} {Φ Ψ : VGrpPow V Y}
    (α : Φ ⟶ Ψ) : vGrpPowSemidirectObj Φ ⟶ vGrpPowSemidirectObj Ψ where
  toMonoidHom := SemidirectProduct.map (VGrpPow.homApp α).toMonoidHom (MonoidHom.id Y)
    fun y ↦ MonoidHom.ext fun x ↦ VGrpPow.homApp_comm_apply α y x
  map_le' p q := mul_le_mul_right' (VGroupCat.map_le (VGrpPow.homApp α) p.left q.left) _

/-- Inverse functor `VGrp^Y ⥤ S-Pt_Y(VGrp)` sending `Φ : VGrpPow V Y` to the semidirect product
`Φ(*) ⋊ Y` equipped with the product `V`-category structure. -/
noncomputable def vGrpPowToSPt (Y : VGroupCat.{w, u} V) :
    VGrpPow V Y ⥤ SPtCat (productPointClass V) Y where
  obj Φ := SPtCat.mk (productPointClass V) (vGrpPowPtCat Φ) (vGrpPowPtCat_mem Φ)
  map α := ObjectProperty.homMk
    { hom := vGrpPowSemiMap α
      w_p := VGroupCat.hom_ext fun _ ↦ rfl
      w_s := VGroupCat.hom_ext fun _ ↦ SemidirectProduct.ext (map_one (VGrpPow.homApp α)) rfl }
  map_id Φ := ObjectProperty.hom_ext _ (PtCat.hom_ext (VGroupCat.hom_ext fun p ↦
    @SemidirectProduct.ext (VGrpPow.carrierObj Φ) Y _ _ (vGrpPowMulAutHom Φ)
      (vGrpPowSemiMap (𝟙 Φ) p) p rfl rfl))
  map_comp {_ _ Θ} α β := ObjectProperty.hom_ext _ (PtCat.hom_ext (VGroupCat.hom_ext fun p ↦
    @SemidirectProduct.ext (VGrpPow.carrierObj Θ) Y _ _ (vGrpPowMulAutHom Θ)
      (vGrpPowSemiMap (α ≫ β) p) (vGrpPowSemiMap β (vGrpPowSemiMap α p)) rfl rfl))

private lemma sPtUnitKer {Y : VGroupCat.{w, u} V} (P : SPtCat (productPointClass V) Y)
    (a : P.obj.obj) : a * (P.obj.s (P.obj.p a))⁻¹ ∈ P.obj.p.toMonoidHom.ker := by
  have hps : P.obj.p (P.obj.s (P.obj.p a)) = P.obj.p a :=
    congrArg (fun m : Y ⟶ Y ↦ m (P.obj.p a)) P.obj.sec
  change P.obj.p (a * (P.obj.s (P.obj.p a))⁻¹) = 1
  rw [map_mul, map_inv, hps, mul_inv_cancel]

private noncomputable def sPtUnitToSemi {Y : VGroupCat.{w, u} V}
    (P : SPtCat (productPointClass V) Y) :
    P.obj.obj ⟶ vGrpPowSemidirectObj ((sPtToVGrpPow Y).obj P) where
  toMonoidHom :=
    { toFun a := SemidirectProduct.mk
        (G := Y) (N := VGroupCat.kernelObj P.obj.p)
        (φ := vGrpPowMulAutHom ((sPtToVGrpPow Y).obj P))
        ⟨a * (P.obj.s (P.obj.p a))⁻¹, sPtUnitKer P a⟩ (P.obj.p a)
      map_one' := SemidirectProduct.ext
        (Subtype.ext (by
          change (1 : P.obj.obj) * (P.obj.s (P.obj.p 1))⁻¹ = 1
          rw [map_one, map_one, inv_one, mul_one]))
        (map_one P.obj.p)
      map_mul' a b := SemidirectProduct.ext
        (Subtype.ext (by
          change (a * b) * (P.obj.s (P.obj.p (a * b)))⁻¹ =
            (a * (P.obj.s (P.obj.p a))⁻¹) *
              (P.obj.s (P.obj.p a) * (b * (P.obj.s (P.obj.p b))⁻¹) *
                (P.obj.s (P.obj.p a))⁻¹)
          rw [map_mul, map_mul, mul_inv_rev]
          simp only [mul_assoc, inv_mul_cancel_left]))
        (map_mul P.obj.p a b) }
  map_le' a b := by
    change (a ⟶[V] b) ≤
      ((a * (P.obj.s (P.obj.p a))⁻¹) ⟶[V] (b * (P.obj.s (P.obj.p b))⁻¹)) *
        (P.obj.p a ⟶[V] P.obj.p b)
    rw [IsCartesianQuantale.mul_eq_inf]
    exact le_inf ((productPointClass_mem_iff P.obj).mp P.property a b)
      (VGroupCat.map_le P.obj.p a b)

private noncomputable def sPtUnitFromSemi {Y : VGroupCat.{w, u} V}
    (P : SPtCat (productPointClass V) Y) :
    vGrpPowSemidirectObj ((sPtToVGrpPow Y).obj P) ⟶ P.obj.obj where
  toMonoidHom := SemidirectProduct.lift (VGroupCat.kernelι P.obj.p).toMonoidHom
    P.obj.s.toMonoidHom fun _ ↦ MonoidHom.ext fun _ ↦ rfl
  map_le' p q :=
    (mul_le_mul_left' (VGroupCat.map_le P.obj.s p.right q.right) _).trans
      (IsVGroup.mul_functor p.left.1 q.left.1 (P.obj.s p.right) (P.obj.s q.right))

private noncomputable def sPtEquivUnitComp {Y : VGroupCat.{w, u} V}
    (P : SPtCat (productPointClass V) Y) :
    P ≅ (sPtToVGrpPow Y ⋙ vGrpPowToSPt Y).obj P :=
  let eDom : P.obj.obj ≅ vGrpPowSemidirectObj ((sPtToVGrpPow Y).obj P) :=
    { hom := sPtUnitToSemi P
      inv := sPtUnitFromSemi P
      hom_inv_id := VGroupCat.hom_ext fun a ↦ by
        change (a * (P.obj.s (P.obj.p a))⁻¹) * P.obj.s (P.obj.p a) = a
        exact inv_mul_cancel_right a _
      inv_hom_id := VGroupCat.hom_ext fun q ↦ by
        have hq : P.obj.p (q.left.1 * P.obj.s q.right) = q.right := by
          have hx : P.obj.p q.left.1 = 1 := q.left.2
          have hy : P.obj.p (P.obj.s q.right) = q.right :=
            congrArg (fun m : Y ⟶ Y ↦ m q.right) P.obj.sec
          rw [map_mul, hx, one_mul, hy]
        refine SemidirectProduct.ext (Subtype.ext ?_) hq
        change (q.left.1 * P.obj.s q.right) *
            (P.obj.s (P.obj.p (q.left.1 * P.obj.s q.right)))⁻¹ = q.left.1
        rw [hq, mul_inv_cancel_right] }
  let ePt : P.obj ≅ vGrpPowPtCat ((sPtToVGrpPow Y).obj P) :=
    PtCat.isoMk (P := P.obj) (Q := vGrpPowPtCat ((sPtToVGrpPow Y).obj P)) eDom
      (VGroupCat.hom_ext fun _ ↦ rfl)
      (VGroupCat.hom_ext fun y ↦ by
        have hy : P.obj.p (P.obj.s y) = y := congrArg (fun m : Y ⟶ Y ↦ m y) P.obj.sec
        refine @SemidirectProduct.ext (VGroupCat.kernelObj P.obj.p) Y _ _
          (vGrpPowMulAutHom ((sPtToVGrpPow Y).obj P))
          (sPtUnitToSemi P (P.obj.s y)) (SemidirectProduct.inr y) (Subtype.ext ?_) hy
        change P.obj.s y * (P.obj.s (P.obj.p (P.obj.s y)))⁻¹ = 1
        rw [hy, mul_inv_cancel])
  ObjectProperty.isoMk _ ePt

/-- Unit isomorphism `𝟭 (S-Pt_Y(VGrp)) ≅ sPtToVGrpPow Y ⋙ vGrpPowToSPt Y`. -/
private noncomputable def sPtEquivUnit (Y : VGroupCat.{w, u} V) :
    𝟭 (SPtCat (productPointClass V) Y) ≅ sPtToVGrpPow Y ⋙ vGrpPowToSPt Y :=
  NatIso.ofComponents sPtEquivUnitComp
    (fun {P Q} f ↦ ObjectProperty.hom_ext _ (PtCat.hom_ext (VGroupCat.hom_ext fun a ↦ by
      let a0 : P.obj.obj := a
      have hwp : Q.obj.p (f.hom.hom a0) = P.obj.p a0 := congrArg (fun m ↦ m a0) f.hom.w_p
      have hws : f.hom.hom (P.obj.s (P.obj.p a0)) = Q.obj.s (P.obj.p a0) :=
        congrArg (fun m ↦ m (P.obj.p a0)) f.hom.w_s
      refine @SemidirectProduct.ext (VGroupCat.kernelObj Q.obj.p) Y _ _
        (vGrpPowMulAutHom ((sPtToVGrpPow Y).obj Q))
        (sPtUnitToSemi Q (f.hom.hom a0))
        (vGrpPowSemiMap ((sPtToVGrpPow Y).map f) (sPtUnitToSemi P a0))
        (Subtype.ext ?_) hwp
      change f.hom.hom a0 * (Q.obj.s (Q.obj.p (f.hom.hom a0)))⁻¹ =
        f.hom.hom (a0 * (P.obj.s (P.obj.p a0))⁻¹)
      rw [map_mul, map_inv, hwp, hws])))

private noncomputable def sPtCounitToCarrier {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    VGroupCat.kernelObj (vGrpPowPtCat Φ).p ⟶ VGrpPow.carrierObj Φ where
  toMonoidHom :=
    { toFun q := (q.1 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y).left
      map_one' := rfl
      map_mul' a b := by
        let a0 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y := a.1
        let b0 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y := b.1
        have ha : a0.right = 1 := a.2
        change (a0 * b0).left = a0.left * b0.left
        rw [SemidirectProduct.mul_left, ha, map_one, MulAut.one_apply] }
  map_le' a b := by
    let a0 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y := a.1
    let b0 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y := b.1
    have hle : (a ⟶[V] b) = (a0.left ⟶[V] b0.left) * (a0.right ⟶[V] b0.right) := rfl
    rw [hle]
    exact mul_le_left _ _

private noncomputable def sPtCounitFromCarrier {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    VGrpPow.carrierObj Φ ⟶ VGroupCat.kernelObj (vGrpPowPtCat Φ).p where
  toMonoidHom :=
    { toFun x := ⟨(SemidirectProduct.inl x : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y), rfl⟩
      map_one' := Subtype.ext
        (@SemidirectProduct.ext (VGrpPow.carrierObj Φ) Y _ _ (vGrpPowMulAutHom Φ)
          (SemidirectProduct.inl 1) 1 (by simp) (by simp))
      map_mul' a b := Subtype.ext (map_mul SemidirectProduct.inl a b) }
  map_le' x x' := by
    change (x ⟶[V] x') ≤ (x ⟶[V] x') * (1 ⟶[V] (1 : Y))
    calc (x ⟶[V] x') = (x ⟶[V] x') * 1 := (mul_one _).symm
      _ ≤ (x ⟶[V] x') * (1 ⟶[V] (1 : Y)) := mul_le_mul_left' (eHom_refl (1 : Y)) _

private noncomputable def sPtEquivCounitComp {Y : VGroupCat.{w, u} V} (Φ : VGrpPow V Y) :
    (vGrpPowToSPt Y ⋙ sPtToVGrpPow Y).obj Φ ≅ Φ :=
  let PΦ : SPtCat (productPointClass V) Y :=
    SPtCat.mk (productPointClass V) (vGrpPowPtCat Φ) (vGrpPowPtCat_mem Φ)
  let eCarrier : VGroupCat.kernelObj PΦ.obj.p ≅ VGrpPow.carrierObj Φ :=
    { hom := sPtCounitToCarrier Φ
      inv := sPtCounitFromCarrier Φ
      hom_inv_id := VGroupCat.hom_ext fun q ↦ Subtype.ext (by
        let q0 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y := q.1
        have hq : q0.right = 1 := q.2
        exact @SemidirectProduct.ext (VGrpPow.carrierObj Φ) Y _ _ (vGrpPowMulAutHom Φ)
          _ _ rfl hq.symm)
      inv_hom_id := VGroupCat.hom_ext fun _ ↦ rfl }
  VGrpPow.isoMk
    (Φ := VGrpPow.ofVAutHom (sPtConjHom PΦ))
    (Ψ := Φ)
    eCarrier fun y ↦ VGroupCat.hom_ext fun q ↦ by
      let q0 : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y := q.1
      have hq : q0.right = 1 := q.2
      have hq_inl : q0 = SemidirectProduct.inl q0.left :=
        SemidirectProduct.ext rfl hq
      have hsemi : (SemidirectProduct.inr y : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y) * q0 *
          (SemidirectProduct.inr y : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y)⁻¹ =
          SemidirectProduct.inl (vGrpPowMulAutHom Φ y q0.left) := by
        rw [hq_inl]
        ext <;> simp
      change ((SemidirectProduct.inr y : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y) * q0 *
          (SemidirectProduct.inr y : (VGrpPow.carrierObj Φ) ⋊[vGrpPowMulAutHom Φ] Y)⁻¹).left =
        VGrpPow.actHom Φ y q0.left
      rw [hsemi]
      rfl

/-- Counit isomorphism `vGrpPowToSPt Y ⋙ sPtToVGrpPow Y ≅ 𝟭 (VGrp^Y)`. -/
private noncomputable def sPtEquivCounit (Y : VGroupCat.{w, u} V) :
    vGrpPowToSPt Y ⋙ sPtToVGrpPow Y ≅ 𝟭 (VGrpPow V Y) :=
  NatIso.ofComponents sPtEquivCounitComp
    (fun {Φ Ψ} α ↦ VGrpPow.hom_ext (by
      rw [VGrpPow.homApp_comp, VGrpPow.homApp_comp]
      exact VGroupCat.hom_ext fun _ ↦ rfl))

/-- Equivalence of categories `S-Pt_Y(VGrp) ≌ VGrp^Y` over a cartesian quantale `V`. -/
noncomputable def sPtEquivVGrpPow (Y : VGroupCat.{w, u} V) :
    SPtCat (productPointClass V) Y ≌ VGrpPow V Y :=
  CategoryTheory.Equivalence.mk (sPtToVGrpPow Y) (vGrpPowToSPt Y)
    (sPtEquivUnit Y) (sPtEquivCounit Y)

/-- Natural isomorphism intertwining pullback change of base
`SPtCat.pullback (productPointClass V) h` with enriched precomposition `precompVGrpPow h` across
`sPtEquivVGrpPow`. -/
noncomputable def sPtPullbackCommPrecomp {X Y : VGroupCat.{w, u} V} (h : X ⟶ Y) :
    SPtCat.pullback (productPointClass V) h ⋙ (sPtEquivVGrpPow X).functor ≅
      (sPtEquivVGrpPow Y).functor ⋙ precompVGrpPow h :=
  NatIso.ofComponents
    (fun P ↦ by
      let Q := ((SPtCat.pullback (productPointClass V) h).obj P).obj
      let π₁ : Q.obj ⟶ P.obj.obj := Limits.pullback.fst P.obj.p h
      let π₂ : Q.obj ⟶ X := Q.p
      let liftKer : VGroupCat.kernelObj P.obj.p ⟶ Q.obj :=
        Limits.pullback.lift (VGroupCat.kernelι P.obj.p) 0
          (by rw [VGroupCat.kernel_w, zero_comp])
      have hlift_fst : liftKer ≫ π₁ = VGroupCat.kernelι P.obj.p :=
        Limits.pullback.lift_fst _ _ _
      have hlift_snd : liftKer ≫ π₂ = 0 :=
        Limits.pullback.lift_snd _ _ _
      let toKerP : VGroupCat.kernelObj Q.p ⟶ VGroupCat.kernelObj P.obj.p :=
        { toMonoidHom :=
            { toFun q := ⟨π₁ q.1, by
                have hcond : P.obj.p (π₁ q.1) = h (π₂ q.1) :=
                  congrArg (fun m : Q.obj ⟶ Y ↦ m q.1)
                    (Limits.pullback.condition (f := P.obj.p) (g := h))
                have hq : π₂ q.1 = 1 := q.2
                change P.obj.p (π₁ q.1) = 1
                rw [hcond, hq, map_one]⟩
              map_one' := Subtype.ext (map_one π₁)
              map_mul' a b := Subtype.ext (map_mul π₁ a.1 b.1) }
          map_le' a b := VGroupCat.map_le π₁ a.1 b.1 }
      let fromKerP : VGroupCat.kernelObj P.obj.p ⟶ VGroupCat.kernelObj Q.p :=
        { toMonoidHom :=
            { toFun z := ⟨liftKer z, by
                have hz : (liftKer ≫ π₂) z = (0 : VGroupCat.kernelObj P.obj.p ⟶ X) z :=
                  congrArg (fun m ↦ m z) hlift_snd
                rwa [VGroupCat.comp_apply, VGroupCat.zero_apply] at hz⟩
              map_one' := Subtype.ext (map_one liftKer)
              map_mul' a b := Subtype.ext (map_mul liftKer a b) }
          map_le' a b := VGroupCat.map_le liftKer a b }
      have hjoint_inj {q₁ q₂ : Q.obj} (h₁ : π₁ q₁ = π₁ q₂) (h₂ : π₂ q₁ = π₂ q₂) : q₁ = q₂ := by
        let iso := VGroupCat.pullbackIsoPullbackObj P.obj.p h
        have hinj : Function.Injective iso.hom :=
          Function.HasLeftInverse.injective ⟨iso.inv, fun z ↦
            congrArg (fun m : Q.obj ⟶ Q.obj ↦ m z) iso.hom_inv_id⟩
        apply hinj
        have hf₁ : VGroupCat.pullbackFst P.obj.p h (iso.hom q₁) = π₁ q₁ :=
          congrArg (fun m ↦ m q₁) (VGroupCat.pullbackIsoPullbackObj_hom_fst P.obj.p h)
        have hf₂ : VGroupCat.pullbackFst P.obj.p h (iso.hom q₂) = π₁ q₂ :=
          congrArg (fun m ↦ m q₂) (VGroupCat.pullbackIsoPullbackObj_hom_fst P.obj.p h)
        have hs₁ : VGroupCat.pullbackSnd P.obj.p h (iso.hom q₁) = π₂ q₁ :=
          congrArg (fun m ↦ m q₁) (VGroupCat.pullbackIsoPullbackObj_hom_snd P.obj.p h)
        have hs₂ : VGroupCat.pullbackSnd P.obj.p h (iso.hom q₂) = π₂ q₂ :=
          congrArg (fun m ↦ m q₂) (VGroupCat.pullbackIsoPullbackObj_hom_snd P.obj.p h)
        exact VGroupCat.pullbackObj_ext (hf₁.trans (h₁.trans hf₂.symm))
          (hs₁.trans (h₂.trans hs₂.symm))
      let eKer : VGroupCat.kernelObj Q.p ≅ VGroupCat.kernelObj P.obj.p :=
        { hom := toKerP
          inv := fromKerP
          hom_inv_id := VGroupCat.hom_ext fun q ↦ Subtype.ext (hjoint_inj
            (congrArg (fun m ↦ m (toKerP q)) hlift_fst)
            (by
              have h1 : π₂ (liftKer (toKerP q)) =
                  (0 : VGroupCat.kernelObj P.obj.p ⟶ X) (toKerP q) :=
                congrArg (fun m ↦ m (toKerP q)) hlift_snd
              rw [VGroupCat.zero_apply] at h1
              exact h1.trans q.2.symm))
          inv_hom_id := VGroupCat.hom_ext fun z ↦ Subtype.ext
            (congrArg (fun m ↦ m z) hlift_fst) }
      exact VGrpPow.isoMk
        (Φ := (sPtToVGrpPow X).obj ((SPtCat.pullback (productPointClass V) h).obj P))
        (Ψ := (precompVGrpPow h).obj ((sPtToVGrpPow Y).obj P))
        eKer fun x ↦ VGroupCat.hom_ext fun q ↦ Subtype.ext (by
          have hQs : π₁ (Q.s x) = P.obj.s (h x) :=
            congrArg (fun m : X ⟶ P.obj.obj ↦ m x) (Limits.pullback.lift_fst (h ≫ P.obj.s) (𝟙 X) _)
          change π₁ (Q.s x * q.1 * (Q.s x)⁻¹) = P.obj.s (h x) * π₁ q.1 * (P.obj.s (h x))⁻¹
          rw [map_mul, map_mul, map_inv, hQs]))
    (fun {P P'} f ↦ VGrpPow.hom_ext (by
      change (sPtKerMap ((SPtCat.pullback (productPointClass V) h).map f) ≫ _) =
        (_ ≫ sPtKerMap f)
      refine VGroupCat.hom_ext fun q ↦ Subtype.ext ?_
      have hmap_fst : ((PtCat.pullback h).map f.hom).hom ≫ Limits.pullback.fst P'.obj.p h =
          Limits.pullback.fst P.obj.p h ≫ f.hom.hom := by
        simp only [PtCat.pullback_map_hom]
        exact Limits.pullback.lift_fst _ _ _
      exact congrArg (fun m ↦ m q.1) hmap_fst))

end SPtEquivalence

end Papers.arxiv_2602_09241
