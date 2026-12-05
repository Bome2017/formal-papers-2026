module

public import Papers.arxiv_2605_09380.Reciprocity
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Restriction and Induction Bimodules for Group Algebras

This module defines the restriction and induction functors on right group-algebra modules together
with the $(kG, kH)$-bimodule $M = (kG){\downarrow}^{G \times G}_{G \times H}$ (`Notation 1.4` and
`Section 1, Corollary 1.2`) and proves that $M$ is finitely generated projective as both a left
$kG$-module and a right $kH$-module when $G$ is finite.

## Main declarations

- `Papers.arxiv_2605_09380.ResRightModule` and `Papers.arxiv_2605_09380.IndRightModule`:
  restriction $X{\downarrow}_H$ and induction $Y{\uparrow}^G = Y \otimes_{kH} kG$ of right
  group-algebra modules.
- `Papers.arxiv_2605_09380.GroupInductionBimodule` and
  `Papers.arxiv_2605_09380.GroupRestrictionBimodule`: $kG$ regarded as a $(kH, kG)$-bimodule
  and as a $(kG, kH)$-bimodule $M = (kG){\downarrow}^{G \times G}_{G \times H}$.
- `Papers.arxiv_2605_09380.groupRestrictionBimoduleRightEquiv`: right $kH$-linear decomposition
  $kG \simeq_{(kH)^{\mathrm{op}}} (G / H \to kH)$ via left coset representatives, yielding
  finiteness and projectivity of $M$ on the right.

## Source correspondence

- `Robinson-Benson-Webb-arXiv.tex`, Section 1, Corollary 1.2 and Notation 1.4.
-/

public section

namespace Papers.arxiv_2605_09380

open MulOpposite TauCeti

universe u v u₁ u₂

/-! ### Restriction and Induction of Right Group-Algebra Modules -/

section RestrictionInduction

/-- Restriction $X{\downarrow}_H$ of a right $kG$-module $X$ to a subgroup $H \le G$. -/
@[ext]
structure ResRightModule (_k : Type u) {G : Type v} [Group G] (_H : Subgroup G) (X : Type u₁) :
    Type u₁ where
  /-- Underlying element of $X$. -/
  val : X

instance (k : Type u) {G : Type v} [Group G] (H : Subgroup G) (X : Type u₁) [AddCommGroup X] :
    AddCommGroup (ResRightModule k H X) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := ResRightModule.ext (add_assoc x.val y.val z.val)
  zero_add x := ResRightModule.ext (zero_add x.val)
  add_zero x := ResRightModule.ext (add_zero x.val)
  nsmul_zero x := ResRightModule.ext (zero_nsmul x.val)
  nsmul_succ n x := ResRightModule.ext (succ_nsmul x.val n)
  zsmul_zero' x := ResRightModule.ext (zero_zsmul x.val)
  zsmul_succ' n x := ResRightModule.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ResRightModule.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := ResRightModule.ext (neg_add_cancel x.val)
  add_comm x y := ResRightModule.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ResRightModule.ext (sub_eq_add_neg x.val y.val)

instance (k : Type u) [CommRing k] {G : Type v} [Group G] (H : Subgroup G) (X : Type u₁)
    [AddCommGroup X] [Module k X] : Module k (ResRightModule k H X) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ResRightModule.ext (one_smul k x.val)
  mul_smul c₁ c₂ x := ResRightModule.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := ResRightModule.ext (smul_zero c)
  smul_add c x y := ResRightModule.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := ResRightModule.ext (add_smul c₁ c₂ x.val)
  zero_smul x := ResRightModule.ext (zero_smul k x.val)

noncomputable instance (k : Type u) [CommRing k] {G : Type v} [Group G] (H : Subgroup G)
    (X : Type u₁) [AddCommGroup X] [Module (MonoidAlgebra k G)ᵐᵒᵖ X] :
    Module (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H X) where
  smul b x := ⟨op (MonoidAlgebra.mapDomainRingHom k H.subtype b.unop) • x.val⟩
  one_smul x := ResRightModule.ext (by
    change op (MonoidAlgebra.mapDomainRingHom k H.subtype 1) • x.val = x.val
    rw [map_one, op_one, one_smul])
  mul_smul b₁ b₂ x := ResRightModule.ext (by
    change op (MonoidAlgebra.mapDomainRingHom k H.subtype (b₂.unop * b₁.unop)) • x.val =
      op (MonoidAlgebra.mapDomainRingHom k H.subtype b₁.unop) •
        (op (MonoidAlgebra.mapDomainRingHom k H.subtype b₂.unop) • x.val)
    rw [map_mul, op_mul, mul_smul])
  smul_zero b := ResRightModule.ext (smul_zero _)
  smul_add b x y := ResRightModule.ext (smul_add _ x.val y.val)
  add_smul b₁ b₂ x := ResRightModule.ext (by
    change op (MonoidAlgebra.mapDomainRingHom k H.subtype (b₁.unop + b₂.unop)) • x.val =
      op (MonoidAlgebra.mapDomainRingHom k H.subtype b₁.unop) • x.val +
        op (MonoidAlgebra.mapDomainRingHom k H.subtype b₂.unop) • x.val
    rw [map_add, op_add, add_smul])
  zero_smul x := ResRightModule.ext (by
    change op (MonoidAlgebra.mapDomainRingHom k H.subtype 0) • x.val = 0
    rw [map_zero, op_zero, zero_smul])

instance (k : Type u) [CommRing k] {G : Type v} [Group G] (H : Subgroup G) (X : Type u₁)
    [AddCommGroup X] [Module k X] [Module (MonoidAlgebra k G)ᵐᵒᵖ X]
    [IsScalarTower k (MonoidAlgebra k G)ᵐᵒᵖ X] :
    IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H X) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    ResRightModule.ext (by
      change op (MonoidAlgebra.mapDomainRingHom k H.subtype
        (unop (algebraMap k (MonoidAlgebra k H)ᵐᵒᵖ c))) • x.val = c • x.val
      rw [MulOpposite.algebraMap_apply, unop_op]
      have hmap : MonoidAlgebra.mapDomainRingHom k H.subtype
          (algebraMap k (MonoidAlgebra k H) c) =
          algebraMap k (MonoidAlgebra k G) c := by
        change MonoidAlgebra.mapDomainRingHom k H.subtype (MonoidAlgebra.single 1 c) =
          MonoidAlgebra.single 1 c
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        rfl
      rw [hmap, ← MulOpposite.algebraMap_apply, algebraMap_smul])

/-- $k$-linear identification between `ResRightModule k H X` and `X`. -/
@[expose]
def ResRightModule.toLinearEquiv (k : Type u) [CommRing k] {G : Type v} [Group G]
    (H : Subgroup G) (X : Type u₁) [AddCommGroup X] [Module k X] :
    ResRightModule k H X ≃ₗ[k] X where
  toFun := ResRightModule.val
  invFun := ResRightModule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem ResRightModule.toLinearEquiv_apply (k : Type u) [CommRing k] {G : Type v} [Group G]
    (H : Subgroup G) {X : Type u₁} [AddCommGroup X] [Module k X] (x : ResRightModule k H X) :
    ResRightModule.toLinearEquiv k H X x = x.val := rfl

@[simp]
theorem ResRightModule.toLinearEquiv_symm_apply (k : Type u) [CommRing k] {G : Type v} [Group G]
    (H : Subgroup G) {X : Type u₁} [AddCommGroup X] [Module k X] (x : X) :
    (ResRightModule.toLinearEquiv k H X).symm x = ⟨x⟩ := rfl

/-- The $(kH, kG)$-bimodule $kG$ used for induction $Y{\uparrow}^G = Y \otimes_{kH} kG$. -/
@[ext]
structure GroupInductionBimodule (k : Type u) [CommRing k] {G : Type v} [Group G]
    (_H : Subgroup G) : Type (max u v) where
  /-- Underlying element of $kG$. -/
  toAlgebra : MonoidAlgebra k G

section GroupInductionInstances

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (H : Subgroup G)

noncomputable instance : AddCommGroup (GroupInductionBimodule k H) where
  add x y := ⟨x.toAlgebra + y.toAlgebra⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toAlgebra⟩
  sub x y := ⟨x.toAlgebra - y.toAlgebra⟩
  nsmul n x := ⟨n • x.toAlgebra⟩
  zsmul z x := ⟨z • x.toAlgebra⟩
  add_assoc x y z := GroupInductionBimodule.ext (add_assoc x.toAlgebra y.toAlgebra z.toAlgebra)
  zero_add x := GroupInductionBimodule.ext (zero_add x.toAlgebra)
  add_zero x := GroupInductionBimodule.ext (add_zero x.toAlgebra)
  nsmul_zero x := GroupInductionBimodule.ext (zero_nsmul x.toAlgebra)
  nsmul_succ n x := GroupInductionBimodule.ext (succ_nsmul x.toAlgebra n)
  zsmul_zero' x := GroupInductionBimodule.ext (zero_zsmul x.toAlgebra)
  zsmul_succ' n x := GroupInductionBimodule.ext (SubNegMonoid.zsmul_succ' n x.toAlgebra)
  zsmul_neg' n x := GroupInductionBimodule.ext (SubNegMonoid.zsmul_neg' n x.toAlgebra)
  neg_add_cancel x := GroupInductionBimodule.ext (neg_add_cancel x.toAlgebra)
  add_comm x y := GroupInductionBimodule.ext (add_comm x.toAlgebra y.toAlgebra)
  sub_eq_add_neg x y := GroupInductionBimodule.ext (sub_eq_add_neg x.toAlgebra y.toAlgebra)

noncomputable instance : Module k (GroupInductionBimodule k H) where
  smul c x := ⟨c • x.toAlgebra⟩
  one_smul x := GroupInductionBimodule.ext (one_smul k x.toAlgebra)
  mul_smul c₁ c₂ x := GroupInductionBimodule.ext (mul_smul c₁ c₂ x.toAlgebra)
  smul_zero c := GroupInductionBimodule.ext (smul_zero c)
  smul_add c x y := GroupInductionBimodule.ext (smul_add c x.toAlgebra y.toAlgebra)
  add_smul c₁ c₂ x := GroupInductionBimodule.ext (add_smul c₁ c₂ x.toAlgebra)
  zero_smul x := GroupInductionBimodule.ext (zero_smul k x.toAlgebra)

noncomputable instance : Module (MonoidAlgebra k H) (GroupInductionBimodule k H) where
  smul a x := ⟨MonoidAlgebra.mapDomainRingHom k H.subtype a * x.toAlgebra⟩
  one_smul x := GroupInductionBimodule.ext (by
    change MonoidAlgebra.mapDomainRingHom k H.subtype 1 * x.toAlgebra = x.toAlgebra
    rw [map_one, one_mul])
  mul_smul a₁ a₂ x := GroupInductionBimodule.ext (by
    change MonoidAlgebra.mapDomainRingHom k H.subtype (a₁ * a₂) * x.toAlgebra =
      MonoidAlgebra.mapDomainRingHom k H.subtype a₁ *
        (MonoidAlgebra.mapDomainRingHom k H.subtype a₂ * x.toAlgebra)
    rw [map_mul, mul_assoc])
  smul_zero a := GroupInductionBimodule.ext (mul_zero _)
  smul_add a x y := GroupInductionBimodule.ext (mul_add _ x.toAlgebra y.toAlgebra)
  add_smul a₁ a₂ x := GroupInductionBimodule.ext (by
    change MonoidAlgebra.mapDomainRingHom k H.subtype (a₁ + a₂) * x.toAlgebra =
      MonoidAlgebra.mapDomainRingHom k H.subtype a₁ * x.toAlgebra +
        MonoidAlgebra.mapDomainRingHom k H.subtype a₂ * x.toAlgebra
    rw [map_add, add_mul])
  zero_smul x := GroupInductionBimodule.ext (by
    change MonoidAlgebra.mapDomainRingHom k H.subtype 0 * x.toAlgebra = 0
    rw [map_zero, zero_mul])

noncomputable instance : Module (MonoidAlgebra k G)ᵐᵒᵖ (GroupInductionBimodule k H) where
  smul b x := ⟨x.toAlgebra * b.unop⟩
  one_smul x := GroupInductionBimodule.ext (mul_one x.toAlgebra)
  mul_smul b₁ b₂ x := GroupInductionBimodule.ext (by
    change x.toAlgebra * (b₂.unop * b₁.unop) = (x.toAlgebra * b₂.unop) * b₁.unop
    rw [mul_assoc])
  smul_zero b := GroupInductionBimodule.ext (zero_mul b.unop)
  smul_add b x y := GroupInductionBimodule.ext (add_mul x.toAlgebra y.toAlgebra b.unop)
  add_smul b₁ b₂ x := GroupInductionBimodule.ext (mul_add x.toAlgebra b₁.unop b₂.unop)
  zero_smul x := GroupInductionBimodule.ext (mul_zero x.toAlgebra)

instance : IsScalarTower k (MonoidAlgebra k H) (GroupInductionBimodule k H) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    GroupInductionBimodule.ext (by
      change MonoidAlgebra.mapDomainRingHom k H.subtype (algebraMap k (MonoidAlgebra k H) c) *
        x.toAlgebra = c • x.toAlgebra
      have hmap : MonoidAlgebra.mapDomainRingHom k H.subtype (algebraMap k (MonoidAlgebra k H) c) =
          algebraMap k (MonoidAlgebra k G) c := by
        change MonoidAlgebra.mapDomainRingHom k H.subtype (MonoidAlgebra.single 1 c) =
          MonoidAlgebra.single 1 c
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        rfl
      rw [hmap, Algebra.smul_def])

instance : IsScalarTower k (MonoidAlgebra k G)ᵐᵒᵖ (GroupInductionBimodule k H) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    GroupInductionBimodule.ext (by
      change x.toAlgebra * unop (algebraMap k (MonoidAlgebra k G)ᵐᵒᵖ c) = c • x.toAlgebra
      rw [MulOpposite.algebraMap_apply, unop_op, ← Algebra.commutes, Algebra.smul_def])

instance : SMulCommClass (MonoidAlgebra k H) (MonoidAlgebra k G)ᵐᵒᵖ
    (GroupInductionBimodule k H) where
  smul_comm a b x :=
    GroupInductionBimodule.ext (by
      change MonoidAlgebra.mapDomainRingHom k H.subtype a * (x.toAlgebra * b.unop) =
        (MonoidAlgebra.mapDomainRingHom k H.subtype a * x.toAlgebra) * b.unop
      rw [mul_assoc])

end GroupInductionInstances

/-- Induced right $kG$-module $Y{\uparrow}^G = Y \otimes_{kH} kG$ for a right $kH$-module $Y$. -/
@[ext]
structure IndRightModule (k : Type u) [CommRing k] {G : Type v} [Group G] (H : Subgroup G)
    (Y : Type u₁) [AddCommGroup Y] [Module k Y]
    [Module (MonoidAlgebra k H)ᵐᵒᵖ Y] [IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ Y] :
    Type (max u v u₁) where
  /-- Underlying balanced tensor element in $Y \otimes_{kH} kG$. -/
  toTensor : BalancedTensorProduct k (MonoidAlgebra k H) Y (GroupInductionBimodule k H)

section IndRightInstances

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (H : Subgroup G)
  (Y : Type u₁) [AddCommGroup Y] [Module k Y]
  [Module (MonoidAlgebra k H)ᵐᵒᵖ Y] [IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ Y]

noncomputable instance : AddCommGroup (IndRightModule k H Y) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  nsmul n x := ⟨n • x.toTensor⟩
  zsmul z x := ⟨z • x.toTensor⟩
  add_assoc x y z := IndRightModule.ext (add_assoc x.toTensor y.toTensor z.toTensor)
  zero_add x := IndRightModule.ext (zero_add x.toTensor)
  add_zero x := IndRightModule.ext (add_zero x.toTensor)
  nsmul_zero x := IndRightModule.ext (zero_nsmul x.toTensor)
  nsmul_succ n x := IndRightModule.ext (succ_nsmul x.toTensor n)
  zsmul_zero' x := IndRightModule.ext (zero_zsmul x.toTensor)
  zsmul_succ' n x := IndRightModule.ext (SubNegMonoid.zsmul_succ' n x.toTensor)
  zsmul_neg' n x := IndRightModule.ext (SubNegMonoid.zsmul_neg' n x.toTensor)
  neg_add_cancel x := IndRightModule.ext (neg_add_cancel x.toTensor)
  add_comm x y := IndRightModule.ext (add_comm x.toTensor y.toTensor)
  sub_eq_add_neg x y := IndRightModule.ext (sub_eq_add_neg x.toTensor y.toTensor)

noncomputable instance : Module k (IndRightModule k H Y) where
  smul c x := ⟨c • x.toTensor⟩
  one_smul x := IndRightModule.ext (one_smul k x.toTensor)
  mul_smul c₁ c₂ x := IndRightModule.ext (mul_smul c₁ c₂ x.toTensor)
  smul_zero c := IndRightModule.ext (smul_zero c)
  smul_add c x y := IndRightModule.ext (smul_add c x.toTensor y.toTensor)
  add_smul c₁ c₂ x := IndRightModule.ext (add_smul c₁ c₂ x.toTensor)
  zero_smul x := IndRightModule.ext (zero_smul k x.toTensor)

noncomputable instance : Module (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H Y) :=
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k H)
    (M := Y) (N := GroupInductionBimodule k H) (MonoidAlgebra k G)ᵐᵒᵖ
  { smul := fun b x ↦ ⟨b • x.toTensor⟩
    one_smul := fun x ↦ IndRightModule.ext (one_smul _ x.toTensor)
    mul_smul := fun b₁ b₂ x ↦ IndRightModule.ext (mul_smul b₁ b₂ x.toTensor)
    smul_zero := fun b ↦ IndRightModule.ext (smul_zero b)
    smul_add := fun b x y ↦ IndRightModule.ext (smul_add b x.toTensor y.toTensor)
    add_smul := fun b₁ b₂ x ↦ IndRightModule.ext (add_smul b₁ b₂ x.toTensor)
    zero_smul := fun x ↦ IndRightModule.ext (zero_smul _ x.toTensor) }

instance : IsScalarTower k (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H Y) :=
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k H)
    (M := Y) (N := GroupInductionBimodule k H) (MonoidAlgebra k G)ᵐᵒᵖ
  let _ := BalancedTensorProduct.rightIsScalarTower (k := k) (A := MonoidAlgebra k H)
    (M := Y) (N := GroupInductionBimodule k H) (MonoidAlgebra k G)ᵐᵒᵖ
  IsScalarTower.of_algebraMap_smul fun c x ↦
    IndRightModule.ext (algebraMap_smul (MonoidAlgebra k G)ᵐᵒᵖ c x.toTensor)

instance : SMulCommClass (MonoidAlgebra k G)ᵐᵒᵖ k (IndRightModule k H Y) :=
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k H)
    (M := Y) (N := GroupInductionBimodule k H) (MonoidAlgebra k G)ᵐᵒᵖ
  let _ := BalancedTensorProduct.rightSMulCommClass (k := k) (A := MonoidAlgebra k H)
    (M := Y) (N := GroupInductionBimodule k H) (MonoidAlgebra k G)ᵐᵒᵖ
  ⟨fun b c x ↦ IndRightModule.ext (smul_comm b c x.toTensor)⟩

end IndRightInstances

end RestrictionInduction

/-! ### The Restriction Bimodule $(kG){\downarrow}^{G \times G}_{G \times H}$ -/

section RestrictionBimodule

/-- The $(kG, kH)$-bimodule $M = (kG){\downarrow}^{G \times G}_{G \times H}$ given by $kG$ with
regular left $kG$-action and restricted right $kH$-action. -/
@[ext]
structure GroupRestrictionBimodule (k : Type u) [CommRing k] {G : Type v} [Group G]
    (_H : Subgroup G) : Type (max u v) where
  /-- Underlying element of $kG$. -/
  toAlgebra : MonoidAlgebra k G

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (H : Subgroup G)

noncomputable instance : AddCommGroup (GroupRestrictionBimodule k H) where
  add x y := ⟨x.toAlgebra + y.toAlgebra⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toAlgebra⟩
  sub x y := ⟨x.toAlgebra - y.toAlgebra⟩
  nsmul n x := ⟨n • x.toAlgebra⟩
  zsmul z x := ⟨z • x.toAlgebra⟩
  add_assoc x y z := GroupRestrictionBimodule.ext (add_assoc x.toAlgebra y.toAlgebra z.toAlgebra)
  zero_add x := GroupRestrictionBimodule.ext (zero_add x.toAlgebra)
  add_zero x := GroupRestrictionBimodule.ext (add_zero x.toAlgebra)
  nsmul_zero x := GroupRestrictionBimodule.ext (zero_nsmul x.toAlgebra)
  nsmul_succ n x := GroupRestrictionBimodule.ext (succ_nsmul x.toAlgebra n)
  zsmul_zero' x := GroupRestrictionBimodule.ext (zero_zsmul x.toAlgebra)
  zsmul_succ' n x := GroupRestrictionBimodule.ext (SubNegMonoid.zsmul_succ' n x.toAlgebra)
  zsmul_neg' n x := GroupRestrictionBimodule.ext (SubNegMonoid.zsmul_neg' n x.toAlgebra)
  neg_add_cancel x := GroupRestrictionBimodule.ext (neg_add_cancel x.toAlgebra)
  add_comm x y := GroupRestrictionBimodule.ext (add_comm x.toAlgebra y.toAlgebra)
  sub_eq_add_neg x y := GroupRestrictionBimodule.ext (sub_eq_add_neg x.toAlgebra y.toAlgebra)

noncomputable instance : Module k (GroupRestrictionBimodule k H) where
  smul c x := ⟨c • x.toAlgebra⟩
  one_smul x := GroupRestrictionBimodule.ext (one_smul k x.toAlgebra)
  mul_smul c₁ c₂ x := GroupRestrictionBimodule.ext (mul_smul c₁ c₂ x.toAlgebra)
  smul_zero c := GroupRestrictionBimodule.ext (smul_zero c)
  smul_add c x y := GroupRestrictionBimodule.ext (smul_add c x.toAlgebra y.toAlgebra)
  add_smul c₁ c₂ x := GroupRestrictionBimodule.ext (add_smul c₁ c₂ x.toAlgebra)
  zero_smul x := GroupRestrictionBimodule.ext (zero_smul k x.toAlgebra)

noncomputable instance : Module (MonoidAlgebra k G) (GroupRestrictionBimodule k H) where
  smul a x := ⟨a * x.toAlgebra⟩
  one_smul x := GroupRestrictionBimodule.ext (one_mul x.toAlgebra)
  mul_smul a₁ a₂ x := GroupRestrictionBimodule.ext (mul_assoc a₁ a₂ x.toAlgebra)
  smul_zero a := GroupRestrictionBimodule.ext (mul_zero a)
  smul_add a x y := GroupRestrictionBimodule.ext (mul_add a x.toAlgebra y.toAlgebra)
  add_smul a₁ a₂ x := GroupRestrictionBimodule.ext (add_mul a₁ a₂ x.toAlgebra)
  zero_smul x := GroupRestrictionBimodule.ext (zero_mul x.toAlgebra)

noncomputable instance : Module (MonoidAlgebra k H)ᵐᵒᵖ (GroupRestrictionBimodule k H) where
  smul b x := ⟨x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype b.unop⟩
  one_smul x := GroupRestrictionBimodule.ext (by
    change x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype 1 = x.toAlgebra
    rw [map_one, mul_one])
  mul_smul b₁ b₂ x := GroupRestrictionBimodule.ext (by
    change x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype (b₂.unop * b₁.unop) =
      (x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype b₂.unop) *
        MonoidAlgebra.mapDomainRingHom k H.subtype b₁.unop
    rw [map_mul, mul_assoc])
  smul_zero b := GroupRestrictionBimodule.ext (zero_mul _)
  smul_add b x y := GroupRestrictionBimodule.ext (add_mul x.toAlgebra y.toAlgebra _)
  add_smul b₁ b₂ x := GroupRestrictionBimodule.ext (by
    change x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype (b₁.unop + b₂.unop) =
      x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype b₁.unop +
        x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype b₂.unop
    rw [map_add, mul_add])
  zero_smul x := GroupRestrictionBimodule.ext (by
    change x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype 0 = 0
    rw [map_zero, mul_zero])

instance : IsScalarTower k (MonoidAlgebra k G) (GroupRestrictionBimodule k H) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    GroupRestrictionBimodule.ext (algebraMap_smul (MonoidAlgebra k G) c x.toAlgebra)

instance : IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ (GroupRestrictionBimodule k H) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    GroupRestrictionBimodule.ext (by
      change x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype
        (unop (algebraMap k (MonoidAlgebra k H)ᵐᵒᵖ c)) = c • x.toAlgebra
      rw [MulOpposite.algebraMap_apply, unop_op]
      have hmap : MonoidAlgebra.mapDomainRingHom k H.subtype
          (algebraMap k (MonoidAlgebra k H) c) =
          algebraMap k (MonoidAlgebra k G) c := by
        change MonoidAlgebra.mapDomainRingHom k H.subtype (MonoidAlgebra.single 1 c) =
          MonoidAlgebra.single 1 c
        rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
        rfl
      rw [hmap, ← Algebra.commutes, Algebra.smul_def])

instance : SMulCommClass (MonoidAlgebra k G) (MonoidAlgebra k H)ᵐᵒᵖ
    (GroupRestrictionBimodule k H) where
  smul_comm a b x :=
    GroupRestrictionBimodule.ext (by
      change a * (x.toAlgebra * MonoidAlgebra.mapDomainRingHom k H.subtype b.unop) =
        (a * x.toAlgebra) * MonoidAlgebra.mapDomainRingHom k H.subtype b.unop
      rw [mul_assoc])

private def groupRestrictionBimoduleLeftLinearEquiv :
    GroupRestrictionBimodule k H ≃ₗ[MonoidAlgebra k G] MonoidAlgebra k G where
  toFun := GroupRestrictionBimodule.toAlgebra
  invFun := GroupRestrictionBimodule.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite (MonoidAlgebra k G) (GroupRestrictionBimodule k H) :=
  Module.Finite.equiv (groupRestrictionBimoduleLeftLinearEquiv k H).symm

instance : Module.Projective (MonoidAlgebra k G) (GroupRestrictionBimodule k H) :=
  Module.Projective.of_equiv (groupRestrictionBimoduleLeftLinearEquiv k H).symm

private lemma coeff_single_mul_mapDomain
    (f : (G ⧸ H) → MonoidAlgebra k H) (q : G ⧸ H) (g : G) :
    (MonoidAlgebra.single q.out (1 : k) *
      MonoidAlgebra.mapDomainRingHom k H.subtype (f q)).coeff g =
      by
        classical
        exact if hq : ((g : G ⧸ H) = q) then (f q).coeff ⟨q.out⁻¹ * g, QuotientGroup.eq.mp
          (by rw [QuotientGroup.out_eq', hq])⟩ else 0 := by
  classical
  have hmul :
      (MonoidAlgebra.single q.out (1 : k) *
        MonoidAlgebra.mapDomainRingHom k H.subtype (f q)).coeff g =
        (MonoidAlgebra.single q.out (1 : k)).coeff.sum fun a r ↦
          (MonoidAlgebra.mapDomainRingHom k H.subtype (f q)).coeff.sum fun b s ↦
            if a * b = g then r * s else 0 :=
    MonoidAlgebra.coeff_mul _ _ g
  rw [hmul]
  simp only [MonoidAlgebra.coeff_single, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain]
  rw [Finsupp.sum_single_index (by simp)]
  simp_rw [one_mul]
  have hsum :
      ((Finsupp.mapDomain H.subtype (f q).coeff).sum fun b s ↦ if q.out * b = g then s else 0) =
        (f q).coeff.sum fun h : H ↦ fun s ↦ if q.out * h.1 = g then s else 0 := by
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp)]
    rfl
  rw [hsum]
  split_ifs with hq
  · rw [Finsupp.sum, Finset.sum_eq_single ⟨q.out⁻¹ * g, QuotientGroup.eq.mp
        (by rw [QuotientGroup.out_eq', hq])⟩]
    · simp [mul_inv_cancel_left]
    · intro h _ hne
      have hne' : q.out * h.1 ≠ g := fun heq ↦
        hne (Subtype.ext (eq_inv_mul_of_mul_eq heq))
      simp [hne']
    · intro hmem
      simp [Finsupp.notMem_support_iff.mp hmem]
  · rw [Finsupp.sum, Finset.sum_eq_zero]
    intro h _
    have hne' : q.out * h.1 ≠ g := fun heq ↦ hq (by
      rw [← heq, QuotientGroup.mk_mul_of_mem _ h.2, QuotientGroup.out_eq'])
    simp [hne']

private noncomputable def groupRestrictionRightToFun [Finite G]
    (m : GroupRestrictionBimodule k H) (q : G ⧸ H) : MonoidAlgebra k H := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  exact MonoidAlgebra.ofCoeff
    (Finsupp.equivFunOnFinite.symm fun h : H ↦ m.toAlgebra.coeff (q.out * h.1))

private noncomputable def groupRestrictionRightInvFun [Finite G]
    (f : (G ⧸ H) → MonoidAlgebra k H) : GroupRestrictionBimodule k H := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  exact ⟨∑ q ∈ (Finset.univ : Finset (G ⧸ H)),
    MonoidAlgebra.single q.out (1 : k) * MonoidAlgebra.mapDomainRingHom k H.subtype (f q)⟩

private lemma groupRestrictionRight_left_inv [Finite G] (m : GroupRestrictionBimodule k H) :
    groupRestrictionRightInvFun k H (groupRestrictionRightToFun k H m) = m := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : Fintype H := Fintype.ofFinite H
  refine GroupRestrictionBimodule.ext (MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_))
  change (∑ q ∈ (Finset.univ : Finset (G ⧸ H)),
    (MonoidAlgebra.single q.out (1 : k) *
      MonoidAlgebra.mapDomainRingHom k H.subtype
        (groupRestrictionRightToFun k H m q))).coeff g = m.toAlgebra.coeff g
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hsum :
      (∑ q ∈ (Finset.univ : Finset (G ⧸ H)),
        (MonoidAlgebra.single q.out (1 : k) *
          MonoidAlgebra.mapDomainRingHom k H.subtype
            (groupRestrictionRightToFun k H m q)).coeff g) =
        ∑ q ∈ (Finset.univ : Finset (G ⧸ H)),
          if hq : ((g : G ⧸ H) = q) then
            (groupRestrictionRightToFun k H m q).coeff
              ⟨q.out⁻¹ * g, QuotientGroup.eq.mp (by rw [QuotientGroup.out_eq', hq])⟩
          else 0 :=
    Finset.sum_congr rfl fun q _ ↦ coeff_single_mul_mapDomain k H _ q g
  rw [hsum, Finset.sum_eq_single (g : G ⧸ H)]
  · simp [groupRestrictionRightToFun, mul_inv_cancel_left]
  · intro q _ hq
    simp [Ne.symm hq]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma groupRestrictionRight_right_inv [Finite G] (f : (G ⧸ H) → MonoidAlgebra k H) :
    groupRestrictionRightToFun k H (groupRestrictionRightInvFun k H f) = f := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : Fintype H := Fintype.ofFinite H
  ext q h
  change (∑ q' ∈ (Finset.univ : Finset (G ⧸ H)),
    MonoidAlgebra.single q'.out (1 : k) *
      MonoidAlgebra.mapDomainRingHom k H.subtype (f q')).coeff (q.out * h.1) =
    (f q).coeff h
  rw [MonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hsum :
      (∑ q' ∈ (Finset.univ : Finset (G ⧸ H)),
        (MonoidAlgebra.single q'.out (1 : k) *
          MonoidAlgebra.mapDomainRingHom k H.subtype (f q')).coeff (q.out * h.1)) =
        ∑ q' ∈ (Finset.univ : Finset (G ⧸ H)),
          if hq : (((q.out * h.1 : G) : G ⧸ H) = q') then
            (f q').coeff ⟨q'.out⁻¹ * (q.out * h.1),
              QuotientGroup.eq.mp (by rw [QuotientGroup.out_eq', hq])⟩
          else 0 :=
    Finset.sum_congr rfl fun q' _ ↦ coeff_single_mul_mapDomain k H f q' (q.out * h.1)
  rw [hsum]
  have hq : (((q.out * h.1 : G) : G ⧸ H)) = q := by
    rw [QuotientGroup.mk_mul_of_mem _ h.2, QuotientGroup.out_eq']
  rw [Finset.sum_eq_single q]
  · simp [hq, inv_mul_cancel_left]
  · intro q' _ hq'
    simp [hq, Ne.symm hq']
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma groupRestrictionRight_map_smul [Finite G]
    (b : (MonoidAlgebra k H)ᵐᵒᵖ) (m : GroupRestrictionBimodule k H) :
    groupRestrictionRightToFun k H (b • m) = b • groupRestrictionRightToFun k H m := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  ext q h
  change (m.toAlgebra *
    MonoidAlgebra.mapDomainRingHom k H.subtype b.unop).coeff (q.out * h.1) =
    (groupRestrictionRightToFun k H m q * b.unop).coeff h
  rw [MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
  change (m.toAlgebra.coeff.sum fun m₁ r₁ ↦
    (Finsupp.mapDomain H.subtype b.unop.coeff).sum fun m₂ r₂ ↦
      if m₁ * m₂ = q.out * h.1 then r₁ * r₂ else 0) =
    ((Finsupp.equivFunOnFinite.symm fun h' : H ↦ m.toAlgebra.coeff (q.out * h'.1)).sum
      fun m₁ r₁ ↦ b.unop.coeff.sum fun m₂ r₂ ↦ if m₁ * m₂ = h then r₁ * r₂ else 0)
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hLHS :
      (∑ m₁ : G, (Finsupp.mapDomain H.subtype b.unop.coeff).sum fun m₂ r₂ ↦
        if m₁ * m₂ = q.out * h.1 then m.toAlgebra.coeff m₁ * r₂ else 0) =
        ∑ m₁ : G, ∑ h' : H,
          if m₁ * h'.1 = q.out * h.1 then m.toAlgebra.coeff m₁ * b.unop.coeff h' else 0 := by
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp [mul_add])]
    exact Finsupp.sum_fintype _ _ (fun _ ↦ by simp)
  have hRHS :
      (∑ h₁ : H, b.unop.coeff.sum fun h₂ r₂ ↦
        if h₁ * h₂ = h then
          (Finsupp.equivFunOnFinite.symm
            fun h' : H ↦ m.toAlgebra.coeff (q.out * h'.1)) h₁ * r₂
        else 0) =
        ∑ h₁ : H, ∑ h₂ : H,
          if h₁ * h₂ = h then m.toAlgebra.coeff (q.out * h₁.1) * b.unop.coeff h₂ else 0 := by
    refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by split_ifs <;> simp)]
    dsimp only [Finsupp.equivFunOnFinite]
    rfl
  rw [hLHS, hRHS, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ ↦ ?_
  rw [Finset.sum_eq_single (q.out * (h * h'⁻¹).1)]
  · rw [Finset.sum_eq_single (h * h'⁻¹)]
    · simp [Subgroup.coe_mul, mul_assoc]
    · intro h'' _ hh''
      have hne : h'' * h' ≠ h := fun heq ↦ hh'' (eq_mul_inv_of_mul_eq heq)
      rw [ite_eq_right hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a _ ha
    have hne : a * h'.1 ≠ q.out * h.1 := fun heq ↦ ha (by
      have h1 : a = q.out * h.1 * h'.1⁻¹ := eq_mul_inv_of_mul_eq heq
      simpa [mul_assoc] using h1)
    rw [ite_eq_right hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Right $kH$-linear isomorphism $kG \simeq_{(kH)^{\mathrm{op}}} (G / H \to kH)$ via left coset
representatives. -/
noncomputable def groupRestrictionBimoduleRightEquiv [Finite G] :
    GroupRestrictionBimodule k H ≃ₗ[(MonoidAlgebra k H)ᵐᵒᵖ] ((G ⧸ H) → MonoidAlgebra k H) where
  toFun := groupRestrictionRightToFun k H
  invFun := groupRestrictionRightInvFun k H
  left_inv := groupRestrictionRight_left_inv k H
  right_inv := groupRestrictionRight_right_inv k H
  map_add' m₁ m₂ := by
    ext q h
    change (m₁.toAlgebra + m₂.toAlgebra).coeff (q.out * h.1) =
      m₁.toAlgebra.coeff (q.out * h.1) + m₂.toAlgebra.coeff (q.out * h.1)
    simp [Finsupp.add_apply]
  map_smul' b m := by
    rw [RingHom.id_apply]
    exact groupRestrictionRight_map_smul k H b m

instance [Finite G] : Module.Finite (MonoidAlgebra k H)ᵐᵒᵖ (GroupRestrictionBimodule k H) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have : Module.Finite k (MonoidAlgebra k H) := inferInstance
  have : Module.Finite k ((G ⧸ H) → MonoidAlgebra k H) := Module.Finite.pi
  have : Module.Finite (MonoidAlgebra k H)ᵐᵒᵖ ((G ⧸ H) → MonoidAlgebra k H) :=
    Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k H)ᵐᵒᵖ _
  exact Module.Finite.equiv (groupRestrictionBimoduleRightEquiv k H).symm

instance [Finite G] : Module.Projective (MonoidAlgebra k H)ᵐᵒᵖ (GroupRestrictionBimodule k H) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let eOp : MonoidAlgebra k H ≃ₗ[(MonoidAlgebra k H)ᵐᵒᵖ] (MonoidAlgebra k H)ᵐᵒᵖ :=
    { toFun := op
      invFun := unop
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun b x ↦ by
        rw [RingHom.id_apply]
        change op (x * b.unop) = b * op x
        rw [op_mul, op_unop] }
  have : Module.Projective (MonoidAlgebra k H)ᵐᵒᵖ ((G ⧸ H) → MonoidAlgebra k H) :=
    Module.Projective.of_equiv (LinearEquiv.piCongrRight fun _ : G ⧸ H ↦ eOp).symm
  exact Module.Projective.of_equiv (groupRestrictionBimoduleRightEquiv k H).symm

end RestrictionBimodule

end Papers.arxiv_2605_09380
