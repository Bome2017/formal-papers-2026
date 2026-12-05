module

public import Papers.arxiv_2605_09380.GroupReciprocity
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Two-Group Mackey Bimodule and Non-Vacuity Witness

This module formalizes the two-group Mackey bimodule construction from Section 3 (`Example 3.1`)
and provides an explicit non-vacuity witness on nontrivial group algebras over
$\overline{\mathbb{Q}}$ verifying joint consistency of all hypotheses of Theorem 1.1 and
Corollary 1.2:

1. **Two-Group Mackey Bimodule (`Section 3, Example 3.1`, `MackeyBimodule`)**: for two finite
   groups $G$ and $H$ with isomorphic subgroups $N_G \le G$ and $N_H \le H$
   ($e_N : N_G \simeq^* N_H$), construction of the $(kG, kH)$-bimodule $M = kG \otimes_{kN} kH$.
2. **Non-vacuity witness (`exists_nontrivial_robinson_benson_webb_witness`)**: explicit
   instantiation with $k = \overline{\mathbb{Q}}$, $G = S_2$, $H = \{1\}$, and trivial modules
   $S = k_G$, $T = k_H$.

## Main declarations

- `Papers.arxiv_2605_09380.TransportedGroupInductionBimodule` and
  `Papers.arxiv_2605_09380.MackeyBimodule`: two-group Mackey bimodule $kG \otimes_{kN} kH$
  from Section 3 (`Example 3.1`).
- `Papers.arxiv_2605_09380.TrivialGroupModule`,
  `Papers.arxiv_2605_09380.isSimpleModule_trivialGroupModule`, and
  `Papers.arxiv_2605_09380.projective_trivialGroupModule_of_charZero`: 1-dimensional trivial
  right $kG$-module, its simplicity, and its projectivity in characteristic zero.
- `Papers.arxiv_2605_09380.exists_nontrivial_robinson_benson_webb_witness`: concrete non-vacuity
  verification.

## Source correspondence

- `Robinson-Benson-Webb-arXiv.tex`, Section 3, Example 3.1
  (lines 479--524).
-/

public section

namespace Papers.arxiv_2605_09380

open MulOpposite TauCeti

universe u v v₁ v₂

/-! ### Example 3.1: Mackey Bimodule $M = kG \otimes_{kN} kH$ for Two Groups -/

section TwoGroupMackey

/-- Transported left `MonoidAlgebra k N_G`-module structure on `GroupInductionBimodule k N_H` along
a group isomorphism $e_N : N_G \simeq^* N_H$. -/
@[ext]
structure TransportedGroupInductionBimodule (k : Type u) [CommRing k]
    {G : Type v₁} [Group G] {H : Type v₂} [Group H]
    {N_G : Subgroup G} {N_H : Subgroup H} (_eN : N_G ≃* N_H) : Type (max u v₂) where
  /-- Underlying element of $kH$. -/
  toAlgebra : MonoidAlgebra k H

section TransportedInstances

variable (k : Type u) [CommRing k]
  {G : Type v₁} [Group G] {H : Type v₂} [Group H]
  {N_G : Subgroup G} {N_H : Subgroup H} (eN : N_G ≃* N_H)

noncomputable instance : AddCommGroup (TransportedGroupInductionBimodule k eN) where
  add x y := ⟨x.toAlgebra + y.toAlgebra⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toAlgebra⟩
  sub x y := ⟨x.toAlgebra - y.toAlgebra⟩
  nsmul n x := ⟨n • x.toAlgebra⟩
  zsmul z x := ⟨z • x.toAlgebra⟩
  add_assoc x y z :=
    TransportedGroupInductionBimodule.ext (add_assoc x.toAlgebra y.toAlgebra z.toAlgebra)
  zero_add x := TransportedGroupInductionBimodule.ext (zero_add x.toAlgebra)
  add_zero x := TransportedGroupInductionBimodule.ext (add_zero x.toAlgebra)
  nsmul_zero x := TransportedGroupInductionBimodule.ext (zero_nsmul x.toAlgebra)
  nsmul_succ n x := TransportedGroupInductionBimodule.ext (succ_nsmul x.toAlgebra n)
  zsmul_zero' x := TransportedGroupInductionBimodule.ext (zero_zsmul x.toAlgebra)
  zsmul_succ' n x := TransportedGroupInductionBimodule.ext (SubNegMonoid.zsmul_succ' n x.toAlgebra)
  zsmul_neg' n x := TransportedGroupInductionBimodule.ext (SubNegMonoid.zsmul_neg' n x.toAlgebra)
  neg_add_cancel x := TransportedGroupInductionBimodule.ext (neg_add_cancel x.toAlgebra)
  add_comm x y := TransportedGroupInductionBimodule.ext (add_comm x.toAlgebra y.toAlgebra)
  sub_eq_add_neg x y :=
    TransportedGroupInductionBimodule.ext (sub_eq_add_neg x.toAlgebra y.toAlgebra)

noncomputable instance : Module k (TransportedGroupInductionBimodule k eN) where
  smul c x := ⟨c • x.toAlgebra⟩
  one_smul x := TransportedGroupInductionBimodule.ext (one_smul k x.toAlgebra)
  mul_smul c₁ c₂ x := TransportedGroupInductionBimodule.ext (mul_smul c₁ c₂ x.toAlgebra)
  smul_zero c := TransportedGroupInductionBimodule.ext (smul_zero c)
  smul_add c x y := TransportedGroupInductionBimodule.ext (smul_add c x.toAlgebra y.toAlgebra)
  add_smul c₁ c₂ x := TransportedGroupInductionBimodule.ext (add_smul c₁ c₂ x.toAlgebra)
  zero_smul x := TransportedGroupInductionBimodule.ext (zero_smul k x.toAlgebra)

noncomputable instance : Module (MonoidAlgebra k N_G) (TransportedGroupInductionBimodule k eN) where
  smul a x :=
    ⟨MonoidAlgebra.mapDomainRingHom k N_H.subtype
      (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom a) * x.toAlgebra⟩
  one_smul x := TransportedGroupInductionBimodule.ext (by
    change MonoidAlgebra.mapDomainRingHom k N_H.subtype
      (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom 1) * x.toAlgebra = x.toAlgebra
    rw [map_one, map_one, one_mul])
  mul_smul a₁ a₂ x := TransportedGroupInductionBimodule.ext (by
    change MonoidAlgebra.mapDomainRingHom k N_H.subtype
      (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom (a₁ * a₂)) * x.toAlgebra =
      MonoidAlgebra.mapDomainRingHom k N_H.subtype
        (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom a₁) *
        (MonoidAlgebra.mapDomainRingHom k N_H.subtype
          (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom a₂) * x.toAlgebra)
    rw [map_mul, map_mul, mul_assoc])
  smul_zero a := TransportedGroupInductionBimodule.ext (mul_zero _)
  smul_add a x y := TransportedGroupInductionBimodule.ext (mul_add _ x.toAlgebra y.toAlgebra)
  add_smul a₁ a₂ x := TransportedGroupInductionBimodule.ext (by
    change MonoidAlgebra.mapDomainRingHom k N_H.subtype
      (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom (a₁ + a₂)) * x.toAlgebra =
      MonoidAlgebra.mapDomainRingHom k N_H.subtype
        (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom a₁) * x.toAlgebra +
        MonoidAlgebra.mapDomainRingHom k N_H.subtype
          (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom a₂) * x.toAlgebra
    rw [map_add, map_add, add_mul])
  zero_smul x := TransportedGroupInductionBimodule.ext (by
    change MonoidAlgebra.mapDomainRingHom k N_H.subtype
      (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom 0) * x.toAlgebra = 0
    rw [map_zero, map_zero, zero_mul])

noncomputable instance :
    Module (MonoidAlgebra k H)ᵐᵒᵖ (TransportedGroupInductionBimodule k eN) where
  smul b x := ⟨x.toAlgebra * b.unop⟩
  one_smul x := TransportedGroupInductionBimodule.ext (mul_one x.toAlgebra)
  mul_smul b₁ b₂ x := TransportedGroupInductionBimodule.ext (by
    change x.toAlgebra * (b₂.unop * b₁.unop) = (x.toAlgebra * b₂.unop) * b₁.unop
    rw [mul_assoc])
  smul_zero b := TransportedGroupInductionBimodule.ext (zero_mul b.unop)
  smul_add b x y := TransportedGroupInductionBimodule.ext (add_mul x.toAlgebra y.toAlgebra b.unop)
  add_smul b₁ b₂ x := TransportedGroupInductionBimodule.ext (mul_add x.toAlgebra b₁.unop b₂.unop)
  zero_smul x := TransportedGroupInductionBimodule.ext (mul_zero x.toAlgebra)

instance : IsScalarTower k (MonoidAlgebra k N_G) (TransportedGroupInductionBimodule k eN) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    TransportedGroupInductionBimodule.ext (by
      change MonoidAlgebra.mapDomainRingHom k N_H.subtype
          (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom
            (algebraMap k (MonoidAlgebra k N_G) c)) * x.toAlgebra =
        c • x.toAlgebra
      have hmap : MonoidAlgebra.mapDomainRingHom k N_H.subtype
          (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom
            (algebraMap k (MonoidAlgebra k N_G) c)) =
          algebraMap k (MonoidAlgebra k H) c := by
        change MonoidAlgebra.mapDomainRingHom k N_H.subtype
            (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom
              (MonoidAlgebra.single 1 c)) =
          MonoidAlgebra.single 1 c
        simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
      rw [hmap, Algebra.smul_def])

instance : IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ (TransportedGroupInductionBimodule k eN) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    TransportedGroupInductionBimodule.ext (by
      change x.toAlgebra * unop (algebraMap k (MonoidAlgebra k H)ᵐᵒᵖ c) = c • x.toAlgebra
      rw [MulOpposite.algebraMap_apply, unop_op, ← Algebra.commutes, Algebra.smul_def])

instance : SMulCommClass (MonoidAlgebra k N_G) (MonoidAlgebra k H)ᵐᵒᵖ
    (TransportedGroupInductionBimodule k eN) where
  smul_comm a b x :=
    TransportedGroupInductionBimodule.ext (by
      change MonoidAlgebra.mapDomainRingHom k N_H.subtype
          (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom a) *
            (x.toAlgebra * b.unop) =
        (MonoidAlgebra.mapDomainRingHom k N_H.subtype
          (MonoidAlgebra.mapDomainRingHom k eN.toMonoidHom a) *
            x.toAlgebra) * b.unop
      rw [mul_assoc])

end TransportedInstances

/-- The $(kG, kH)$-bimodule $M = kG \otimes_{kN} kH$ connecting two finite groups $G$ and $H$ along
an isomorphism $e_N : N_G \simeq^* N_H$ (`Section 3, Example 3.1`). -/
@[ext]
structure MackeyBimodule (k : Type u) [CommRing k]
    {G : Type v₁} [Group G] {H : Type v₂} [Group H]
    {N_G : Subgroup G} {N_H : Subgroup H} (eN : N_G ≃* N_H) : Type (max u v₁ v₂) where
  /-- Underlying balanced tensor element in $kG \otimes_{kN} kH$. -/
  toTensor : BalancedTensorProduct k (MonoidAlgebra k N_G)
    (GroupRestrictionBimodule k N_G) (TransportedGroupInductionBimodule k eN)

section MackeyInstances

variable (k : Type u) [CommRing k]
  {G : Type v₁} [Group G] {H : Type v₂} [Group H]
  {N_G : Subgroup G} {N_H : Subgroup H} (eN : N_G ≃* N_H)

noncomputable instance : AddCommGroup (MackeyBimodule k eN) where
  add x y := ⟨x.toTensor + y.toTensor⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  nsmul n x := ⟨n • x.toTensor⟩
  zsmul z x := ⟨z • x.toTensor⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ n
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _

noncomputable instance : Module k (MackeyBimodule k eN) where
  smul c x := ⟨c • x.toTensor⟩
  one_smul x := by ext; exact one_smul k _
  mul_smul c₁ c₂ x := by ext; exact mul_smul c₁ c₂ _
  smul_zero c := by ext; exact smul_zero c
  smul_add c x y := by ext; exact smul_add c _ _
  add_smul c₁ c₂ x := by ext; exact add_smul c₁ c₂ _
  zero_smul x := by ext; exact zero_smul k _

noncomputable instance : Module (MonoidAlgebra k G) (MackeyBimodule k eN) :=
  let _ := BalancedTensorProduct.leftModule (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k G)
  { smul := fun a x ↦ ⟨a • x.toTensor⟩
    one_smul := fun x ↦ by ext; exact one_smul _ _
    mul_smul := fun a₁ a₂ x ↦ by ext; exact mul_smul a₁ a₂ _
    smul_zero := fun a ↦ by ext; exact smul_zero a
    smul_add := fun a x y ↦ by ext; exact smul_add a _ _
    add_smul := fun a₁ a₂ x ↦ by ext; exact add_smul a₁ a₂ _
    zero_smul := fun x ↦ by ext; exact zero_smul _ _ }

noncomputable instance : Module (MonoidAlgebra k H)ᵐᵒᵖ (MackeyBimodule k eN) :=
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k H)ᵐᵒᵖ
  { smul := fun b x ↦ ⟨b • x.toTensor⟩
    one_smul := fun x ↦ by ext; exact one_smul _ _
    mul_smul := fun b₁ b₂ x ↦ by ext; exact mul_smul b₁ b₂ _
    smul_zero := fun b ↦ by ext; exact smul_zero b
    smul_add := fun b x y ↦ by ext; exact smul_add b _ _
    add_smul := fun b₁ b₂ x ↦ by ext; exact add_smul b₁ b₂ _
    zero_smul := fun x ↦ by ext; exact zero_smul _ _ }

instance : IsScalarTower k (MonoidAlgebra k G) (MackeyBimodule k eN) :=
  let _ := BalancedTensorProduct.leftModule (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k G)
  let _ := BalancedTensorProduct.leftIsScalarTower (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k G)
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    ext
    exact algebraMap_smul (MonoidAlgebra k G) c x.toTensor

instance : IsScalarTower k (MonoidAlgebra k H)ᵐᵒᵖ (MackeyBimodule k eN) :=
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k H)ᵐᵒᵖ
  let _ := BalancedTensorProduct.rightIsScalarTower (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k H)ᵐᵒᵖ
  IsScalarTower.of_algebraMap_smul fun c x ↦ by
    ext
    exact algebraMap_smul (MonoidAlgebra k H)ᵐᵒᵖ c x.toTensor

instance : SMulCommClass (MonoidAlgebra k G) (MonoidAlgebra k H)ᵐᵒᵖ (MackeyBimodule k eN) :=
  let _ := BalancedTensorProduct.leftModule (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k G)
  let _ := BalancedTensorProduct.rightModule (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k H)ᵐᵒᵖ
  let _ := BalancedTensorProduct.outerSMulCommClass (k := k) (A := MonoidAlgebra k N_G)
    (M := GroupRestrictionBimodule k N_G) (N := TransportedGroupInductionBimodule k eN)
    (MonoidAlgebra k G) (MonoidAlgebra k H)ᵐᵒᵖ
  ⟨fun a b x ↦ by ext; exact smul_comm a b x.toTensor⟩

end MackeyInstances

end TwoGroupMackey

/-! ### Non-Vacuity Witness on Nontrivial Group Algebras -/

section NonVacuity

/-- Trivial 1-dimensional right $kG$-module on $k$. -/
@[ext]
structure TrivialGroupModule (k : Type u) (_G : Type v) : Type u where
  /-- Underlying scalar in $k$. -/
  val : k

instance (k : Type u) [Field k] (G : Type v) :
    AddCommGroup (TrivialGroupModule k G) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc x y z := by ext; exact add_assoc _ _ _
  zero_add x := by ext; exact zero_add _
  add_zero x := by ext; exact add_zero _
  nsmul_zero x := by ext; exact zero_nsmul _
  nsmul_succ n x := by ext; exact succ_nsmul _ n
  zsmul_zero' x := by ext; exact zero_zsmul _
  zsmul_succ' n x := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext; exact neg_add_cancel _
  add_comm x y := by ext; exact add_comm _ _
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg _ _

instance (k : Type u) [Field k] (G : Type v) :
    Module k (TrivialGroupModule k G) where
  smul c x := ⟨c • x.val⟩
  one_smul x := by ext; exact one_smul k _
  mul_smul c₁ c₂ x := by ext; exact mul_smul c₁ c₂ _
  smul_zero c := by ext; exact smul_zero c
  smul_add c x y := by ext; exact smul_add c _ _
  add_smul c₁ c₂ x := by ext; exact add_smul c₁ c₂ _
  zero_smul x := by ext; exact zero_smul k _

/-- Augmentation homomorphism $kG \to k$ sending $\sum_g c_g g \mapsto \sum_g c_g$. -/
noncomputable def augHom (k : Type u) [Field k] (G : Type v) [Group G] :
    MonoidAlgebra k G →+* k :=
  (MonoidAlgebra.lift k k G (1 : G →* k)).toRingHom

private lemma augHom_single (k : Type u) [Field k] (G : Type v) [Group G] (g : G) (c : k) :
    augHom k G (MonoidAlgebra.single g c) = c := by
  change (MonoidAlgebra.lift k k G (1 : G →* k)) (MonoidAlgebra.single g c) = c
  rw [MonoidAlgebra.lift_single]
  simp

private lemma augHom_algebraMap (k : Type u) [Field k] (G : Type v) [Group G] (c : k) :
    augHom k G (algebraMap k (MonoidAlgebra k G) c) = c :=
  AlgHom.commutes (MonoidAlgebra.lift k k G (1 : G →* k)) c

noncomputable instance (k : Type u) [Field k] (G : Type v) [Group G] :
    Module (MonoidAlgebra k G)ᵐᵒᵖ (TrivialGroupModule k G) where
  smul b x := ⟨augHom k G b.unop * x.val⟩
  one_smul x := TrivialGroupModule.ext (by
    change augHom k G 1 * x.val = x.val
    rw [map_one, one_mul])
  mul_smul b₁ b₂ x := TrivialGroupModule.ext (by
    change augHom k G (b₂.unop * b₁.unop) * x.val =
      augHom k G b₁.unop * (augHom k G b₂.unop * x.val)
    rw [map_mul]
    ring)
  smul_zero b := TrivialGroupModule.ext (mul_zero _)
  smul_add b x y := TrivialGroupModule.ext (mul_add _ x.val y.val)
  add_smul b₁ b₂ x := TrivialGroupModule.ext (by
    change augHom k G (b₁.unop + b₂.unop) * x.val =
      augHom k G b₁.unop * x.val + augHom k G b₂.unop * x.val
    rw [map_add, add_mul])
  zero_smul x := TrivialGroupModule.ext (by
    change augHom k G 0 * x.val = 0
    rw [map_zero, zero_mul])

instance (k : Type u) [Field k] (G : Type v) [Group G] :
    IsScalarTower k (MonoidAlgebra k G)ᵐᵒᵖ (TrivialGroupModule k G) :=
  IsScalarTower.of_algebraMap_smul fun c x ↦
    TrivialGroupModule.ext (by
      change augHom k G (unop (algebraMap k (MonoidAlgebra k G)ᵐᵒᵖ c)) * x.val = c * x.val
      rw [MulOpposite.algebraMap_apply, unop_op, augHom_algebraMap])

/-- Simplicity of the 1-dimensional trivial right $kG$-module. -/
theorem isSimpleModule_trivialGroupModule (k : Type u) [Field k] (G : Type v) [Group G] :
    IsSimpleModule (MonoidAlgebra k G)ᵐᵒᵖ (TrivialGroupModule k G) := by
  let _ : Nontrivial (TrivialGroupModule k G) :=
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg TrivialGroupModule.val h)⟩⟩
  rw [isSimpleModule_iff]
  refine { toNontrivial := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩, eq_bot_or_eq_top := fun N ↦ ?_ }
  by_cases hNbot : N = ⊥
  · exact Or.inl hNbot
  · right
    rw [Submodule.eq_top_iff']
    obtain ⟨x, hxN, hx0⟩ : ∃ x ∈ N, x ≠ (0 : TrivialGroupModule k G) := by
      by_contra hall; push Not at hall
      exact hNbot ((Submodule.eq_bot_iff N).mpr hall)
    have hxval : x.val ≠ 0 := fun h0 ↦ hx0 (TrivialGroupModule.ext h0)
    intro y
    have hsmul : (op (algebraMap k (MonoidAlgebra k G) (y.val * x.val⁻¹))) • x = y :=
      TrivialGroupModule.ext (by
        change augHom k G (algebraMap k (MonoidAlgebra k G) (y.val * x.val⁻¹)) * x.val = y.val
        rw [augHom_algebraMap, inv_mul_cancel_right₀ hxval])
    exact hsmul ▸ N.smul_mem _ hxN

/-- Projectivity of the trivial right $kG$-module in characteristic zero (Maschke section). -/
theorem projective_trivialGroupModule_of_charZero
    (k : Type u) [Field k] [CharZero k] (G : Type v) [Group G] [Finite G] :
    Module.Projective (MonoidAlgebra k G)ᵐᵒᵖ (TrivialGroupModule k G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let n : k := (Fintype.card G : k)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let avg : MonoidAlgebra k G := ∑ g : G, MonoidAlgebra.single g (1 : k)
  have havg_mul (g₀ : G) : avg * MonoidAlgebra.single g₀ (1 : k) = avg := by
    simp only [avg, Finset.sum_mul, MonoidAlgebra.single_mul_single, mul_one]
    exact Fintype.sum_bijective (· * g₀) (Group.mulRight_bijective g₀) _ _ (fun _ ↦ rfl)
  have havg_aug : augHom k G avg = n := by
    simp [avg, augHom_single, n]
  let inc : TrivialGroupModule k G →ₗ[(MonoidAlgebra k G)ᵐᵒᵖ] (MonoidAlgebra k G)ᵐᵒᵖ :=
    { toFun := fun c ↦ op ((c.val * n⁻¹) • avg)
      map_add' := fun c₁ c₂ ↦ by
        change op (((c₁.val + c₂.val) * n⁻¹) • avg) =
          op ((c₁.val * n⁻¹) • avg + (c₂.val * n⁻¹) • avg)
        rw [add_mul, add_smul]
      map_smul' := fun b c ↦ by
        rw [RingHom.id_apply]
        change op (((augHom k G b.unop * c.val) * n⁻¹) • avg) = b * op ((c.val * n⁻¹) • avg)
        rw [← op_unop b, ← op_mul]
        congr 1
        induction b.unop using MonoidAlgebra.induction_on with
        | of g =>
          rw [MonoidAlgebra.of_apply, unop_op, augHom_single, one_mul, smul_mul_assoc, havg_mul]
        | add x y hx hy =>
          rw [unop_op] at hx hy ⊢
          rw [map_add (augHom k G), add_mul, add_mul, add_smul, mul_add, hx, hy]
        | smul r x hx =>
          rw [unop_op] at hx ⊢
          have haug_smul : augHom k G (r • x) = r * augHom k G x := by
            change (MonoidAlgebra.lift k k G (1 : G →* k)) (r • x) =
              r * (MonoidAlgebra.lift k k G (1 : G →* k)) x
            rw [map_smul, smul_eq_mul]
          rw [haug_smul, mul_assoc, mul_assoc, mul_smul, ← mul_assoc (augHom k G x), hx,
            mul_smul_comm] }
  let ret : (MonoidAlgebra k G)ᵐᵒᵖ →ₗ[(MonoidAlgebra k G)ᵐᵒᵖ] TrivialGroupModule k G :=
    { toFun := fun x ↦ ⟨augHom k G x.unop⟩
      map_add' := fun x y ↦ by ext; exact map_add _ x.unop y.unop
      map_smul' := fun b x ↦ by
        rw [RingHom.id_apply]
        ext
        change augHom k G (x.unop * b.unop) = augHom k G b.unop * augHom k G x.unop
        rw [map_mul, mul_comm] }
  have hri : ret ∘ₗ inc = LinearMap.id := by
    ext c
    change augHom k G ((c.val * n⁻¹) • avg) = c.val
    rw [Algebra.smul_def, map_mul, augHom_algebraMap, havg_aug, mul_assoc, inv_mul_cancel₀ hn,
      mul_one]
  exact Module.Projective.of_split inc ret hri

/-- Non-vacuity witness: over $k = \overline{\mathbb{Q}}$, the nontrivial group $G = S_2$ and its
subgroup $H = \{1\}$ satisfy every hypothesis of Corollary 1.2 (`robinson_benson_webb_reciprocity`)
and Theorem 1.1 (`koshitani_reciprocity`), with both sides equal to $1$. -/
theorem exists_nontrivial_robinson_benson_webb_witness :
    let k := AlgebraicClosure ℚ
    let G := Equiv.Perm (Fin 2)
    let H : Subgroup G := ⊥
    let S := TrivialGroupModule k G
    let T := TrivialGroupModule k H
    have : IsSimpleModule (MonoidAlgebra k G)ᵐᵒᵖ S := isSimpleModule_trivialGroupModule k G
    have : IsSimpleModule (MonoidAlgebra k H)ᵐᵒᵖ T := isSimpleModule_trivialGroupModule k H
    have : Module.Projective (MonoidAlgebra k G)ᵐᵒᵖ S :=
      projective_trivialGroupModule_of_charZero k G
    have : Module.Projective (MonoidAlgebra k H)ᵐᵒᵖ T :=
      projective_trivialGroupModule_of_charZero k H
    have : IsNoetherian (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S) ∧
        IsArtinian (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S) := by
      let eS : S ≃ₗ[k] k :=
        { toFun := fun (x : TrivialGroupModule k G) ↦ x.val
          invFun := fun c ↦ (⟨c⟩ : TrivialGroupModule k G)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have : FiniteDimensional k (MonoidAlgebra k H)ᵐᵒᵖ :=
        Module.Finite.equiv (MulOpposite.opLinearEquiv k)
      have : IsArtinianRing (MonoidAlgebra k H)ᵐᵒᵖ :=
        RelEmbedding.wellFounded
          ⟨⟨Submodule.restrictScalars k, Submodule.restrictScalars_injective k _ _⟩, Iff.rfl⟩
          (inferInstance : IsArtinian k (MonoidAlgebra k H)ᵐᵒᵖ)
      have : FiniteDimensional k (ResRightModule k H S) :=
        Module.Finite.equiv ((ResRightModule.toLinearEquiv k H S).trans eS).symm
      have : Module.Finite (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S) :=
        Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k H)ᵐᵒᵖ _
      have hArtRes : IsArtinian (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S) :=
        RelEmbedding.wellFounded
          ⟨⟨Submodule.restrictScalars k, Submodule.restrictScalars_injective k _ _⟩, Iff.rfl⟩
          (inferInstance : IsArtinian k (ResRightModule k H S))
      exact ⟨inferInstance, hArtRes⟩
    have : IsNoetherian (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T) ∧
        IsArtinian (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T) := by
      let eIndT :
          BalancedTensorProduct k (MonoidAlgebra k H) T (GroupInductionBimodule k H) ≃ₗ[k]
            IndRightModule k H T :=
        { toFun := IndRightModule.mk
          invFun := IndRightModule.toTensor
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let ψ : TensorProduct k T (GroupInductionBimodule k H) →ₗ[k] IndRightModule k H T :=
        eIndT.toLinearMap.comp (TensorProduct.lift (BalancedTensorProduct.mk k (MonoidAlgebra k H)))
      have hsurj : Function.Surjective ψ := fun z ↦ by
        rcases z with ⟨z⟩
        induction z using BalancedTensorProduct.induction_on with
        | ht t y =>
          refine ⟨t ⊗ₜ[k] y, ?_⟩
          simp [ψ, eIndT, TensorProduct.lift.tmul]
        | ha x y hx hy =>
          obtain ⟨tx, htx⟩ := hx
          obtain ⟨ty, hty⟩ := hy
          refine ⟨tx + ty, ?_⟩
          rw [map_add, htx, hty]
          rfl
      let eT : T ≃ₗ[k] k :=
        { toFun := fun (x : TrivialGroupModule k H) ↦ x.val
          invFun := fun c ↦ (⟨c⟩ : TrivialGroupModule k H)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let eInd : GroupInductionBimodule k H ≃ₗ[k] MonoidAlgebra k G :=
        { toFun := GroupInductionBimodule.toAlgebra
          invFun := GroupInductionBimodule.mk
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have : FiniteDimensional k (MonoidAlgebra k G)ᵐᵒᵖ :=
        Module.Finite.equiv (MulOpposite.opLinearEquiv k)
      have : IsArtinianRing (MonoidAlgebra k G)ᵐᵒᵖ :=
        RelEmbedding.wellFounded
          ⟨⟨Submodule.restrictScalars k, Submodule.restrictScalars_injective k _ _⟩, Iff.rfl⟩
          (inferInstance : IsArtinian k (MonoidAlgebra k G)ᵐᵒᵖ)
      have : FiniteDimensional k T := Module.Finite.equiv eT.symm
      have : FiniteDimensional k (GroupInductionBimodule k H) := Module.Finite.equiv eInd.symm
      have : FiniteDimensional k (IndRightModule k H T) := Module.Finite.of_surjective ψ hsurj
      have : Module.Finite (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T) :=
        Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k G)ᵐᵒᵖ _
      have hArtInd : IsArtinian (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T) :=
        RelEmbedding.wellFounded
          ⟨⟨Submodule.restrictScalars k, Submodule.restrictScalars_injective k _ _⟩, Iff.rfl⟩
          (inferInstance : IsArtinian k (IndRightModule k H T))
      exact ⟨inferInstance, hArtInd⟩
    Nontrivial G ∧
      ∀ [IsArtinian (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S)]
        [IsArtinian (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T)],
        TauCeti.indecomposableMultiplicity (MonoidAlgebra k H)ᵐᵒᵖ (ResRightModule k H S) T =
          TauCeti.indecomposableMultiplicity (MonoidAlgebra k G)ᵐᵒᵖ (IndRightModule k H T) S := by
  intro k G H S T _ _ _ _ hS hT
  have := hS.1
  have := hT.1
  refine ⟨⟨1, Equiv.swap 0 1, by decide⟩, ?_⟩
  exact robinson_benson_webb_reciprocity H
    (TauCeti.isProjectiveCover_id (R := (MonoidAlgebra k G)ᵐᵒᵖ) (M := S))
    (TauCeti.isProjectiveCover_id (R := (MonoidAlgebra k H)ᵐᵒᵖ) (M := T))

end NonVacuity

end Papers.arxiv_2605_09380
