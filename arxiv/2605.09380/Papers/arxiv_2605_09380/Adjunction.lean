module

public import Papers.arxiv_2605_09380.SymmetricAlgebra
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DualHom

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tensor–Hom Adjunction for Symmetric Algebras and Bimodules

This module proves the tensor–Hom adjunction for balanced tensor products over finite-dimensional
symmetric algebras: for a finite-dimensional symmetric $k$-algebra $B$, an $(A, B)$-bimodule $M$
that is finitely generated projective as a right $B$-module, a right $A$-module $U$, and a right
$B$-module $V$, there is a natural $k$-linear isomorphism
$$\mathrm{Hom}_A(U, V \otimes_B M^*) \simeq_k \mathrm{Hom}_B(U \otimes_A M, V)$$
and consequently equality of $k$-dimensions when both Hom spaces are finite-dimensional.

## Main declarations

- `Papers.arxiv_2605_09380.balancedTensorHomEquiv`: general tensor–Hom adjunction
  $\mathrm{Hom}_B(U \otimes_A M, V) \simeq_k \mathrm{Hom}_A(U, \mathrm{Hom}_B(M, V))$ for an
  $(A, B)$-bimodule $M$.
- `Papers.arxiv_2605_09380.tensorBimoduleDualEquivHom`: evaluation equivalence
  $V \otimes_B M^* \simeq_{A^{\mathrm{op}}} \mathrm{Hom}_B(M, V)$ when $B$ is symmetric and $M$ is
  finitely generated projective as a right $B$-module.
- `Papers.arxiv_2605_09380.symmetricBimoduleHomEquiv`: natural $k$-linear equivalence
  $\mathrm{Hom}_A(U, V \otimes_B M^*) \simeq_k \mathrm{Hom}_B(U \otimes_A M, V)$.
- `Papers.arxiv_2605_09380.symmetricBimoduleHomEquiv_natural_left` and
  `Papers.arxiv_2605_09380.symmetricBimoduleHomEquiv_natural_right`: naturality of
  `symmetricBimoduleHomEquiv` in $U$ and $V$.
- `Papers.arxiv_2605_09380.finrank_hom_tensorBimoduleDual_eq`: equality of $k$-dimensions
  $\dim_k \mathrm{Hom}_A(U, V \otimes_B M^*) = \dim_k \mathrm{Hom}_B(U \otimes_A M, V)$.

## Source correspondence

- `Robinson-Benson-Webb-arXiv.tex`, Section 2, Equation `(4)` (citing `[Lin18, Theorem 2.12.7]`).
-/

public section

namespace Papers.arxiv_2605_09380

open MulOpposite TauCeti

universe u v₁ v₂ w u₁ u₂ u₃

/-! ### General Tensor–Hom Adjunction for Balanced Tensor Products -/

section TensorHom

variable {k : Type u} [CommRing k]
  {A : Type v₁} [Ring A] [Algebra k A]
  {B : Type v₂} [Ring B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

attribute [local instance] BalancedTensorProduct.rightModule
  BalancedTensorProduct.rightSMulCommClass BalancedTensorProduct.rightIsScalarTower

private def homRightBimoduleSMul
    {V : Type u₂} [AddCommGroup V] [Module Bᵐᵒᵖ V]
    (a : Aᵐᵒᵖ) (g : M →ₗ[Bᵐᵒᵖ] V) : M →ₗ[Bᵐᵒᵖ] V where
  toFun m := g (a.unop • m)
  map_add' m₁ m₂ := by rw [smul_add, map_add]
  map_smul' b m := by rw [RingHom.id_apply, smul_comm, g.map_smul]

/-- Right $A$-module action on $\mathrm{Hom}_B(M, V)$ induced by the left $A$-action on an
$(A, B)$-bimodule $M$. -/
@[instance_reducible]
def homRightBimoduleAction
    (V : Type u₂) [AddCommGroup V] [Module Bᵐᵒᵖ V] :
    Module Aᵐᵒᵖ (M →ₗ[Bᵐᵒᵖ] V) where
  smul := homRightBimoduleSMul
  one_smul g := LinearMap.ext fun m ↦ by change g ((1 : Aᵐᵒᵖ).unop • m) = g m; simp
  mul_smul a₁ a₂ g := LinearMap.ext fun m ↦ by
    change g ((a₁ * a₂).unop • m) = g (a₂.unop • a₁.unop • m)
    simp [unop_mul, mul_smul]
  smul_zero a := LinearMap.ext fun m ↦ by
    change (0 : M →ₗ[Bᵐᵒᵖ] V) (a.unop • m) = 0; simp
  smul_add _ _ _ := LinearMap.ext fun _ ↦ rfl
  add_smul a₁ a₂ g := LinearMap.ext fun m ↦ by
    change g ((a₁ + a₂).unop • m) = g (a₁.unop • m) + g (a₂.unop • m)
    simp [unop_add, add_smul]
  zero_smul g := LinearMap.ext fun m ↦ by
    change g ((0 : Aᵐᵒᵖ).unop • m) = 0; simp

attribute [local instance] homRightBimoduleAction

scoped instance smulCommClassOpRightOfIsScalarTower
    {R : Type*} [Ring R] [Algebra k R]
    {X : Type*} [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X] [IsScalarTower k Rᵐᵒᵖ X] :
    SMulCommClass Rᵐᵒᵖ k X where
  smul_comm r c x := by
    rw [← algebraMap_smul Rᵐᵒᵖ c x, ← mul_smul, ← Algebra.commutes, mul_smul, algebraMap_smul]

private lemma homRightBimoduleAction_apply (V : Type u₂) [AddCommGroup V] [Module Bᵐᵒᵖ V]
    (a : Aᵐᵒᵖ) (g : M →ₗ[Bᵐᵒᵖ] V) (m : M) :
    (a • g) m = g (a.unop • m) := (rfl)

scoped instance homRightBimoduleIsScalarTower (V : Type u₂) [AddCommGroup V] [Module k V]
    [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V] : IsScalarTower k Aᵐᵒᵖ (M →ₗ[Bᵐᵒᵖ] V) :=
  IsScalarTower.of_algebraMap_smul fun (c : k) g ↦ LinearMap.ext fun m ↦ by
    change g (unop (algebraMap k Aᵐᵒᵖ c) • m) = c • g m
    rw [MulOpposite.algebraMap_apply, unop_op, algebraMap_smul]
    exact (g.restrictScalars k).map_smul c m

private def balancedTensorHomToFun
    (U : Type u₁) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U]
    (V : Type u₂) [AddCommGroup V] [Module Bᵐᵒᵖ V]
    (f : BalancedTensorProduct k A U M →ₗ[Bᵐᵒᵖ] V) : U →ₗ[Aᵐᵒᵖ] (M →ₗ[Bᵐᵒᵖ] V) where
  toFun u :=
    { toFun := fun m ↦ f (BalancedTensorProduct.tmul k A u m)
      map_add' := fun m₁ m₂ ↦ by rw [BalancedTensorProduct.tmul_add, map_add]
      map_smul' := fun b m ↦ by
        rw [← BalancedTensorProduct.smul_tmul_right, f.map_smul, RingHom.id_apply] }
  map_add' u₁ u₂ := LinearMap.ext fun m ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      BalancedTensorProduct.add_tmul, map_add]
  map_smul' a u := LinearMap.ext fun m ↦ by
    simp only [RingHom.id_apply, homRightBimoduleAction_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← op_unop a, BalancedTensorProduct.balance k A a.unop u m, unop_op]

private def balancedTensorHomInvFun
    (U : Type u₁) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V]
    (g : U →ₗ[Aᵐᵒᵖ] (M →ₗ[Bᵐᵒᵖ] V)) : BalancedTensorProduct k A U M →ₗ[Bᵐᵒᵖ] V where
  toFun := BalancedTensorProduct.lift
    { toFun := fun u ↦ (g u).restrictScalars k
      map_add' := fun u₁ u₂ ↦ by rw [map_add, LinearMap.restrictScalars_add]
      map_smul' := fun c u ↦ by
        rw [g.map_smul_of_tower, LinearMap.restrictScalars_smul, RingHom.id_apply] }
    (fun a u m ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrictScalars]
      have ha := LinearMap.congr_fun (g.map_smul (op a) u) m
      simp [homRightBimoduleAction_apply])
  map_add' x y := map_add _ x y
  map_smul' b x := by
    rw [RingHom.id_apply]
    induction x using BalancedTensorProduct.induction_on with
    | ht u m =>
      rw [BalancedTensorProduct.smul_tmul_right, BalancedTensorProduct.lift_tmul]
      simp [(g u).map_smul b m]
    | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- Tensor–Hom adjunction for balanced tensor products: for a right $A$-module $U$, an
$(A, B)$-bimodule $M$, and a right $B$-module $V$,
$\mathrm{Hom}_B(U \otimes_A M, V) \simeq_k \mathrm{Hom}_A(U, \mathrm{Hom}_B(M, V))$. -/
def balancedTensorHomEquiv
    (U : Type u₁) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V] :
    (BalancedTensorProduct k A U M →ₗ[Bᵐᵒᵖ] V) ≃ₗ[k] (U →ₗ[Aᵐᵒᵖ] (M →ₗ[Bᵐᵒᵖ] V)) where
  toFun := balancedTensorHomToFun U V
  invFun := balancedTensorHomInvFun U V
  left_inv f := LinearMap.ext fun x ↦ by
    induction x using BalancedTensorProduct.induction_on with
    | ht u m => simp [balancedTensorHomToFun, balancedTensorHomInvFun]
    | ha x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv g := LinearMap.ext fun u ↦ LinearMap.ext fun m ↦ by
    simp [balancedTensorHomToFun, balancedTensorHomInvFun]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem balancedTensorHomEquiv_apply_apply
    {U : Type u₁} [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    {V : Type u₂} [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V]
    (f : BalancedTensorProduct k A U M →ₗ[Bᵐᵒᵖ] V) (u : U) (m : M) :
    balancedTensorHomEquiv (k := k) (A := A) (B := B) U V f u m =
      f (BalancedTensorProduct.tmul k A u m) := (rfl)

@[simp, grind =]
theorem balancedTensorHomEquiv_symm_apply_tmul
    {U : Type u₁} [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    {V : Type u₂} [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V]
    (g : U →ₗ[Aᵐᵒᵖ] (M →ₗ[Bᵐᵒᵖ] V)) (u : U) (m : M) :
    (balancedTensorHomEquiv (k := k) (A := A) (B := B) U V).symm g
        (BalancedTensorProduct.tmul k A u m) = g u m := by
  simp [balancedTensorHomEquiv, balancedTensorHomInvFun]

end TensorHom

/-! ### Evaluation and Symmetric Algebra Adjunction -/

section SymmetricAdjunction

variable {k : Type u} [Field k]
  {A : Type v₁} [Ring A] [Algebra k A] [FiniteDimensional k A]
  {B : Type v₂} [Ring B] [Algebra k B] [FiniteDimensional k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

attribute [local instance] homRightBimoduleAction

/-- Right $B$-module action on $U \otimes_A M$ inherited from the right $B$-action on $M$. -/
@[expose, instance_reducible]
def tensorBimoduleRightModule
    (U : Type u₁) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] :
    Module Bᵐᵒᵖ (BalancedTensorProduct k A U M) :=
  BalancedTensorProduct.rightModule Bᵐᵒᵖ

attribute [local instance] tensorBimoduleRightModule

/-- Right $A$-module action on $V \otimes_B M^*$ inherited from the right $A$-action on $M^*$. -/
@[expose, instance_reducible]
def tensorBimoduleDualRightModule
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] :
    Module Aᵐᵒᵖ (BalancedTensorProduct k B V (BimoduleDual k A B M)) :=
  BalancedTensorProduct.rightModule Aᵐᵒᵖ

attribute [local instance] tensorBimoduleDualRightModule

scoped instance tensorBimoduleDualRightIsScalarTower
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] :
    IsScalarTower k Aᵐᵒᵖ (BalancedTensorProduct k B V (BimoduleDual k A B M)) :=
  BalancedTensorProduct.rightIsScalarTower Aᵐᵒᵖ

private def rightDualToOpDual : (M →ₗ[Bᵐᵒᵖ] B) ≃ₗ[k] Module.Dual Bᵐᵒᵖ M where
  toFun α :=
    { toFun := fun m ↦ op (α m)
      map_add' := fun m₁ m₂ ↦ by rw [map_add, op_add]
      map_smul' := fun b m ↦ by
        rw [RingHom.id_apply, α.map_smul, MulOpposite.smul_eq_mul_unop, op_mul, op_unop,
          smul_eq_mul] }
  invFun β :=
    { toFun := fun m ↦ unop (β m)
      map_add' := fun m₁ m₂ ↦ by rw [map_add, unop_add]
      map_smul' := fun b m ↦ by
        rw [RingHom.id_apply, β.map_smul, smul_eq_mul, unop_mul, MulOpposite.smul_eq_mul_unop] }
  left_inv α := LinearMap.ext fun m ↦ unop_op (α m)
  right_inv β := LinearMap.ext fun m ↦ op_unop (β m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [FiniteDimensional k B] [Module k M] [IsScalarTower k Bᵐᵒᵖ M] in
private lemma rightDualToOpDual_smul (b : B) (α : M →ₗ[Bᵐᵒᵖ] B) :
    rightDualToOpDual (k := k) (b • α) = op (op b) • rightDualToOpDual (k := k) α := by
  ext m
  simp [rightDualToOpDual, MulOpposite.smul_eq_mul_unop, op_mul]

omit [FiniteDimensional k B] [Module k M] [IsScalarTower k Bᵐᵒᵖ M] in
private lemma rightDualToOpDual_symm_smul (b : Bᵐᵒᵖ) (β : Module.Dual Bᵐᵒᵖ M) :
    (rightDualToOpDual (k := k)).symm (op b • β) =
      b.unop • (rightDualToOpDual (k := k)).symm β := by
  ext m
  simp [rightDualToOpDual, MulOpposite.smul_eq_mul_unop, unop_mul]

/-- Swap equivalence identifying $V \otimes_B M^*$ with
$\mathrm{Hom}_{B^{\mathrm{op}}}(M, B^{\mathrm{op}}) \otimes_{B^{\mathrm{op}}} V$
when $B$ is a finite-dimensional symmetric $k$-algebra. -/
private noncomputable def swapTensorBimoduleDual (hB : IsSymmetricAlgebra k B)
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] :
    BalancedTensorProduct k B V (BimoduleDual k A B M) ≃ₗ[k]
      BalancedTensorProduct k Bᵐᵒᵖ (Module.Dual Bᵐᵒᵖ M) V :=
  let φ : BimoduleDual k A B M ≃ₗ[k] Module.Dual Bᵐᵒᵖ M :=
    (BimoduleDual.homRightEquiv (A := A) hB).symm.trans rightDualToOpDual
  LinearEquiv.ofLinearMap
    (BalancedTensorProduct.lift
      ({ toFun := fun v ↦
           { toFun := fun f ↦ BalancedTensorProduct.tmul k Bᵐᵒᵖ (φ f) v
             map_add' := fun f₁ f₂ ↦ by rw [map_add, BalancedTensorProduct.add_tmul]
             map_smul' := fun c f ↦ by
               rw [map_smul, BalancedTensorProduct.smul_tmul, RingHom.id_apply] }
         map_add' := fun v₁ v₂ ↦ LinearMap.ext fun f ↦ by
           simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
             BalancedTensorProduct.tmul_add]
         map_smul' := fun c v ↦ LinearMap.ext fun f ↦ by
           simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
             BalancedTensorProduct.tmul_smul] } :
        V →ₗ[k] BimoduleDual k A B M →ₗ[k]
          BalancedTensorProduct k Bᵐᵒᵖ (Module.Dual Bᵐᵒᵖ M) V)
      (fun (b : B) (v : V) (f : BimoduleDual k A B M) ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hL : φ (b • f) = op (op b) • φ f := by
          have h1 : (BimoduleDual.homRightEquiv (A := A) hB).symm (b • f) =
              b • (BimoduleDual.homRightEquiv (A := A) hB).symm f := by
            apply (BimoduleDual.homRightEquiv (A := A) hB).injective
            rw [LinearEquiv.apply_symm_apply, BimoduleDual.homRightEquiv_smul_left,
              LinearEquiv.apply_symm_apply]
          simp only [φ, LinearEquiv.trans_apply, h1]
          exact rightDualToOpDual_smul b _
        rw [hL]
        exact (BalancedTensorProduct.balance k Bᵐᵒᵖ (op b) (φ f) v).symm))
    (BalancedTensorProduct.lift
      ({ toFun := fun β ↦
           { toFun := fun v ↦ BalancedTensorProduct.tmul k B v (φ.symm β)
             map_add' := fun v₁ v₂ ↦ by rw [BalancedTensorProduct.add_tmul]
             map_smul' := fun c v ↦ by
               rw [BalancedTensorProduct.smul_tmul, RingHom.id_apply] }
         map_add' := fun β₁ β₂ ↦ LinearMap.ext fun v ↦ by
           simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
             BalancedTensorProduct.tmul_add]
         map_smul' := fun c β ↦ LinearMap.ext fun v ↦ by
           simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
             map_smul, BalancedTensorProduct.tmul_smul] } :
        Module.Dual Bᵐᵒᵖ M →ₗ[k] V →ₗ[k]
          BalancedTensorProduct k B V (BimoduleDual k A B M))
      (fun (b : Bᵐᵒᵖ) (β : Module.Dual Bᵐᵒᵖ M) (v : V) ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hR : φ.symm (op b • β) = b.unop • φ.symm β := by
          have h1 := rightDualToOpDual_symm_smul (k := k) b β
          simp only [φ, LinearEquiv.symm_trans_apply, h1]
          exact BimoduleDual.homRightEquiv_smul_left (A := A) hB b.unop _
        rw [hR]
        exact (BalancedTensorProduct.balance k B b.unop v (φ.symm β)).symm))
    (by
      apply BalancedTensorProduct.hom_ext
      intro β v
      simp)
    (by
      apply BalancedTensorProduct.hom_ext
      intro v f
      simp)

/-- For a finite-dimensional symmetric $k$-algebra $B$ and an $(A, B)$-bimodule $M$ that is
finitely generated projective as a right $B$-module, evaluation yields a right $A$-linear
isomorphism $V \otimes_B M^* \simeq_{A^{\mathrm{op}}} \mathrm{Hom}_B(M, V)$. -/
noncomputable def tensorBimoduleDualEquivHom (hB : IsSymmetricAlgebra k B)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V] :
    BalancedTensorProduct k B V (BimoduleDual k A B M) ≃ₗ[Aᵐᵒᵖ] (M →ₗ[Bᵐᵒᵖ] V) :=
  let e := (swapTensorBimoduleDual hB V).trans
    (LinearEquiv.ofBijective (TauCeti.balancedDualTensorHom k Bᵐᵒᵖ M V)
      (TauCeti.balancedDualTensorHom_bijective k Bᵐᵒᵖ))
  { toFun := e
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_add' := e.map_add
    map_smul' := fun a z ↦ by
      rw [RingHom.id_apply]
      induction z using BalancedTensorProduct.induction_on with
      | ht v f =>
        ext m
        have hR : (BimoduleDual.homRightEquiv (A := A) hB).symm (a • f) =
            ((BimoduleDual.homRightEquiv (A := A) hB).symm f) ∘ₗ
              DistribSMul.toLinearMap Bᵐᵒᵖ M a.unop := by
          apply (BimoduleDual.homRightEquiv (A := A) hB).injective
          rw [LinearEquiv.apply_symm_apply, BimoduleDual.homRightEquiv_smul_right,
            LinearEquiv.apply_symm_apply]
        rw [BalancedTensorProduct.smul_tmul_right]
        simp only [e, swapTensorBimoduleDual, LinearEquiv.trans_apply,
          LinearEquiv.coe_ofLinearMap, BalancedTensorProduct.lift_tmul, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.ofBijective_apply,
          balancedDualTensorHom_tmul, hR, rightDualToOpDual, DistribSMul.toLinearMap_apply,
          LinearMap.comp_apply, homRightBimoduleAction_apply]
      | ha x y hx hy =>
        rw [smul_add, map_add, map_add, smul_add, hx, hy] }

omit [FiniteDimensional k A] in
@[simp, grind =]
theorem tensorBimoduleDualEquivHom_tmul_apply (hB : IsSymmetricAlgebra k B)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    {V : Type u₂} [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V]
    (v : V) (f : BimoduleDual k A B M) (m : M) :
    tensorBimoduleDualEquivHom hB V (BalancedTensorProduct.tmul k B v f) m =
      op ((BimoduleDual.homRightEquiv (A := A) hB).symm f m) • v := by
  simp [tensorBimoduleDualEquivHom, swapTensorBimoduleDual, rightDualToOpDual]

/-- **Symmetric Bimodule Tensor–Hom Adjunction** (`[Lin18, Theorem 2.12.7]`): if $B$ is a
finite-dimensional symmetric $k$-algebra and $M$ is an $(A, B)$-bimodule that is finitely generated
projective as a right $B$-module, then for any right $A$-module $U$ and right $B$-module $V$,
$$\mathrm{Hom}_A(U, V \otimes_B M^*) \simeq_k \mathrm{Hom}_B(U \otimes_A M, V).$$ -/
noncomputable def symmetricBimoduleHomEquiv (hB : IsSymmetricAlgebra k B)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    (U : Type u₁) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V] :
    (U →ₗ[Aᵐᵒᵖ] BalancedTensorProduct k B V (BimoduleDual k A B M)) ≃ₗ[k]
      (BalancedTensorProduct k A U M →ₗ[Bᵐᵒᵖ] V) :=
  let ePost : (U →ₗ[Aᵐᵒᵖ] BalancedTensorProduct k B V (BimoduleDual k A B M)) ≃ₗ[k]
      (U →ₗ[Aᵐᵒᵖ] (M →ₗ[Bᵐᵒᵖ] V)) :=
    { toFun := fun φ ↦ (tensorBimoduleDualEquivHom hB V).toLinearMap ∘ₗ φ
      invFun := fun ψ ↦ (tensorBimoduleDualEquivHom hB V).symm.toLinearMap ∘ₗ ψ
      left_inv := fun _ ↦ LinearMap.ext fun _ ↦
        (tensorBimoduleDualEquivHom hB V).symm_apply_apply _
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦
        (tensorBimoduleDualEquivHom hB V).apply_symm_apply _
      map_add' := fun _ _ ↦ LinearMap.comp_add _ _ _
      map_smul' := fun _ _ ↦ LinearMap.comp_smul _ _ _ }
  ePost.trans (balancedTensorHomEquiv U V).symm

omit [FiniteDimensional k A] in
@[simp, grind =]
theorem symmetricBimoduleHomEquiv_apply_tmul (hB : IsSymmetricAlgebra k B)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    {U : Type u₁} [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    {V : Type u₂} [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V]
    (φ : U →ₗ[Aᵐᵒᵖ] BalancedTensorProduct k B V (BimoduleDual k A B M)) (u : U) (m : M) :
    symmetricBimoduleHomEquiv hB U V φ (BalancedTensorProduct.tmul k A u m) =
      tensorBimoduleDualEquivHom hB V (φ u) m := by
  simp [symmetricBimoduleHomEquiv]

omit [FiniteDimensional k A] in
/-- Naturality of `symmetricBimoduleHomEquiv` with respect to right $A$-linear maps on the
left argument $U$. -/
theorem symmetricBimoduleHomEquiv_natural_left (hB : IsSymmetricAlgebra k B)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    {U : Type u₁} {U' : Type u₃}
    [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    [AddCommGroup U'] [Module k U'] [Module Aᵐᵒᵖ U'] [IsScalarTower k Aᵐᵒᵖ U']
    {V : Type u₂} [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V]
    (α : U' →ₗ[Aᵐᵒᵖ] U)
    (φ : U →ₗ[Aᵐᵒᵖ] BalancedTensorProduct k B V (BimoduleDual k A B M)) :
    symmetricBimoduleHomEquiv hB U' V (φ ∘ₗ α) =
      (symmetricBimoduleHomEquiv hB U V φ) ∘ₗ
        ({ toFun := BalancedTensorProduct.map (α.restrictScalars k) LinearMap.id
            (fun a u ↦ by
              have ha := α.map_smul (op a) u
              simp [ha])
            (fun _ _ ↦ rfl)
           map_add' := fun x y ↦ map_add _ x y
           map_smul' := fun b z ↦ by
             rw [RingHom.id_apply]
             induction z using BalancedTensorProduct.induction_on with
             | ht u' m =>
               rw [BalancedTensorProduct.smul_tmul_right, BalancedTensorProduct.map_tmul,
                 BalancedTensorProduct.map_tmul, BalancedTensorProduct.smul_tmul_right]
               rfl
             | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] } :
          BalancedTensorProduct k A U' M →ₗ[Bᵐᵒᵖ] BalancedTensorProduct k A U M) := by
  ext z
  induction z using BalancedTensorProduct.induction_on with
  | ht u' m => simp [symmetricBimoduleHomEquiv_apply_tmul]
  | ha x y hx hy => simp [hx, hy]

omit [FiniteDimensional k A] in
/-- Naturality of `symmetricBimoduleHomEquiv` with respect to right $B$-linear maps on the
right argument $V$. -/
theorem symmetricBimoduleHomEquiv_natural_right (hB : IsSymmetricAlgebra k B)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    {U : Type u₁} [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    {V : Type u₂} {V' : Type u₃}
    [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V]
    [AddCommGroup V'] [Module k V'] [Module Bᵐᵒᵖ V'] [IsScalarTower k Bᵐᵒᵖ V']
    (β : V →ₗ[Bᵐᵒᵖ] V')
    (φ : U →ₗ[Aᵐᵒᵖ] BalancedTensorProduct k B V (BimoduleDual k A B M)) :
    symmetricBimoduleHomEquiv hB U V'
        (({ toFun := BalancedTensorProduct.map (β.restrictScalars k) LinearMap.id
             (fun b v ↦ by
               have hb := β.map_smul (op b) v
               simp [hb])
             (fun _ _ ↦ rfl)
            map_add' := fun x y ↦ map_add _ x y
            map_smul' := fun a z ↦ by
              rw [RingHom.id_apply]
              induction z using BalancedTensorProduct.induction_on with
              | ht v f =>
                rw [BalancedTensorProduct.smul_tmul_right, BalancedTensorProduct.map_tmul,
                  BalancedTensorProduct.map_tmul, BalancedTensorProduct.smul_tmul_right]
                rfl
              | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] } :
          BalancedTensorProduct k B V (BimoduleDual k A B M) →ₗ[Aᵐᵒᵖ]
            BalancedTensorProduct k B V' (BimoduleDual k A B M)) ∘ₗ φ) =
      β ∘ₗ symmetricBimoduleHomEquiv hB U V φ := by
  ext z
  induction z using BalancedTensorProduct.induction_on with
  | ht u m =>
    simp only [LinearMap.comp_apply, symmetricBimoduleHomEquiv_apply_tmul]
    induction φ u using BalancedTensorProduct.induction_on with
    | ht v f =>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, BalancedTensorProduct.map_tmul,
        LinearMap.id_apply, tensorBimoduleDualEquivHom_tmul_apply, LinearMap.coe_restrictScalars]
      exact (β.map_smul _ v).symm
    | ha x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | ha x y hx hy => simp [hx, hy]

omit [FiniteDimensional k A] in
/-- Dimension equality (`[Lin18, Theorem 2.12.7]`, Equation `(4)`):
$\dim_k \mathrm{Hom}_A(U, V \otimes_B M^*) = \dim_k \mathrm{Hom}_B(U \otimes_A M, V)$. -/
theorem finrank_hom_tensorBimoduleDual_eq (hB : IsSymmetricAlgebra k B)
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    (U : Type u₁) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V] :
    Module.finrank k (U →ₗ[Aᵐᵒᵖ] BalancedTensorProduct k B V (BimoduleDual k A B M)) =
      Module.finrank k (BalancedTensorProduct k A U M →ₗ[Bᵐᵒᵖ] V) :=
  (symmetricBimoduleHomEquiv hB U V).finrank_eq

end SymmetricAdjunction

end Papers.arxiv_2605_09380

end
