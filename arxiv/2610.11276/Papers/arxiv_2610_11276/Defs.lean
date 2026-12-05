module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeo Koshitani and Taro Sakurai,
"Reciprocity for projective and injective direct summands", arXiv:2610.11276 (v1),
https://arxiv.org/abs/2610.11276.
Original paper copyright (c) 2026 Shigeo Koshitani and Taro Sakurai, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_11276/README.md.
-/

public import PaperLib.RingTheory.Artinian.ProjectiveFree
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.Algebra.Module.Dual.ProjectiveInjective
public import TauCeti.Algebra.Module.Injective.DivisionRing
public import TauCeti.Algebra.Module.Injective.Envelope.Existence
public import TauCeti.Algebra.Module.Injective.Envelope.FiniteDimensional
public import TauCeti.Algebra.Module.Injective.Frobenius
public import TauCeti.Algebra.Module.ProjectiveCover.Existence
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.DualHom
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.OuterFactors
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Pi
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
public import TauCeti.RingTheory.MatlisDuality.ArtinAlgebra
public import TauCeti.RingTheory.Semisimple.Schur

/-!
# Definitions for Reciprocity of Projective and Injective Direct Summands

This module sets up the foundational module-theoretic, bimodule-theoretic, and stable-homological
definitions for `arXiv:2610.11276v1` (*Reciprocity for projective and injective direct summands*,
by Shigeo Koshitani and Taro Sakurai).

Throughout, right modules over an algebra $A$ are represented as left modules over the opposite
algebra $A^{\mathrm{op}}$ (`Module Aᵐᵒᵖ`), and $(A, B)$-bimodules carry commuting actions
`[Module A M]` and `[Module Bᵐᵒᵖ M]` (`[SMulCommClass A Bᵐᵒᵖ M]`) compatible with the ground field
$F$.

## Main declarations

- `Papers.arxiv_2610_11276.RightTensor`, `Papers.arxiv_2610_11276.LeftTensor`: balanced tensor
  products $X \otimes_A M$ (carrying the outer right $B$-action) and $M \otimes_B N$ (carrying the
  outer left $A$-action), exposed over `TauCeti.BalancedTensorProduct` to avoid typeclass diamonds
  when $A = B$.
- `Papers.arxiv_2610_11276.RightHom`, `Papers.arxiv_2610_11276.RightDual`: the right $A$-module
  $\mathrm{Hom}_B(M, Y)$ of right $B$-linear maps and the $(B, A)$-bimodule dual
  $M^\vee = \mathrm{Hom}_B(M, B)$, together with the natural $F$-linear tensor–Hom adjunction
  `Papers.arxiv_2610_11276.tensorHomEquiv`.
- `Papers.arxiv_2610_11276.StandardDual`: the standard linear duality
  $M^* = \mathrm{Hom}_F(M, F)$ over a field $F$, carrying canonical $(B, A)$-bimodule actions when
  $M$ is an $(A, B)$-bimodule and $(A, A)$-bimodule actions on $A^*$.
- `Papers.arxiv_2610_11276.IsPerfectBimodule`, `Papers.arxiv_2610_11276.IsSkewBimodule`:
  perfect $(A, B)$-bimodules (left $A$-projective and right $B$-projective) and skew
  $(A, B)$-bimodules ($M \otimes_B B^*$ is left $A$-projective and $A^* \otimes_A M$ is right
  $B$-projective).
- `Papers.arxiv_2610_11276.projectiveCover`, `Papers.arxiv_2610_11276.injectiveHull`:
  canonical chosen projective cover $P(X)$ and injective hull $I(X)$ of a right $A$-module $X$ over
  a finite-dimensional $F$-algebra $A$.
- `Papers.arxiv_2610_11276.IsSplitAlgebra`, `Papers.arxiv_2610_11276.IsFrobeniusAlgebra`,
  `Papers.arxiv_2610_11276.IsSymmetricAlgebra`: splitting-field, Frobenius, and symmetric
  finite-dimensional algebra predicates over $F$.

## Source correspondence

- Section 1 introduction (`st-cat.tex`, lines 146–182): Krull–Schmidt multiplicity
  `TauCeti.indecomposableMultiplicity`, projective cover `projectiveCover`, injective hull
  `injectiveHull`, standard duality `StandardDual`, perfect bimodule `IsPerfectBimodule`, skew
  bimodule `IsSkewBimodule`, and splitting-field condition `IsSplitAlgebra`.
- Section 3 corollaries (`st-cat.tex`, lines 519–546): `RightDual`, `IsFrobeniusAlgebra`, and
  `IsSymmetricAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11276

open MulOpposite TauCeti
open scoped TensorProduct

universe u

/-! ### Balanced tensor products with outer bimodule actions -/

section BalancedTensors

/-- For a right `A`-module `X` and a left `A`-module `M` over a commutative ring `F`,
`RightTensor F A X M` is the balanced tensor product $X \otimes_A M$, equipped as a right
`B`-module whenever `M` is an `(A, B)`-bimodule. -/
def RightTensor (F A X M : Type u) [CommRing F] [Semiring A]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] : Type u :=
  BalancedTensorProduct F A X M

namespace RightTensor

section Base

variable {F A X M : Type u} [CommRing F] [Semiring A]
  [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X]
  [AddCommGroup M] [Module F M] [Module A M]

/-- Additive group structure on `RightTensor F A X M`. -/
instance instAddCommGroup : AddCommGroup (RightTensor F A X M) :=
  inferInstanceAs (AddCommGroup (BalancedTensorProduct F A X M))

/-- Ground-ring module structure on `RightTensor F A X M`. -/
instance instModuleBase : Module F (RightTensor F A X M) :=
  inferInstanceAs (Module F (BalancedTensorProduct F A X M))

/-- Trivial left factor makes `RightTensor F A X M` a subsingleton. -/
instance instSubsingletonLeft [Subsingleton X] : Subsingleton (RightTensor F A X M) :=
  inferInstanceAs (Subsingleton (BalancedTensorProduct F A X M))

/-- Trivial right factor makes `RightTensor F A X M` a subsingleton. -/
instance instSubsingletonRight [Subsingleton M] : Subsingleton (RightTensor F A X M) :=
  inferInstanceAs (Subsingleton (BalancedTensorProduct F A X M))

variable (F A) in
/-- Pure balanced tensor $x \otimes_A m$ in `RightTensor F A X M`. -/
def tmul (x : X) (m : M) : RightTensor F A X M :=
  BalancedTensorProduct.tmul F A x m

variable (F A X M) in
/-- Underlying `F`-linear identification with `TauCeti.BalancedTensorProduct F A X M`. -/
def equivBalanced : RightTensor F A X M ≃ₗ[F] BalancedTensorProduct F A X M :=
  LinearEquiv.refl F _

@[simp]
theorem zero_tmul (m : M) : tmul F A (0 : X) m = 0 :=
  BalancedTensorProduct.zero_tmul F A m

@[simp]
theorem tmul_zero (x : X) : tmul F A x (0 : M) = 0 :=
  BalancedTensorProduct.tmul_zero F A x

theorem add_tmul (x₁ x₂ : X) (m : M) :
    tmul F A (x₁ + x₂) m = tmul F A x₁ m + tmul F A x₂ m :=
  BalancedTensorProduct.add_tmul F A x₁ x₂ m

theorem tmul_add (x : X) (m₁ m₂ : M) :
    tmul F A x (m₁ + m₂) = tmul F A x m₁ + tmul F A x m₂ :=
  BalancedTensorProduct.tmul_add F A x m₁ m₂

@[simp]
theorem smul_tmul_base (c : F) (x : X) (m : M) :
    tmul F A (c • x) m = c • tmul F A x m :=
  BalancedTensorProduct.smul_tmul F A c x m

@[simp]
theorem tmul_smul_base (c : F) (x : X) (m : M) :
    tmul F A x (c • m) = c • tmul F A x m :=
  BalancedTensorProduct.tmul_smul F A c x m

/-- Balancing relation $(x \cdot a) \otimes_A m = x \otimes_A (a \cdot m)$ in `RightTensor`. -/
theorem balance (a : A) (x : X) (m : M) :
    tmul F A (op a • x) m = tmul F A x (a • m) :=
  BalancedTensorProduct.balance F A a x m

end Base

section OuterRight

variable {F A B X M : Type u} [CommRing F] [Semiring A] [Semiring B] [Algebra F B]
  [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X]
  [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- Outer right `B`-module structure on $X \otimes_A M$ induced by the right `B`-action on `M`. -/
instance (priority := low) instModuleRight : Module Bᵐᵒᵖ (RightTensor F A X M) :=
  have : SMulCommClass Bᵐᵒᵖ F M := SMulCommClass.symm F Bᵐᵒᵖ M
  BalancedTensorProduct.rightModule Bᵐᵒᵖ

/-- Scalar tower compatibility between `F` and `Bᵐᵒᵖ` on $X \otimes_A M$. -/
instance instIsScalarTowerRight : IsScalarTower F Bᵐᵒᵖ (RightTensor F A X M) :=
  have : SMulCommClass Bᵐᵒᵖ F M := SMulCommClass.symm F Bᵐᵒᵖ M
  BalancedTensorProduct.rightIsScalarTower Bᵐᵒᵖ

@[simp]
theorem smul_tmul (b : Bᵐᵒᵖ) (x : X) (m : M) :
    b • tmul F A x m = tmul F A x (b • m) := by
  have : SMulCommClass Bᵐᵒᵖ F M := SMulCommClass.symm F Bᵐᵒᵖ M
  exact BalancedTensorProduct.smul_tmul_right Bᵐᵒᵖ b x m

@[ext high]
theorem hom_ext {Y : Type u} [AddCommGroup Y] [Module Bᵐᵒᵖ Y]
    {f g : RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y}
    (h : ∀ x m, f (tmul F A x m) = g (tmul F A x m)) : f = g := by
  let _ : Module F Y := Module.compHom Y (algebraMap F Bᵐᵒᵖ)
  have : IsScalarTower F Bᵐᵒᵖ Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hF : f.restrictScalars F = g.restrictScalars F :=
    BalancedTensorProduct.hom_ext h
  ext z
  exact DFunLike.congr_fun hF z

/-- Universal property of `RightTensor F A X M` for right `B`-linear maps. -/
def lift {Y : Type u} [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]
    (f : X →ₗ[F] M →ₗ[Bᵐᵒᵖ] Y)
    (hf : ∀ (a : A) (x : X) (m : M), f (op a • x) m = f x (a • m)) :
    RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y where
  toFun := BalancedTensorProduct.lift
    { toFun := fun x ↦ (f x).restrictScalars F
      map_add' := fun x₁ x₂ ↦ by ext m; exact LinearMap.congr_fun (f.map_add x₁ x₂) m
      map_smul' := fun c x ↦ by ext m; exact LinearMap.congr_fun (f.map_smul c x) m } hf
  map_add' z₁ z₂ := map_add _ z₁ z₂
  map_smul' b z := by
    have : SMulCommClass Bᵐᵒᵖ F M := SMulCommClass.symm F Bᵐᵒᵖ M
    exact BalancedTensorProduct.lift_smul_right Bᵐᵒᵖ
      { toFun := fun x ↦ (f x).restrictScalars F
        map_add' := fun x₁ x₂ ↦ by ext m; exact LinearMap.congr_fun (f.map_add x₁ x₂) m
        map_smul' := fun c x ↦ by ext m; exact LinearMap.congr_fun (f.map_smul c x) m }
      hf (fun b' x m ↦ (f x).map_smul b' m) b z

@[simp]
theorem lift_tmul {Y : Type u} [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y]
    [IsScalarTower F Bᵐᵒᵖ Y] (f : X →ₗ[F] M →ₗ[Bᵐᵒᵖ] Y)
    (hf : ∀ (a : A) (x : X) (m : M), f (op a • x) m = f x (a • m)) (x : X) (m : M) :
    lift f hf (tmul F A x m) = f x m :=
  BalancedTensorProduct.lift_tmul _ hf x m

/-- Covariant functoriality of `RightTensor F A X M` in `X` and `M` as a right `B`-linear map. -/
def map {X' M' : Type u} [Algebra F A] [IsScalarTower F Aᵐᵒᵖ X]
    [AddCommGroup X'] [Module F X'] [Module Aᵐᵒᵖ X'] [IsScalarTower F Aᵐᵒᵖ X']
    [AddCommGroup M'] [Module F M'] [Module A M'] [Module Bᵐᵒᵖ M']
    [IsScalarTower F Bᵐᵒᵖ M'] [SMulCommClass A Bᵐᵒᵖ M']
    (f : X →ₗ[Aᵐᵒᵖ] X') (g : M →ₗ[Bᵐᵒᵖ] M')
    (hg : ∀ (a : A) (m : M), g (a • m) = a • g m) :
    RightTensor F A X M →ₗ[Bᵐᵒᵖ] RightTensor F A X' M' where
  toFun := BalancedTensorProduct.map (f.restrictScalars F) (g.restrictScalars F)
    (fun a x ↦ f.map_smul (op a) x) hg
  map_add' z₁ z₂ := map_add _ z₁ z₂
  map_smul' b z := by
    have : SMulCommClass Bᵐᵒᵖ F M := SMulCommClass.symm F Bᵐᵒᵖ M
    have : SMulCommClass Bᵐᵒᵖ F M' := SMulCommClass.symm F Bᵐᵒᵖ M'
    exact BalancedTensorProduct.map_smul_right Bᵐᵒᵖ (f.restrictScalars F) (g.restrictScalars F)
      (fun a x ↦ f.map_smul (op a) x) hg (fun b' m ↦ g.map_smul b' m) b z

@[simp]
theorem map_tmul {X' M' : Type u} [Algebra F A] [IsScalarTower F Aᵐᵒᵖ X]
    [AddCommGroup X'] [Module F X'] [Module Aᵐᵒᵖ X'] [IsScalarTower F Aᵐᵒᵖ X']
    [AddCommGroup M'] [Module F M'] [Module A M'] [Module Bᵐᵒᵖ M']
    [IsScalarTower F Bᵐᵒᵖ M'] [SMulCommClass A Bᵐᵒᵖ M']
    (f : X →ₗ[Aᵐᵒᵖ] X') (g : M →ₗ[Bᵐᵒᵖ] M')
    (hg : ∀ (a : A) (m : M), g (a • m) = a • g m) (x : X) (m : M) :
    map f g hg (tmul F A x m) = tmul F A (f x) (g m) :=
  BalancedTensorProduct.map_tmul (f.restrictScalars F) (g.restrictScalars F)
    (fun a x ↦ f.map_smul (op a) x) hg x m

/-- Right `B`-linear equivalence on `RightTensor` induced by equivariant equivalences of factors. -/
def congr {X' M' : Type u} [Algebra F A] [IsScalarTower F Aᵐᵒᵖ X]
    [AddCommGroup X'] [Module F X'] [Module Aᵐᵒᵖ X'] [IsScalarTower F Aᵐᵒᵖ X']
    [AddCommGroup M'] [Module F M'] [Module A M'] [Module Bᵐᵒᵖ M']
    [IsScalarTower F Bᵐᵒᵖ M'] [SMulCommClass A Bᵐᵒᵖ M']
    (f : X ≃ₗ[Aᵐᵒᵖ] X') (g : M ≃ₗ[Bᵐᵒᵖ] M')
    (hg : ∀ (a : A) (m : M), g (a • m) = a • g m) :
    RightTensor F A X M ≃ₗ[Bᵐᵒᵖ] RightTensor F A X' M' :=
  LinearEquiv.ofLinearMap
    (map f.toLinearMap g.toLinearMap hg)
    (map f.symm.toLinearMap g.symm.toLinearMap fun a m' ↦
      g.injective (by simp [hg]))
    (hom_ext fun _ _ ↦ by simp)
    (hom_ext fun _ _ ↦ by simp)

@[simp]
theorem congr_tmul {X' M' : Type u} [Algebra F A] [IsScalarTower F Aᵐᵒᵖ X]
    [AddCommGroup X'] [Module F X'] [Module Aᵐᵒᵖ X'] [IsScalarTower F Aᵐᵒᵖ X']
    [AddCommGroup M'] [Module F M'] [Module A M'] [Module Bᵐᵒᵖ M']
    [IsScalarTower F Bᵐᵒᵖ M'] [SMulCommClass A Bᵐᵒᵖ M']
    (f : X ≃ₗ[Aᵐᵒᵖ] X') (g : M ≃ₗ[Bᵐᵒᵖ] M')
    (hg : ∀ (a : A) (m : M), g (a • m) = a • g m) (x : X) (m : M) :
    congr f g hg (tmul F A x m) = tmul F A (f x) (g m) :=
  map_tmul f.toLinearMap g.toLinearMap hg x m

end OuterRight

end RightTensor

/-- For a right `B`-module `M` and a left `B`-module `N` over a commutative ring `F`,
`LeftTensor F B M N` is the balanced tensor product $M \otimes_B N$, equipped as a left `A`-module
whenever `M` is an `(A, B)`-bimodule. -/
def LeftTensor (F B M N : Type u) [CommRing F] [Semiring B]
    [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module B N] : Type u :=
  BalancedTensorProduct F B M N

namespace LeftTensor

section Base

variable {F B M N : Type u} [CommRing F] [Semiring B]
  [AddCommGroup M] [Module F M] [Module Bᵐᵒᵖ M]
  [AddCommGroup N] [Module F N] [Module B N]

/-- Additive group structure on `LeftTensor F B M N`. -/
instance instAddCommGroup : AddCommGroup (LeftTensor F B M N) :=
  inferInstanceAs (AddCommGroup (BalancedTensorProduct F B M N))

/-- Ground-ring module structure on `LeftTensor F B M N`. -/
instance instModuleBase : Module F (LeftTensor F B M N) :=
  inferInstanceAs (Module F (BalancedTensorProduct F B M N))

/-- Trivial left factor makes `LeftTensor F B M N` a subsingleton. -/
instance instSubsingletonLeft [Subsingleton M] : Subsingleton (LeftTensor F B M N) :=
  inferInstanceAs (Subsingleton (BalancedTensorProduct F B M N))

/-- Trivial right factor makes `LeftTensor F B M N` a subsingleton. -/
instance instSubsingletonRight [Subsingleton N] : Subsingleton (LeftTensor F B M N) :=
  inferInstanceAs (Subsingleton (BalancedTensorProduct F B M N))

variable (F B) in
/-- Pure balanced tensor $m \otimes_B n$ in `LeftTensor F B M N`. -/
def tmul (m : M) (n : N) : LeftTensor F B M N :=
  BalancedTensorProduct.tmul F B m n

variable (F B M N) in
/-- Underlying `F`-linear identification with `TauCeti.BalancedTensorProduct F B M N`. -/
def equivBalanced : LeftTensor F B M N ≃ₗ[F] BalancedTensorProduct F B M N :=
  LinearEquiv.refl F _

@[simp]
theorem zero_tmul (n : N) : tmul F B (0 : M) n = 0 :=
  BalancedTensorProduct.zero_tmul F B n

@[simp]
theorem tmul_zero (m : M) : tmul F B m (0 : N) = 0 :=
  BalancedTensorProduct.tmul_zero F B m

/-- Balancing relation $(m \cdot b) \otimes_B n = m \otimes_B (b \cdot n)$ in `LeftTensor`. -/
theorem balance (b : B) (m : M) (n : N) :
    tmul F B (op b • m) n = tmul F B m (b • n) :=
  BalancedTensorProduct.balance F B b m n

end Base

section OuterLeft

variable {F A B M N : Type u} [CommRing F] [Semiring A] [Algebra F A] [Semiring B]
  [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower F A M] [SMulCommClass A Bᵐᵒᵖ M]
  [AddCommGroup N] [Module F N] [Module B N]

/-- Outer left `A`-module structure on $M \otimes_B N$ induced by the left `A`-action on `M`. -/
instance (priority := low) instModuleLeft : Module A (LeftTensor F B M N) :=
  have : SMulCommClass A F M := SMulCommClass.symm F A M
  BalancedTensorProduct.leftModule A

/-- Scalar tower compatibility between `F` and `A` on $M \otimes_B N$. -/
instance instIsScalarTowerLeft : IsScalarTower F A (LeftTensor F B M N) :=
  have : SMulCommClass A F M := SMulCommClass.symm F A M
  BalancedTensorProduct.leftIsScalarTower A

@[simp]
theorem smul_tmul (a : A) (m : M) (n : N) :
    a • tmul F B m n = tmul F B (a • m) n := by
  have : SMulCommClass A F M := SMulCommClass.symm F A M
  exact BalancedTensorProduct.smul_tmul_left A a m n

@[ext high]
theorem hom_ext {P : Type u} [AddCommGroup P] [Module A P]
    {f g : LeftTensor F B M N →ₗ[A] P}
    (h : ∀ m n, f (tmul F B m n) = g (tmul F B m n)) : f = g := by
  let _ : Module F P := Module.compHom P (algebraMap F A)
  have : IsScalarTower F A P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hF : f.restrictScalars F = g.restrictScalars F :=
    BalancedTensorProduct.hom_ext h
  ext z
  exact DFunLike.congr_fun hF z

/-- Left `A`-linear functoriality of `LeftTensor F B M N`. -/
def map {M' N' : Type u} [Algebra F B] [IsScalarTower F B N]
    [AddCommGroup M'] [Module F M'] [Module A M'] [Module Bᵐᵒᵖ M']
    [IsScalarTower F A M'] [SMulCommClass A Bᵐᵒᵖ M']
    [AddCommGroup N'] [Module F N'] [Module B N'] [IsScalarTower F B N']
    (f : M →ₗ[A] M') (g : N →ₗ[B] N')
    (hf : ∀ (b : B) (m : M), f (op b • m) = op b • f m) :
    LeftTensor F B M N →ₗ[A] LeftTensor F B M' N' where
  toFun := BalancedTensorProduct.map (f.restrictScalars F) (g.restrictScalars F)
    hf (fun b n ↦ g.map_smul b n)
  map_add' z₁ z₂ := map_add _ z₁ z₂
  map_smul' a z := by
    have : SMulCommClass A F M := SMulCommClass.symm F A M
    have : SMulCommClass A F M' := SMulCommClass.symm F A M'
    exact BalancedTensorProduct.map_smul_left A (f.restrictScalars F) (g.restrictScalars F)
      hf (fun b n ↦ g.map_smul b n) (fun a' m ↦ f.map_smul a' m) a z

@[simp]
theorem map_tmul {M' N' : Type u} [Algebra F B] [IsScalarTower F B N]
    [AddCommGroup M'] [Module F M'] [Module A M'] [Module Bᵐᵒᵖ M']
    [IsScalarTower F A M'] [SMulCommClass A Bᵐᵒᵖ M']
    [AddCommGroup N'] [Module F N'] [Module B N'] [IsScalarTower F B N']
    (f : M →ₗ[A] M') (g : N →ₗ[B] N')
    (hf : ∀ (b : B) (m : M), f (op b • m) = op b • f m) (m : M) (n : N) :
    map f g hf (tmul F B m n) = tmul F B (f m) (g n) :=
  BalancedTensorProduct.map_tmul (f.restrictScalars F) (g.restrictScalars F)
    hf (fun b n ↦ g.map_smul b n) m n

/-- Left `A`-linear equivalence on `LeftTensor` induced by equivariant equivalences of factors. -/
def congr {M' N' : Type u} [Algebra F B] [IsScalarTower F B N]
    [AddCommGroup M'] [Module F M'] [Module A M'] [Module Bᵐᵒᵖ M']
    [IsScalarTower F A M'] [SMulCommClass A Bᵐᵒᵖ M']
    [AddCommGroup N'] [Module F N'] [Module B N'] [IsScalarTower F B N']
    (f : M ≃ₗ[A] M') (g : N ≃ₗ[B] N')
    (hf : ∀ (b : B) (m : M), f (op b • m) = op b • f m) :
    LeftTensor F B M N ≃ₗ[A] LeftTensor F B M' N' :=
  LinearEquiv.ofLinearMap
    (map f.toLinearMap g.toLinearMap hf)
    (map f.symm.toLinearMap g.symm.toLinearMap fun b m' ↦
      f.injective (by simp [hf]))
    (hom_ext fun _ _ ↦ by simp)
    (hom_ext fun _ _ ↦ by simp)

@[simp]
theorem congr_tmul {M' N' : Type u} [Algebra F B] [IsScalarTower F B N]
    [AddCommGroup M'] [Module F M'] [Module A M'] [Module Bᵐᵒᵖ M']
    [IsScalarTower F A M'] [SMulCommClass A Bᵐᵒᵖ M']
    [AddCommGroup N'] [Module F N'] [Module B N'] [IsScalarTower F B N']
    (f : M ≃ₗ[A] M') (g : N ≃ₗ[B] N')
    (hf : ∀ (b : B) (m : M), f (op b • m) = op b • f m) (m : M) (n : N) :
    congr f g hf (tmul F B m n) = tmul F B (f m) (g n) :=
  map_tmul f.toLinearMap g.toLinearMap hf m n

end OuterLeft

end LeftTensor

end BalancedTensors

/-! ### Bimodule Hom spaces, dual bimodules, and standard duality -/

section BimoduleHomAndDual

/-- For a right `B`-module `M` and a right `B`-module `Y` over `F`, `RightHom F B M Y` is the
space $\mathrm{Hom}_B(M, Y)$ of right `B`-linear maps `M →ₗ[Bᵐᵒᵖ] Y`, carrying the induced right
`A`-module action `(op a • ξ) m = ξ (a • m)` whenever `M` is an `(A, B)`-bimodule. -/
def RightHom (_F B M Y : Type u) [Semiring B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M]
    [AddCommGroup Y] [Module Bᵐᵒᵖ Y] : Type u :=
  M →ₗ[Bᵐᵒᵖ] Y

namespace RightHom

section Base

variable {F B M Y : Type u} [CommSemiring F] [Semiring B] [Algebra F B]
  [AddCommMonoid M] [Module Bᵐᵒᵖ M]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]

/-- Additive group structure on `RightHom F B M Y`. -/
instance instAddCommGroup : AddCommGroup (RightHom F B M Y) :=
  inferInstanceAs (AddCommGroup (M →ₗ[Bᵐᵒᵖ] Y))

/-- Ground-ring module structure on `RightHom F B M Y`. -/
instance instModuleBase : Module F (RightHom F B M Y) :=
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  inferInstanceAs (Module F (M →ₗ[Bᵐᵒᵖ] Y))

variable (F B M Y) in
/-- Underlying `F`-linear identification of `RightHom F B M Y` with `M →ₗ[Bᵐᵒᵖ] Y`. -/
def equivLinearMap : RightHom F B M Y ≃ₗ[F] (M →ₗ[Bᵐᵒᵖ] Y) :=
  have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  LinearEquiv.refl F _

@[ext]
theorem ext {f g : RightHom F B M Y}
    (h : ∀ m, equivLinearMap F B M Y f m = equivLinearMap F B M Y g m) : f = g :=
  LinearMap.ext h

end Base

section RightAction

variable {F A B M Y : Type u} [CommSemiring F] [Semiring A] [Semiring B] [Algebra F B]
  [AddCommMonoid M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]

/-- Right `A`-module structure on $\mathrm{Hom}_B(M, Y)$ given by `(op a • f) m = f (a • m)`. -/
instance (priority := low) instModuleRight : Module Aᵐᵒᵖ (RightHom F B M Y) where
  smul a f :=
    { toFun := fun m ↦ equivLinearMap F B M Y f (a.unop • m)
      map_add' := fun m₁ m₂ ↦ by simp [smul_add]
      map_smul' := fun b m ↦ by
        simp only [RingHom.id_apply]
        rw [smul_comm a.unop b m, LinearMap.map_smul] }
  one_smul f := ext fun m ↦ by
    change equivLinearMap F B M Y f ((1 : A) • m) = equivLinearMap F B M Y f m
    rw [one_smul]
  mul_smul a₁ a₂ f := ext fun m ↦ by
    change equivLinearMap F B M Y f ((a₂.unop * a₁.unop) • m) =
      equivLinearMap F B M Y f (a₂.unop • (a₁.unop • m))
    rw [mul_smul]
  smul_zero a := ext fun _ ↦ rfl
  smul_add a f₁ f₂ := ext fun _ ↦ rfl
  add_smul a₁ a₂ f := ext fun m ↦ by
    change equivLinearMap F B M Y f ((a₁.unop + a₂.unop) • m) =
      equivLinearMap F B M Y f (a₁.unop • m) + equivLinearMap F B M Y f (a₂.unop • m)
    rw [add_smul, map_add]
  zero_smul f := ext fun m ↦ by
    change equivLinearMap F B M Y f ((0 : A) • m) = 0
    rw [zero_smul, map_zero]

@[simp]
theorem smul_op_apply (a : Aᵐᵒᵖ) (f : RightHom F B M Y) (m : M) :
    equivLinearMap F B M Y (a • f) m = equivLinearMap F B M Y f (a.unop • m) :=
  (rfl)

/-- Scalar tower compatibility between `F` and `Aᵐᵒᵖ` on `RightHom F B M Y`. -/
instance instIsScalarTowerRight [Algebra F A] [Module F M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] :
    IsScalarTower F Aᵐᵒᵖ (RightHom F B M Y) :=
  IsScalarTower.of_algebraMap_smul fun c f ↦ ext fun m ↦ by
    rw [smul_op_apply]
    have halg : (algebraMap F Aᵐᵒᵖ c).unop = algebraMap F A c := rfl
    rw [halg, IsScalarTower.algebraMap_smul, ← IsScalarTower.algebraMap_smul Bᵐᵒᵖ c m,
      LinearMap.map_smul, IsScalarTower.algebraMap_smul]
    rfl

variable (A) in
/-- Covariant functoriality of `RightHom F B M Y` in `Y` as a right `A`-linear map. -/
def mapRight {Y' : Type u} [AddCommGroup Y'] [Module F Y'] [Module Bᵐᵒᵖ Y']
    [IsScalarTower F Bᵐᵒᵖ Y'] (v : Y →ₗ[Bᵐᵒᵖ] Y') :
    RightHom F B M Y →ₗ[Aᵐᵒᵖ] RightHom F B M Y' where
  toFun f := (equivLinearMap F B M Y').symm (v ∘ₗ equivLinearMap F B M Y f)
  map_add' f₁ f₂ := by ext m; simp
  map_smul' a f := by ext m; simp

@[simp]
theorem mapRight_apply {Y' : Type u} [AddCommGroup Y'] [Module F Y'] [Module Bᵐᵒᵖ Y']
    [IsScalarTower F Bᵐᵒᵖ Y'] (v : Y →ₗ[Bᵐᵒᵖ] Y') (f : RightHom F B M Y) (m : M) :
    equivLinearMap F B M Y' (mapRight A v f) m = v (equivLinearMap F B M Y f m) :=
  (rfl)

end RightAction

end RightHom

/-- For an `(A, B)`-bimodule `M` over `F`, `RightDual F B M` is the `(B, A)`-bimodule
$M^\vee = \mathrm{Hom}_B(M, B)$ with left `B`-action `(b • f) m = b * f m` and right `A`-action
`(op a • f) m = f (a • m)`. -/
def RightDual (_F B M : Type u) [Semiring B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M] : Type u :=
  M →ₗ[Bᵐᵒᵖ] B

namespace RightDual

/-- Additive group structure on `RightDual F B M`. -/
instance instAddCommGroup {F B M : Type u} [Ring B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M] : AddCommGroup (RightDual F B M) :=
  inferInstanceAs (AddCommGroup (M →ₗ[Bᵐᵒᵖ] B))

/-- Ground-ring module structure on `RightDual F B M`. -/
instance instModuleBase {F B M : Type u} [CommRing F] [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M] : Module F (RightDual F B M) :=
  have : SMulCommClass Bᵐᵒᵖ F B := SMulCommClass.symm F Bᵐᵒᵖ B
  inferInstanceAs (Module F (M →ₗ[Bᵐᵒᵖ] B))

/-- Left `B`-module structure on $M^\vee = \mathrm{Hom}_B(M, B)$ by left multiplication on `B`. -/
instance (priority := low) instModuleLeft {F B M : Type u} [Ring B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M] : Module B (RightDual F B M) :=
  inferInstanceAs (Module B (M →ₗ[Bᵐᵒᵖ] B))

/-- Right `A`-module structure on $M^\vee = \mathrm{Hom}_B(M, B)$ by precomposition with the left
`A`-action on `M`. -/
instance (priority := low) instModuleRight {F A B M : Type u} [CommRing F] [Ring A]
    [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    Module Aᵐᵒᵖ (RightDual F B M) :=
  inferInstanceAs (Module Aᵐᵒᵖ (RightHom F B M B))

/-- Underlying `F`-linear identification of `RightDual F B M` with `M →ₗ[Bᵐᵒᵖ] B`. -/
def equivLinearMap (F B M : Type u) [CommRing F] [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M] : RightDual F B M ≃ₗ[F] (M →ₗ[Bᵐᵒᵖ] B) :=
  have : SMulCommClass Bᵐᵒᵖ F B := SMulCommClass.symm F Bᵐᵒᵖ B
  LinearEquiv.refl F _

/-- Identification of `RightDual F B M` with `RightHom F B M B` as right `A`-modules. -/
def equivRightHom (F A B M : Type u) [CommRing F] [Ring A]
    [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    RightDual F B M ≃ₗ[Aᵐᵒᵖ] RightHom F B M B :=
  LinearEquiv.refl Aᵐᵒᵖ _

@[ext]
theorem ext {F B M : Type u} [CommRing F] [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M] {f g : RightDual F B M}
    (h : ∀ m, equivLinearMap F B M f m = equivLinearMap F B M g m) : f = g :=
  LinearMap.ext h

@[simp]
theorem smul_left_apply {F B M : Type u} [CommRing F] [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M] (b : B) (f : RightDual F B M) (m : M) :
    equivLinearMap F B M (b • f) m = b * equivLinearMap F B M f m :=
  (rfl)

@[simp]
theorem smul_op_apply {F A B M : Type u} [CommRing F] [Ring A]
    [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    (a : Aᵐᵒᵖ) (f : RightDual F B M) (m : M) :
    equivLinearMap F B M (a • f) m = equivLinearMap F B M f (a.unop • m) :=
  (rfl)

/-- Scalar tower compatibility between `F` and `B` on `RightDual F B M`. -/
instance instIsScalarTowerLeft {F B M : Type u} [CommRing F] [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module Bᵐᵒᵖ M] : IsScalarTower F B (RightDual F B M) :=
  IsScalarTower.of_algebraMap_smul fun c f ↦
    ext fun m ↦ (Algebra.smul_def c (equivLinearMap F B M f m)).symm

/-- Scalar tower compatibility between `F` and `Aᵐᵒᵖ` on `RightDual F B M`. -/
instance instIsScalarTowerRight {F A B M : Type u} [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    IsScalarTower F Aᵐᵒᵖ (RightDual F B M) :=
  inferInstanceAs (IsScalarTower F Aᵐᵒᵖ (RightHom F B M B))

/-- Commutativity of the left `B`-action and right `A`-action on $M^\vee$, making `RightDual F B M`
a `(B, A)`-bimodule. -/
instance instSMulCommClassBimodule {F A B M : Type u} [CommRing F] [Ring A]
    [Ring B] [Algebra F B]
    [AddCommMonoid M] [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    SMulCommClass B Aᵐᵒᵖ (RightDual F B M) where
  smul_comm _ _ _ := ext fun _ ↦ rfl

end RightDual

/-- The **standard linear duality** $M^* = \mathrm{Hom}_F(M, F)$ over a commutative ring `F`,
exchanging left `A`-modules and right `A`-modules and turning an `(A, B)`-bimodule `M` into a
`(B, A)`-bimodule. -/
def StandardDual (F M : Type u) [CommRing F] [AddCommGroup M] [Module F M] : Type u :=
  MatlisDual F F M

namespace StandardDual

section Base

variable {F M : Type u} [CommRing F] [AddCommGroup M] [Module F M]

/-- Additive group structure on `StandardDual F M`. -/
instance instAddCommGroup : AddCommGroup (StandardDual F M) :=
  inferInstanceAs (AddCommGroup (MatlisDual F F M))

/-- Ground-ring module structure on `StandardDual F M`. -/
instance instModuleBase : Module F (StandardDual F M) :=
  inferInstanceAs (Module F (MatlisDual F F M))

variable (F M) in
/-- Underlying `F`-linear identification of `StandardDual F M` with `Module.Dual F M`. -/
def equivDual : StandardDual F M ≃ₗ[F] Module.Dual F M :=
  MatlisDual.equivLinearMap F F M

@[ext]
theorem ext {φ ψ : StandardDual F M}
    (h : ∀ m, equivDual F M φ m = equivDual F M ψ m) : φ = ψ :=
  MatlisDual.ext h

end Base

section Actions

variable {F A B M : Type u} [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
  [AddCommGroup M] [Module F M]

/-- Right `A`-module structure on $M^*$ when `M` is a left `A`-module:
`(op a • φ) m = φ (a • m)`. -/
instance (priority := low) instModuleRight [Module A M] [IsScalarTower F A M] :
    Module Aᵐᵒᵖ (StandardDual F M) :=
  inferInstanceAs (Module Aᵐᵒᵖ (MatlisDual F F M))

/-- Scalar tower compatibility between `F` and `Aᵐᵒᵖ` on $M^*$. -/
instance instIsScalarTowerRight [Module A M] [IsScalarTower F A M] :
    IsScalarTower F Aᵐᵒᵖ (StandardDual F M) :=
  inferInstanceAs (IsScalarTower F Aᵐᵒᵖ (MatlisDual F F M))

@[simp]
theorem smul_op_apply [Module A M] [IsScalarTower F A M]
    (a : Aᵐᵒᵖ) (φ : StandardDual F M) (m : M) :
    equivDual F M (a • φ) m = equivDual F M φ (a.unop • m) :=
  MatlisDual.smul_op_apply a φ m

/-- Left `B`-module structure on $M^*$ when `M` is a right `B`-module:
`(b • φ) m = φ (op b • m)`. -/
instance (priority := low) instModuleLeft [Module Bᵐᵒᵖ M] [IsScalarTower F Bᵐᵒᵖ M] :
    Module B (StandardDual F M) :=
  inferInstanceAs (Module B (MatlisDual F F M))

/-- Scalar tower compatibility between `F` and `B` on $M^*$. -/
instance instIsScalarTowerLeft [Module Bᵐᵒᵖ M] [IsScalarTower F Bᵐᵒᵖ M] :
    IsScalarTower F B (StandardDual F M) :=
  inferInstanceAs (IsScalarTower F B (MatlisDual F F M))

@[simp]
theorem smul_left_apply [Module Bᵐᵒᵖ M] [IsScalarTower F Bᵐᵒᵖ M]
    (b : B) (φ : StandardDual F M) (m : M) :
    equivDual F M (b • φ) m = equivDual F M φ (op b • m) :=
  MatlisDual.smul_apply b φ m

/-- For an `(A, B)`-bimodule `M`, the left `B`-action and right `A`-action on $M^*$ commute, making
`StandardDual F M` a `(B, A)`-bimodule. -/
instance instSMulCommClassBimodule [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    SMulCommClass B Aᵐᵒᵖ (StandardDual F M) where
  smul_comm b a φ := ext fun m ↦ by
    simp only [smul_left_apply, smul_op_apply, smul_comm a.unop (op b) m]

/-- Contravariant functoriality of `StandardDual` on left `A`-linear maps. -/
def mapLeft {N : Type u} [AddCommGroup N] [Module F N] [Module A M] [Module A N]
    [IsScalarTower F A M] [IsScalarTower F A N] (g : M →ₗ[A] N) :
    StandardDual F N →ₗ[Aᵐᵒᵖ] StandardDual F M :=
  MatlisDual.map g

/-- Contravariant functoriality of `StandardDual` on right `A`-linear maps. -/
def mapRight {N : Type u} [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]
    [IsScalarTower F Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ N] (g : M →ₗ[Aᵐᵒᵖ] N) :
    StandardDual F N →ₗ[A] StandardDual F M :=
  MatlisDual.mapOp g

/-- Isomorphism of right `A`-modules induced on `StandardDual` by a left `A`-linear equivalence. -/
def congrLeft {N : Type u} [AddCommGroup N] [Module F N] [Module A M] [Module A N]
    [IsScalarTower F A M] [IsScalarTower F A N] (e : M ≃ₗ[A] N) :
    StandardDual F N ≃ₗ[Aᵐᵒᵖ] StandardDual F M :=
  MatlisDual.congr e

/-- Isomorphism of left `A`-modules induced on `StandardDual` by a right `A`-linear equivalence. -/
def congrRight {N : Type u} [AddCommGroup N] [Module F N] [Module Aᵐᵒᵖ M] [Module Aᵐᵒᵖ N]
    [IsScalarTower F Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ N] (e : M ≃ₗ[Aᵐᵒᵖ] N) :
    StandardDual F N ≃ₗ[A] StandardDual F M :=
  MatlisDual.congrOp e

end Actions

section FieldInstances

variable {F A M : Type u} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup M] [Module F M]

/-- Over a field `F`, the standard dual of a projective right `A`-module is an injective left
`A`-module. -/
instance instInjectiveLeftOfProjective [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M]
    [Module.Projective Aᵐᵒᵖ M] : Module.Injective A (StandardDual F M) :=
  inferInstanceAs (Module.Injective A (MatlisDual F F M))

/-- Over a field `F`, the standard dual of a projective left `A`-module is an injective right
`A`-module. -/
instance instInjectiveRightOfProjective [Module A M] [IsScalarTower F A M]
    [Module.Projective A M] : Module.Injective Aᵐᵒᵖ (StandardDual F M) :=
  inferInstanceAs (Module.Injective Aᵐᵒᵖ (MatlisDual F F M))

/-- Over a field `F`, `StandardDual F A` ($A^*$) is an injective left `A`-module. -/
instance instInjectiveSelfLeft : Module.Injective A (StandardDual F A) :=
  inferInstanceAs (Module.Injective A (MatlisDual F F A))

/-- Over a field `F`, `StandardDual F A` ($A^*$) is an injective right `A`-module. -/
instance instInjectiveSelfRight : Module.Injective Aᵐᵒᵖ (StandardDual F A) :=
  inferInstanceAs (Module.Injective Aᵐᵒᵖ (MatlisDual F F A))

/-- Finite-dimensionality of `StandardDual F M` when `M` is finite-dimensional over `F`. -/
instance instFiniteDimensional [FiniteDimensional F M] :
    FiniteDimensional F (StandardDual F M) :=
  LinearEquiv.finiteDimensional (equivDual F M).symm

end FieldInstances

/-- Canonical double-dual isomorphism $M \simeq_A M^{**}$ of right `A`-modules for a
finite-dimensional right `A`-module `M`. -/
noncomputable def bidualEquivRight (F A M : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M]
    [FiniteDimensional F M] : M ≃ₗ[Aᵐᵒᵖ] StandardDual F (StandardDual F M) :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ (equivDual F (StandardDual F M)).symm
        (Module.evalEquiv F M x ∘ₗ (equivDual F M).toLinearMap)
      map_add' := fun x₁ x₂ ↦ ext fun _ ↦ by simp
      map_smul' := fun a x ↦ ext fun φ ↦ by
        simp [smul_op_apply, smul_left_apply] }
    (((Module.evalEquiv F M).trans
      (((equivDual F M).symm.arrowCongr (LinearEquiv.refl F F)).trans
        (equivDual F (StandardDual F M)).symm)).bijective)

@[simp]
theorem bidualEquivRight_apply (F A M : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module Aᵐᵒᵖ M] [IsScalarTower F Aᵐᵒᵖ M]
    [FiniteDimensional F M] (x : M) (φ : StandardDual F M) :
    equivDual F (StandardDual F M) (bidualEquivRight F A M x) φ = equivDual F M φ x := by
  simp [bidualEquivRight]

/-- Canonical double-dual isomorphism $M \simeq_A M^{**}$ of left `A`-modules for a
finite-dimensional left `A`-module `M`. -/
noncomputable def bidualEquivLeft (F A M : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    [FiniteDimensional F M] : M ≃ₗ[A] StandardDual F (StandardDual F M) :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ (equivDual F (StandardDual F M)).symm
        (Module.evalEquiv F M x ∘ₗ (equivDual F M).toLinearMap)
      map_add' := fun x₁ x₂ ↦ ext fun _ ↦ by simp
      map_smul' := fun a x ↦ ext fun φ ↦ by
        simp [smul_left_apply, smul_op_apply] }
    (((Module.evalEquiv F M).trans
      (((equivDual F M).symm.arrowCongr (LinearEquiv.refl F F)).trans
        (equivDual F (StandardDual F M)).symm)).bijective)

@[simp]
theorem bidualEquivLeft_apply (F A M : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    [FiniteDimensional F M] (x : M) (φ : StandardDual F M) :
    equivDual F (StandardDual F M) (bidualEquivLeft F A M x) φ = equivDual F M φ x := by
  simp [bidualEquivLeft]

end StandardDual

end BimoduleHomAndDual

/-! ### Ordinary tensor–Hom adjunction for bimodules -/

section TensorHomAdjunction

variable (F A B X M Y : Type u) [CommRing F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
  [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X]
  [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
  [AddCommGroup Y] [Module F Y] [Module Bᵐᵒᵖ Y] [IsScalarTower F Bᵐᵒᵖ Y]

/-- Curried evaluation of a right `B`-linear map $f : X \otimes_A M \to Y$ at $x \in X$. -/
def tensorHomToFun (f : RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y) : X →ₗ[Aᵐᵒᵖ] RightHom F B M Y where
  toFun x := (RightHom.equivLinearMap F B M Y).symm
    { toFun := fun m ↦ f (RightTensor.tmul F A x m)
      map_add' := fun m₁ m₂ ↦ by rw [RightTensor.tmul_add, map_add]
      map_smul' := fun b m ↦ by rw [← RightTensor.smul_tmul, LinearMap.map_smul]; rfl }
  map_add' x₁ x₂ := RightHom.ext fun m ↦ by
    simp [RightTensor.add_tmul]
  map_smul' a x := RightHom.ext fun m ↦ by
    simp only [RingHom.id_apply, RightHom.smul_op_apply, LinearEquiv.apply_symm_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [← RightTensor.balance, op_unop]

/-- Uncurried balanced lift of a right `A`-linear map $\xi : X \to \mathrm{Hom}_B(M, Y)$. -/
def tensorHomInvFun (ξ : X →ₗ[Aᵐᵒᵖ] RightHom F B M Y) : RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y :=
  RightTensor.lift
    { toFun := fun x ↦ RightHom.equivLinearMap F B M Y (ξ x)
      map_add' := fun x₁ x₂ ↦ by rw [map_add, map_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [← IsScalarTower.algebraMap_smul Aᵐᵒᵖ c x, ξ.map_smul,
          IsScalarTower.algebraMap_smul, map_smul] }
    (fun a x m ↦ by
      change RightHom.equivLinearMap F B M Y (ξ (op a • x)) m =
        RightHom.equivLinearMap F B M Y (ξ x) (a • m)
      rw [ξ.map_smul, RightHom.smul_op_apply, unop_op])

/-- **Tensor–Hom Adjunction for Bimodules**: the canonical `F`-linear isomorphism
$\Phi_{X, Y} : \mathrm{Hom}_B(X \otimes_A M, Y) \simeq_F \mathrm{Hom}_A(X, \mathrm{Hom}_B(M, Y))$
sending $f : X \otimes_A M \to Y$ to $x \mapsto (m \mapsto f(x \otimes m))$. -/
def tensorHomEquiv :
    have : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
    have : SMulCommClass Aᵐᵒᵖ F (RightHom F B M Y) := SMulCommClass.symm F Aᵐᵒᵖ _
    (RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y) ≃ₗ[F] (X →ₗ[Aᵐᵒᵖ] RightHom F B M Y) :=
  let _ : SMulCommClass Bᵐᵒᵖ F Y := SMulCommClass.symm F Bᵐᵒᵖ Y
  let _ : SMulCommClass Aᵐᵒᵖ F (RightHom F B M Y) := SMulCommClass.symm F Aᵐᵒᵖ _
  { toFun := tensorHomToFun F A B X M Y
    invFun := tensorHomInvFun F A B X M Y
    left_inv := fun f ↦ RightTensor.hom_ext fun x m ↦ by
      simp [tensorHomToFun, tensorHomInvFun]
    right_inv := fun ξ ↦ LinearMap.ext fun x ↦ RightHom.ext fun m ↦ by
      simp [tensorHomToFun, tensorHomInvFun]
    map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ RightHom.ext fun _ ↦ by
      simp [tensorHomToFun]
    map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ RightHom.ext fun _ ↦ by
      simp [tensorHomToFun] }

variable {F A B X M Y}

@[simp]
theorem tensorHomEquiv_apply (f : RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y) (x : X) (m : M) :
    RightHom.equivLinearMap F B M Y (tensorHomEquiv F A B X M Y f x) m =
      f (RightTensor.tmul F A x m) := by
  simp [tensorHomEquiv, tensorHomToFun]

@[simp]
theorem tensorHomEquiv_symm_tmul (ξ : X →ₗ[Aᵐᵒᵖ] RightHom F B M Y) (x : X) (m : M) :
    (tensorHomEquiv F A B X M Y).symm ξ (RightTensor.tmul F A x m) =
      RightHom.equivLinearMap F B M Y (ξ x) m := by
  simp [tensorHomEquiv, tensorHomInvFun]

/-- Naturality of `tensorHomEquiv` in both `X` (contravariantly) and `Y` (covariantly). -/
theorem tensorHomEquiv_naturality {X' Y' : Type u}
    [AddCommGroup X'] [Module F X'] [Module Aᵐᵒᵖ X'] [IsScalarTower F Aᵐᵒᵖ X']
    [AddCommGroup Y'] [Module F Y'] [Module Bᵐᵒᵖ Y'] [IsScalarTower F Bᵐᵒᵖ Y']
    (u : X' →ₗ[Aᵐᵒᵖ] X) (v : Y →ₗ[Bᵐᵒᵖ] Y') (f : RightTensor F A X M →ₗ[Bᵐᵒᵖ] Y) :
    tensorHomEquiv F A B X' M Y'
        (v ∘ₗ f ∘ₗ RightTensor.map u (LinearMap.id : M →ₗ[Bᵐᵒᵖ] M) (fun _ _ ↦ rfl)) =
      RightHom.mapRight A v ∘ₗ tensorHomEquiv F A B X M Y f ∘ₗ u := by
  ext x' m
  simp

end TensorHomAdjunction

/-! ### Perfect and skew bimodules -/

section PerfectAndSkew

/-- An `(A, B)`-bimodule `M` is **perfect** (`IsPerfectBimodule A B M`) if `M` is projective both
as a left `A`-module and as a right `B`-module. -/
def IsPerfectBimodule (A B M : Type u) [Ring A] [Ring B] [AddCommGroup M]
    [Module A M] [Module Bᵐᵒᵖ M] : Prop :=
  Module.Projective A M ∧ Module.Projective Bᵐᵒᵖ M

/-- Unfolding characterization of `IsPerfectBimodule`. -/
theorem isPerfectBimodule_iff {A B M : Type u} [Ring A] [Ring B] [AddCommGroup M]
    [Module A M] [Module Bᵐᵒᵖ M] :
    IsPerfectBimodule A B M ↔ Module.Projective A M ∧ Module.Projective Bᵐᵒᵖ M :=
  Iff.rfl

/-- An `(A, B)`-bimodule `M` over a field `F` is **skew** (`IsSkewBimodule F A B M`) if
$M \otimes_B B^*$ is a projective left `A`-module and $A^* \otimes_A M$ is a projective right
`B`-module. -/
def IsSkewBimodule (F A B M : Type u) [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] : Prop :=
  Module.Projective A (LeftTensor F B M (StandardDual F B)) ∧
    Module.Projective Bᵐᵒᵖ (RightTensor F A (StandardDual F A) M)

/-- Unfolding characterization of `IsSkewBimodule`. -/
theorem isSkewBimodule_iff {F A B M : Type u} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    IsSkewBimodule F A B M ↔
      Module.Projective A (LeftTensor F B M (StandardDual F B)) ∧
        Module.Projective Bᵐᵒᵖ (RightTensor F A (StandardDual F A) M) :=
  Iff.rfl

/-- Isomorphism invariance of `IsSkewBimodule` along `(A, B)`-bimodule equivalences. -/
theorem IsSkewBimodule.of_equiv {F A B M N : Type u} [Field F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module A N] [Module Bᵐᵒᵖ N]
    [IsScalarTower F A N] [IsScalarTower F Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
    (hM : IsSkewBimodule F A B M)
    (eL : M ≃ₗ[A] N) (heR : ∀ (b : B) (m : M), eL (op b • m) = op b • eL m) :
    IsSkewBimodule F A B N := by
  rcases hM with ⟨hL, hR⟩
  let eB : M ≃ₗ[Bᵐᵒᵖ] N :=
    LinearEquiv.ofBijective
      { toFun := eL
        map_add' := eL.map_add
        map_smul' := fun b m ↦ heR b.unop m }
      eL.bijective
  exact ⟨Module.Projective.of_equiv
      (LeftTensor.congr eL (LinearEquiv.refl B (StandardDual F B)) heR),
    Module.Projective.of_equiv
      (RightTensor.congr (LinearEquiv.refl Aᵐᵒᵖ (StandardDual F A)) eB
        fun a m ↦ eL.map_smul a m)⟩

end PerfectAndSkew

/-! ### Projective covers, injective hulls, and algebra classes -/

section CoversHullsAndAlgebras

/-- Canonical chosen **projective cover** $P(X)$ of a right `A`-module `X` over a
finite-dimensional `F`-algebra `A`. -/
noncomputable def projectiveCover (F A X : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup X] [Module Aᵐᵒᵖ X] : Type u :=
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  ↥(TauCeti.exists_isProjectiveCover_of_finite F Aᵐᵒᵖ X).choose

namespace projectiveCover

variable {F A X : Type u} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [AddCommGroup X] [Module Aᵐᵒᵖ X]

/-- Additive group structure on `projectiveCover F A X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (projectiveCover F A X) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  exact inferInstanceAs
    (AddCommGroup ↥(TauCeti.exists_isProjectiveCover_of_finite F Aᵐᵒᵖ X).choose)

/-- Right `A`-module structure on `projectiveCover F A X`. -/
noncomputable instance instModuleRight : Module Aᵐᵒᵖ (projectiveCover F A X) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  exact inferInstanceAs
    (Module Aᵐᵒᵖ ↥(TauCeti.exists_isProjectiveCover_of_finite F Aᵐᵒᵖ X).choose)

/-- Ground-field module structure on `projectiveCover F A X`. -/
noncomputable instance instModuleBase : Module F (projectiveCover F A X) :=
  Module.compHom (projectiveCover F A X) (algebraMap F Aᵐᵒᵖ)

/-- Scalar tower compatibility between `F` and `Aᵐᵒᵖ` on `projectiveCover F A X`. -/
instance instIsScalarTower : IsScalarTower F Aᵐᵒᵖ (projectiveCover F A X) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end projectiveCover

/-- Canonical covering epimorphism $\pi_X : P(X) \to X$ from `projectiveCover F A X` onto `X`. -/
noncomputable def projectiveCoverπ (F A X : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup X] [Module Aᵐᵒᵖ X] :
    projectiveCover F A X →ₗ[Aᵐᵒᵖ] X :=
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  Finsupp.linearCombination Aᵐᵒᵖ id ∘ₗ
    (TauCeti.exists_isProjectiveCover_of_finite F Aᵐᵒᵖ X).choose.subtype

/-- The canonical map `projectiveCoverπ F A X` is a projective cover of `X`. -/
theorem isProjectiveCover_projectiveCoverπ (F A X : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup X] [Module Aᵐᵒᵖ X] :
    IsProjectiveCover (projectiveCoverπ F A X) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  exact (TauCeti.exists_isProjectiveCover_of_finite F Aᵐᵒᵖ X).choose_spec

/-- `projectiveCover F A X` is a projective right `A`-module. -/
instance instProjectiveProjectiveCover (F A X : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup X] [Module Aᵐᵒᵖ X] :
    Module.Projective Aᵐᵒᵖ (projectiveCover F A X) :=
  (isProjectiveCover_projectiveCoverπ F A X).projective

/-- When `X` is a finitely generated right `A`-module, `projectiveCover F A X` is finitely
generated over `Aᵐᵒᵖ`. -/
instance instFiniteProjectiveCover (F A X : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X] :
    Module.Finite Aᵐᵒᵖ (projectiveCover F A X) :=
  (isProjectiveCover_projectiveCoverπ F A X).finite

/-- When `X` is a finitely generated right `A`-module over a finite-dimensional `F`-algebra `A`,
`projectiveCover F A X` is finite-dimensional over `F`. -/
instance instFiniteDimensionalProjectiveCover (F A X : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X] :
    FiniteDimensional F (projectiveCover F A X) :=
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  Module.Finite.trans Aᵐᵒᵖ (projectiveCover F A X)

/-- Every simple module `S` over a ring `R` is finitely generated over `R`. -/
scoped instance instModuleFiniteOfIsSimple (R S : Type u) [Ring R] [AddCommGroup S] [Module R S]
    [IsSimpleModule R S] : Module.Finite R S := by
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  have hne : LinearMap.toSpanSingleton R S s ≠ 0 := fun h ↦
    hs (by simpa using LinearMap.congr_fun h 1)
  exact Module.Finite.of_surjective _ (LinearMap.surjective_of_ne_zero hne)

/-- Every simple right `A`-module over a finite-dimensional `F`-algebra `A` is finite-dimensional
over `F`. -/
theorem finiteDimensional_of_isSimpleModule (F A S : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S]
    [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S] : FiniteDimensional F S :=
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  Module.Finite.trans Aᵐᵒᵖ S

/-- Canonical chosen **injective hull** (injective envelope) $I(X)$ of a right `A`-module `X` over
an `F`-algebra `A`. -/
noncomputable def injectiveHull (_F A X : Type u) [Ring A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] : Type u :=
  (TauCeti.exists_isInjectiveEnvelope Aᵐᵒᵖ X).choose

namespace injectiveHull

variable {F A X : Type u} [Field F] [Ring A] [Algebra F A]
  [AddCommGroup X] [Module Aᵐᵒᵖ X]

/-- Additive group structure on `injectiveHull F A X`. -/
noncomputable instance instAddCommGroup : AddCommGroup (injectiveHull F A X) :=
  (TauCeti.exists_isInjectiveEnvelope Aᵐᵒᵖ X).choose_spec.choose

/-- Right `A`-module structure on `injectiveHull F A X`. -/
noncomputable instance instModuleRight : Module Aᵐᵒᵖ (injectiveHull F A X) :=
  (TauCeti.exists_isInjectiveEnvelope Aᵐᵒᵖ X).choose_spec.choose_spec.choose

/-- Ground-field module structure on `injectiveHull F A X`. -/
noncomputable instance instModuleBase : Module F (injectiveHull F A X) :=
  Module.compHom (injectiveHull F A X) (algebraMap F Aᵐᵒᵖ)

/-- Scalar tower compatibility between `F` and `Aᵐᵒᵖ` on `injectiveHull F A X`. -/
instance instIsScalarTower : IsScalarTower F Aᵐᵒᵖ (injectiveHull F A X) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

end injectiveHull

/-- Canonical essential monomorphism $\iota_X : X \to I(X)$ into `injectiveHull F A X`. -/
noncomputable def injectiveHullι (_F A X : Type u) [Ring A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] :
    X →ₗ[Aᵐᵒᵖ] injectiveHull _F A X :=
  (TauCeti.exists_isInjectiveEnvelope Aᵐᵒᵖ X).choose_spec.choose_spec.choose_spec.choose

/-- The canonical map `injectiveHullι F A X` is an injective envelope of `X`. -/
theorem isInjectiveEnvelope_injectiveHullι (_F A X : Type u) [Ring A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] :
    IsInjectiveEnvelope (injectiveHullι _F A X) :=
  (TauCeti.exists_isInjectiveEnvelope Aᵐᵒᵖ X).choose_spec.choose_spec.choose_spec.choose_spec

/-- `injectiveHull F A X` is an injective right `A`-module. -/
instance instInjectiveInjectiveHull (F A X : Type u) [Ring A]
    [AddCommGroup X] [Module Aᵐᵒᵖ X] :
    Module.Injective Aᵐᵒᵖ (injectiveHull F A X) :=
  (isInjectiveEnvelope_injectiveHullι F A X).moduleInjective

/-- When `A` is finite-dimensional over `F` and `X` is finitely generated over `Aᵐᵒᵖ`,
`injectiveHull F A X` is finitely generated over `Aᵐᵒᵖ`. -/
instance instFiniteInjectiveHull (F A X : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X] :
    Module.Finite Aᵐᵒᵖ (injectiveHull F A X) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  obtain ⟨Q, _, _, _, _, hfinQ, i, hi⟩ :=
    TauCeti.exists_isInjectiveEnvelope_of_finite (k := F) (A := Aᵐᵒᵖ) X
  obtain ⟨e, -⟩ := hi.exists_linearEquiv (isInjectiveEnvelope_injectiveHullι F A X)
  have : Module.Finite Aᵐᵒᵖ Q := Module.Finite.of_restrictScalars_finite F Aᵐᵒᵖ Q
  exact Module.Finite.equiv e

/-- When `A` is finite-dimensional over `F` and `X` is finitely generated over `Aᵐᵒᵖ`,
`injectiveHull F A X` is finite-dimensional over `F`. -/
instance instFiniteDimensionalInjectiveHull (F A X : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup X] [Module Aᵐᵒᵖ X] [Module.Finite Aᵐᵒᵖ X] :
    FiniteDimensional F (injectiveHull F A X) :=
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  Module.Finite.trans Aᵐᵒᵖ (injectiveHull F A X)

/-- A field `F` is a **splitting field** for an `F`-algebra `A` (`IsSplitAlgebra F A`) if for every
simple right `A`-module `S`, the scalar structure map `F →+* Module.End Aᵐᵒᵖ S` is bijective. -/
class IsSplitAlgebra (F A : Type u) [Field F] [Ring A] [Algebra F A] : Prop where
  /-- Scalar multiplication identifies `F` with `Module.End Aᵐᵒᵖ S` on every simple right
  `A`-module `S`. -/
  algebraMap_end_bijective :
    ∀ (S : Type u) [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S]
      [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S],
      Function.Bijective (algebraMap F (Module.End Aᵐᵒᵖ S))

/-- Over an algebraically closed field `F`, every finite-dimensional `F`-algebra `A` is split. -/
instance instIsSplitAlgebraOfIsAlgClosed (F A : Type u) [Field F] [IsAlgClosed F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] : IsSplitAlgebra F A where
  algebraMap_end_bijective S _ _ _ _ _ := by
    have : FiniteDimensional F S := finiteDimensional_of_isSimpleModule F A S
    let e := TauCeti.endAlgEquivSelfOfIsSimpleModule (k := F) (A := Aᵐᵒᵖ) (S := S)
    have hEq : (algebraMap F (Module.End Aᵐᵒᵖ S) : F → Module.End Aᵐᵒᵖ S) = e.symm :=
      funext fun c ↦ (TauCeti.endAlgEquivSelfOfIsSimpleModule_symm_apply c).symm
    exact hEq ▸ e.symm.bijective

/-- Every field `F` is a split algebra over itself. -/
instance instIsSplitAlgebraSelf (F : Type u) [Field F] : IsSplitAlgebra F F where
  algebraMap_end_bijective S _ _ _ _ _ := by
    have : Nontrivial S := IsSimpleModule.nontrivial Fᵐᵒᵖ S
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    have hne : LinearMap.toSpanSingleton Fᵐᵒᵖ S s ≠ 0 := fun h ↦
      hs (by simpa using LinearMap.congr_fun h 1)
    have hsurj := LinearMap.surjective_of_ne_zero hne
    refine ⟨RingHom.injective (algebraMap F (Module.End Fᵐᵒᵖ S)), fun f ↦ ?_⟩
    obtain ⟨c, hc⟩ := hsurj (f s)
    refine ⟨c.unop, LinearMap.ext fun x ↦ ?_⟩
    obtain ⟨d, rfl⟩ := hsurj x
    simp only [LinearMap.toSpanSingleton_apply] at hc ⊢
    have halg : algebraMap F Fᵐᵒᵖ c.unop = c := by simp [MulOpposite.algebraMap_apply]
    calc
      (algebraMap F (Module.End Fᵐᵒᵖ S) c.unop) (d • s)
          = c.unop • (d • s) := by simp only [Module.algebraMap_end_apply]
      _ = (algebraMap F Fᵐᵒᵖ c.unop) • (d • s) :=
          (IsScalarTower.algebraMap_smul Fᵐᵒᵖ c.unop (d • s)).symm
      _ = c • (d • s) := by rw [halg]
      _ = (c * d) • s := (mul_smul c d s).symm
      _ = (d * c) • s := by
          have hcomm : c * d = d * c := unop_injective (mul_comm d.unop c.unop)
          rw [hcomm]
      _ = d • (c • s) := mul_smul d c s
      _ = d • f s := by rw [hc]
      _ = f (d • s) := (f.map_smul d s).symm

/-- Over a split algebra `A`, the endomorphism algebra of every simple right `A`-module is
`F`-linearly isomorphic to `F`, hence finite-dimensional of `F`-dimension `1`. -/
noncomputable def endLinearEquivOfIsSplitAlgebra (F A S : Type u) [Field F] [Ring A]
    [Algebra F A] [IsSplitAlgebra F A] [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S]
    [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S] : Module.End Aᵐᵒᵖ S ≃ₗ[F] F :=
  (AlgEquiv.ofBijective (Algebra.ofId F (Module.End Aᵐᵒᵖ S))
    (IsSplitAlgebra.algebraMap_end_bijective S)).symm.toLinearEquiv

@[simp]
theorem finrank_end_eq_one_of_isSplitAlgebra (F A S : Type u) [Field F] [Ring A]
    [Algebra F A] [IsSplitAlgebra F A] [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S]
    [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S] :
    Module.finrank F (Module.End Aᵐᵒᵖ S) = 1 := by
  rw [(endLinearEquivOfIsSplitAlgebra F A S).finrank_eq, Module.finrank_self]

/-- A finite-dimensional `F`-algebra `A` is a **Frobenius algebra** (`IsFrobeniusAlgebra F A`) if
it carries a Frobenius functional `φ : A →ₗ[F] F`. -/
class IsFrobeniusAlgebra (F A : Type u) [CommSemiring F] [Semiring A] [Algebra F A] : Prop where
  /-- Existence of a Frobenius linear functional on `A`. -/
  exists_isFrobeniusFunctional : ∃ φ : A →ₗ[F] F, φ.IsFrobeniusFunctional

/-- A finite-dimensional `F`-algebra `A` is a **symmetric algebra** (`IsSymmetricAlgebra F A`) if
it carries a symmetric Frobenius functional `φ : A →ₗ[F] F`. -/
class IsSymmetricAlgebra (F A : Type u) [CommSemiring F] [Semiring A] [Algebra F A] : Prop where
  /-- Existence of a symmetric Frobenius linear functional on `A`. -/
  exists_isSymmetricFrobeniusFunctional : ∃ φ : A →ₗ[F] F, φ.IsSymmetricFrobeniusFunctional

/-- Every symmetric algebra is a Frobenius algebra. -/
instance instIsFrobeniusAlgebraOfIsSymmetric (F A : Type u) [CommSemiring F] [Semiring A]
    [Algebra F A] [IsSymmetricAlgebra F A] : IsFrobeniusAlgebra F A where
  exists_isFrobeniusFunctional :=
    let ⟨φ, hφ⟩ := IsSymmetricAlgebra.exists_isSymmetricFrobeniusFunctional (F := F) (A := A)
    ⟨φ, hφ.isFrobeniusFunctional⟩

/-- Every field `F` is a symmetric algebra over itself via the identity functional. -/
instance instIsSymmetricAlgebraSelf (F : Type u) [Field F] : IsSymmetricAlgebra F F where
  exists_isSymmetricFrobeniusFunctional :=
    ⟨LinearMap.id,
      ⟨LinearMap.isFrobeniusFunctional_iff.mpr
        ⟨fun a ha ↦ by simpa using ha 1, fun b hb ↦ by simpa using hb 1⟩,
       fun a b ↦ by simp [mul_comm]⟩⟩

end CoversHullsAndAlgebras

end Papers.arxiv_2610_11276

end
