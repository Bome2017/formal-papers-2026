module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import PaperLib.RingTheory.QuasiFrobenius.Defs
public import TauCeti.Algebra.Algebra.Frobenius.Basic
public import TauCeti.LinearAlgebra.Dual.FiniteProjective

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ext

/-!
# Symmetric Algebras and Bimodule Duals

This module formalizes the bimodule $k$-dual $M^* = \mathrm{Hom}_k(M, k)$ of an
$(A,B)$-bimodule $M$ with $(b \cdot f \cdot a)(m) = f(a \cdot m \cdot b)$, the notion of a
finite-dimensional symmetric $k$-algebra ($A \cong A^*$ as $(A,A)$-bimodules), its equivalence
with the existence of a symmetric Frobenius functional, the symmetry of finite group algebras
$kG$, and right projectivity of $M^*$ when $A$ is symmetric and $M$ is finitely generated
projective as a left $A$-module.

## Main declarations

- `Papers.arxiv_2605_09380.BimoduleDual`: the $k$-linear dual $M^* = \mathrm{Hom}_k(M, k)$
  equipped with its canonical $(B, A)$-bimodule structure (`Module B`, `Module Aᵐᵒᵖ`).
- `Papers.arxiv_2605_09380.IsSymmetricAlgebra`: predicate asserting that a finite-dimensional
  $k$-algebra $A$ is isomorphic to its $k$-dual $A^*$ as an $(A, A)$-bimodule.
- `Papers.arxiv_2605_09380.isSymmetricAlgebra_iff_exists_isSymmetricFrobeniusFunctional`:
  equivalence between `IsSymmetricAlgebra k A` and the existence of a symmetric Frobenius
  functional $\varphi : A \to_k k$.
- `Papers.arxiv_2605_09380.IsSymmetricAlgebra.toIsQuasiFrobenius`: every finite-dimensional
  symmetric $k$-algebra is quasi-Frobenius (left and right Artinian and self-injective).
- `Papers.arxiv_2605_09380.isSymmetricAlgebra_monoidAlgebra`: the group algebra $k[G]$ of any
  finite group $G$ over a field $k$ is a symmetric $k$-algebra.
- `Papers.arxiv_2605_09380.BimoduleDual.homLeftEquiv`: $(B, A)$-bimodule equivalence
  $\mathrm{Hom}_A(M, A) \simeq_k M^*$ when $A$ is symmetric.
- `Papers.arxiv_2605_09380.BimoduleDual.homRightEquiv`: $(B, A)$-bimodule equivalence
  $\mathrm{Hom}_{B^{\mathrm{op}}}(M, B) \simeq_k M^*$ when $B$ is symmetric.
- `Papers.arxiv_2605_09380.BimoduleDual.projective_right`: if $A$ is symmetric and $M$ is
  finitely generated projective as a left $A$-module, then $M^*$ is projective as a right
  $A$-module.

## Source correspondence

- `Robinson-Benson-Webb-arXiv.tex`, Notation 1.4 (`Notation`,
  lines 361--375): bimodule dual $(bfa)(m) := f(amb)$, symmetric $k$-algebra $A \cong A^*$, and
  symmetry of finite group algebras $kG$.
-/

public section

namespace Papers.arxiv_2605_09380

open MulOpposite

universe u v₁ v₂ w

/-! ### Bimodule $k$-Dual -/

section BimoduleDual

/-- The $k$-dual $M^* = \mathrm{Hom}_k(M, k)$ of an $(A, B)$-bimodule $M$, wrapped to carry the
canonical $(B, A)$-bimodule actions $(b \cdot f \cdot a)(m) = f(a \cdot m \cdot b)$. -/
structure BimoduleDual (k : Type u) [CommRing k] (A : Type v₁) [Ring A] (B : Type v₂) [Ring B]
    (M : Type w) [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
    [SMulCommClass A k M] [SMulCommClass Bᵐᵒᵖ k M] [SMulCommClass A Bᵐᵒᵖ M] where
  /-- The underlying $k$-linear functional $M \to_k k$. -/
  toLinearMap : M →ₗ[k] k

namespace BimoduleDual

variable {k : Type u} [CommRing k] {A : Type v₁} [Ring A] {B : Type v₂} [Ring B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
  [SMulCommClass A k M] [SMulCommClass Bᵐᵒᵖ k M] [SMulCommClass A Bᵐᵒᵖ M]

/-- Extensionality for elements of `BimoduleDual`. -/
@[ext]
theorem ext {f g : BimoduleDual k A B M} (h : ∀ m : M, f.toLinearMap m = g.toLinearMap m) :
    f = g := by
  cases f; cases g; congr; exact LinearMap.ext h

instance : AddCommGroup (BimoduleDual k A B M) where
  add f g := ⟨f.toLinearMap + g.toLinearMap⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toLinearMap⟩
  sub f g := ⟨f.toLinearMap - g.toLinearMap⟩
  nsmul n f := ⟨n • f.toLinearMap⟩
  zsmul z f := ⟨z • f.toLinearMap⟩
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n _ := ext fun _ ↦ SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := ext fun _ ↦ SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

@[simp]
theorem zero_apply (m : M) : (0 : BimoduleDual k A B M).toLinearMap m = 0 := (rfl)

@[simp]
theorem add_apply (f g : BimoduleDual k A B M) (m : M) :
    (f + g).toLinearMap m = f.toLinearMap m + g.toLinearMap m := (rfl)

@[simp]
theorem sub_apply (f g : BimoduleDual k A B M) (m : M) :
    (f - g).toLinearMap m = f.toLinearMap m - g.toLinearMap m := (rfl)

@[simp]
theorem neg_apply (f : BimoduleDual k A B M) (m : M) :
    (-f).toLinearMap m = -f.toLinearMap m := (rfl)

instance : Module k (BimoduleDual k A B M) where
  smul c f := ⟨c • f.toLinearMap⟩
  one_smul _ := ext fun _ ↦ one_smul k _
  mul_smul c d _ := ext fun _ ↦ mul_smul c d _
  smul_zero c := ext fun _ ↦ smul_zero c
  smul_add c _ _ := ext fun _ ↦ smul_add c _ _
  add_smul c d _ := ext fun _ ↦ add_smul c d _
  zero_smul _ := ext fun _ ↦ zero_smul k _

@[simp]
theorem smul_apply (c : k) (f : BimoduleDual k A B M) (m : M) :
    (c • f).toLinearMap m = c * f.toLinearMap m := (rfl)

/-- Left $B$-module structure on $M^*$ given by $(b \cdot f)(m) = f(\mathrm{op}(b) \cdot m)$. -/
instance : Module B (BimoduleDual k A B M) where
  smul b f :=
    ⟨{ toFun := fun m ↦ f.toLinearMap (op b • m)
       map_add' := fun m₁ m₂ ↦ by rw [smul_add, map_add]
       map_smul' := fun c m ↦ by rw [smul_comm (op b) c m, map_smul, RingHom.id_apply] }⟩
  one_smul f := ext fun m ↦ congrArg f.toLinearMap (one_smul Bᵐᵒᵖ m)
  mul_smul b₁ b₂ f := ext fun m ↦ congrArg f.toLinearMap (by rw [op_mul, mul_smul])
  smul_zero _ := ext fun _ ↦ rfl
  smul_add _ _ _ := ext fun _ ↦ rfl
  add_smul b₁ b₂ f := ext fun m ↦ by
    change f.toLinearMap (op (b₁ + b₂) • m) =
      f.toLinearMap (op b₁ • m) + f.toLinearMap (op b₂ • m)
    rw [op_add, add_smul, map_add]
  zero_smul f := ext fun m ↦ by
    change f.toLinearMap (op (0 : B) • m) = 0
    rw [op_zero, zero_smul, map_zero]

@[simp]
theorem left_smul_apply (b : B) (f : BimoduleDual k A B M) (m : M) :
    (b • f).toLinearMap m = f.toLinearMap (op b • m) := rfl

/-- Right $A$-module structure on $M^*$ given by $(\mathrm{op}(a) \cdot f)(m) = f(a \cdot m)$. -/
instance : Module Aᵐᵒᵖ (BimoduleDual k A B M) where
  smul a f :=
    ⟨{ toFun := fun m ↦ f.toLinearMap (a.unop • m)
       map_add' := fun m₁ m₂ ↦ by rw [smul_add, map_add]
       map_smul' := fun c m ↦ by rw [smul_comm a.unop c m, map_smul, RingHom.id_apply] }⟩
  one_smul f := ext fun m ↦ congrArg f.toLinearMap (one_smul A m)
  mul_smul a₁ a₂ f := ext fun m ↦ congrArg f.toLinearMap (by rw [unop_mul, mul_smul])
  smul_zero _ := ext fun _ ↦ rfl
  smul_add _ _ _ := ext fun _ ↦ rfl
  add_smul a₁ a₂ f := ext fun m ↦ by
    change f.toLinearMap ((a₁ + a₂).unop • m) =
      f.toLinearMap (a₁.unop • m) + f.toLinearMap (a₂.unop • m)
    rw [unop_add, add_smul, map_add]
  zero_smul f := ext fun m ↦ by
    change f.toLinearMap ((0 : Aᵐᵒᵖ).unop • m) = 0
    rw [unop_zero, zero_smul, map_zero]

@[simp]
theorem right_smul_apply (a : Aᵐᵒᵖ) (f : BimoduleDual k A B M) (m : M) :
    (a • f).toLinearMap m = f.toLinearMap (a.unop • m) := rfl

instance : SMulCommClass B k (BimoduleDual k A B M) where
  smul_comm _ _ _ := rfl

instance : SMulCommClass Aᵐᵒᵖ k (BimoduleDual k A B M) where
  smul_comm _ _ _ := rfl

instance : SMulCommClass B Aᵐᵒᵖ (BimoduleDual k A B M) where
  smul_comm b a f := ext fun m ↦ by
    simp only [left_smul_apply, right_smul_apply]
    rw [smul_comm a.unop (op b) m]

instance [Algebra k B] [IsScalarTower k Bᵐᵒᵖ M] : IsScalarTower k B (BimoduleDual k A B M) :=
  IsScalarTower.of_algebraMap_smul fun c f ↦ ext fun m ↦ by
    rw [left_smul_apply, smul_apply, ← MulOpposite.algebraMap_apply,
      algebraMap_smul, map_smul, smul_eq_mul]

instance [Algebra k A] [IsScalarTower k A M] : IsScalarTower k Aᵐᵒᵖ (BimoduleDual k A B M) :=
  IsScalarTower.of_algebraMap_smul fun c f ↦ ext fun m ↦ by
    rw [right_smul_apply, smul_apply, MulOpposite.algebraMap_apply, unop_op,
      algebraMap_smul, map_smul, smul_eq_mul]

variable (k A B M) in
/-- Underlying $k$-linear equivalence between `BimoduleDual k A B M` and `Module.Dual k M`. -/
@[expose] def toDualLinearEquiv : BimoduleDual k A B M ≃ₗ[k] Module.Dual k M where
  toFun := toLinearMap
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem toDualLinearEquiv_apply (f : BimoduleDual k A B M) :
    toDualLinearEquiv k A B M f = f.toLinearMap := rfl

@[simp]
theorem toDualLinearEquiv_symm_apply (f : Module.Dual k M) :
    (toDualLinearEquiv k A B M).symm f = ⟨f⟩ := rfl

instance [Module.Finite k (Module.Dual k M)] : Module.Finite k (BimoduleDual k A B M) :=
  Module.Finite.equiv (toDualLinearEquiv k A B M).symm

end BimoduleDual

end BimoduleDual

/-! ### Symmetric $k$-Algebras -/

section SymmetricAlgebra

variable (k : Type u) [Field k] (A : Type v₁) [Ring A] [Algebra k A]

/-- A $k$-algebra $A$ is **symmetric** (`IsSymmetricAlgebra k A`) if there exists a $k$-linear
isomorphism $e : A \simeq_k A^*$ that is both left $A$-linear and right $A$-linear, i.e., an
$(A, A)$-bimodule isomorphism between $A$ and $A^* = \mathrm{Hom}_k(A, k)$. -/
def IsSymmetricAlgebra : Prop :=
  ∃ e : A ≃ₗ[k] BimoduleDual k A A A,
    (∀ (a x : A), e (a * x) = a • e x) ∧ (∀ (a x : A), e (x * a) = op a • e x)

/-- Unfolding definition of `IsSymmetricAlgebra`. -/
theorem isSymmetricAlgebra_iff :
    IsSymmetricAlgebra k A ↔
      ∃ e : A ≃ₗ[k] BimoduleDual k A A A,
        (∀ (a x : A), e (a * x) = a • e x) ∧ (∀ (a x : A), e (x * a) = op a • e x) :=
  Iff.rfl

variable {k A}

/-- Construct `IsSymmetricAlgebra k A` from a symmetric Frobenius functional on a
finite-dimensional $k$-algebra $A$. -/
theorem isSymmetricAlgebra_of_isSymmetricFrobeniusFunctional [FiniteDimensional k A]
    {φ : A →ₗ[k] k} (hφ : φ.IsSymmetricFrobeniusFunctional) :
    IsSymmetricAlgebra k A := by
  let e : A ≃ₗ[k] BimoduleDual k A A A :=
    hφ.isFrobeniusFunctional.toDualEquiv.trans (BimoduleDual.toDualLinearEquiv k A A A).symm
  refine ⟨e, fun a x ↦ ?_, fun a x ↦ ?_⟩
  · ext y
    simp only [e, LinearEquiv.trans_apply, BimoduleDual.toDualLinearEquiv_symm_apply,
      LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, BimoduleDual.left_smul_apply,
      MulOpposite.smul_eq_mul_unop, unop_op]
    rw [← mul_assoc, hφ.apply_mul_comm (a * x) y, ← mul_assoc, hφ.apply_mul_comm (y * a) x,
      ← mul_assoc]
  · ext y
    simp only [e, LinearEquiv.trans_apply, BimoduleDual.toDualLinearEquiv_symm_apply,
      LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, BimoduleDual.right_smul_apply,
      unop_op, smul_eq_mul]
    rw [mul_assoc]

/-- Extract a symmetric Frobenius functional from `IsSymmetricAlgebra k A` on a finite-dimensional
$k$-algebra $A$. -/
theorem IsSymmetricAlgebra.exists_isSymmetricFrobeniusFunctional [FiniteDimensional k A]
    (hA : IsSymmetricAlgebra k A) :
    ∃ φ : A →ₗ[k] k, φ.IsSymmetricFrobeniusFunctional := by
  obtain ⟨e, heL, heR⟩ := hA
  let φ : A →ₗ[k] k := (e 1).toLinearMap
  have he_eval (a b : A) : (e a).toLinearMap b = φ (a * b) := by
    have h1 : e (1 * a) = op a • e 1 := heR a 1
    rw [one_mul] at h1
    calc (e a).toLinearMap b = (op a • e 1).toLinearMap b := by rw [h1]
      _ = φ (a * b) := rfl
  have hcomm (a b : A) : φ (a * b) = φ (b * a) := by
    have h1 : (e (a * 1)).toLinearMap b = (a • e 1).toLinearMap b :=
      congrArg (fun f ↦ f.toLinearMap b) (heL a 1)
    rw [mul_one, he_eval] at h1
    exact h1
  have hleft : ∀ a : A, (∀ b, φ (a * b) = 0) → a = 0 := fun a ha ↦ by
    apply e.injective
    rw [map_zero]
    ext b
    rw [he_eval, ha b, BimoduleDual.zero_apply]
  refine ⟨φ, LinearMap.IsFrobeniusFunctional.of_left hleft, hcomm⟩

/-- A finite-dimensional $k$-algebra is symmetric if and only if it admits a symmetric Frobenius
functional. -/
theorem isSymmetricAlgebra_iff_exists_isSymmetricFrobeniusFunctional [FiniteDimensional k A] :
    IsSymmetricAlgebra k A ↔ ∃ φ : A →ₗ[k] k, φ.IsSymmetricFrobeniusFunctional :=
  ⟨IsSymmetricAlgebra.exists_isSymmetricFrobeniusFunctional,
    fun ⟨_, hφ⟩ ↦ isSymmetricAlgebra_of_isSymmetricFrobeniusFunctional hφ⟩

/-- Every finite-dimensional symmetric $k$-algebra is quasi-Frobenius (left and right Artinian and
left and right self-injective). -/
theorem IsSymmetricAlgebra.toIsQuasiFrobenius [FiniteDimensional k A]
    (hA : IsSymmetricAlgebra k A) :
    Ring.IsQuasiFrobenius A := by
  obtain ⟨_, hφ⟩ := hA.exists_isSymmetricFrobeniusFunctional
  exact hφ.isFrobeniusFunctional.isQuasiFrobenius

/-- The group algebra $k[G]$ of any finite group $G$ over a field $k$ is a symmetric
$k$-algebra. -/
theorem isSymmetricAlgebra_monoidAlgebra (G : Type*) [Group G] [Finite G] :
    IsSymmetricAlgebra k (MonoidAlgebra k G) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let φ : MonoidAlgebra k G →ₗ[k] k :=
    { toFun := fun x ↦ x.coeff 1
      map_add' := fun x y ↦ DFunLike.congr_fun (MonoidAlgebra.coeff_add x y) 1
      map_smul' := fun c x ↦ DFunLike.congr_fun (MonoidAlgebra.coeff_smul c x) 1 }
  have hmul (x y : MonoidAlgebra k G) :
      φ (x * y) = x.coeff.sum fun a r ↦ y.coeff.sum fun b s ↦ if a * b = 1 then r * s else 0 :=
    MonoidAlgebra.coeff_mul x y 1
  have hcomm (x y : MonoidAlgebra k G) : φ (x * y) = φ (y * x) := by
    rw [hmul, hmul, Finsupp.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hgh : g * h = 1
    · have hhg : h * g = 1 := by rw [eq_inv_of_mul_eq_one_right hgh, inv_mul_cancel]
      simp [hgh, hhg, mul_comm]
    · have hhg : h * g ≠ 1 := fun h1 ↦ hgh (by rw [eq_inv_of_mul_eq_one_right h1, inv_mul_cancel])
      simp [hgh, hhg]
  have hleft : ∀ x : MonoidAlgebra k G, (∀ y, φ (x * y) = 0) → x = 0 := fun x hx ↦ by
    refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
    have h1 := hx (MonoidAlgebra.single g⁻¹ 1)
    rw [hmul] at h1
    simp only [MonoidAlgebra.coeff_single, Finsupp.sum] at h1
    rw [Finset.sum_eq_single g] at h1
    · simpa using h1
    · intro h _ hne
      have hne1 : h * g⁻¹ ≠ 1 := fun heq ↦ hne (eq_of_mul_inv_eq_one heq)
      simp [hne1]
    · intro hg
      simp [Finsupp.notMem_support_iff.mp hg]
  exact isSymmetricAlgebra_of_isSymmetricFrobeniusFunctional
    ⟨LinearMap.IsFrobeniusFunctional.of_left hleft, hcomm⟩

end SymmetricAlgebra

/-! ### Bimodule Dual Isomorphisms and Projectivity -/

section DualEquiv

variable {k : Type u} [Field k]
  {A : Type v₁} [Ring A] [Algebra k A]
  {B : Type v₂} [Ring B] [Algebra k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

private lemma smul_smul_left (c : k) (a : A) (m : M) :
    (c • a) • m = c • (a • m) := by
  rw [Algebra.smul_def, mul_smul, IsScalarTower.algebraMap_smul]

private lemma op_smul_smul_right (c : k) (b : B) (m : M) :
    op (c • b) • m = c • (op b • m) := by
  rw [Algebra.smul_def, op_mul, ← MulOpposite.algebraMap_apply, mul_smul,
    IsScalarTower.algebraMap_smul, smul_comm]

section LeftSymmetric

variable [FiniteDimensional k A]

private noncomputable def homLeftToDual (hA : IsSymmetricAlgebra k A) :
    (M →ₗ[A] A) →ₗ[k] BimoduleDual k A B M where
  toFun α := ⟨hA.exists_isSymmetricFrobeniusFunctional.choose.comp (α.restrictScalars k)⟩
  map_add' _ _ := BimoduleDual.ext fun _ ↦ by simp
  map_smul' _ _ := BimoduleDual.ext fun _ ↦ by simp

private theorem homLeftToDual_injective (hA : IsSymmetricAlgebra k A) :
    Function.Injective (homLeftToDual (B := B) (M := M) hA) := by
  intro α β h
  have hφ := hA.exists_isSymmetricFrobeniusFunctional.choose_spec
  ext m
  refine hφ.isFrobeniusFunctional.eq_of_forall_apply_mul_eq fun a ↦ ?_
  have hm := congrArg (fun f : BimoduleDual k A B M ↦ f.toLinearMap (a • m)) h
  simpa [homLeftToDual, LinearMap.map_smul, smul_eq_mul] using hm

private noncomputable def dualToHomLeft (hA : IsSymmetricAlgebra k A) :
    BimoduleDual k A B M →ₗ[k] (M →ₗ[A] A) :=
  let φ := hA.exists_isSymmetricFrobeniusFunctional.choose
  have hφ := hA.exists_isSymmetricFrobeniusFunctional.choose_spec
  { toFun := fun f ↦
      { toFun := fun m ↦
          hφ.isFrobeniusFunctional.toDualEquiv.symm
            { toFun := fun a ↦ f.toLinearMap (a • m)
              map_add' := fun a₁ a₂ ↦ by rw [add_smul, map_add]
              map_smul' := fun c a ↦ by
                rw [RingHom.id_apply, smul_smul_left, map_smul, smul_eq_mul] }
        map_add' := fun m₁ m₂ ↦ hφ.isFrobeniusFunctional.toDualEquiv.injective (by
          ext a; simp [smul_add])
        map_smul' := fun a m ↦ hφ.isFrobeniusFunctional.toDualEquiv.injective (by
          ext x
          simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, smul_eq_mul]
          have hc := hφ.apply_mul_comm
            (a * hφ.isFrobeniusFunctional.toDualEquiv.symm
              { toFun := fun a ↦ f.toLinearMap (a • m)
                map_add' := fun a₁ a₂ ↦ by rw [add_smul, map_add]
                map_smul' := fun c a ↦ by
                  rw [RingHom.id_apply, smul_smul_left, map_smul, smul_eq_mul] }) x
          have hu := LinearMap.congr_fun
            (hφ.isFrobeniusFunctional.toDualEquiv.apply_symm_apply
              { toFun := fun a ↦ f.toLinearMap (a • m)
                map_add' := fun a₁ a₂ ↦ by rw [add_smul, map_add]
                map_smul' := fun c a ↦ by
                  rw [RingHom.id_apply, smul_smul_left, map_smul, smul_eq_mul] }) (x * a)
          simp only [LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, LinearMap.coe_mk,
            AddHom.coe_mk, mul_smul] at hu
          rw [hc, ← mul_assoc, hφ.apply_mul_comm (x * a), hu]) }
    map_add' := fun _ _ ↦ by
      ext m; apply hφ.isFrobeniusFunctional.toDualEquiv.injective; ext a; simp
    map_smul' := fun _ _ ↦ by
      ext m; apply hφ.isFrobeniusFunctional.toDualEquiv.injective; ext a; simp }

/-- When $A$ is a finite-dimensional symmetric $k$-algebra, postcomposition with a symmetric
Frobenius functional identifies $\mathrm{Hom}_A(M, A)$ with $M^*$ as $(B, A)$-bimodules. -/
noncomputable def BimoduleDual.homLeftEquiv (hA : IsSymmetricAlgebra k A) :
    (M →ₗ[A] A) ≃ₗ[k] BimoduleDual k A B M :=
  LinearEquiv.ofLinearMap (homLeftToDual hA) (dualToHomLeft hA)
    (by
      ext f m
      have hφ := hA.exists_isSymmetricFrobeniusFunctional.choose_spec
      have h1 := LinearMap.congr_fun
        (hφ.isFrobeniusFunctional.toDualEquiv.apply_symm_apply
          { toFun := fun a ↦ f.toLinearMap (a • m)
            map_add' := fun a₁ a₂ ↦ by rw [add_smul, map_add]
            map_smul' := fun c a ↦ by
              rw [RingHom.id_apply, smul_smul_left, map_smul, smul_eq_mul] }) 1
      simp only [LinearMap.comp_apply, LinearMap.id_apply, homLeftToDual, dualToHomLeft,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrictScalars,
        LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, mul_one, one_smul] at h1 ⊢
      exact h1)
    (by
      refine LinearMap.ext fun α ↦ ?_
      exact homLeftToDual_injective (B := B) (M := M) hA (by
        ext x
        have hφ := hA.exists_isSymmetricFrobeniusFunctional.choose_spec
        have h1 := LinearMap.congr_fun
          (hφ.isFrobeniusFunctional.toDualEquiv.apply_symm_apply
            { toFun := fun a ↦ (homLeftToDual (B := B) hA α).toLinearMap (a • x)
              map_add' := fun a₁ a₂ ↦ by rw [add_smul, map_add]
              map_smul' := fun c a ↦ by
                rw [RingHom.id_apply, smul_smul_left, map_smul, smul_eq_mul] }) 1
        simp only [LinearMap.comp_apply, homLeftToDual,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrictScalars,
          LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, mul_one, one_smul] at h1 ⊢
        exact h1))

/-- `BimoduleDual.homLeftEquiv` is left $B$-linear. -/
theorem BimoduleDual.homLeftEquiv_smul_left (hA : IsSymmetricAlgebra k A)
    (b : B) (α : M →ₗ[A] A) :
    let _ : SMulCommClass Bᵐᵒᵖ A M := SMulCommClass.symm A Bᵐᵒᵖ M
    BimoduleDual.homLeftEquiv (B := B) hA
        (α ∘ₗ DistribSMul.toLinearMap A M (op b)) =
      b • BimoduleDual.homLeftEquiv (B := B) hA α := by
  ext m
  simp [BimoduleDual.homLeftEquiv, LinearEquiv.coe_ofLinearMap, homLeftToDual]

/-- `BimoduleDual.homLeftEquiv` is right $A$-linear. -/
theorem BimoduleDual.homLeftEquiv_smul_right (hA : IsSymmetricAlgebra k A)
    (a : Aᵐᵒᵖ) (α : M →ₗ[A] A) :
    BimoduleDual.homLeftEquiv (B := B) hA (a • α) =
      a • BimoduleDual.homLeftEquiv (B := B) hA α := by
  have hφ := hA.exists_isSymmetricFrobeniusFunctional.choose_spec
  ext m
  simp only [BimoduleDual.homLeftEquiv, LinearEquiv.coe_ofLinearMap, homLeftToDual,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearMap.smul_apply, MulOpposite.smul_eq_mul_unop, BimoduleDual.right_smul_apply]
  rw [hφ.apply_mul_comm (α m) a.unop, α.map_smul, smul_eq_mul]

/-- If $A$ is a finite-dimensional symmetric $k$-algebra and $M$ is finitely generated projective as
a left $A$-module, then $M^* = \mathrm{BimoduleDual}\ k\ A\ B\ M$ is projective as a right
$A$-module. -/
theorem BimoduleDual.projective_right (hA : IsSymmetricAlgebra k A)
    [Module.Finite A M] [Module.Projective A M] :
    Module.Projective Aᵐᵒᵖ (BimoduleDual k A B M) := by
  let e : Module.Dual A M ≃ₗ[Aᵐᵒᵖ] BimoduleDual k A B M :=
    { BimoduleDual.homLeftEquiv (B := B) hA with
      map_smul' := fun a α ↦ BimoduleDual.homLeftEquiv_smul_right hA a α }
  exact Module.Projective.of_equiv e

end LeftSymmetric

section RightSymmetric

variable [FiniteDimensional k B]

private noncomputable def homRightToDual (hB : IsSymmetricAlgebra k B) :
    (M →ₗ[Bᵐᵒᵖ] B) →ₗ[k] BimoduleDual k A B M where
  toFun α := ⟨hB.exists_isSymmetricFrobeniusFunctional.choose.comp (α.restrictScalars k)⟩
  map_add' _ _ := BimoduleDual.ext fun _ ↦ by simp
  map_smul' _ _ := BimoduleDual.ext fun _ ↦ by simp

private theorem homRightToDual_injective (hB : IsSymmetricAlgebra k B) :
    Function.Injective (homRightToDual (A := A) (M := M) hB) := by
  intro α β h
  have hφ := hB.exists_isSymmetricFrobeniusFunctional.choose_spec
  ext m
  refine hφ.isFrobeniusFunctional.eq_of_forall_apply_mul_eq fun b ↦ ?_
  have hm := congrArg (fun f : BimoduleDual k A B M ↦ f.toLinearMap (op b • m)) h
  have hα : α (op b • m) = α m * b := by simp [MulOpposite.smul_eq_mul_unop]
  have hβ : β (op b • m) = β m * b := by simp [MulOpposite.smul_eq_mul_unop]
  rw [hφ.apply_mul_comm b (α m), hφ.apply_mul_comm b (β m)]
  simpa [homRightToDual, hα, hβ] using hm

private noncomputable def dualToHomRight (hB : IsSymmetricAlgebra k B) :
    BimoduleDual k A B M →ₗ[k] (M →ₗ[Bᵐᵒᵖ] B) :=
  let φ := hB.exists_isSymmetricFrobeniusFunctional.choose
  have hφ := hB.exists_isSymmetricFrobeniusFunctional.choose_spec
  { toFun := fun f ↦
      { toFun := fun m ↦
          hφ.isFrobeniusFunctional.toDualEquiv.symm
            { toFun := fun b ↦ f.toLinearMap (op b • m)
              map_add' := fun b₁ b₂ ↦ by rw [op_add, add_smul, map_add]
              map_smul' := fun c b ↦ by
                rw [RingHom.id_apply, op_smul_smul_right, map_smul, smul_eq_mul] }
        map_add' := fun m₁ m₂ ↦ hφ.isFrobeniusFunctional.toDualEquiv.injective (by
          ext b; simp [smul_add])
        map_smul' := fun b m ↦ hφ.isFrobeniusFunctional.toDualEquiv.injective (by
          ext x
          simp only [RingHom.id_apply, LinearEquiv.apply_symm_apply, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply,
            MulOpposite.smul_eq_mul_unop, ← mul_smul]
          have hc := hφ.apply_mul_comm
            (hφ.isFrobeniusFunctional.toDualEquiv.symm
              { toFun := fun b ↦ f.toLinearMap (op b • m)
                map_add' := fun b₁ b₂ ↦ by rw [op_add, add_smul, map_add]
                map_smul' := fun c b ↦ by
                  rw [RingHom.id_apply, op_smul_smul_right, map_smul, smul_eq_mul] } * b.unop) x
          have hu := LinearMap.congr_fun
            (hφ.isFrobeniusFunctional.toDualEquiv.apply_symm_apply
              { toFun := fun b ↦ f.toLinearMap (op b • m)
                map_add' := fun b₁ b₂ ↦ by rw [op_add, add_smul, map_add]
                map_smul' := fun c b ↦ by
                  rw [RingHom.id_apply, op_smul_smul_right, map_smul, smul_eq_mul] }) (unop b * x)
          simp only [LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, LinearMap.coe_mk,
            AddHom.coe_mk, op_mul, op_unop, mul_smul] at hu
          rw [mul_assoc, hu, mul_smul]) }
    map_add' := fun _ _ ↦ by
      ext m; apply hφ.isFrobeniusFunctional.toDualEquiv.injective; ext b; simp
    map_smul' := fun _ _ ↦ by
      ext m; apply hφ.isFrobeniusFunctional.toDualEquiv.injective; ext b; simp }

/-- When $B$ is a finite-dimensional symmetric $k$-algebra, postcomposition with a symmetric
Frobenius functional identifies $\mathrm{Hom}_{B^{\mathrm{op}}}(M, B)$ with $M^*$ as
$(B, A)$-bimodules. -/
noncomputable def BimoduleDual.homRightEquiv (hB : IsSymmetricAlgebra k B) :
    (M →ₗ[Bᵐᵒᵖ] B) ≃ₗ[k] BimoduleDual k A B M :=
  LinearEquiv.ofLinearMap (homRightToDual hB) (dualToHomRight hB)
    (by
      ext f m
      have hφ := hB.exists_isSymmetricFrobeniusFunctional.choose_spec
      have h1 := LinearMap.congr_fun
        (hφ.isFrobeniusFunctional.toDualEquiv.apply_symm_apply
          { toFun := fun b ↦ f.toLinearMap (op b • m)
            map_add' := fun b₁ b₂ ↦ by rw [op_add, add_smul, map_add]
            map_smul' := fun c b ↦ by
              rw [RingHom.id_apply, op_smul_smul_right, map_smul, smul_eq_mul] }) 1
      simp only [LinearMap.comp_apply, LinearMap.id_apply, homRightToDual, dualToHomRight,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrictScalars,
        LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, mul_one, op_one,
        one_smul] at h1 ⊢
      exact h1)
    (by
      refine LinearMap.ext fun α ↦ ?_
      exact homRightToDual_injective (A := A) (M := M) hB (by
        ext x
        have hφ := hB.exists_isSymmetricFrobeniusFunctional.choose_spec
        have h1 := LinearMap.congr_fun
          (hφ.isFrobeniusFunctional.toDualEquiv.apply_symm_apply
            { toFun := fun b ↦ (homRightToDual (A := A) hB α).toLinearMap (op b • x)
              map_add' := fun b₁ b₂ ↦ by rw [op_add, add_smul, map_add]
              map_smul' := fun c b ↦ by
                rw [RingHom.id_apply, op_smul_smul_right, map_smul, smul_eq_mul] }) 1
        simp only [LinearMap.comp_apply, homRightToDual,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coe_restrictScalars,
          LinearMap.IsFrobeniusFunctional.toDualEquiv_apply_apply, mul_one, op_one,
          one_smul] at h1 ⊢
        exact h1))

/-- `BimoduleDual.homRightEquiv` is left $B$-linear. -/
theorem BimoduleDual.homRightEquiv_smul_left (hB : IsSymmetricAlgebra k B)
    (b : B) (α : M →ₗ[Bᵐᵒᵖ] B) :
    BimoduleDual.homRightEquiv (A := A) hB (b • α) =
      b • BimoduleDual.homRightEquiv (A := A) hB α := by
  have hφ := hB.exists_isSymmetricFrobeniusFunctional.choose_spec
  ext m
  have hα : α (op b • m) = α m * b := by simp [MulOpposite.smul_eq_mul_unop]
  simp only [BimoduleDual.homRightEquiv, LinearEquiv.coe_ofLinearMap, homRightToDual,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearMap.smul_apply, smul_eq_mul, BimoduleDual.left_smul_apply]
  rw [hα, hφ.apply_mul_comm b (α m)]

/-- `BimoduleDual.homRightEquiv` is right $A$-linear. -/
theorem BimoduleDual.homRightEquiv_smul_right (hB : IsSymmetricAlgebra k B)
    (a : Aᵐᵒᵖ) (α : M →ₗ[Bᵐᵒᵖ] B) :
    BimoduleDual.homRightEquiv (A := A) hB
        (α ∘ₗ DistribSMul.toLinearMap Bᵐᵒᵖ M a.unop) =
      a • BimoduleDual.homRightEquiv (A := A) hB α := by
  ext m
  simp [BimoduleDual.homRightEquiv, LinearEquiv.coe_ofLinearMap, homRightToDual]

end RightSymmetric

end DualEquiv

end Papers.arxiv_2605_09380

end
