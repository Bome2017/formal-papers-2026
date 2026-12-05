module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Cimprič, "Semiprime and real
   submodules of arbitrary modules are intersections of prime and real prime submodules",
   arXiv:2610.15869v1, https://arxiv.org/abs/2610.15869v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2610_15869.NoncommutativeSemiprime
public import Papers.arxiv_2610_15869.RealModules
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Star-Real Modules, Left Ideals, and Two-Sided Semiprimality

Formalization of the involutive noncommutative theory of real modules and submodules over a
$*$-ring (`\label{rem:nc}`) from Section 6 of Jakob Cimprič, *Semiprime and real submodules of
arbitrary modules are intersections of prime and real prime submodules* (`arXiv:2610.15869`).

Given `[Ring R] [StarRing R]` and a left $R$-module $M$, `ConjugateModule R M` ($M^*$) equips
$M$ with the right $R$-action $m \cdot r := r^* \cdot m$, forming the balanced tensor product
`TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R M) M` ($M^* \otimes_R M$). We define
`IsStarRealModule` and `IsStarRealSubmodule`, bridge them under `[TrivialStar R]` to
`IsRealModule` and `IsRealSubmodule`, prove $(R / I)^* \otimes_R (R / I) \simeq_+ R / (I + I^*)$
and the CHKMN real left ideal criterion, verify the $M_2(\mathbb{Q})$ witness `firstColIdeal`,
and prove that every star-real module, submodule, and left ideal is two-sided semiprime.

## Main declarations

- `ConjugateModule`, `.instAddCommGroup`, `.instModuleOp`, `.instSubsingleton`, `.toConjugate`,
  `.ofConjugate`, `.tmul`, `.tmul_star_smul_left`, `.tmul_smul_left`.
- `IsStarRealModule`, `isStarRealModule_def`, `isStarRealModule_iff`,
  `IsStarRealModule.eq_zero_of_tmul_self_eq_zero`, `isStarRealModule_of_subsingleton`,
  `IsStarRealSubmodule`, `isStarRealSubmodule_def`, `isStarRealSubmodule_iff`,
  `isStarRealSubmodule_top`, `isStarRealSubmodule_iff_mkQ`.
- `ConjugateModule.balancedTensorAddEquiv`, `_apply`, `_symm_apply`,
  `isStarRealModule_iff_isRealModule`, `isStarRealSubmodule_iff_isRealSubmodule`.
- `symmetrizedAddSubgroup`, `symmetrizedAddSubgroup_def`, `mem_symmetrizedAddSubgroup_iff`,
  `mem_symmetrizedAddSubgroup_left`, `star_mem_symmetrizedAddSubgroup_right`,
  `quotientBalancedTensorAddEquiv`, `_apply`, `_symm_apply`, `isStarRealSubmodule_ideal_iff`.
- `firstColIdeal`, `firstColIdeal_def`, `mem_firstColIdeal_iff`,
  `symmetrizedAddSubgroup_firstCol_not_ideal`, `isStarReal_firstColIdeal`.
- `IsStarRealModule.star_mem_bot_twoSidedColon`, `IsStarRealModule.isTwoSidedSemiprimeModule`,
  `IsStarRealSubmodule.isTwoSidedSemiprime`, `IsStarRealSubmodule.ideal_isTwoSidedSemiprime`.

## Source correspondence

- Section 6 (`\label{sec:remarks}`, `\label{rem:nc}`, lines 364–378):
  conjugate module $M^*$, star-real modules/submodules, trivial-star bridge to `\label{def:real}`,
  $(R/I)^* \otimes_R (R/I) \simeq_+ R/(I+I^*)$, CHKMN criterion, $M_2(\mathbb{Q})$ witness, and
  implication to two-sided semiprimality (`\label{rem:ncsemi}`).
-/

public section

namespace Papers.arxiv_2610_15869

open Submodule
open scoped TensorProduct

/-! ### 1. Conjugate right modules and balanced pure tensors -/

/-- For a ring $R$ with involution and a left $R$-module $M$, `ConjugateModule R M` is the
additive group $M$ equipped with the conjugate right $R$-module (`Module Rᵐᵒᵖ`) action
$m \cdot r := r^* \cdot m$. -/
@[expose]
def ConjugateModule (_R M : Type*) : Type _ := M

section ConjugateAddCommGroup

variable (R : Type*) {M : Type*} [AddCommGroup M]

/-- Additive group structure on `ConjugateModule R M` inherited from $M$. -/
instance ConjugateModule.instAddCommGroup : AddCommGroup (ConjugateModule R M) :=
  inferInstanceAs (AddCommGroup M)

/-- Canonical additive equivalence $M \simeq_+ M^*$ into the conjugate module carrier. -/
def ConjugateModule.toConjugate : M ≃+ ConjugateModule R M := AddEquiv.refl M

/-- Canonical additive equivalence $M^* \simeq_+ M$ out of the conjugate module carrier. -/
def ConjugateModule.ofConjugate : ConjugateModule R M ≃+ M := (ConjugateModule.toConjugate R).symm

@[simp]
theorem ConjugateModule.ofConjugate_toConjugate (m : M) :
    ConjugateModule.ofConjugate R (ConjugateModule.toConjugate R m) = m := by rfl

@[simp]
theorem ConjugateModule.toConjugate_ofConjugate (x : ConjugateModule R M) :
    ConjugateModule.toConjugate R (ConjugateModule.ofConjugate R x) = x := by rfl

@[simp]
theorem ConjugateModule.toConjugate_symm :
    (ConjugateModule.toConjugate R (M := M)).symm = ConjugateModule.ofConjugate R := by rfl

@[simp]
theorem ConjugateModule.ofConjugate_symm :
    (ConjugateModule.ofConjugate R (M := M)).symm = ConjugateModule.toConjugate R := by rfl

instance ConjugateModule.instSubsingleton [Subsingleton M] :
    Subsingleton (ConjugateModule R M) := inferInstanceAs (Subsingleton M)

end ConjugateAddCommGroup

section ConjugateStarRing

variable (R : Type*) {M : Type*} [Ring R] [StarRing R] [AddCommGroup M] [Module R M]

/-- Right $R$-module (`Module Rᵐᵒᵖ`) structure on `ConjugateModule R M` given by
$(\mathrm{op}\,r) \cdot m := r^* \cdot m$. -/
instance ConjugateModule.instModuleOp : Module Rᵐᵒᵖ (ConjugateModule R M) where
  smul a x := ConjugateModule.toConjugate R (star a.unop • ConjugateModule.ofConjugate R x)
  one_smul x := by
    change ConjugateModule.toConjugate R (star (1 : R) • ConjugateModule.ofConjugate R x) = x
    rw [star_one, one_smul, ConjugateModule.toConjugate_ofConjugate]
  mul_smul a b x := by
    change ConjugateModule.toConjugate R
        (star (b.unop * a.unop) • ConjugateModule.ofConjugate R x) =
      ConjugateModule.toConjugate R
        (star a.unop • (star b.unop • ConjugateModule.ofConjugate R x))
    rw [star_mul, mul_smul]
  smul_zero a := by
    change ConjugateModule.toConjugate R (star a.unop • (0 : M)) = 0; rw [smul_zero, map_zero]
  smul_add a x y := by
    change ConjugateModule.toConjugate R
      (star a.unop • (ConjugateModule.ofConjugate R x + ConjugateModule.ofConjugate R y)) = _
    rw [smul_add, map_add]; rfl
  add_smul a b x := by
    change ConjugateModule.toConjugate R
      (star (a.unop + b.unop) • ConjugateModule.ofConjugate R x) = _
    rw [star_add, add_smul, map_add]; rfl
  zero_smul x := by
    change ConjugateModule.toConjugate R (star (0 : R) • ConjugateModule.ofConjugate R x) = 0
    rw [star_zero, zero_smul, map_zero]

@[simp]
theorem ConjugateModule.op_smul_toConjugate (r : R) (m : M) :
    MulOpposite.op r • ConjugateModule.toConjugate R m =
      ConjugateModule.toConjugate R (star r • m) := by rfl

@[simp]
theorem ConjugateModule.ofConjugate_op_smul (r : R) (x : ConjugateModule R M) :
    ConjugateModule.ofConjugate R (MulOpposite.op r • x) =
      star r • ConjugateModule.ofConjugate R x := by rfl

/-- Pure tensor $m \otimes n \in M^* \otimes_R M$ inside the balanced tensor product
`TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R M) M`. -/
def ConjugateModule.tmul (m n : M) :
    TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R M) M :=
  TauCeti.BalancedTensorProduct.tmul ℤ R (ConjugateModule.toConjugate R m) n

/-- Definitional unfolding of `ConjugateModule.tmul`. -/
theorem ConjugateModule.tmul_def (m n : M) :
    ConjugateModule.tmul R m n =
      TauCeti.BalancedTensorProduct.tmul ℤ R (ConjugateModule.toConjugate R m) n := by rfl

end ConjugateStarRing

section ConjugateTmul

open ConjugateModule

variable (R : Type*) {M : Type*} [Ring R] [StarRing R] [AddCommGroup M] [Module R M]

@[simp]
theorem ConjugateModule.zero_tmul (n : M) : tmul R (0 : M) n = 0 := by
  rw [tmul_def, map_zero, TauCeti.BalancedTensorProduct.zero_tmul]

@[simp]
theorem ConjugateModule.tmul_zero (m : M) : tmul R m (0 : M) = 0 := by
  rw [tmul_def, TauCeti.BalancedTensorProduct.tmul_zero]

@[simp]
theorem ConjugateModule.add_tmul (m₁ m₂ n : M) :
    tmul R (m₁ + m₂) n = tmul R m₁ n + tmul R m₂ n := by
  rw [tmul_def, map_add, TauCeti.BalancedTensorProduct.add_tmul, ← tmul_def, ← tmul_def]

@[simp]
theorem ConjugateModule.tmul_add (m n₁ n₂ : M) :
    tmul R m (n₁ + n₂) = tmul R m n₁ + tmul R m n₂ := by
  rw [tmul_def, TauCeti.BalancedTensorProduct.tmul_add, ← tmul_def, ← tmul_def]

@[simp]
theorem ConjugateModule.neg_tmul (m n : M) : tmul R (-m) n = -tmul R m n :=
  eq_neg_of_add_eq_zero_left (by rw [← add_tmul, neg_add_cancel, zero_tmul])

@[simp]
theorem ConjugateModule.tmul_neg (m n : M) : tmul R m (-n) = -tmul R m n :=
  eq_neg_of_add_eq_zero_left (by rw [← tmul_add, neg_add_cancel, tmul_zero])

@[simp]
theorem ConjugateModule.sub_tmul (m₁ m₂ n : M) :
    tmul R (m₁ - m₂) n = tmul R m₁ n - tmul R m₂ n := by
  rw [sub_eq_add_neg, add_tmul, neg_tmul, ← sub_eq_add_neg]

@[simp]
theorem ConjugateModule.tmul_sub (m n₁ n₂ : M) :
    tmul R m (n₁ - n₂) = tmul R m n₁ - tmul R m n₂ := by
  rw [sub_eq_add_neg, tmul_add, tmul_neg, ← sub_eq_add_neg]

@[simp]
theorem ConjugateModule.zsmul_tmul (c : ℤ) (m n : M) : tmul R (c • m) n = c • tmul R m n := by
  rw [tmul_def, map_zsmul, TauCeti.BalancedTensorProduct.smul_tmul, ← tmul_def]; rfl

@[simp]
theorem ConjugateModule.tmul_zsmul (c : ℤ) (m n : M) : tmul R m (c • n) = c • tmul R m n := by
  rw [tmul_def, TauCeti.BalancedTensorProduct.tmul_smul, ← tmul_def]; rfl

/-- Balancing identity $(r^* \cdot m) \otimes n = m \otimes (r \cdot n)$ in $M^* \otimes_R M$. -/
theorem ConjugateModule.tmul_star_smul_left (r : R) (m n : M) :
    tmul R (star r • m) n = tmul R m (r • n) := by
  rw [tmul_def, ← op_smul_toConjugate, TauCeti.BalancedTensorProduct.balance, ← tmul_def]

/-- Symmetric balancing identity $(r \cdot m) \otimes n = m \otimes (r^* \cdot n)$ in
$M^* \otimes_R M$. -/
theorem ConjugateModule.tmul_smul_left (r : R) (m n : M) :
    tmul R (r • m) n = tmul R m (star r • n) := by
  simpa only [star_star] using tmul_star_smul_left R (star r) m n

end ConjugateTmul

/-! ### 2. Star-real modules and star-real submodules -/

section StarRealDefs

variable (R M : Type*) [Ring R] [StarRing R] [AddCommGroup M] [Module R M]

/-- A left $R$-module $M$ over a ring with involution $R$ is *star-real* if for every finite tuple
$m_1, \dots, m_k \in M$, $\sum_i m_i \otimes m_i = 0$ in $M^* \otimes_R M$ implies $m_i = 0$ for all
$i$. -/
def IsStarRealModule : Prop :=
  ∀ ⦃k : ℕ⦄ (m : Fin k → M),
    (∑ i : Fin k, ConjugateModule.tmul R (m i) (m i)) = 0 → ∀ i, m i = 0

/-- Definitional unfolding of `IsStarRealModule`. -/
theorem isStarRealModule_def :
    IsStarRealModule R M =
      ∀ ⦃k : ℕ⦄ (m : Fin k → M),
        (∑ i : Fin k, ConjugateModule.tmul R (m i) (m i)) = 0 → ∀ i, m i = 0 := by rfl

end StarRealDefs

section StarRealAPI

variable {R M : Type*} [Ring R] [StarRing R] [AddCommGroup M] [Module R M]

/-- Characterization of `IsStarRealModule`. -/
@[grind =]
theorem isStarRealModule_iff :
    IsStarRealModule R M ↔
      ∀ ⦃k : ℕ⦄ (m : Fin k → M),
        (∑ i : Fin k, ConjugateModule.tmul R (m i) (m i)) = 0 → ∀ i, m i = 0 := by rfl

/-- In a star-real module $M$, $z \otimes z = 0$ in $M^* \otimes_R M$ implies $z = 0$. -/
theorem IsStarRealModule.eq_zero_of_tmul_self_eq_zero (hM : IsStarRealModule R M) {z : M}
    (hz : ConjugateModule.tmul R z z = 0) : z = 0 :=
  hM (fun _ : Fin 1 ↦ z) (by simpa only [Fin.sum_univ_one] using hz) 0

/-- Every subsingleton $R$-module is star-real. -/
theorem isStarRealModule_of_subsingleton [Subsingleton M] : IsStarRealModule R M :=
  fun _ m _ i ↦ Subsingleton.elim (m i) 0

/-- A submodule $N \le M$ of a left $R$-module $M$ over a ring with involution $R$ is *star-real* if
the quotient module $M / N$ is star-real. -/
def IsStarRealSubmodule (N : Submodule R M) : Prop :=
  IsStarRealModule R (M ⧸ N)

/-- Definitional unfolding of `IsStarRealSubmodule`. -/
theorem isStarRealSubmodule_def (N : Submodule R M) :
    IsStarRealSubmodule N = IsStarRealModule R (M ⧸ N) := by rfl

/-- Characterization of `IsStarRealSubmodule` via the quotient module $M / N$. -/
@[grind =]
theorem isStarRealSubmodule_iff {N : Submodule R M} :
    IsStarRealSubmodule N ↔ IsStarRealModule R (M ⧸ N) := by rfl

/-- The improper submodule $\top \le M$ is always star-real. -/
@[simp]
theorem isStarRealSubmodule_top : IsStarRealSubmodule (⊤ : Submodule R M) :=
  let _ : Subsingleton (M ⧸ (⊤ : Submodule R M)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  isStarRealModule_of_subsingleton

/-- Elementwise lift characterization of `IsStarRealSubmodule` via representatives in $M$. -/
theorem isStarRealSubmodule_iff_mkQ {N : Submodule R M} :
    IsStarRealSubmodule N ↔
      ∀ ⦃k : ℕ⦄ (m : Fin k → M),
        (∑ i : Fin k, ConjugateModule.tmul R (N.mkQ (m i)) (N.mkQ (m i))) = 0 →
          ∀ i, m i ∈ N := by
  rw [isStarRealSubmodule_iff, isStarRealModule_iff]
  refine ⟨fun h k m hm i ↦ ?_, fun h k q hq i ↦ ?_⟩
  · rw [← Quotient.mk_eq_zero, ← mkQ_apply]; exact h (fun j ↦ N.mkQ (m j)) hm i
  · choose m hm using fun j ↦ mkQ_surjective N (q j)
    rw [← hm i, mkQ_apply, Quotient.mk_eq_zero]; exact h m (by simpa only [hm] using hq) i

end StarRealAPI

/-! ### 3. Commutative trivial-star bridge to `IsRealModule` and `IsRealSubmodule` -/

section TrivialStarCommRing

open ConjugateModule

variable (R M : Type*) [CommRing R] [StarRing R] [TrivialStar R] [AddCommGroup M] [Module R M]

private def balancedToTensorLinear :
    TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R M) M →+ (M ⊗[R] M) :=
  (TauCeti.BalancedTensorProduct.lift
    (LinearMap.comp (LinearMap.comp (LinearMap.restrictScalarsₗ ℤ R M (M ⊗[R] M) ℤ)
      ((TensorProduct.mk R M M).restrictScalars ℤ))
      (ofConjugate R).toIntLinearEquiv.toLinearMap)
    (fun r x n ↦ by
      change (ofConjugate R (MulOpposite.op r • x)) ⊗ₜ[R] n = (ofConjugate R x) ⊗ₜ[R] (r • n)
      rw [ofConjugate_op_smul, star_trivial]
      exact TensorProduct.smul_tmul r (ofConjugate R x) n)).toAddMonoidHom

private lemma balancedToTensorLinear_tmul (m n : M) :
    balancedToTensorLinear R M (tmul R m n) = m ⊗ₜ[R] n := by
  change (TauCeti.BalancedTensorProduct.lift _ _)
    (TauCeti.BalancedTensorProduct.tmul ℤ R (toConjugate R m) n) = m ⊗ₜ[R] n
  rw [TauCeti.BalancedTensorProduct.lift_tmul]
  change (ofConjugate R (toConjugate R m)) ⊗ₜ[R] n = m ⊗ₜ[R] n
  rw [ofConjugate_toConjugate]

private def tensorToBalancedAddHom :
    (M ⊗[R] M) →+ TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R M) M :=
  TensorProduct.liftAddHom
    { toFun := fun m ↦
        { toFun := fun n ↦ tmul R m n
          map_zero' := tmul_zero R m
          map_add' := fun n₁ n₂ ↦ tmul_add R m n₁ n₂ }
      map_zero' := AddMonoidHom.ext fun n ↦ zero_tmul R n
      map_add' := fun m₁ m₂ ↦ AddMonoidHom.ext fun n ↦ add_tmul R m₁ m₂ n }
    (fun r m n ↦ by
      change tmul R (r • m) n = tmul R m (r • n)
      rw [← star_trivial r, tmul_star_smul_left, star_trivial])

/-- Over a commutative ring $R$ equipped with the trivial involution, the balanced tensor product
$M^* \otimes_R M$ is canonically isomorphic as an additive group to $M \otimes_R M$ via
$m \otimes n \mapsto m \otimes_R n$. -/
noncomputable def ConjugateModule.balancedTensorAddEquiv :
    TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R M) M ≃+ (M ⊗[R] M) :=
  AddEquiv.mk'
    (Equiv.ofBijective (balancedToTensorLinear R M)
      ⟨Function.LeftInverse.injective (g := tensorToBalancedAddHom R M) fun z ↦ by
          refine TauCeti.BalancedTensorProduct.induction_on (k := ℤ) (A := R) z
            (fun x n ↦ ?_) (fun x y hx hy ↦ ?_)
          · have h1 : balancedToTensorLinear R M (TauCeti.BalancedTensorProduct.tmul ℤ R x n) =
                ofConjugate R x ⊗ₜ[R] n := by
              simpa only [tmul_def, toConjugate_ofConjugate] using
                balancedToTensorLinear_tmul R M (ofConjugate R x) n
            change tensorToBalancedAddHom R M (balancedToTensorLinear R M _) = _
            rw [h1]; rfl
          · rw [map_add, map_add, hx, hy],
       Function.RightInverse.surjective (g := tensorToBalancedAddHom R M) fun z ↦ by
          refine TensorProduct.inductionOn z (fun m n ↦ ?_) (fun x y hx hy ↦ ?_)
          · exact balancedToTensorLinear_tmul R M m n
          · rw [map_add, map_add, hx, hy]⟩)
    (map_add (balancedToTensorLinear R M))

/-- `ConjugateModule.balancedTensorAddEquiv` sends a pure tensor $m \otimes n \in M^* \otimes_R M$
to $m \otimes_R n \in M \otimes_R M$. -/
@[simp]
theorem ConjugateModule.balancedTensorAddEquiv_apply (m n : M) :
    balancedTensorAddEquiv R M (tmul R m n) = m ⊗ₜ[R] n :=
  balancedToTensorLinear_tmul R M m n

/-- The inverse of `ConjugateModule.balancedTensorAddEquiv` sends $m \otimes_R n \in M \otimes_R M$
to $m \otimes n \in M^* \otimes_R M$. -/
@[simp]
theorem ConjugateModule.balancedTensorAddEquiv_symm_apply (m n : M) :
    (balancedTensorAddEquiv R M).symm (m ⊗ₜ[R] n) = tmul R m n :=
  (balancedTensorAddEquiv R M).symm_apply_eq.mpr (balancedTensorAddEquiv_apply R M m n).symm

end TrivialStarCommRing

section TrivialStarBridge

variable {R M : Type*} [CommRing R] [StarRing R] [TrivialStar R] [AddCommGroup M] [Module R M]

/-- Over a commutative ring $R$ with the trivial involution, `IsStarRealModule R M` coincides with
`IsRealModule R M`. -/
theorem isStarRealModule_iff_isRealModule :
    IsStarRealModule R M ↔ IsRealModule R M := by
  rw [isStarRealModule_iff, isRealModule_iff]
  refine forall_congr' fun k ↦ forall_congr' fun m ↦ imp_congr_left ?_
  let e := ConjugateModule.balancedTensorAddEquiv R M
  rw [← map_eq_zero_iff e e.injective, map_sum]
  simp only [e, ConjugateModule.balancedTensorAddEquiv_apply]

/-- Over a commutative ring $R$ with the trivial involution, `IsStarRealSubmodule N` coincides
with `IsRealSubmodule N`. -/
theorem isStarRealSubmodule_iff_isRealSubmodule {N : Submodule R M} :
    IsStarRealSubmodule N ↔ IsRealSubmodule N := by
  rw [isStarRealSubmodule_iff, isRealSubmodule_iff]
  exact isStarRealModule_iff_isRealModule

end TrivialStarBridge

/-! ### 4. Symmetrized subgroup $I + I^*$ and left-ideal isomorphism -/

section SymmetrizedAddSubgroup

open ConjugateModule

variable {R : Type*} [Ring R] [StarRing R]

/-- For a left ideal $I$ of a ring with involution $R$, `symmetrizedAddSubgroup I` is the additive
subgroup $I + I^*$ of $R$ generated by $I$ and its star image $I^*$. -/
def symmetrizedAddSubgroup (I : Ideal R) : AddSubgroup R :=
  I.toAddSubgroup ⊔ I.toAddSubgroup.map (starAddEquiv : R ≃+ R).toAddMonoidHom

/-- Definitional unfolding of `symmetrizedAddSubgroup`. -/
theorem symmetrizedAddSubgroup_def (I : Ideal R) :
    symmetrizedAddSubgroup I =
      I.toAddSubgroup ⊔ I.toAddSubgroup.map (starAddEquiv : R ≃+ R).toAddMonoidHom := by rfl

/-- An element $x \in R$ lies in `symmetrizedAddSubgroup I` ($I + I^*$) if and only if
$x = u + v^*$ for some $u, v \in I$. -/
@[simp, grind =]
theorem mem_symmetrizedAddSubgroup_iff {I : Ideal R} {x : R} :
    x ∈ symmetrizedAddSubgroup I ↔ ∃ u ∈ I, ∃ v ∈ I, u + star v = x := by
  rw [symmetrizedAddSubgroup_def, AddSubgroup.mem_sup]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, w, hw, rfl⟩
    obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.mp hw
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hu, star v, AddSubgroup.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩

/-- Every element of $I$ belongs to `symmetrizedAddSubgroup I`. -/
theorem mem_symmetrizedAddSubgroup_left {I : Ideal R} {u : R} (hu : u ∈ I) :
    u ∈ symmetrizedAddSubgroup I :=
  mem_symmetrizedAddSubgroup_iff.mpr ⟨u, hu, 0, I.zero_mem, by simp⟩

/-- For every $v \in I$, `star v` belongs to `symmetrizedAddSubgroup I`. -/
theorem star_mem_symmetrizedAddSubgroup_right {I : Ideal R} {v : R} (hv : v ∈ I) :
    star v ∈ symmetrizedAddSubgroup I :=
  mem_symmetrizedAddSubgroup_iff.mpr ⟨0, I.zero_mem, v, hv, by simp⟩

private def quotientRightMulAddHom (I : Ideal R) (a : R) :
    (R ⧸ I) →+ (R ⧸ symmetrizedAddSubgroup I) :=
  QuotientAddGroup.lift I.toAddSubgroup
    { toFun := fun b ↦ QuotientAddGroup.mk (star a * b)
      map_zero' := by rw [mul_zero, QuotientAddGroup.mk_zero]
      map_add' := fun b₁ b₂ ↦ by rw [mul_add, QuotientAddGroup.mk_add] }
    (fun b hb ↦ (QuotientAddGroup.eq_zero_iff _).mpr
      (mem_symmetrizedAddSubgroup_left (I.mul_mem_left (star a) hb)))

private def quotientBilinearAddHom (I : Ideal R) :
    (R ⧸ I) →+ ((R ⧸ I) →+ (R ⧸ symmetrizedAddSubgroup I)) :=
  QuotientAddGroup.lift I.toAddSubgroup
    { toFun := fun a ↦ quotientRightMulAddHom I a
      map_zero' := AddMonoidHom.ext fun q ↦ by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q
        change QuotientAddGroup.mk (star (0 : R) * b) = 0
        rw [star_zero, zero_mul, QuotientAddGroup.mk_zero]
      map_add' := fun a₁ a₂ ↦ AddMonoidHom.ext fun q ↦ by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q
        change QuotientAddGroup.mk (star (a₁ + a₂) * b) =
          QuotientAddGroup.mk (star a₁ * b) + QuotientAddGroup.mk (star a₂ * b)
        rw [star_add, add_mul, QuotientAddGroup.mk_add] }
    (fun a ha ↦ AddMonoidHom.ext fun q ↦ by
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I q
      change QuotientAddGroup.mk (star a * b) = (0 : R ⧸ symmetrizedAddSubgroup I)
      rw [QuotientAddGroup.eq_zero_iff]
      have hstar : star (star b * a) = star a * b := by rw [star_mul, star_star]
      exact hstar ▸ star_mem_symmetrizedAddSubgroup_right (I.mul_mem_left (star b) ha))

private def quotientBilinearLinear (I : Ideal R) :
    ConjugateModule R (R ⧸ I) →ₗ[ℤ] (R ⧸ I) →ₗ[ℤ] (R ⧸ symmetrizedAddSubgroup I) :=
  LinearMap.mk₂ ℤ (fun x y ↦ quotientBilinearAddHom I (ofConjugate R x) y)
    (fun _ _ _ ↦ by rw [map_add, map_add, AddMonoidHom.add_apply])
    (fun _ _ _ ↦ by rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply])
    (fun x y₁ y₂ ↦ map_add (quotientBilinearAddHom I (ofConjugate R x)) y₁ y₂)
    (fun c x y ↦ map_zsmul (quotientBilinearAddHom I (ofConjugate R x)) c y)

private lemma quotientBilinearLinear_apply (I : Ideal R) (a b : R) :
    quotientBilinearLinear I (toConjugate R (Submodule.Quotient.mk a)) (Submodule.Quotient.mk b) =
      QuotientAddGroup.mk (star a * b) := by
  simp only [quotientBilinearLinear, LinearMap.mk₂_apply, ofConjugate_toConjugate]; rfl

private def quotientBalancedToSymm (I : Ideal R) :
    TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R (R ⧸ I)) (R ⧸ I) →+
      (R ⧸ symmetrizedAddSubgroup I) :=
  (TauCeti.BalancedTensorProduct.lift (quotientBilinearLinear I) fun r x y ↦ by
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective I (ofConjugate R x)
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I y
    have hx : x = toConjugate R (Submodule.Quotient.mk a) :=
      (toConjugate_ofConjugate R x).symm.trans (congr_arg (toConjugate R) ha.symm)
    rw [hx, op_smul_toConjugate, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      smul_eq_mul, smul_eq_mul, quotientBilinearLinear_apply, quotientBilinearLinear_apply,
      star_mul, star_star, mul_assoc]).toAddMonoidHom

private lemma quotientBalancedToSymm_tmul (I : Ideal R) (a b : R) :
    quotientBalancedToSymm I
      (tmul R (Submodule.Quotient.mk (p := I) a) (Submodule.Quotient.mk (p := I) b)) =
      QuotientAddGroup.mk (star a * b) := by
  change (TauCeti.BalancedTensorProduct.lift (quotientBilinearLinear I) _)
    (TauCeti.BalancedTensorProduct.tmul ℤ R (toConjugate R (Submodule.Quotient.mk a))
      (Submodule.Quotient.mk b)) = QuotientAddGroup.mk (star a * b)
  rw [TauCeti.BalancedTensorProduct.lift_tmul, quotientBilinearLinear_apply]

private def symmToQuotientBalanced (I : Ideal R) :
    (R ⧸ symmetrizedAddSubgroup I) →+
      TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R (R ⧸ I)) (R ⧸ I) :=
  QuotientAddGroup.lift (symmetrizedAddSubgroup I)
    { toFun := fun r ↦ tmul R (Submodule.Quotient.mk (p := I) 1) (Submodule.Quotient.mk (p := I) r)
      map_zero' := by rw [Submodule.Quotient.mk_zero, tmul_zero]
      map_add' := fun _ _ ↦ by rw [Submodule.Quotient.mk_add, tmul_add] }
    (fun x hx ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_symmetrizedAddSubgroup_iff.mp hx
      change tmul R (Submodule.Quotient.mk (p := I) 1)
        (Submodule.Quotient.mk (p := I) (u + star v)) = 0
      rw [Submodule.Quotient.mk_add, tmul_add]
      have hu0 : (Submodule.Quotient.mk u : R ⧸ I) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hu
      have hv_eq : (Submodule.Quotient.mk (star v) : R ⧸ I) =
          star v • (Submodule.Quotient.mk 1 : R ⧸ I) := by
        rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
      have hv0 : (Submodule.Quotient.mk v : R ⧸ I) = 0 := (Submodule.Quotient.mk_eq_zero I).mpr hv
      rw [hu0, tmul_zero, zero_add, hv_eq, ← tmul_smul_left, ← Submodule.Quotient.mk_smul,
        smul_eq_mul, mul_one, hv0, zero_tmul])

/-- For any left ideal $I$ of a ring with involution $R$, the balanced tensor product
$(R / I)^* \otimes_R (R / I)$ is isomorphic as an additive group to $R / (I + I^*)$, sending
$\bar{a} \otimes \bar{b} \mapsto a^* b + (I + I^*)$ with inverse
$r + (I + I^*) \mapsto \bar{1} \otimes \bar{r}$. -/
noncomputable def quotientBalancedTensorAddEquiv (I : Ideal R) :
    TauCeti.BalancedTensorProduct ℤ R (ConjugateModule R (R ⧸ I)) (R ⧸ I) ≃+
      (R ⧸ symmetrizedAddSubgroup I) :=
  AddEquiv.mk'
    (Equiv.ofBijective (quotientBalancedToSymm I)
      ⟨Function.LeftInverse.injective (g := symmToQuotientBalanced I) fun z ↦ by
          refine TauCeti.BalancedTensorProduct.induction_on (k := ℤ) (A := R) z
            (fun x y ↦ ?_) (fun x y hx hy ↦ ?_)
          · obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective I (ofConjugate R x)
            obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective I y
            have hx : x = toConjugate R (Submodule.Quotient.mk a) :=
              (toConjugate_ofConjugate R x).symm.trans (congr_arg (toConjugate R) ha.symm)
            rw [hx, ← tmul_def, quotientBalancedToSymm_tmul]
            change tmul R (Submodule.Quotient.mk 1) (Submodule.Quotient.mk (star a * b)) = _
            have hmul : (Submodule.Quotient.mk (star a * b) : R ⧸ I) =
                star a • (Submodule.Quotient.mk b : R ⧸ I) := by
              rw [← Submodule.Quotient.mk_smul, smul_eq_mul]
            rw [hmul, ← tmul_smul_left, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
          · rw [map_add, map_add, hx, hy],
       Function.RightInverse.surjective (g := symmToQuotientBalanced I) fun q ↦ by
          obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective (symmetrizedAddSubgroup I) q
          change quotientBalancedToSymm I (tmul R _ _) = QuotientAddGroup.mk r
          rw [quotientBalancedToSymm_tmul, star_one, one_mul]⟩)
    (map_add (quotientBalancedToSymm I))

/-- `quotientBalancedTensorAddEquiv` maps $\bar{a} \otimes \bar{b}$ to $a^* b + (I + I^*)$. -/
@[simp]
theorem quotientBalancedTensorAddEquiv_apply (I : Ideal R) (a b : R) :
    quotientBalancedTensorAddEquiv I
      (tmul R (Submodule.Quotient.mk (p := I) a) (Submodule.Quotient.mk (p := I) b)) =
      QuotientAddGroup.mk (star a * b) :=
  quotientBalancedToSymm_tmul I a b

/-- The inverse of `quotientBalancedTensorAddEquiv` maps $r + (I + I^*)$ to
$\bar{1} \otimes \bar{r}$. -/
@[simp]
theorem quotientBalancedTensorAddEquiv_symm_apply (I : Ideal R) (r : R) :
    (quotientBalancedTensorAddEquiv I).symm (QuotientAddGroup.mk r) =
      tmul R (Submodule.Quotient.mk (p := I) 1) (Submodule.Quotient.mk (p := I) r) := by
  apply (quotientBalancedTensorAddEquiv I).symm_apply_eq.mpr
  rw [quotientBalancedTensorAddEquiv_apply, star_one, one_mul]

/-- **Cimprič–Helton–Klep–McCullough–Nelson real left ideal criterion**: a left ideal $I$ of a ring
with involution $R$ is star-real if and only if $\sum_i a_i^* a_i \in I + I^*$ implies $a_i \in I$
for all $i$. -/
theorem isStarRealSubmodule_ideal_iff {I : Ideal R} :
    IsStarRealSubmodule (I : Submodule R R) ↔
      ∀ ⦃k : ℕ⦄ (a : Fin k → R), (∑ i : Fin k, star (a i) * a i) ∈ symmetrizedAddSubgroup I →
        ∀ i, a i ∈ I := by
  rw [isStarRealSubmodule_iff_mkQ]
  refine forall_congr' fun k ↦ forall_congr' fun a ↦ imp_congr_left ?_
  let e := quotientBalancedTensorAddEquiv I
  rw [← map_eq_zero_iff e e.injective, map_sum]
  simp only [mkQ_apply, e, quotientBalancedTensorAddEquiv_apply, ← QuotientAddGroup.mk_sum,
    QuotientAddGroup.eq_zero_iff]

end SymmetrizedAddSubgroup

/-! ### 5. Concrete $2 \times 2$ rational matrix witness -/

section MatrixSymmetrizedWitness

/-- The left ideal of $M_2(\mathbb{Q})$ generated by $E_{11} = \mathrm{single}\,0\,0\,1$,
consisting of matrices whose second column is zero. -/
def firstColIdeal : Ideal (Matrix (Fin 2) (Fin 2) ℚ) :=
  Ideal.span {Matrix.single (0 : Fin 2) 0 (1 : ℚ)}

/-- Definitional unfolding of `firstColIdeal`. -/
theorem firstColIdeal_def :
    firstColIdeal = Ideal.span {Matrix.single (0 : Fin 2) 0 (1 : ℚ)} := by rfl

/-- A matrix $A \in M_2(\mathbb{Q})$ belongs to `firstColIdeal` if and only if its second column
vanishes ($A_{i, 1} = 0$ for all $i$). -/
@[grind =]
theorem mem_firstColIdeal_iff {A : Matrix (Fin 2) (Fin 2) ℚ} :
    A ∈ firstColIdeal ↔ ∀ i : Fin 2, A i 1 = 0 := by
  rw [firstColIdeal_def]
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hA
    · rintro _ rfl i; fin_cases i <;> simp
    · intro i; rfl
    · intro X Y _ _ hX hY i; simp [hX i, hY i]
    · intro C X _ hX i
      rw [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, hX 0, hX 1, mul_zero, mul_zero,
        add_zero]
  · have heq : A • Matrix.single (0 : Fin 2) 0 (1 : ℚ) = A := by
      ext i j
      rw [smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [hA 0, hA 1]
    exact heq ▸ Submodule.smul_mem _ A (Ideal.subset_span rfl)

private lemma apply_one_one_eq_zero_of_mem_symmetrized {X : Matrix (Fin 2) (Fin 2) ℚ}
    (hX : X ∈ symmetrizedAddSubgroup firstColIdeal) : X 1 1 = 0 := by
  obtain ⟨U, hU, V, hV, rfl⟩ := mem_symmetrizedAddSubgroup_iff.mp hX
  simp [mem_firstColIdeal_iff.mp hU 1, mem_firstColIdeal_iff.mp hV 1]

/-- Under the transpose involution on $M_2(\mathbb{Q})$, the additive subgroup
$I + I^* = \mathrm{symmetrizedAddSubgroup}\,\mathrm{firstColIdeal}$ is closed under neither left
multiplication nor right multiplication by $M_2(\mathbb{Q})$, so $I + I^*$ is neither a left ideal
nor a right ideal. -/
theorem symmetrizedAddSubgroup_firstCol_not_ideal :
    (¬ ∀ R₀ X : Matrix (Fin 2) (Fin 2) ℚ,
      X ∈ symmetrizedAddSubgroup firstColIdeal → R₀ * X ∈ symmetrizedAddSubgroup firstColIdeal) ∧
    (¬ ∀ R₀ X : Matrix (Fin 2) (Fin 2) ℚ,
      X ∈ symmetrizedAddSubgroup firstColIdeal →
        X * R₀ ∈ symmetrizedAddSubgroup firstColIdeal) := by
  let E₀₁ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 0 1 1
  let E₁₀ : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  have hE₁₀ : E₁₀ ∈ firstColIdeal :=
    mem_firstColIdeal_iff.mpr fun i ↦ by fin_cases i <;> simp [E₁₀]
  refine ⟨fun hleft ↦ ?_, fun hright ↦ ?_⟩
  · have hstar : star E₁₀ = E₀₁ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₁, E₁₀]
    have hmem : E₀₁ ∈ symmetrizedAddSubgroup firstColIdeal :=
      hstar ▸ star_mem_symmetrizedAddSubgroup_right hE₁₀
    have h11 := apply_one_one_eq_zero_of_mem_symmetrized (hleft E₁₀ E₀₁ hmem)
    simp [E₀₁, E₁₀, Matrix.mul_apply, Fin.sum_univ_two] at h11
  · have hmem : E₁₀ ∈ symmetrizedAddSubgroup firstColIdeal :=
      mem_symmetrizedAddSubgroup_left hE₁₀
    have h11 := apply_one_one_eq_zero_of_mem_symmetrized (hright E₀₁ E₁₀ hmem)
    simp [E₀₁, E₁₀, Matrix.mul_apply, Fin.sum_univ_two] at h11

/-- The proper non-two-sided left ideal `firstColIdeal` of $M_2(\mathbb{Q})$ (with transpose
involution) is star-real. -/
theorem isStarReal_firstColIdeal :
    IsStarRealSubmodule
      (firstColIdeal : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)) ∧
      firstColIdeal ≠ ⊤ ∧ ¬ firstColIdeal.IsTwoSided := by
  refine ⟨isStarRealSubmodule_ideal_iff.mpr fun {k} a ha idx ↦ ?_, ?_, ?_⟩
  · have h11 : (∑ m, star (a m) * a m) 1 1 = 0 := apply_one_one_eq_zero_of_mem_symmetrized ha
    have hsum : ∑ m : Fin k, (a m 0 1 * a m 0 1 + a m 1 1 * a m 1 1) = 0 := by
      simpa [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_two] using h11
    have hterm : a idx 0 1 * a idx 0 1 + a idx 1 1 * a idx 1 1 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)).mp hsum idx (Finset.mem_univ idx)
    have h0 : a idx 0 1 * a idx 0 1 = 0 :=
      le_antisymm (by linarith [mul_self_nonneg (a idx 1 1)]) (mul_self_nonneg _)
    have h1 : a idx 1 1 * a idx 1 1 = 0 :=
      le_antisymm (by linarith [mul_self_nonneg (a idx 0 1)]) (mul_self_nonneg _)
    refine mem_firstColIdeal_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact mul_self_eq_zero.mp h0
    · exact mul_self_eq_zero.mp h1
  · intro htop
    have h11 : (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 0 :=
      mem_firstColIdeal_iff.mp (htop ▸ Submodule.mem_top) 1
    simp at h11
  · intro htwo
    have hE₀₀ : Matrix.single (0 : Fin 2) 0 (1 : ℚ) ∈ firstColIdeal :=
      firstColIdeal_def ▸ Ideal.subset_span rfl
    have h01 := mem_firstColIdeal_iff.mp (htwo.mul_mem_of_left (Matrix.single 0 1 1) hE₀₀) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

end MatrixSymmetrizedWitness

/-! ### 6. Star-real modules, submodules, and left ideals are two-sided semiprime -/

section StarRealSemiprime

variable {R M : Type*} [Ring R] [StarRing R] [AddCommGroup M] [Module R M]

/-- In a star-real left $R$-module $M$, the two-sided annihilator ideal $\mathrm{Ann}_R(R q)$ of
every cyclic submodule $R q$ is closed under the involution $*$. -/
theorem IsStarRealModule.star_mem_bot_twoSidedColon (hM : IsStarRealModule R M) {q : M} {b : R}
    (hb : b ∈ twoSidedColon (⊥ : Submodule R M) q) :
    star b ∈ twoSidedColon (⊥ : Submodule R M) q := by
  rw [mem_twoSidedColon_iff] at hb ⊢
  intro s
  rw [Submodule.mem_bot]
  set z : M := (star b * s) • q
  apply hM.eq_zero_of_tmul_self_eq_zero
  have hz : z = star b • (s • q) := mul_smul (star b) s q
  have hbz : b • z = 0 := by
    change b • ((star b * s) • q) = 0
    rw [← mul_smul]
    exact (Submodule.mem_bot R).mp (hb (star b * s))
  calc
    ConjugateModule.tmul R z z = ConjugateModule.tmul R (star b • (s • q)) z := by rw [← hz]
    _ = ConjugateModule.tmul R (s • q) (b • z) := ConjugateModule.tmul_star_smul_left R b (s • q) z
    _ = 0 := by rw [hbz, ConjugateModule.tmul_zero]

/-- **Every star-real module over a ring with involution is two-sided semiprime.** -/
theorem IsStarRealModule.isTwoSidedSemiprimeModule (hM : IsStarRealModule R M) :
    IsTwoSidedSemiprimeModule R M := by
  rw [isTwoSidedSemiprimeModule_iff]
  intro q hq
  have hstar_ann : ∀ b ∈ twoSidedColon (⊥ : Submodule R M) q, star b • q = 0 := fun b hb ↦ by
    simpa only [mul_one, Submodule.mem_bot] using
      mem_twoSidedColon_iff.mp (hM.star_mem_bot_twoSidedColon hb) 1
  have htmul : ∀ x ∈ (twoSidedColon (⊥ : Submodule R M) q) • (⊤ : Submodule R M),
      ConjugateModule.tmul R x q = 0 := fun x hx ↦
    Submodule.smul_induction_on hx
      (fun b hb _ _ ↦ by
        rw [ConjugateModule.tmul_smul_left, hstar_ann b hb, ConjugateModule.tmul_zero])
      (fun _ _ hx₁ hx₂ ↦ by rw [ConjugateModule.add_tmul, hx₁, hx₂, add_zero])
  exact hM.eq_zero_of_tmul_self_eq_zero (htmul q hq)

/-- **Every star-real submodule over a ring with involution is two-sided semiprime.** -/
theorem IsStarRealSubmodule.isTwoSidedSemiprime {N : Submodule R M} (hN : IsStarRealSubmodule N) :
    IsTwoSidedSemiprime N :=
  (isTwoSidedSemiprime_iff_quotient N).mpr (IsStarRealModule.isTwoSidedSemiprimeModule hN)

/-- Every star-real left ideal $I$ of a ring with involution $R$ is two-sided semiprime (and hence a
semiprime left ideal in the classical sense $a R a \subseteq I \implies a \in I$). -/
theorem IsStarRealSubmodule.ideal_isTwoSidedSemiprime {I : Ideal R}
    (hI : IsStarRealSubmodule (I : Submodule R R)) :
    IsTwoSidedSemiprime (I : Submodule R R) ∧ ∀ a : R, (∀ r : R, a * r * a ∈ I) → a ∈ I :=
  ⟨hI.isTwoSidedSemiprime, isTwoSidedSemiprime_ideal_iff.mp hI.isTwoSidedSemiprime⟩

end StarRealSemiprime

end Papers.arxiv_2610_15869
