module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24320, https://arxiv.org/abs/2609.24320. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Automorphism
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional Structure-Constants Carrier, Matrix Bridge, and Product Decompositions

This module defines the canonical three-dimensional structure-constants carrier `Leibniz3 F c`
over an arbitrary field `F`, its standard basis `(a₁, a₂, a₃)`, the basis monomorphism
`Ξ : Aut(Leibniz3 F c) →* GL 3 F` with exact matrix characterization `xi_mem_iff`, and bundled
`MulEquiv` constructors for internal semidirect and direct product decompositions.

## Main declarations

- `autCongr`, `aut_characteristic_invariance`, `centralizerSubmodule`,
  `centralizerSubmodule_normal`, `centralizerQuotient`, `centralizerQuotient_normal`: conjugation
  transfer `Aut(L₁) ≃* Aut(L₂)`, characteristic invariance of canonical ideals, and normality of
  `C_G(A)` and `C_G(L / A)` for `G`-invariant subspaces and ideals.
- `Leibniz3`, `Leibniz3.stdBasis`, `Leibniz3.basis`, `Leibniz3.finrank_eq_three`: generic
  three-dimensional structure-constants carrier and canonical basis.
- `Leibniz3.mkLeftLeibnizRing`, `Leibniz3.mkLeftLeibnizAlgebra`, `Leibniz3.nonLie_of_diag_ne_zero`:
  constructors for left Leibniz algebra instances and non-Lie witnesses.
- `Leibniz3.xi`, `Leibniz3.xi_injective`, `Leibniz3.equivOfMatrix`, `Leibniz3.xi_mem_iff`:
  basis monomorphism `Ξ : Aut(L) →* GL 3 F` and exact matrix characterization of automorphisms.
- `internalSemidirectMulEquiv`, `semidirectMulEquivOfEquiv`, `internalDirectMulEquiv`,
  `directMulEquivOfEquiv`: bundled `MulEquiv` constructors for internal semidirect and direct
  product decompositions.

## Source correspondence

- `automorphism_groups_3d_leibniz.tex`, :
  `aut_characteristic_invariance`.
- `automorphism_groups_3d_leibniz.tex`, :
  `centralizerSubmodule`, `centralizerSubmodule_normal`, `centralizerQuotient`,
  `centralizerQuotient_normal`.
- `automorphism_groups_3d_leibniz.tex`, Section 2 (`\Xi`):
  `Leibniz3`, `Leibniz3.stdBasis`, `Leibniz3.xi`, `Leibniz3.xi_injective`, `Leibniz3.xi_mem_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24320

universe u v w

/-! ### General Leibniz automorphism preliminaries: characteristic ideals and centralizers -/

section Preliminaries

variable {R : Type u} {L : Type v} {L₁ : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [LeftLeibnizRing L₁] [LeftLeibnizAlgebra R L₁]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Conjugation group isomorphism `Aut(L₁) ≃* Aut(L₂)` induced by a left Leibniz algebra
equivalence `e : LeibnizEquiv R L₁ L₂`. -/
def autCongr (e : LeibnizEquiv R L₁ L₂) :
    LeibnizEquiv R L₁ L₁ ≃* LeibnizEquiv R L₂ L₂ where
  toFun f := (e.symm.trans f).trans e
  invFun g := (e.trans g).trans e.symm
  left_inv f := LeibnizEquiv.ext fun x ↦ by simp
  right_inv g := LeibnizEquiv.ext fun x ↦ by simp
  map_mul' f₁ f₂ := LeibnizEquiv.ext fun x ↦ by simp [LeibnizEquiv.mul_eq_trans]

/-- Evaluating `autCongr e f` at `x` yields `e (f (e.symm x))`. -/
@[simp] theorem autCongr_apply (e : LeibnizEquiv R L₁ L₂) (f : LeibnizEquiv R L₁ L₁) (x : L₂) :
    autCongr e f x = e (f (e.symm x)) := rfl

/-- Evaluating `(autCongr e).symm g` at `x` yields `e.symm (g (e x))`. -/
@[simp] theorem autCongr_symm_apply (e : LeibnizEquiv R L₁ L₂) (g : LeibnizEquiv R L₂ L₂)
    (x : L₁) : (autCongr e).symm g x = e.symm (g (e x)) := rfl

/-- Every automorphism `f ∈ Aut(L)` preserves the Leibniz kernel, derived ideal, left center,
right center, and two-sided center of `L`. -/
theorem aut_characteristic_invariance (f : LeftLeibnizAlgebra.Aut R L) :
    (LeftLeibnizAlgebra.leibnizKernel R L).map f.toLinearEquiv.toLinearMap =
      LeftLeibnizAlgebra.leibnizKernel R L ∧
    (LeftLeibnizAlgebra.derivedIdeal R L).map f.toLeibnizHom =
      LeftLeibnizAlgebra.derivedIdeal R L ∧
    (LeftLeibnizAlgebra.leftCenter R L).map f.toLeibnizHom =
      LeftLeibnizAlgebra.leftCenter R L ∧
    (LeftLeibnizAlgebra.rightCenter R L).map f.toLeibnizHom =
      LeftLeibnizAlgebra.rightCenter R L ∧
    (LeftLeibnizAlgebra.center R L).map f.toLeibnizHom =
      LeftLeibnizAlgebra.center R L :=
  ⟨LeftLeibnizAlgebra.Aut.map_leibnizKernel f,
   LeftLeibnizAlgebra.Aut.map_derivedIdeal f,
   LeftLeibnizAlgebra.Aut.map_leftCenter f,
   LeftLeibnizAlgebra.Aut.map_rightCenter f,
   LeftLeibnizAlgebra.Aut.map_center f⟩

/-- The pointwise centralizer subgroup `C_G(A) = {f ∈ Aut(L) | ∀ a ∈ A, f a = a}` of an
`R`-submodule `A ≤ L`. -/
def centralizerSubmodule (A : Submodule R L) : Subgroup (LeftLeibnizAlgebra.Aut R L) :=
  LeftLeibnizAlgebra.Aut.fixingSubgroup R L (A : Set L)

/-- Membership characterization for `centralizerSubmodule A`. -/
@[simp] theorem mem_centralizerSubmodule_iff {A : Submodule R L}
    {f : LeftLeibnizAlgebra.Aut R L} :
    f ∈ centralizerSubmodule A ↔ ∀ a ∈ A, f a = a :=
  LeftLeibnizAlgebra.Aut.mem_fixingSubgroup_iff

/-- If `A ≤ L` is an `Aut(L)`-invariant submodule, then `C_G(A)` is a normal subgroup of
`Aut(L)`. -/
theorem centralizerSubmodule_normal {A : Submodule R L}
    (hA : ∀ f : LeftLeibnizAlgebra.Aut R L, A.map f.toLinearEquiv.toLinearMap ≤ A) :
    (centralizerSubmodule A).Normal where
  conj_mem f hf g := by
    rw [mem_centralizerSubmodule_iff] at hf ⊢
    intro a ha
    have hga : g⁻¹ a ∈ A := hA g⁻¹ ⟨a, ha, rfl⟩
    change g (f (g⁻¹ a)) = a
    rw [hf (g⁻¹ a) hga, LeibnizEquiv.coe_inv, g.apply_symm_apply]

/-- The quotient centralizer subgroup `C_G(L / A) = {f ∈ Aut(L) | ∀ x ∈ L, f x - x ∈ A}` of a
left Leibniz ideal `A` of `L`. -/
def centralizerQuotient (A : LeftLeibnizIdeal R L) : Subgroup (LeftLeibnizAlgebra.Aut R L) where
  carrier := {f : LeftLeibnizAlgebra.Aut R L | ∀ x : L, f x - x ∈ A}
  one_mem' x := by
    change (1 : LeftLeibnizAlgebra.Aut R L) x - x ∈ A.toSubmodule
    simp
  mul_mem' {f g} hf hg x := by
    have hgx : g x - x ∈ A.toSubmodule := hg x
    have hfgx : f (g x - x) - (g x - x) ∈ A.toSubmodule := hf (g x - x)
    have hfg_mem : f (g x - x) ∈ A.toSubmodule := by
      have heq : f (g x - x) = (f (g x - x) - (g x - x)) + (g x - x) := by abel
      rw [heq]
      exact A.toSubmodule.add_mem hfgx hgx
    have hrew : f (g x) - x = f (g x - x) + (f x - x) := by rw [map_sub]; abel
    change f (g x) - x ∈ A.toSubmodule
    rw [hrew]
    exact A.toSubmodule.add_mem hfg_mem (hf x)
  inv_mem' {f} hf x := by
    have hfx : f (f.symm x) - f.symm x ∈ A.toSubmodule := hf (f.symm x)
    rw [f.apply_symm_apply] at hfx
    have hrew : f.symm x - x = -(x - f.symm x) := by abel
    change f.symm x - x ∈ A.toSubmodule
    rw [hrew]
    exact A.toSubmodule.neg_mem hfx

/-- Membership characterization for `centralizerQuotient A`. -/
@[simp] theorem mem_centralizerQuotient_iff {A : LeftLeibnizIdeal R L}
    {f : LeftLeibnizAlgebra.Aut R L} :
    f ∈ centralizerQuotient A ↔ ∀ x : L, f x - x ∈ A := Iff.rfl

/-- If `A` is an `Aut(L)`-invariant ideal of `L`, then `C_G(L / A)` is a normal subgroup of
`Aut(L)`. -/
theorem centralizerQuotient_normal {A : LeftLeibnizIdeal R L}
    (hA : ∀ f : LeftLeibnizAlgebra.Aut R L, A.toSubmodule.map f.toLinearEquiv.toLinearMap ≤
      A.toSubmodule) :
    (centralizerQuotient A).Normal where
  conj_mem f hf g x := by
    have h1 : g (f (g⁻¹ x) - g⁻¹ x) ∈ A.toSubmodule :=
      hA g ⟨f (g⁻¹ x) - g⁻¹ x, hf (g⁻¹ x), rfl⟩
    have h2 : g (f (g⁻¹ x)) - x = g (f (g⁻¹ x) - g⁻¹ x) := by
      rw [map_sub, LeibnizEquiv.coe_inv, g.apply_symm_apply]
    change g (f (g⁻¹ x)) - x ∈ A.toSubmodule
    rw [h2]
    exact h1

end Preliminaries

/-! ### Generic three-dimensional structure-constants left Leibniz carrier -/

/-- Three-dimensional coordinate vector space `Fin 3 → F` tagged by a structure-constants tensor
`c : Fin 3 → Fin 3 → Fin 3 → F`, where `c i j k` is the `k`-th coordinate of `⁅aᵢ, aⱼ⁆`. -/
@[ext]
structure Leibniz3 (F : Type u) (c : Fin 3 → Fin 3 → Fin 3 → F) where
  /-- Coordinate vector in `Fin 3 → F` relative to the canonical basis `(a₁, a₂, a₃)`. -/
  vec : Fin 3 → F

namespace Leibniz3

section Basic

variable {F : Type u} {c : Fin 3 → Fin 3 → Fin 3 → F}

instance instAddCommGroup [AddCommGroup F] : AddCommGroup (Leibniz3 F c) where
  add x y := ⟨x.vec + y.vec⟩
  zero := ⟨0⟩
  neg x := ⟨-x.vec⟩
  sub x y := ⟨x.vec - y.vec⟩
  nsmul n x := ⟨n • x.vec⟩
  zsmul n x := ⟨n • x.vec⟩
  add_assoc _ _ _ := Leibniz3.ext (add_assoc _ _ _)
  zero_add _ := Leibniz3.ext (zero_add _)
  add_zero _ := Leibniz3.ext (add_zero _)
  nsmul_zero _ := Leibniz3.ext (zero_nsmul _)
  nsmul_succ _ _ := Leibniz3.ext (succ_nsmul _ _)
  zsmul_zero' _ := Leibniz3.ext (zero_zsmul _)
  zsmul_succ' _ _ := Leibniz3.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Leibniz3.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := Leibniz3.ext (neg_add_cancel _)
  add_comm _ _ := Leibniz3.ext (add_comm _ _)
  sub_eq_add_neg _ _ := Leibniz3.ext (sub_eq_add_neg _ _)

@[simp] theorem add_vec [AddCommGroup F] (x y : Leibniz3 F c) : (x + y).vec = x.vec + y.vec := rfl
@[simp] theorem zero_vec [AddCommGroup F] : (0 : Leibniz3 F c).vec = 0 := rfl
@[simp] theorem neg_vec [AddCommGroup F] (x : Leibniz3 F c) : (-x).vec = -x.vec := rfl
@[simp] theorem sub_vec [AddCommGroup F] (x y : Leibniz3 F c) : (x - y).vec = x.vec - y.vec := rfl

instance instModule [Ring F] : Module F (Leibniz3 F c) where
  smul r x := ⟨r • x.vec⟩
  one_smul _ := Leibniz3.ext (one_smul _ _)
  mul_smul _ _ _ := Leibniz3.ext (mul_smul _ _ _)
  smul_zero _ := Leibniz3.ext (smul_zero _)
  smul_add _ _ _ := Leibniz3.ext (smul_add _ _ _)
  add_smul r s x := Leibniz3.ext (add_smul r s x.vec)
  zero_smul x := Leibniz3.ext (zero_smul F x.vec)

@[simp] theorem smul_vec [Ring F] (r : F) (x : Leibniz3 F c) : (r • x).vec = r • x.vec := rfl

instance instBracket [CommRing F] : Bracket (Leibniz3 F c) (Leibniz3 F c) where
  bracket x y := ⟨fun k ↦ ∑ i : Fin 3, ∑ j : Fin 3, x.vec i * y.vec j * c i j k⟩

@[simp] theorem bracket_vec [CommRing F] (x y : Leibniz3 F c) (k : Fin 3) :
    ⁅x, y⁆.vec k = ∑ i : Fin 3, ∑ j : Fin 3, x.vec i * y.vec j * c i j k := rfl

/-- The `i`-th standard basis element `aᵢ` (`i ∈ {0, 1, 2}`) of `Leibniz3 F c`. -/
def stdBasis [Zero F] [One F] (i : Fin 3) : Leibniz3 F c := ⟨Pi.single i 1⟩

@[simp] theorem stdBasis_vec [Zero F] [One F] (i k : Fin 3) :
    (stdBasis (F := F) (c := c) i).vec k = (Pi.single i (1 : F) : Fin 3 → F) k := rfl

/-- Evaluating the bracket on standard basis elements gives `⁅aᵢ, aⱼ⁆ = ∑ k, c i j k • aₖ`. -/
theorem bracket_stdBasis_vec [CommRing F] (i j k : Fin 3) :
    ⁅stdBasis (F := F) (c := c) i, stdBasis (F := F) (c := c) j⁆.vec k = c i j k := by
  simp [stdBasis, Pi.single_apply]

/-- Linear isomorphism identifying `Leibniz3 F c` with `Fin 3 → F`. -/
def linearEquivFin3 [Ring F] : Leibniz3 F c ≃ₗ[F] (Fin 3 → F) where
  toFun := Leibniz3.vec
  invFun := Leibniz3.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical `F`-basis `(a₁, a₂, a₃)` of `Leibniz3 F c`. -/
noncomputable def basis [Field F] : Module.Basis (Fin 3) F (Leibniz3 F c) :=
  (Pi.basisFun F (Fin 3)).map linearEquivFin3.symm

@[simp] theorem basis_apply [Field F] (i : Fin 3) :
    basis (F := F) (c := c) i = stdBasis i := by
  ext k
  simp [basis, stdBasis, linearEquivFin3]

@[simp] theorem basis_repr_apply [Field F] (x : Leibniz3 F c) (i : Fin 3) :
    (basis (F := F) (c := c)).repr x i = x.vec i := by
  simp [basis, linearEquivFin3]

/-- Every `Leibniz3 F c` over a field `F` has `F`-dimension `3`. -/
theorem finrank_eq_three [Field F] : Module.finrank F (Leibniz3 F c) = 3 := by
  rw [Module.finrank_eq_card_basis (basis (F := F) (c := c)), Fintype.card_fin]

/-- Expand any element of `Leibniz3 F c` in the standard basis `(a₁, a₂, a₃)`. -/
theorem eq_sum_stdBasis [Ring F] (x : Leibniz3 F c) :
    x = x.vec 0 • stdBasis 0 + x.vec 1 • stdBasis 1 + x.vec 2 • stdBasis 2 := by
  ext k
  fin_cases k <;> simp [stdBasis]

/-- Construct a `LeftLeibnizRing (Leibniz3 F c)` instance from the structure-constant left
Leibniz identities. -/
@[instance_reducible]
def mkLeftLeibnizRing [CommRing F]
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m) :
    LeftLeibnizRing (Leibniz3 F c) where
  add_lie x y z := Leibniz3.ext <| funext fun k ↦ by
    simp only [bracket_vec, add_vec, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  lie_add x y z := Leibniz3.ext <| funext fun k ↦ by
    simp only [bracket_vec, add_vec, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  leibniz_lie x y z := by
    ext m
    rw [← sub_eq_zero]
    have hterm : ∀ i j k : Fin 3,
        x.vec i * y.vec j * z.vec k *
          ((∑ p : Fin 3, c j k p * c i p m) -
            (∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)) = 0 := by
      intro i j k
      rw [sub_eq_zero.mpr (hjac i j k m), mul_zero]
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
        x.vec i * y.vec j * z.vec k *
          ((∑ p : Fin 3, c j k p * c i p m) -
            (∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)) = 0 := by
      simp [hterm]
    convert hsum using 1
    simp only [bracket_vec, add_vec, Pi.add_apply, Fin.sum_univ_three]
    ring

/-- Construct a `LeftLeibnizAlgebra F (Leibniz3 F c)` instance from `mkLeftLeibnizRing hjac`. -/
@[instance_reducible]
def mkLeftLeibnizAlgebra [CommRing F]
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m) :
    @LeftLeibnizAlgebra F (Leibniz3 F c) _ (mkLeftLeibnizRing hjac) :=
  let _ : LeftLeibnizRing (Leibniz3 F c) := mkLeftLeibnizRing hjac
  { toModule := instModule
    smul_lie := fun r x y ↦ by
      ext k
      simp only [bracket_vec, smul_vec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    lie_smul := fun r x y ↦ by
      ext k
      simp only [bracket_vec, smul_vec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring }

/-- If `c i i k ≠ 0`, then `Leibniz3 F c` is non-Lie (`⁅aᵢ, aᵢ⁆ ≠ 0`). -/
theorem nonLie_of_diag_ne_zero [CommRing F] {i k : Fin 3} (h : c i i k ≠ 0) :
    ∃ x : Leibniz3 F c, ⁅x, x⁆ ≠ 0 := by
  refine ⟨stdBasis i, fun hzero ↦ h ?_⟩
  have hk := congrArg (fun v : Leibniz3 F c ↦ v.vec k) hzero
  simpa [stdBasis, Pi.single_apply] using hk

end Basic

/-! ### Matrix representation `Ξ` and `LeibnizEquiv` construction from invertible matrices -/

section MatrixBridge

variable {F : Type u} [Field F]

/-- Build a `LeibnizEquiv F (Leibniz3 F c₁) (Leibniz3 F c₂)` from an invertible `3 × 3` matrix `M`
whose columns preserve the structure constants `c₁` into `c₂`. -/
noncomputable def equivOfMatrix {c₁ c₂ : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac₁ : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c₁ j k p * c₁ i p m =
        ∑ p : Fin 3, c₁ i j p * c₁ p k m + ∑ p : Fin 3, c₁ i k p * c₁ j p m)
    (hjac₂ : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c₂ j k p * c₂ i p m =
        ∑ p : Fin 3, c₂ i j p * c₂ p k m + ∑ p : Fin 3, c₂ i k p * c₂ j p m)
    (M : Matrix (Fin 3) (Fin 3) F) (hdet : M.det ≠ 0)
    (hlie : ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : Leibniz3 F c₂), (⟨M.col j⟩ : Leibniz3 F c₂)⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ c₁ i j k))) :
    @LeibnizEquiv F (Leibniz3 F c₁) (Leibniz3 F c₂) _
      (mkLeftLeibnizRing hjac₁) (mkLeftLeibnizAlgebra hjac₁)
      (mkLeftLeibnizRing hjac₂) (mkLeftLeibnizAlgebra hjac₂) :=
  let _ : LeftLeibnizRing (Leibniz3 F c₁) := mkLeftLeibnizRing hjac₁
  let _ : LeftLeibnizAlgebra F (Leibniz3 F c₁) := mkLeftLeibnizAlgebra hjac₁
  let _ : LeftLeibnizRing (Leibniz3 F c₂) := mkLeftLeibnizRing hjac₂
  let _ : LeftLeibnizAlgebra F (Leibniz3 F c₂) := mkLeftLeibnizAlgebra hjac₂
  { toLinearEquiv :=
      { toFun := fun x ↦ ⟨Matrix.mulVec M x.vec⟩
        invFun := fun y ↦ ⟨Matrix.mulVec M⁻¹ y.vec⟩
        left_inv := fun x ↦ Leibniz3.ext (by
          dsimp only
          have hinv : M⁻¹ * M = 1 :=
            (Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hdet)).inv_mul
          rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec])
        right_inv := fun y ↦ Leibniz3.ext (by
          dsimp only
          have hinv : M * M⁻¹ = 1 :=
            (Matrix.nonsingInvUnit M (isUnit_iff_ne_zero.mpr hdet)).mul_inv
          rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec])
        map_add' := fun x y ↦ Leibniz3.ext (Matrix.mulVec_add M x.vec y.vec)
        map_smul' := fun r x ↦ Leibniz3.ext (Matrix.mulVec_smul M r x.vec) }
    map_lie' := fun x y ↦ by
      ext m
      have hbasis : ∀ i j : Fin 3,
          (M 0 i * M 0 j * c₂ 0 0 m + M 0 i * M 1 j * c₂ 0 1 m + M 0 i * M 2 j * c₂ 0 2 m) +
          (M 1 i * M 0 j * c₂ 1 0 m + M 1 i * M 1 j * c₂ 1 1 m + M 1 i * M 2 j * c₂ 1 2 m) +
          (M 2 i * M 0 j * c₂ 2 0 m + M 2 i * M 1 j * c₂ 2 1 m + M 2 i * M 2 j * c₂ 2 2 m) =
            M m 0 * c₁ i j 0 + M m 1 * c₁ i j 1 + M m 2 * c₁ i j 2 := by
        intro i j
        have h := congrArg (fun v : Leibniz3 F c₂ ↦ v.vec m) (hlie i j)
        simpa [bracket_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
      simp only [bracket_vec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hrearr :
          M m 0 *
              (x.vec 0 * y.vec 0 * c₁ 0 0 0 + x.vec 0 * y.vec 1 * c₁ 0 1 0 +
                x.vec 0 * y.vec 2 * c₁ 0 2 0 +
                (x.vec 1 * y.vec 0 * c₁ 1 0 0 + x.vec 1 * y.vec 1 * c₁ 1 1 0 +
                  x.vec 1 * y.vec 2 * c₁ 1 2 0) +
                (x.vec 2 * y.vec 0 * c₁ 2 0 0 + x.vec 2 * y.vec 1 * c₁ 2 1 0 +
                  x.vec 2 * y.vec 2 * c₁ 2 2 0)) +
            M m 1 *
              (x.vec 0 * y.vec 0 * c₁ 0 0 1 + x.vec 0 * y.vec 1 * c₁ 0 1 1 +
                x.vec 0 * y.vec 2 * c₁ 0 2 1 +
                (x.vec 1 * y.vec 0 * c₁ 1 0 1 + x.vec 1 * y.vec 1 * c₁ 1 1 1 +
                  x.vec 1 * y.vec 2 * c₁ 1 2 1) +
                (x.vec 2 * y.vec 0 * c₁ 2 0 1 + x.vec 2 * y.vec 1 * c₁ 2 1 1 +
                  x.vec 2 * y.vec 2 * c₁ 2 2 1)) +
            M m 2 *
              (x.vec 0 * y.vec 0 * c₁ 0 0 2 + x.vec 0 * y.vec 1 * c₁ 0 1 2 +
                x.vec 0 * y.vec 2 * c₁ 0 2 2 +
                (x.vec 1 * y.vec 0 * c₁ 1 0 2 + x.vec 1 * y.vec 1 * c₁ 1 1 2 +
                  x.vec 1 * y.vec 2 * c₁ 1 2 2) +
                (x.vec 2 * y.vec 0 * c₁ 2 0 2 + x.vec 2 * y.vec 1 * c₁ 2 1 2 +
                  x.vec 2 * y.vec 2 * c₁ 2 2 2)) =
          x.vec 0 * y.vec 0 * (M m 0 * c₁ 0 0 0 + M m 1 * c₁ 0 0 1 + M m 2 * c₁ 0 0 2) +
          x.vec 0 * y.vec 1 * (M m 0 * c₁ 0 1 0 + M m 1 * c₁ 0 1 1 + M m 2 * c₁ 0 1 2) +
          x.vec 0 * y.vec 2 * (M m 0 * c₁ 0 2 0 + M m 1 * c₁ 0 2 1 + M m 2 * c₁ 0 2 2) +
          x.vec 1 * y.vec 0 * (M m 0 * c₁ 1 0 0 + M m 1 * c₁ 1 0 1 + M m 2 * c₁ 1 0 2) +
          x.vec 1 * y.vec 1 * (M m 0 * c₁ 1 1 0 + M m 1 * c₁ 1 1 1 + M m 2 * c₁ 1 1 2) +
          x.vec 1 * y.vec 2 * (M m 0 * c₁ 1 2 0 + M m 1 * c₁ 1 2 1 + M m 2 * c₁ 1 2 2) +
          x.vec 2 * y.vec 0 * (M m 0 * c₁ 2 0 0 + M m 1 * c₁ 2 0 1 + M m 2 * c₁ 2 0 2) +
          x.vec 2 * y.vec 1 * (M m 0 * c₁ 2 1 0 + M m 1 * c₁ 2 1 1 + M m 2 * c₁ 2 1 2) +
          x.vec 2 * y.vec 2 * (M m 0 * c₁ 2 2 0 + M m 1 * c₁ 2 2 1 + M m 2 * c₁ 2 2 2) := by
        ring
      rw [hrearr, ← hbasis 0 0, ← hbasis 0 1, ← hbasis 0 2,
        ← hbasis 1 0, ← hbasis 1 1, ← hbasis 1 2,
        ← hbasis 2 0, ← hbasis 2 1, ← hbasis 2 2]
      ring }

@[simp] theorem equivOfMatrix_apply_vec {c₁ c₂ : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac₁ : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c₁ j k p * c₁ i p m =
        ∑ p : Fin 3, c₁ i j p * c₁ p k m + ∑ p : Fin 3, c₁ i k p * c₁ j p m)
    (hjac₂ : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c₂ j k p * c₂ i p m =
        ∑ p : Fin 3, c₂ i j p * c₂ p k m + ∑ p : Fin 3, c₂ i k p * c₂ j p m)
    (M : Matrix (Fin 3) (Fin 3) F) (hdet : M.det ≠ 0)
    (hlie : ∀ i j : Fin 3,
      ⁅(⟨M.col i⟩ : Leibniz3 F c₂), (⟨M.col j⟩ : Leibniz3 F c₂)⁆ =
        Leibniz3.mk (Matrix.mulVec M (fun k ↦ c₁ i j k)))
    (x : Leibniz3 F c₁) :
    (equivOfMatrix hjac₁ hjac₂ M hdet hlie x).vec = Matrix.mulVec M x.vec := rfl

/-- Standard basis on `Leibniz3 F c` associated to `mkLeftLeibnizAlgebra hjac`. -/
noncomputable def stdBasisOfJac (c : Fin 3 → Fin 3 → Fin 3 → F)
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m) :
    @Module.Basis (Fin 3) F (Leibniz3 F c) _
      (mkLeftLeibnizRing hjac).toAddCommGroup.toAddCommMonoid
      (mkLeftLeibnizAlgebra hjac).toModule :=
  basis (F := F) (c := c)

/-- The canonical monomorphism `Ξ : Aut(Leibniz3 F c) →* GL 3 F` in the standard basis
`(a₁, a₂, a₃)`. -/
noncomputable def xi (c : Fin 3 → Fin 3 → Fin 3 → F)
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m) :
    @LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
      (mkLeftLeibnizRing hjac) (mkLeftLeibnizAlgebra hjac)
      (mkLeftLeibnizRing hjac) (mkLeftLeibnizAlgebra hjac) →*
      Matrix.GeneralLinearGroup (Fin 3) F :=
  @LeftLeibnizAlgebra.Aut.toGLMonoidHom F (Leibniz3 F c) _
    (mkLeftLeibnizRing hjac) (mkLeftLeibnizAlgebra hjac) (Fin 3) _ _ (stdBasisOfJac c hjac)

@[simp] theorem xi_apply_apply (c : Fin 3 → Fin 3 → Fin 3 → F)
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    (f : @LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
      (mkLeftLeibnizRing hjac) (mkLeftLeibnizAlgebra hjac)
      (mkLeftLeibnizRing hjac) (mkLeftLeibnizAlgebra hjac))
    (i j : Fin 3) :
    ((xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) i j =
      (f (stdBasis j)).vec i := by
  unfold xi stdBasisOfJac
  rw [@LeftLeibnizAlgebra.Aut.coe_toGLMonoidHom, @LeftLeibnizAlgebra.Aut.toMatrixMonoidHom_apply]
  simp

theorem xi_injective (c : Fin 3 → Fin 3 → Fin 3 → F)
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m) :
    Function.Injective (xi c hjac) :=
  @LeftLeibnizAlgebra.Aut.toGLMonoidHom_injective F (Leibniz3 F c) _
    (mkLeftLeibnizRing hjac) (mkLeftLeibnizAlgebra hjac) (Fin 3) _ _ (stdBasisOfJac c hjac)

/-- Exact matrix characterization of `Ξ(Aut(Leibniz3 F c))` inside `Mat₃(F)`. -/
theorem xi_mem_iff (c : Fin 3 → Fin 3 → Fin 3 → F)
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    (M : Matrix (Fin 3) (Fin 3) F) :
    (∃ f : @LeibnizEquiv F (Leibniz3 F c) (Leibniz3 F c) _
        (mkLeftLeibnizRing hjac) (mkLeftLeibnizAlgebra hjac)
        (mkLeftLeibnizRing hjac) (mkLeftLeibnizAlgebra hjac),
      (xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F).val = M) ↔
      M.det ≠ 0 ∧ ∀ i j : Fin 3,
        ⁅(⟨M.col i⟩ : Leibniz3 F c), (⟨M.col j⟩ : Leibniz3 F c)⁆ =
          Leibniz3.mk (Matrix.mulVec M (fun k ↦ c i j k)) := by
  let instR : LeftLeibnizRing (Leibniz3 F c) := mkLeftLeibnizRing hjac
  let instA : LeftLeibnizAlgebra F (Leibniz3 F c) := mkLeftLeibnizAlgebra hjac
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨?_, fun i j ↦ ?_⟩
    · exact isUnit_iff_ne_zero.mp
        ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit (xi c hjac f)))
    · have hcol :
          (⟨((xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F).val).col i⟩ :
            Leibniz3 F c) = f (stdBasis i) := Leibniz3.ext <| funext fun r ↦ by simp
      have hcolj :
          (⟨((xi c hjac f : Matrix.GeneralLinearGroup (Fin 3) F).val).col j⟩ :
            Leibniz3 F c) = f (stdBasis j) := Leibniz3.ext <| funext fun r ↦ by simp
      rw [hcol, hcolj]
      ext k
      have hmap : ⁅f (stdBasis i), f (stdBasis j)⁆ = f ⁅stdBasis i, stdBasis j⁆ :=
        (@LeibnizEquiv.map_lie F (Leibniz3 F c) (Leibniz3 F c) _
          instR instA instR instA f (stdBasis i) (stdBasis j)).symm
      refine (congrArg (fun v : Leibniz3 F c ↦ v.vec k) hmap).trans ?_
      rw [eq_sum_stdBasis ⁅stdBasis i, stdBasis j⁆]
      fin_cases i <;> fin_cases j <;>
        simp [map_add, map_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Pi.single_apply, mul_comm]
  · rintro ⟨hdet, hlie⟩
    refine ⟨equivOfMatrix hjac hjac M hdet hlie, ?_⟩
    ext i j
    simp [equivOfMatrix_apply_vec, Matrix.mulVec, dotProduct, Pi.single_apply]

end MatrixBridge

end Leibniz3

/-! ### Internal semidirect and direct product isomorphism constructors -/

section GroupDecompositions

/-- Conjugation action of `H` on a normal subgroup `N ≤ G`. -/
def subgroupConjAct {G : Type u} [Group G] {N H : Subgroup G} (hN : N.Normal) :
    H →* MulAut N where
  toFun h :=
    { toFun := fun n ↦ ⟨h.1 * n.1 * h.1⁻¹, hN.conj_mem n.1 n.2 h.1⟩
      invFun := fun n ↦ ⟨h.1⁻¹ * n.1 * h.1, by
        have hc := hN.conj_mem n.1 n.2 h.1⁻¹
        simpa using hc⟩
      left_inv := fun n ↦ Subtype.ext (by group)
      right_inv := fun n ↦ Subtype.ext (by group)
      map_mul' := fun n₁ n₂ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  map_one' := MulEquiv.ext fun n ↦ Subtype.ext (by simp)
  map_mul' := fun h₁ h₂ ↦ MulEquiv.ext fun n ↦ Subtype.ext (by
    change (h₁.1 * h₂.1) * n.1 * (h₁.1 * h₂.1)⁻¹ =
      h₁.1 * (h₂.1 * n.1 * h₂.1⁻¹) * h₁.1⁻¹
    simp only [mul_inv_rev, mul_assoc])

@[simp] theorem subgroupConjAct_apply {G : Type u} [Group G] {N H : Subgroup G}
    (hN : N.Normal) (h : H) (n : N) :
    ((subgroupConjAct hN h n : N) : G) = (h : G) * (n : G) * (h : G)⁻¹ := rfl

/-- Internal semidirect product isomorphism `(N ⋊[subgroupConjAct hN] H) ≃* G` when `N ⊴ G`,
`Disjoint N H`, and `G = N * H`. -/
noncomputable def internalSemidirectMulEquiv {G : Type u} [Group G] {N H : Subgroup G}
    (hN : N.Normal) (hdisj : Disjoint N H)
    (hmul : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g) :
    (N ⋊[subgroupConjAct hN] H) ≃* G := by
  let f : (N ⋊[subgroupConjAct hN] H) →* G :=
    SemidirectProduct.lift N.subtype H.subtype fun h ↦ MonoidHom.ext fun n ↦ by
      simp [subgroupConjAct]
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro ⟨n₁, h₁⟩ ⟨n₂, h₂⟩ heq
    have hmul_eq : (n₁ : G) * (h₁ : G) = (n₂ : G) * (h₂ : G) := heq
    have hcommon : ((n₂⁻¹ * n₁ : N) : G) = ((h₂ * h₁⁻¹ : H) : G) := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      calc
        (n₂ : G)⁻¹ * (n₁ : G)
            = (n₂ : G)⁻¹ * (((n₁ : G) * (h₁ : G)) * (h₁ : G)⁻¹) := by group
        _ = (n₂ : G)⁻¹ * (((n₂ : G) * (h₂ : G)) * (h₁ : G)⁻¹) := by rw [hmul_eq]
        _ = (h₂ : G) * (h₁ : G)⁻¹ := by group
    have hmemN : ((n₂⁻¹ * n₁ : N) : G) ∈ N := (n₂⁻¹ * n₁).2
    have hmemH : ((n₂⁻¹ * n₁ : N) : G) ∈ H := by
      rw [hcommon]
      exact (h₂ * h₁⁻¹).2
    have h1 : ((n₂⁻¹ * n₁ : N) : G) = 1 := Subgroup.disjoint_def.mp hdisj hmemN hmemH
    have hn : n₁ = n₂ := (inv_mul_eq_one.mp (Subtype.ext h1)).symm
    subst hn
    have hh : h₁ = h₂ := Subtype.ext (mul_left_cancel hmul_eq)
    rw [hh]
  · intro g
    rcases hmul g with ⟨n, hn, h, hh, rfl⟩
    exact ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, rfl⟩

/-- Transported conjugation action of `B` on `A` along `eN : A ≃* N` and `eH : B ≃* H`. -/
def transportedConjAct {G A B : Type u} [Group G] [Group A] [Group B]
    {N H : Subgroup G} (hN : N.Normal) (eN : A ≃* N) (eH : B ≃* H) :
    B →* MulAut A where
  toFun b :=
    { toFun := fun a ↦ eN.symm ⟨(eH b : G) * (eN a : G) * (eH b : G)⁻¹,
        hN.conj_mem (eN a).1 (eN a).2 (eH b).1⟩
      invFun := fun a ↦ eN.symm ⟨(eH b : G)⁻¹ * (eN a : G) * (eH b : G), by
        have hc := hN.conj_mem (eN a).1 (eN a).2 (eH b).1⁻¹
        simpa using hc⟩
      left_inv := fun a ↦ by
        apply eN.injective
        simp only [MulEquiv.apply_symm_apply]
        ext; simp; group
      right_inv := fun a ↦ by
        apply eN.injective
        simp only [MulEquiv.apply_symm_apply]
        ext; simp; group
      map_mul' := fun a₁ a₂ ↦ by
        rw [← map_mul eN.symm]
        congr 1; ext; simp only [map_mul, Subgroup.coe_mul]; group }
  map_one' := MulEquiv.ext fun a ↦ by
    apply eN.injective
    simp only [map_one, OneMemClass.coe_one]
    ext; simp
  map_mul' := fun b₁ b₂ ↦ MulEquiv.ext fun a ↦ by
    apply eN.injective
    change eN (eN.symm ⟨(eH (b₁ * b₂) : G) * (eN a : G) * (eH (b₁ * b₂) : G)⁻¹, _⟩) =
      eN (eN.symm ⟨(eH b₁ : G) *
        (eN (eN.symm ⟨(eH b₂ : G) * (eN a : G) * (eH b₂ : G)⁻¹, _⟩) : G) *
        (eH b₁ : G)⁻¹, _⟩)
    simp only [MulEquiv.apply_symm_apply, map_mul, Subgroup.coe_mul, mul_inv_rev, mul_assoc]

@[simp] theorem transportedConjAct_apply {G A B : Type u} [Group G] [Group A] [Group B]
    {N H : Subgroup G} (hN : N.Normal) (eN : A ≃* N) (eH : B ≃* H) (b : B) (a : A) :
    (eN (transportedConjAct hN eN eH b a) : G) = (eH b : G) * (eN a : G) * (eH b : G)⁻¹ := by
  change (eN (eN.symm ⟨(eH b : G) * (eN a : G) * (eH b : G)⁻¹, _⟩) : G) = _
  simp only [MulEquiv.apply_symm_apply]

/-- Transport an internal semidirect product `G = N ⋊ H` along group isomorphisms `eN : A ≃* N`
and `eH : B ≃* H`. -/
noncomputable def semidirectMulEquivOfEquiv {G A B : Type u} [Group G] [Group A] [Group B]
    {N H : Subgroup G} (hN : N.Normal) (hdisj : Disjoint N H)
    (hmul : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, n * h = g)
    (eN : A ≃* N) (eH : B ≃* H) :
    (A ⋊[transportedConjAct hN eN eH] B) ≃* G := by
  let f : (A ⋊[transportedConjAct hN eN eH] B) →* G :=
    SemidirectProduct.lift (N.subtype.comp eN.toMonoidHom) (H.subtype.comp eH.toMonoidHom)
      fun b ↦ MonoidHom.ext fun a ↦ by
        change (eN (eN.symm ⟨(eH b : G) * (eN a : G) * (eH b : G)⁻¹, _⟩) : G) =
          (eH b : G) * (eN a : G) * (eH b : G)⁻¹
        simp only [MulEquiv.apply_symm_apply]
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hmul_eq : (eN a₁ : G) * (eH b₁ : G) = (eN a₂ : G) * (eH b₂ : G) := heq
    have hcommon : (((eN a₂)⁻¹ * eN a₁ : N) : G) = (((eH b₂) * (eH b₁)⁻¹ : H) : G) := by
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
      calc
        (eN a₂ : G)⁻¹ * (eN a₁ : G)
            = (eN a₂ : G)⁻¹ * (((eN a₁ : G) * (eH b₁ : G)) * (eH b₁ : G)⁻¹) := by group
        _ = (eN a₂ : G)⁻¹ * (((eN a₂ : G) * (eH b₂ : G)) * (eH b₁ : G)⁻¹) := by rw [hmul_eq]
        _ = (eH b₂ : G) * (eH b₁ : G)⁻¹ := by group
    have hmemN : (((eN a₂)⁻¹ * eN a₁ : N) : G) ∈ N := ((eN a₂)⁻¹ * eN a₁).2
    have hmemH : (((eN a₂)⁻¹ * eN a₁ : N) : G) ∈ H := by
      rw [hcommon]
      exact ((eH b₂) * (eH b₁)⁻¹).2
    have h1 : (((eN a₂)⁻¹ * eN a₁ : N) : G) = 1 := Subgroup.disjoint_def.mp hdisj hmemN hmemH
    have ha : a₁ = a₂ := eN.injective (inv_mul_eq_one.mp (Subtype.ext h1)).symm
    subst ha
    have hb : b₁ = b₂ := eH.injective (Subtype.ext (mul_left_cancel hmul_eq))
    rw [hb]
  · intro g
    rcases hmul g with ⟨n, hn, h, hh, rfl⟩
    refine ⟨⟨eN.symm ⟨n, hn⟩, eH.symm ⟨h, hh⟩⟩, ?_⟩
    simp [f]

/-- Internal direct product isomorphism `(C₁ × C₂) ≃* G` when `C₁, C₂ ≤ G` commute elementwise,
satisfy `Disjoint C₁ C₂`, and `G = C₁ * C₂`. -/
noncomputable def internalDirectMulEquiv {G : Type u} [Group G] {C₁ C₂ : Subgroup G}
    (hcomm : ∀ a ∈ C₁, ∀ b ∈ C₂, Commute a b) (hdisj : Disjoint C₁ C₂)
    (hmul : ∀ g : G, ∃ a ∈ C₁, ∃ b ∈ C₂, a * b = g) :
    (C₁ × C₂) ≃* G where
  toFun p := (p.1 : G) * (p.2 : G)
  invFun g :=
    ⟨⟨(hmul g).choose, (hmul g).choose_spec.1⟩,
      ⟨(hmul g).choose_spec.2.choose, (hmul g).choose_spec.2.choose_spec.1⟩⟩
  left_inv := by
    rintro ⟨a, b⟩
    set n := (hmul ((a : G) * (b : G))).choose
    set k := (hmul ((a : G) * (b : G))).choose_spec.2.choose
    have hn : n ∈ C₁ := (hmul ((a : G) * (b : G))).choose_spec.1
    have hk : k ∈ C₂ := (hmul ((a : G) * (b : G))).choose_spec.2.choose_spec.1
    have hspec : n * k = (a : G) * (b : G) :=
      (hmul ((a : G) * (b : G))).choose_spec.2.choose_spec.2
    have hcommon : n⁻¹ * (a : G) = k * (b : G)⁻¹ := by
      calc
        n⁻¹ * (a : G) = n⁻¹ * (((a : G) * (b : G)) * (b : G)⁻¹) := by group
        _ = n⁻¹ * ((n * k) * (b : G)⁻¹) := by rw [← hspec]
        _ = k * (b : G)⁻¹ := by group
    have hmem1 : n⁻¹ * (a : G) ∈ C₁ := C₁.mul_mem (C₁.inv_mem hn) a.2
    have hmem2 : n⁻¹ * (a : G) ∈ C₂ := by
      rw [hcommon]
      exact C₂.mul_mem hk (C₂.inv_mem b.2)
    have h1 : n⁻¹ * (a : G) = 1 := Subgroup.disjoint_def.mp hdisj hmem1 hmem2
    have ha : (⟨n, hn⟩ : C₁) = a := Subtype.ext (inv_mul_eq_one.mp h1)
    have hb : (⟨k, hk⟩ : C₂) = b := by
      apply Subtype.ext
      have ha' : n = (a : G) := congrArg Subtype.val ha
      rw [ha'] at hspec
      exact mul_left_cancel hspec
    exact Prod.ext ha hb
  right_inv g := (hmul g).choose_spec.2.choose_spec.2
  map_mul' p q := by
    have hc := (hcomm q.1.1 q.1.2 p.2.1 p.2.2).symm
    calc
      ((p.1 : G) * (q.1 : G)) * ((p.2 : G) * (q.2 : G))
          = (p.1 : G) * ((q.1 : G) * (p.2 : G)) * (q.2 : G) := by group
      _ = (p.1 : G) * ((p.2 : G) * (q.1 : G)) * (q.2 : G) := by rw [hc.eq]
      _ = ((p.1 : G) * (p.2 : G)) * ((q.1 : G) * (q.2 : G)) := by group

/-- Transport an internal direct product `G = C₁ × C₂` along `e₁ : A ≃* C₁` and `e₂ : B ≃* C₂`. -/
noncomputable def directMulEquivOfEquiv {G A B : Type u} [Group G] [Group A] [Group B]
    {C₁ C₂ : Subgroup G} (hcomm : ∀ a ∈ C₁, ∀ b ∈ C₂, Commute a b) (hdisj : Disjoint C₁ C₂)
    (hmul : ∀ g : G, ∃ a ∈ C₁, ∃ b ∈ C₂, a * b = g)
    (e₁ : A ≃* C₁) (e₂ : B ≃* C₂) :
    (A × B) ≃* G :=
  (MulEquiv.prodCongr e₁ e₂).trans (internalDirectMulEquiv hcomm hdisj hmul)

end GroupDecompositions

end Papers.arxiv_2609_24320
