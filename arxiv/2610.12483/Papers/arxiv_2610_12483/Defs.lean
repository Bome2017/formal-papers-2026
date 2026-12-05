module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Jesús Bermejo Valdés, "Complex
   slices, inverses, and deformations of a three-dimensional real algebra", arXiv:2610.12483,
   https://arxiv.org/abs/2610.12483. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Three-Dimensional Algebra `𝒜` and Deformation Family `𝒜_t`

Defines the three-dimensional unital nonassociative algebra `AlgA R` over a commutative ring `R`
with ordered basis `{1, i, j}` and multiplication table `i^2 = j^2 = -1`, `i * j = 0`,
`j * i = i + j`, together with the one-parameter deformation family `AlgAt R t` where
`j * i = t • (i + j)`, the scalar extension bridge `F ⊗[ℝ] AlgA ℝ ≃ₗ[F] AlgA F`, and the
elementary structural identities of Section 2.

## Main declarations

- `AlgA`: the three-dimensional unital nonassociative algebra `\mathcal{A}` over a commutative
  ring `R`, equipped with `NonAssocRing`, `Module R`, `IsScalarTower`, `SMulCommClass`, and
  ordered basis `AlgA.basis : Module.Basis (Fin 3) R (AlgA R)`.
- `AlgAt`: the deformed algebra `\mathcal{A}_t` with `j * i = t • (i + j)` and identification
  `AlgAt.oneEquivAlgA : AlgAt R 1 ≃ₙₐ[R] AlgA R`.
- `AlgA.scalarExtLinearEquiv`: canonical `F`-linear isomorphism
  `F ⊗[ℝ] AlgA ℝ ≃ₗ[F] AlgA F` for every `ℝ`-algebra `F`.
- `associator_formula`, `associator_self_self_self`: closed coordinate formulas for the
  associator `(x, y, z)` and `(x, x, x) = b * c * (b - c) • (i + j)`.
- `algA_not_comm`, `algA_not_assoc`, `algA_not_isLeftAlternative`,
  `algA_not_isRightAlternative`, `algA_not_isFlexible`, `algA_not_isPowerAssociative`:
  failure of commutativity, associativity, left/right alternativity, flexibility, and
  power-associativity over any nontrivial ring with `2 ≠ 0`.
- `leftNucleus_eq`, `middleNucleus_eq`, `rightNucleus_eq`, `nucleus_eq`, `assocCenter_eq`:
  coincidence of the left, middle, and right nuclei, total nucleus, and center with
  `R • (1 : AlgA R)`.

## Source correspondence

- `three_dimensional_lie_admissible_algebra.tex`
  (`arXiv:2610.12483`):
  - , ,  — `AlgA`, `AlgA.instMul`,
    `AlgA.elemI_mul_elemI`, `AlgA.elemI_mul_elemJ`, `AlgA.elemJ_mul_elemI`,
    `AlgA.elemJ_mul_elemJ`
  - , ,  —
    `associator_formula`, `associator_self_self_self`
  -  — `algA_not_comm`, `algA_not_assoc`,
    `algA_not_isLeftAlternative`, `algA_not_isRightAlternative`, `algA_not_isFlexible`,
    `algA_not_isPowerAssociative`
  -  — `leftNucleus_eq`, `middleNucleus_eq`, `rightNucleus_eq`,
    `nucleus_eq`, `assocCenter_eq`

## Formalization Notes

None.
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2610_12483

/-- The three-dimensional unital algebra `\mathcal{A}` over `R` with ordered basis
`{\mathbf{1}, i, j}` and product `(a, b, c) * (d, e, f) = (ad - be - cf, ae + bd + ce,
af + ce + cd)`. -/
@[ext]
structure AlgA (R : Type*) where
  /-- Coordinate along the two-sided unit `\mathbf{1}`. -/
  re : R
  /-- Coordinate along the basis element `i`. -/
  imI : R
  /-- Coordinate along the basis element `j`. -/
  imJ : R

namespace AlgA

section RingOps

variable {R : Type*}

instance [Zero R] : Zero (AlgA R) where
  zero := ⟨Zero.zero, Zero.zero, Zero.zero⟩

instance [Zero R] [One R] : One (AlgA R) where
  one := ⟨One.one, Zero.zero, Zero.zero⟩

instance [Add R] : Add (AlgA R) where
  add x y := ⟨x.re + y.re, x.imI + y.imI, x.imJ + y.imJ⟩

instance [Neg R] : Neg (AlgA R) where
  neg x := ⟨-x.re, -x.imI, -x.imJ⟩

instance [Sub R] : Sub (AlgA R) where
  sub x y := ⟨x.re - y.re, x.imI - y.imI, x.imJ - y.imJ⟩

instance {S : Type*} [SMul S R] : SMul S (AlgA R) where
  smul s x := ⟨s • x.re, s • x.imI, s • x.imJ⟩

instance [Add R] [Sub R] [Mul R] : Mul (AlgA R) where
  mul x y :=
    ⟨x.re * y.re - x.imI * y.imI - x.imJ * y.imJ,
     x.re * y.imI + x.imI * y.re + x.imJ * y.imI,
     x.re * y.imJ + x.imJ * y.imI + x.imJ * y.re⟩

instance [NatCast R] [Zero R] : NatCast (AlgA R) where
  natCast n := ⟨n, Zero.zero, Zero.zero⟩

instance [IntCast R] [Zero R] : IntCast (AlgA R) where
  intCast z := ⟨z, Zero.zero, Zero.zero⟩

@[simp] theorem zero_re [Zero R] : (0 : AlgA R).re = 0 := rfl
@[simp] theorem zero_imI [Zero R] : (0 : AlgA R).imI = 0 := rfl
@[simp] theorem zero_imJ [Zero R] : (0 : AlgA R).imJ = 0 := rfl

@[simp] theorem one_re [Zero R] [One R] : (1 : AlgA R).re = 1 := rfl
@[simp] theorem one_imI [Zero R] [One R] : (1 : AlgA R).imI = 0 := rfl
@[simp] theorem one_imJ [Zero R] [One R] : (1 : AlgA R).imJ = 0 := rfl

@[simp] theorem add_re [Add R] (x y : AlgA R) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_imI [Add R] (x y : AlgA R) : (x + y).imI = x.imI + y.imI := rfl
@[simp] theorem add_imJ [Add R] (x y : AlgA R) : (x + y).imJ = x.imJ + y.imJ := rfl

@[simp] theorem neg_re [Neg R] (x : AlgA R) : (-x).re = -x.re := rfl
@[simp] theorem neg_imI [Neg R] (x : AlgA R) : (-x).imI = -x.imI := rfl
@[simp] theorem neg_imJ [Neg R] (x : AlgA R) : (-x).imJ = -x.imJ := rfl

@[simp] theorem sub_re [Sub R] (x y : AlgA R) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_imI [Sub R] (x y : AlgA R) : (x - y).imI = x.imI - y.imI := rfl
@[simp] theorem sub_imJ [Sub R] (x y : AlgA R) : (x - y).imJ = x.imJ - y.imJ := rfl

@[simp] theorem smul_re {S : Type*} [SMul S R] (s : S) (x : AlgA R) :
    (s • x).re = s • x.re := rfl
@[simp] theorem smul_imI {S : Type*} [SMul S R] (s : S) (x : AlgA R) :
    (s • x).imI = s • x.imI := rfl
@[simp] theorem smul_imJ {S : Type*} [SMul S R] (s : S) (x : AlgA R) :
    (s • x).imJ = s • x.imJ := rfl

@[simp] theorem mul_re [Add R] [Sub R] [Mul R] (x y : AlgA R) :
    (x * y).re = x.re * y.re - x.imI * y.imI - x.imJ * y.imJ := rfl
@[simp] theorem mul_imI [Add R] [Sub R] [Mul R] (x y : AlgA R) :
    (x * y).imI = x.re * y.imI + x.imI * y.re + x.imJ * y.imI := rfl
@[simp] theorem mul_imJ [Add R] [Sub R] [Mul R] (x y : AlgA R) :
    (x * y).imJ = x.re * y.imJ + x.imJ * y.imI + x.imJ * y.re := rfl

@[simp] theorem natCast_re [NatCast R] [Zero R] (n : ℕ) : (n : AlgA R).re = n := rfl
@[simp] theorem natCast_imI [NatCast R] [Zero R] (n : ℕ) : (n : AlgA R).imI = 0 := rfl
@[simp] theorem natCast_imJ [NatCast R] [Zero R] (n : ℕ) : (n : AlgA R).imJ = 0 := rfl

@[simp] theorem intCast_re [IntCast R] [Zero R] (z : ℤ) : (z : AlgA R).re = z := rfl
@[simp] theorem intCast_imI [IntCast R] [Zero R] (z : ℤ) : (z : AlgA R).imI = 0 := rfl
@[simp] theorem intCast_imJ [IntCast R] [Zero R] (z : ℤ) : (z : AlgA R).imJ = 0 := rfl

instance [Zero R] : Inhabited (AlgA R) :=
  ⟨{ re := Zero.zero, imI := Zero.zero, imJ := Zero.zero }⟩

instance [Zero R] [Nontrivial R] : Nontrivial (AlgA R) where
  exists_pair_ne := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne R
    refine ⟨⟨a, 0, 0⟩, ⟨b, 0, 0⟩, fun h ↦ hab (congrArg re h)⟩

instance [AddCommGroup R] : AddCommGroup (AlgA R) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [add_nsmul]
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [Nat.cast_add, add_zsmul]
  zsmul_neg' n x := by
    ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

instance [CommRing R] : NonAssocRing (AlgA R) where
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [neg_add_rev, add_comm]

instance [CommRing R] : Module R (AlgA R) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [mul_add]
  add_smul r s x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

instance [CommRing R] : IsScalarTower R (AlgA R) (AlgA R) where
  smul_assoc r x y := by ext <;> simp <;> ring

instance [CommRing R] : SMulCommClass R (AlgA R) (AlgA R) where
  smul_comm r x y := by ext <;> simp <;> ring

/-- Basis vector `i = (0, 1, 0)` of `AlgA R`. -/
def elemI [Zero R] [One R] : AlgA R := ⟨0, 1, 0⟩

/-- Basis vector `j = (0, 0, 1)` of `AlgA R`. -/
def elemJ [Zero R] [One R] : AlgA R := ⟨0, 0, 1⟩

/-- Sum `k = i + j = (0, 1, 1)` of the two imaginary basis vectors of `AlgA R`. -/
def elemK [Zero R] [One R] [Add R] : AlgA R := elemI + elemJ

@[simp] theorem elemI_re [Zero R] [One R] : (elemI : AlgA R).re = 0 := by
  unfold elemI; rfl
@[simp] theorem elemI_imI [Zero R] [One R] : (elemI : AlgA R).imI = 1 := by
  unfold elemI; rfl
@[simp] theorem elemI_imJ [Zero R] [One R] : (elemI : AlgA R).imJ = 0 := by
  unfold elemI; rfl

@[simp] theorem elemJ_re [Zero R] [One R] : (elemJ : AlgA R).re = 0 := by
  unfold elemJ; rfl
@[simp] theorem elemJ_imI [Zero R] [One R] : (elemJ : AlgA R).imI = 0 := by
  unfold elemJ; rfl
@[simp] theorem elemJ_imJ [Zero R] [One R] : (elemJ : AlgA R).imJ = 1 := by
  unfold elemJ; rfl

@[simp] theorem elemK_re [AddZeroClass R] [One R] : (elemK : AlgA R).re = 0 := by
  unfold elemK; simp

@[simp] theorem elemK_imI [AddZeroClass R] [One R] : (elemK : AlgA R).imI = 1 := by
  unfold elemK; simp

@[simp] theorem elemK_imJ [AddZeroClass R] [One R] : (elemK : AlgA R).imJ = 1 := by
  unfold elemK; simp

theorem elemK_eq_add [Zero R] [One R] [Add R] :
    (elemK : AlgA R) = elemI + elemJ := by
  unfold elemK; rfl

/-- Decomposition of any element `⟨a, b, c⟩` in the basis `{1, i, j}`. -/
theorem mk_eq_add_smul [CommRing R] (a b c : R) :
    (⟨a, b, c⟩ : AlgA R) = a • (1 : AlgA R) + b • elemI + c • elemJ := by
  ext <;> simp

/-- Every element decomposes along the basis `{1, i, j}`. -/
theorem eq_re_smul_add [CommRing R] (x : AlgA R) :
    x = x.re • (1 : AlgA R) + x.imI • elemI + x.imJ • elemJ := by
  ext <;> simp

/-- Multiplication table relation `i * i = -1`. -/
@[simp]
theorem elemI_mul_elemI [CommRing R] : (elemI : AlgA R) * elemI = -1 := by
  ext <;> simp [elemI]

/-- Multiplication table relation `i * j = 0`. -/
@[simp]
theorem elemI_mul_elemJ [CommRing R] : (elemI : AlgA R) * elemJ = 0 := by
  ext <;> simp [elemI, elemJ]

/-- Multiplication table relation `j * i = i + j`. -/
@[simp]
theorem elemJ_mul_elemI [CommRing R] : (elemJ : AlgA R) * elemI = elemI + elemJ := by
  ext <;> simp [elemI, elemJ]

/-- Multiplication table relation `j * j = -1`. -/
@[simp]
theorem elemJ_mul_elemJ [CommRing R] : (elemJ : AlgA R) * elemJ = -1 := by
  ext <;> simp [elemJ]

/-- Quadratic relation `k * k = -2 • 1 + k` for `k = i + j`. -/
theorem elemK_mul_elemK [CommRing R] :
    (elemK : AlgA R) * elemK = (-2 : R) • (1 : AlgA R) + elemK := by
  ext <;> simp; ring

/-- Coordinate linear equivalence `AlgA R ≃ₗ[R] (Fin 3 → R)`. -/
def coordEquiv (R : Type*) [CommRing R] : AlgA R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.re, x.imI, x.imJ]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by ext <;> rfl
  right_inv v := by
    ext idx
    fin_cases idx <;> rfl
  map_add' x y := by
    ext idx
    fin_cases idx <;> rfl
  map_smul' r x := by
    ext idx
    fin_cases idx <;> rfl

@[simp]
theorem coordEquiv_apply_zero [CommRing R] (x : AlgA R) : coordEquiv R x 0 = x.re := by
  unfold coordEquiv; rfl

@[simp]
theorem coordEquiv_apply_one [CommRing R] (x : AlgA R) : coordEquiv R x 1 = x.imI := by
  unfold coordEquiv; rfl

@[simp]
theorem coordEquiv_apply_two [CommRing R] (x : AlgA R) : coordEquiv R x 2 = x.imJ := by
  unfold coordEquiv; rfl

@[simp]
theorem coordEquiv_symm_apply [CommRing R] (v : Fin 3 → R) :
    (coordEquiv R).symm v = ⟨v 0, v 1, v 2⟩ := by
  unfold coordEquiv; rfl

/-- The ordered basis `{1, i, j}` of `AlgA R`. -/
noncomputable def basis (R : Type*) [CommRing R] : Module.Basis (Fin 3) R (AlgA R) :=
  Module.Basis.ofEquivFun (coordEquiv R)

@[simp]
theorem basis_zero [CommRing R] : basis R 0 = (1 : AlgA R) := by
  ext <;> simp [basis]

@[simp]
theorem basis_one [CommRing R] : basis R 1 = (elemI : AlgA R) := by
  ext <;> simp [basis]

@[simp]
theorem basis_two [CommRing R] : basis R 2 = (elemJ : AlgA R) := by
  ext <;> simp [basis]

@[simp]
theorem basis_repr_apply [CommRing R] (x : AlgA R) (idx : Fin 3) :
    (basis R).repr x idx = coordEquiv R x idx := by
  simp [basis]

/-- Bilinear multiplication map on `AlgA R`. -/
def mulBilin (R : Type*) [CommRing R] : AlgA R →ₗ[R] AlgA R →ₗ[R] AlgA R where
  toFun x :=
    { toFun := fun y ↦ x * y
      map_add' := fun y z ↦ mul_add x y z
      map_smul' := fun r y ↦ mul_smul_comm r x y }
  map_add' x y := by
    ext z <;> simp [add_mul]
  map_smul' r x := by
    ext z <;> simp <;> ring

@[simp]
theorem mulBilin_apply [CommRing R] (x y : AlgA R) : mulBilin R x y = x * y := by
  unfold mulBilin; rfl

section ScalarExtension

open scoped TensorProduct

private noncomputable def scalarExtToAddHom (F : Type*) [CommRing F] [Algebra ℝ F] :
    (F ⊗[ℝ] AlgA ℝ) →+ AlgA F :=
  TensorProduct.liftAddHom
    { toFun := fun c ↦
        { toFun := fun x ↦
            ⟨c * algebraMap ℝ F x.re, c * algebraMap ℝ F x.imI, c * algebraMap ℝ F x.imJ⟩
          map_zero' := by ext <;> simp
          map_add' := fun x₁ x₂ ↦ by ext <;> simp [mul_add] }
      map_zero' := by ext x <;> simp
      map_add' := fun c₁ c₂ ↦ by ext x <;> simp [add_mul] }
    (fun r c x ↦ by
      ext <;> simp [Algebra.smul_def, mul_left_comm, mul_assoc])

/-- Forward `F`-linear map from `F ⊗[ℝ] AlgA ℝ` to `AlgA F` for an `ℝ`-algebra `F`. -/
noncomputable def scalarExtToFun (F : Type*) [CommRing F] [Algebra ℝ F] :
    (F ⊗[ℝ] AlgA ℝ) →ₗ[F] AlgA F where
  toFun := scalarExtToAddHom F
  map_add' := map_add (scalarExtToAddHom F)
  map_smul' c t := by
    induction t using TensorProduct.inductionOn with
    | tmul d x =>
      simp only [RingHom.id_apply, TensorProduct.smul_tmul', smul_eq_mul, scalarExtToAddHom,
        TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      ext <;> simp [mul_assoc]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [smul_add, map_add, map_add, ih₁, ih₂, smul_add]

@[simp]
theorem scalarExtToFun_tmul {F : Type*} [CommRing F] [Algebra ℝ F] (c : F) (x : AlgA ℝ) :
    scalarExtToFun F (c ⊗ₜ[ℝ] x) =
      ⟨c * algebraMap ℝ F x.re, c * algebraMap ℝ F x.imI, c * algebraMap ℝ F x.imJ⟩ := by
  unfold scalarExtToFun scalarExtToAddHom
  rfl

/-- Inverse `F`-linear map from `AlgA F` to `F ⊗[ℝ] AlgA ℝ`. -/
def scalarExtInvFun (F : Type*) [CommRing F] [Algebra ℝ F] :
    AlgA F →ₗ[F] (F ⊗[ℝ] AlgA ℝ) where
  toFun y :=
    y.re ⊗ₜ[ℝ] (1 : AlgA ℝ) + y.imI ⊗ₜ[ℝ] (elemI : AlgA ℝ) + y.imJ ⊗ₜ[ℝ] (elemJ : AlgA ℝ)
  map_add' y₁ y₂ := by
    simp only [add_re, add_imI, add_imJ, TensorProduct.add_tmul]
    abel
  map_smul' c y := by
    simp only [smul_re, smul_imI, smul_imJ, RingHom.id_apply, smul_eq_mul,
      TensorProduct.smul_tmul', smul_add]

@[simp]
theorem scalarExtInvFun_apply {F : Type*} [CommRing F] [Algebra ℝ F] (y : AlgA F) :
    scalarExtInvFun F y =
      y.re ⊗ₜ[ℝ] (1 : AlgA ℝ) + y.imI ⊗ₜ[ℝ] (elemI : AlgA ℝ) + y.imJ ⊗ₜ[ℝ] (elemJ : AlgA ℝ) := by
  unfold scalarExtInvFun; rfl

/-- Canonical `F`-linear isomorphism `F ⊗[ℝ] AlgA ℝ ≃ₗ[F] AlgA F` identifying the scalar extension
`\mathcal{A}_F = F \otimes_{\mathbb{R}} \mathcal{A}` with `AlgA F`. -/
noncomputable def scalarExtLinearEquiv (F : Type*) [CommRing F] [Algebra ℝ F] :
    (F ⊗[ℝ] AlgA ℝ) ≃ₗ[F] AlgA F where
  toLinearMap := scalarExtToFun F
  invFun := scalarExtInvFun F
  left_inv t := by
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      simp only [LinearMap.toFun_eq_coe, scalarExtToFun_tmul, scalarExtInvFun_apply]
      have hx : x = x.re • (1 : AlgA ℝ) + x.imI • elemI + x.imJ • elemJ := eq_re_smul_add x
      conv_rhs => rw [hx]
      simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_comm]
    | add t₁ t₂ ih₁ ih₂ =>
      rw [LinearMap.toFun_eq_coe, map_add, map_add]
      rw [LinearMap.toFun_eq_coe] at ih₁ ih₂
      rw [ih₁, ih₂]
  right_inv y := by
    ext <;> simp

end ScalarExtension

end RingOps

end AlgA

/-- Closed coordinate formula for the associator `(x, y, z) = (x * y) * z - x * (y * z)` in
`AlgA R` (Proposition 2.2, `eq:associator`). -/
theorem associator_formula {R : Type*} [CommRing R] (x y z : AlgA R) :
    associator x y z =
      ⟨x.imI * y.imJ * z.imI - x.imJ * y.imI * z.imI - x.imJ * y.imI * z.imJ +
        x.imJ * y.imJ * z.imI,
       x.imI * y.imJ * z.imJ + x.imJ * y.imI * z.imI - 2 * x.imJ * y.imJ * z.imI,
       -x.imI * y.imI * z.imJ + 2 * x.imJ * y.imI * z.imI - x.imJ * y.imJ * z.imI⟩ := by
  ext <;> simp [associator] <;> ring

/-- Self-associator formula `(x, x, x) = b * c * (b - c) • (i + j)` for `x = ⟨a, b, c⟩`
(Proposition 2.2, `eq:third-power`). -/
theorem associator_self_self_self {R : Type*} [CommRing R] (x : AlgA R) :
    associator x x x = (x.imI * x.imJ * (x.imI - x.imJ)) • (AlgA.elemI + AlgA.elemJ) := by
  rw [associator_formula]
  ext <;> simp <;> ring

/-- `AlgA R` is noncommutative whenever `R` is nontrivial (Corollary 2.3). -/
theorem algA_not_comm {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ x y : AlgA R, x * y ≠ y * x := by
  refine ⟨AlgA.elemI, AlgA.elemJ, fun h ↦ ?_⟩
  have h1 : ((AlgA.elemI : AlgA R) * AlgA.elemJ).imI =
      ((AlgA.elemJ : AlgA R) * AlgA.elemI).imI := congrArg AlgA.imI h
  simp at h1

/-- `AlgA R` is nonassociative whenever `R` is nontrivial (Corollary 2.3). -/
theorem algA_not_assoc {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ x y z : AlgA R, (x * y) * z ≠ x * (y * z) := by
  refine ⟨AlgA.elemI, AlgA.elemJ, AlgA.elemI, fun h ↦ ?_⟩
  have h0 : (((AlgA.elemI : AlgA R) * AlgA.elemJ) * AlgA.elemI).re =
      ((AlgA.elemI : AlgA R) * (AlgA.elemJ * AlgA.elemI)).re := congrArg AlgA.re h
  simp at h0

/-- `AlgA R` is not left alternative whenever `R` is nontrivial (Corollary 2.3). -/
theorem algA_not_isLeftAlternative {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsLeftAlternative (AlgA R) := by
  intro h
  have h1 := h.left_alt AlgA.elemI AlgA.elemJ
  have hj : (((AlgA.elemI : AlgA R) * AlgA.elemI) * AlgA.elemJ).imJ =
      ((AlgA.elemI : AlgA R) * (AlgA.elemI * AlgA.elemJ)).imJ := congrArg AlgA.imJ h1
  simp at hj

/-- `AlgA R` is not right alternative whenever `R` is nontrivial (Corollary 2.3). -/
theorem algA_not_isRightAlternative {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsRightAlternative (AlgA R) := by
  intro h
  have h1 := h.right_alt AlgA.elemI AlgA.elemJ
  have hi : (((AlgA.elemI : AlgA R) * AlgA.elemJ) * AlgA.elemJ).imI =
      ((AlgA.elemI : AlgA R) * (AlgA.elemJ * AlgA.elemJ)).imI := congrArg AlgA.imI h1
  simp at hi

/-- `AlgA R` is not alternative whenever `R` is nontrivial (Corollary 2.3). -/
theorem algA_not_isAlternative {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsAlternative (AlgA R) :=
  fun h ↦ algA_not_isLeftAlternative h.toIsLeftAlternative

/-- `AlgA R` is not flexible whenever `R` is nontrivial (Corollary 2.3). -/
theorem algA_not_isFlexible {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ IsFlexible (AlgA R) := by
  intro h
  have h1 := h.flexible AlgA.elemJ AlgA.elemI
  have hr : (((AlgA.elemJ : AlgA R) * AlgA.elemI) * AlgA.elemJ).re =
      ((AlgA.elemJ : AlgA R) * (AlgA.elemI * AlgA.elemJ)).re := congrArg AlgA.re h1
  simp at hr

/-- `AlgA R` is not power-associative when `(2 : R) ≠ 0` (Corollary 2.3). -/
theorem algA_not_isPowerAssociative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬ IsPowerAssociative (AlgA R) := by
  intro h
  let x : AlgA R := AlgA.elemI + (2 : R) • AlgA.elemJ
  have h3 := h.rightMulPow_mul x 1 0
  rw [rightMulPow_one, rightMulPow_zero, rightMulPow_two] at h3
  have hi : ((x * x) * x).imI = (x * (x * x)).imI := congrArg AlgA.imI h3
  dsimp [x] at hi
  simp at hi
  apply h2
  linear_combination -hi

/-- Left nucleus of `AlgA R` equals `R • 1` (Proposition 2.4). -/
theorem leftNucleus_eq {R : Type*} [CommRing R] :
    (NonAssocRing.leftNucleus (AlgA R) : Set (AlgA R)) =
      Set.range (fun a : R ↦ a • (1 : AlgA R)) := by
  ext n
  simp only [SetLike.mem_coe, NonAssocRing.mem_leftNucleus_iff, Set.mem_range]
  constructor
  · intro hn
    have hij := hn AlgA.elemI AlgA.elemJ
    rw [associator_formula] at hij
    have hc : -n.imJ = 0 := by simpa using congrArg AlgA.re hij
    have hb : -n.imI = 0 := by simpa using congrArg AlgA.imJ hij
    refine ⟨n.re, ?_⟩
    ext <;> simp [neg_eq_zero.mp hc, neg_eq_zero.mp hb]
  · rintro ⟨a, rfl⟩ y z
    rw [associator_formula]
    ext <;> simp

/-- Middle nucleus of `AlgA R` equals `R • 1` (Proposition 2.4). -/
theorem middleNucleus_eq {R : Type*} [CommRing R] :
    (NonAssocRing.middleNucleus (AlgA R) : Set (AlgA R)) =
      Set.range (fun a : R ↦ a • (1 : AlgA R)) := by
  ext n
  simp only [SetLike.mem_coe, NonAssocRing.mem_middleNucleus_iff, Set.mem_range]
  constructor
  · intro hn
    have hij := hn AlgA.elemI AlgA.elemJ
    rw [associator_formula] at hij
    have hc : n.imJ = 0 := by simpa using congrArg AlgA.imI hij
    have hb : -n.imI = 0 := by simpa using congrArg AlgA.imJ hij
    refine ⟨n.re, ?_⟩
    ext <;> simp [hc, neg_eq_zero.mp hb]
  · rintro ⟨a, rfl⟩ x z
    rw [associator_formula]
    ext <;> simp

/-- Right nucleus of `AlgA R` equals `R • 1` (Proposition 2.4). -/
theorem rightNucleus_eq {R : Type*} [CommRing R] :
    (NonAssocRing.rightNucleus (AlgA R) : Set (AlgA R)) =
      Set.range (fun a : R ↦ a • (1 : AlgA R)) := by
  ext n
  simp only [SetLike.mem_coe, NonAssocRing.mem_rightNucleus_iff, Set.mem_range]
  constructor
  · intro hn
    have hij := hn AlgA.elemI AlgA.elemJ
    rw [associator_formula] at hij
    have hb : n.imI = 0 := by simpa using congrArg AlgA.re hij
    have hc : n.imJ = 0 := by simpa using congrArg AlgA.imI hij
    refine ⟨n.re, ?_⟩
    ext <;> simp [hb, hc]
  · rintro ⟨a, rfl⟩ x y
    rw [associator_formula]
    ext <;> simp

/-- Total nucleus of `AlgA R` equals `R • 1` (Proposition 2.4). -/
theorem nucleus_eq {R : Type*} [CommRing R] :
    (NonAssocRing.nucleus (AlgA R) : Set (AlgA R)) =
      Set.range (fun a : R ↦ a • (1 : AlgA R)) := by
  ext n
  simp only [SetLike.mem_coe, NonAssocRing.mem_nucleus_iff, NonAssocRing.mem_leftNucleus_iff,
    NonAssocRing.mem_middleNucleus_iff, NonAssocRing.mem_rightNucleus_iff, Set.mem_range]
  constructor
  · intro hn
    have hmem : n ∈ (NonAssocRing.leftNucleus (AlgA R) : Set (AlgA R)) := by
      simpa [NonAssocRing.mem_leftNucleus_iff] using hn.1
    rw [leftNucleus_eq] at hmem
    exact hmem
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> intro u v <;> rw [associator_formula] <;> ext <;> simp

/-- Commutative-associative center `Z(𝒜)` of `AlgA R` equals `R • 1` (Proposition 2.4). -/
theorem assocCenter_eq {R : Type*} [CommRing R] :
    (NonAssocRing.assocCenter (AlgA R) : Set (AlgA R)) =
      Set.range (fun a : R ↦ a • (1 : AlgA R)) := by
  ext n
  simp only [SetLike.mem_coe, NonAssocRing.mem_assocCenter_iff, Set.mem_range]
  constructor
  · intro hn
    have hmem : n ∈ (NonAssocRing.nucleus (AlgA R) : Set (AlgA R)) := hn.1
    rw [nucleus_eq] at hmem
    exact hmem
  · rintro ⟨a, rfl⟩
    refine ⟨?_, fun y ↦ ?_⟩
    · have hmem : a • (1 : AlgA R) ∈ (NonAssocRing.nucleus (AlgA R) : Set (AlgA R)) := by
        rw [nucleus_eq]
        exact ⟨a, rfl⟩
      exact hmem
    · ext <;> simp

/-- The deformed three-dimensional unital algebra `\mathcal{A}_t` over `R` with ordered basis
`{\mathbf{1}, i, j}` and relations `i^2 = j^2 = -1`, `i * j = 0`, `j * i = t • (i + j)`
(Section 9, `sec:deformations`). -/
@[ext]
structure AlgAt (R : Type*) (t : R) where
  /-- Coordinate along the two-sided unit `\mathbf{1}`. -/
  re : R
  /-- Coordinate along the basis element `i`. -/
  imI : R
  /-- Coordinate along the basis element `j`. -/
  imJ : R

namespace AlgAt

section RingOps

variable {R : Type*} {t : R}

instance [Zero R] : Zero (AlgAt R t) where
  zero := ⟨Zero.zero, Zero.zero, Zero.zero⟩

instance [Zero R] [One R] : One (AlgAt R t) where
  one := ⟨One.one, Zero.zero, Zero.zero⟩

instance [Add R] : Add (AlgAt R t) where
  add x y := ⟨x.re + y.re, x.imI + y.imI, x.imJ + y.imJ⟩

instance [Neg R] : Neg (AlgAt R t) where
  neg x := ⟨-x.re, -x.imI, -x.imJ⟩

instance [Sub R] : Sub (AlgAt R t) where
  sub x y := ⟨x.re - y.re, x.imI - y.imI, x.imJ - y.imJ⟩

instance {S : Type*} [SMul S R] : SMul S (AlgAt R t) where
  smul s x := ⟨s • x.re, s • x.imI, s • x.imJ⟩

instance [Add R] [Sub R] [Mul R] : Mul (AlgAt R t) where
  mul x y :=
    ⟨x.re * y.re - x.imI * y.imI - x.imJ * y.imJ,
     x.re * y.imI + x.imI * y.re + t * x.imJ * y.imI,
     x.re * y.imJ + t * x.imJ * y.imI + x.imJ * y.re⟩

instance [NatCast R] [Zero R] : NatCast (AlgAt R t) where
  natCast n := ⟨n, Zero.zero, Zero.zero⟩

instance [IntCast R] [Zero R] : IntCast (AlgAt R t) where
  intCast z := ⟨z, Zero.zero, Zero.zero⟩

@[simp] theorem zero_re [Zero R] : (0 : AlgAt R t).re = 0 := rfl
@[simp] theorem zero_imI [Zero R] : (0 : AlgAt R t).imI = 0 := rfl
@[simp] theorem zero_imJ [Zero R] : (0 : AlgAt R t).imJ = 0 := rfl

@[simp] theorem one_re [Zero R] [One R] : (1 : AlgAt R t).re = 1 := rfl
@[simp] theorem one_imI [Zero R] [One R] : (1 : AlgAt R t).imI = 0 := rfl
@[simp] theorem one_imJ [Zero R] [One R] : (1 : AlgAt R t).imJ = 0 := rfl

@[simp] theorem add_re [Add R] (x y : AlgAt R t) : (x + y).re = x.re + y.re := rfl
@[simp] theorem add_imI [Add R] (x y : AlgAt R t) : (x + y).imI = x.imI + y.imI := rfl
@[simp] theorem add_imJ [Add R] (x y : AlgAt R t) : (x + y).imJ = x.imJ + y.imJ := rfl

@[simp] theorem neg_re [Neg R] (x : AlgAt R t) : (-x).re = -x.re := rfl
@[simp] theorem neg_imI [Neg R] (x : AlgAt R t) : (-x).imI = -x.imI := rfl
@[simp] theorem neg_imJ [Neg R] (x : AlgAt R t) : (-x).imJ = -x.imJ := rfl

@[simp] theorem sub_re [Sub R] (x y : AlgAt R t) : (x - y).re = x.re - y.re := rfl
@[simp] theorem sub_imI [Sub R] (x y : AlgAt R t) : (x - y).imI = x.imI - y.imI := rfl
@[simp] theorem sub_imJ [Sub R] (x y : AlgAt R t) : (x - y).imJ = x.imJ - y.imJ := rfl

@[simp] theorem smul_re {S : Type*} [SMul S R] (s : S) (x : AlgAt R t) :
    (s • x).re = s • x.re := rfl
@[simp] theorem smul_imI {S : Type*} [SMul S R] (s : S) (x : AlgAt R t) :
    (s • x).imI = s • x.imI := rfl
@[simp] theorem smul_imJ {S : Type*} [SMul S R] (s : S) (x : AlgAt R t) :
    (s • x).imJ = s • x.imJ := rfl

@[simp] theorem mul_re [Add R] [Sub R] [Mul R] (x y : AlgAt R t) :
    (x * y).re = x.re * y.re - x.imI * y.imI - x.imJ * y.imJ := rfl
@[simp] theorem mul_imI [Add R] [Sub R] [Mul R] (x y : AlgAt R t) :
    (x * y).imI = x.re * y.imI + x.imI * y.re + t * x.imJ * y.imI := rfl
@[simp] theorem mul_imJ [Add R] [Sub R] [Mul R] (x y : AlgAt R t) :
    (x * y).imJ = x.re * y.imJ + t * x.imJ * y.imI + x.imJ * y.re := rfl

@[simp] theorem natCast_re [NatCast R] [Zero R] (n : ℕ) : (n : AlgAt R t).re = n := rfl
@[simp] theorem natCast_imI [NatCast R] [Zero R] (n : ℕ) : (n : AlgAt R t).imI = 0 := rfl
@[simp] theorem natCast_imJ [NatCast R] [Zero R] (n : ℕ) : (n : AlgAt R t).imJ = 0 := rfl

@[simp] theorem intCast_re [IntCast R] [Zero R] (z : ℤ) : (z : AlgAt R t).re = z := rfl
@[simp] theorem intCast_imI [IntCast R] [Zero R] (z : ℤ) : (z : AlgAt R t).imI = 0 := rfl
@[simp] theorem intCast_imJ [IntCast R] [Zero R] (z : ℤ) : (z : AlgAt R t).imJ = 0 := rfl

instance [Zero R] : Inhabited (AlgAt R t) :=
  ⟨{ re := Zero.zero, imI := Zero.zero, imJ := Zero.zero }⟩

instance [Zero R] [Nontrivial R] : Nontrivial (AlgAt R t) where
  exists_pair_ne := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne R
    refine ⟨⟨a, 0, 0⟩, ⟨b, 0, 0⟩, fun h ↦ hab (congrArg re h)⟩

instance [AddCommGroup R] : AddCommGroup (AlgAt R t) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [add_nsmul]
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [Nat.cast_add, add_zsmul]
  zsmul_neg' n x := by
    ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

instance [CommRing R] : NonAssocRing (AlgAt R t) where
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [neg_add_rev, add_comm]

instance [CommRing R] : Module R (AlgAt R t) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r x y := by ext <;> simp [mul_add]
  add_smul r s x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

instance [CommRing R] : IsScalarTower R (AlgAt R t) (AlgAt R t) where
  smul_assoc r x y := by ext <;> simp <;> ring

instance [CommRing R] : SMulCommClass R (AlgAt R t) (AlgAt R t) where
  smul_comm r x y := by ext <;> simp <;> ring

/-- Basis vector `i = (0, 1, 0)` of `AlgAt R t`. -/
def elemI [Zero R] [One R] : AlgAt R t := ⟨0, 1, 0⟩

/-- Basis vector `j = (0, 0, 1)` of `AlgAt R t`. -/
def elemJ [Zero R] [One R] : AlgAt R t := ⟨0, 0, 1⟩

/-- Sum `k = i + j = (0, 1, 1)` in `AlgAt R t`. -/
def elemK [Zero R] [One R] [Add R] : AlgAt R t := elemI + elemJ

@[simp] theorem elemI_re [Zero R] [One R] : (elemI : AlgAt R t).re = 0 := by
  unfold elemI; rfl
@[simp] theorem elemI_imI [Zero R] [One R] : (elemI : AlgAt R t).imI = 1 := by
  unfold elemI; rfl
@[simp] theorem elemI_imJ [Zero R] [One R] : (elemI : AlgAt R t).imJ = 0 := by
  unfold elemI; rfl

@[simp] theorem elemJ_re [Zero R] [One R] : (elemJ : AlgAt R t).re = 0 := by
  unfold elemJ; rfl
@[simp] theorem elemJ_imI [Zero R] [One R] : (elemJ : AlgAt R t).imI = 0 := by
  unfold elemJ; rfl
@[simp] theorem elemJ_imJ [Zero R] [One R] : (elemJ : AlgAt R t).imJ = 1 := by
  unfold elemJ; rfl

@[simp] theorem elemK_re [AddZeroClass R] [One R] : (elemK : AlgAt R t).re = 0 := by
  unfold elemK; simp

@[simp] theorem elemK_imI [AddZeroClass R] [One R] : (elemK : AlgAt R t).imI = 1 := by
  unfold elemK; simp

@[simp] theorem elemK_imJ [AddZeroClass R] [One R] : (elemK : AlgAt R t).imJ = 1 := by
  unfold elemK; simp

@[simp]
theorem elemI_mul_elemI [CommRing R] : (elemI : AlgAt R t) * elemI = -1 := by
  ext <;> simp [elemI]

@[simp]
theorem elemI_mul_elemJ [CommRing R] : (elemI : AlgAt R t) * elemJ = 0 := by
  ext <;> simp [elemI, elemJ]

@[simp]
theorem elemJ_mul_elemI [CommRing R] : (elemJ : AlgAt R t) * elemI = t • (elemI + elemJ) := by
  ext <;> simp [elemI, elemJ]

@[simp]
theorem elemJ_mul_elemJ [CommRing R] : (elemJ : AlgAt R t) * elemJ = -1 := by
  ext <;> simp [elemJ]

theorem elemK_mul_elemK [CommRing R] :
    (elemK : AlgAt R t) * elemK = (-2 : R) • (1 : AlgAt R t) + t • elemK := by
  ext <;> simp; ring

/-- Coordinate linear equivalence `AlgAt R t ≃ₗ[R] (Fin 3 → R)`. -/
def coordEquiv (R : Type*) [CommRing R] (t : R) : AlgAt R t ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.re, x.imI, x.imJ]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv x := by ext <;> rfl
  right_inv v := by
    ext idx
    fin_cases idx <;> rfl
  map_add' x y := by
    ext idx
    fin_cases idx <;> rfl
  map_smul' r x := by
    ext idx
    fin_cases idx <;> rfl

/-- Ordered basis `{1, i, j}` of `AlgAt R t`. -/
noncomputable def basis (R : Type*) [CommRing R] (t : R) : Module.Basis (Fin 3) R (AlgAt R t) :=
  Module.Basis.ofEquivFun (coordEquiv R t)

@[simp]
theorem basis_zero [CommRing R] (t : R) : basis R t 0 = (1 : AlgAt R t) := by
  ext <;> simp [basis, coordEquiv]

@[simp]
theorem basis_one [CommRing R] (t : R) : basis R t 1 = (elemI : AlgAt R t) := by
  ext <;> simp [basis, coordEquiv]

@[simp]
theorem basis_two [CommRing R] (t : R) : basis R t 2 = (elemJ : AlgAt R t) := by
  ext <;> simp [basis, coordEquiv]

/-- Canonical identification `\mathcal{A}_1 \simeq \mathcal{A}` (Theorem 9.1). -/
def oneEquivAlgA (R : Type*) [CommRing R] : AlgAt R 1 ≃ₙₐ[R] AlgA R where
  toFun x := ⟨x.re, x.imI, x.imJ⟩
  invFun y := ⟨y.re, y.imI, y.imJ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by ext <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem oneEquivAlgA_apply [CommRing R] (x : AlgAt R 1) :
    oneEquivAlgA R x = ⟨x.re, x.imI, x.imJ⟩ := by
  unfold oneEquivAlgA; rfl

@[simp]
theorem oneEquivAlgA_symm_apply [CommRing R] (y : AlgA R) :
    (oneEquivAlgA R).symm y = ⟨y.re, y.imI, y.imJ⟩ := by
  unfold oneEquivAlgA; rfl

end RingOps

end AlgAt

end Papers.arxiv_2610_12483
