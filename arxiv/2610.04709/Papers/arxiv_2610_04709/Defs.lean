module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeriya Kirova, "Formal Matrix Rings with the Involution Property", arXiv:2610.04709,
https://arxiv.org/abs/2610.04709. Original paper copyright (c) 2026 Valeriya Kirova, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2610_04709/README.md. -/

public import PaperLib.RingTheory.Idempotents.InvolutionClean
public import PaperLib.RingTheory.Morita.FormalMatrix.Block
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

import Mathlib.Tactic.Abel

/-!
# Definitions and Morita-Context Formal Matrix Construction

Formalizes Definitions 1--4 and the Section* Construction of Formal Matrix Rings from
Valeriya Kirova, *Formal Matrix Rings with the Involution Property* (`arXiv:2610.04709`),
connecting them directly to the canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`Module`, `SMulCommClass`, `TauCeti.BalancedTensorProduct`, `Algebra.MoritaPairing`,
`FormalTriangular`, `IsUnit`, `Ring.IsInvolutionElem`, `Ring.HasInvolutionProperty`).

## Main declarations

* `Papers.arxiv_2610_04709.leftModule_axioms`,
  `Papers.arxiv_2610_04709.rightModule_axioms`,
  `Papers.arxiv_2610_04709.bimodule_axiom` (Definitions 1--2).
* `Papers.arxiv_2610_04709.ofTensorMaps`,
  `Papers.arxiv_2610_04709.moritaContextOfBlockMulAssoc`,
  `Papers.arxiv_2610_04709.blockMul_assoc_mixed_assoc`,
  `Papers.arxiv_2610_04709.upperTriangularOfMorita`,
  `Papers.arxiv_2610_04709.lowerTriangularOfMorita`,
  `Papers.arxiv_2610_04709.cornerEmbedFst` (Section* Construction).
* `Papers.arxiv_2610_04709.unit_unique_inv`,
  `Papers.arxiv_2610_04709.involution_one_and_neg_one` (Definitions 3--4).

## Source correspondence

* `main__2_.tex` (`arXiv:2610.04709`):
  * Definition 1 (L72--L85): `Module`, `Papers.arxiv_2610_04709.leftModule_axioms`,
    `Papers.arxiv_2610_04709.rightModule_axioms`.
  * Definition 2 (L87--L92): `SMulCommClass`, `Papers.arxiv_2610_04709.bimodule_axiom`.
  * Section* Construction (L94--L160): `Papers.arxiv_2610_04709.ofTensorMaps`,
    `Papers.arxiv_2610_04709.moritaContextOfBlockMulAssoc`,
    `Papers.arxiv_2610_04709.blockMul_assoc_mixed_assoc`,
    `Papers.arxiv_2610_04709.upperTriangularOfMorita`,
    `Papers.arxiv_2610_04709.lowerTriangularOfMorita`,
    `Papers.arxiv_2610_04709.cornerEmbedFst`.
  * Definition 3 (L162--L172): `IsUnit`, `Papers.arxiv_2610_04709.unit_unique_inv`.
  * Definition 4 & Involution Property (L174--L192): `Ring.IsInvolutionElem`,
    `Ring.HasInvolutionProperty`, `Papers.arxiv_2610_04709.involution_one_and_neg_one`.
-/

public section

namespace Papers.arxiv_2610_04709

open MulOpposite TauCeti

section ModulesAndBimodules

/-- A left `R`-module `(A, +)` satisfies all four unital left-module axioms
(`r • (a + b)`, `(r + s) • a`, `(r * s) • a`, `1 • a`). -/
theorem leftModule_axioms {R A : Type*} [Ring R] [AddCommGroup A] [Module R A] :
    (∀ (r : R) (a b : A), r • (a + b) = r • a + r • b) ∧
    (∀ (r s : R) (a : A), (r + s) • a = r • a + s • a) ∧
    (∀ (r s : R) (a : A), (r * s) • a = r • (s • a)) ∧
    (∀ a : A, (1 : R) • a = a) :=
  ⟨fun r a b ↦ smul_add r a b, fun r s a ↦ add_smul r s a,
    fun r s a ↦ mul_smul r s a, fun a ↦ one_smul R a⟩

/-- A right `R`-module (`Module Rᵐᵒᵖ A`) satisfies the four analogous unital right-module axioms
(`(a + b) · r`, `a · (r + s)`, `a · (r * s)`, `a · 1`). -/
theorem rightModule_axioms {R A : Type*} [Ring R] [AddCommGroup A] [Module Rᵐᵒᵖ A] :
    (∀ (r : R) (a b : A), op r • (a + b) = op r • a + op r • b) ∧
    (∀ (r s : R) (a : A), op (r + s) • a = op r • a + op s • a) ∧
    (∀ (r s : R) (a : A), op (r * s) • a = op s • (op r • a)) ∧
    (∀ a : A, op (1 : R) • a = a) :=
  ⟨fun r a b ↦ smul_add (op r) a b,
    fun r s a ↦ by rw [op_add, add_smul],
    fun r s a ↦ by rw [op_mul, mul_smul],
    fun a ↦ by rw [op_one, one_smul]⟩

/-- An `(R, S)`-bimodule (`Module R A`, `Module Sᵐᵒᵖ A`, `SMulCommClass R Sᵐᵒᵖ A`) satisfies the
associative bimodule axiom `(r • a) · s = r • (a · s)`. -/
theorem bimodule_axiom {R S A : Type*} [Ring R] [Ring S] [AddCommGroup A]
    [Module R A] [Module Sᵐᵒᵖ A] [SMulCommClass R Sᵐᵒᵖ A]
    (r : R) (s : S) (a : A) :
    op s • (r • a) = r • (op s • a) :=
  (smul_comm r (op s) a).symm

end ModulesAndBimodules

section MoritaConstruction

variable {R S M N : Type*} [Ring R] [Ring S]
  [AddCommGroup M] [Module R M] [Module Sᵐᵒᵖ M] [SMulCommClass R Sᵐᵒᵖ M]
  [AddCommGroup N] [Module S N] [Module Rᵐᵒᵖ N] [SMulCommClass S Rᵐᵒᵖ N]

/-- Given bimodule homomorphisms `φ : M ⊗_S N → R` (as an `R`-bimodule linear map out of
`BalancedTensorProduct ℤ S M N`) and `ψ : N ⊗_R M → S` (out of `BalancedTensorProduct ℤ R N M`)
satisfying the mixed associativity identities `(mn)m₁ = m(nm₁)` and `(nm)n₁ = n(mn₁)`,
construct the Morita context `Algebra.MoritaPairing ℤ R S M N`, making `C.MatrixRing` an
associative unital ring. -/
noncomputable def ofTensorMaps
    (φ : BalancedTensorProduct ℤ S M N →+ R)
    (hφ_left : ∀ (r : R) (m : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S (r • m) n) =
        r * φ (BalancedTensorProduct.tmul ℤ S m n))
    (hφ_right : ∀ (r : R) (m : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S m (op r • n)) =
        φ (BalancedTensorProduct.tmul ℤ S m n) * r)
    (ψ : BalancedTensorProduct ℤ R N M →+ S)
    (hψ_left : ∀ (s : S) (n : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R (s • n) m) =
        s * ψ (BalancedTensorProduct.tmul ℤ R n m))
    (hψ_right : ∀ (s : S) (n : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R n (op s • m)) =
        ψ (BalancedTensorProduct.tmul ℤ R n m) * s)
    (hassoc₁ : ∀ (m m₁ : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S m n) • m₁ =
        op (ψ (BalancedTensorProduct.tmul ℤ R n m₁)) • m)
    (hassoc₂ : ∀ (n n₁ : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R n m) • n₁ =
        op (φ (BalancedTensorProduct.tmul ℤ S m n₁)) • n) :
    Algebra.MoritaPairing ℤ R S M N :=
  { fstPairing :=
      { toFun := fun m ↦
          { toFun := fun n ↦ φ (BalancedTensorProduct.tmul ℤ S m n)
            map_add' := fun n₁ n₂ ↦ by rw [BalancedTensorProduct.tmul_add, map_add]
            map_smul' := fun z n ↦ by
              rw [BalancedTensorProduct.tmul_smul]
              change φ ((Int.cast z : ℤ) • BalancedTensorProduct.tmul ℤ S m n) = _
              rw [Int.cast_smul_eq_zsmul ℤ, map_zsmul]
              rfl }
        map_add' := fun m₁ m₂ ↦ LinearMap.ext fun n ↦ by
          simp [BalancedTensorProduct.add_tmul]
        map_smul' := fun z m ↦ LinearMap.ext fun n ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
          rw [BalancedTensorProduct.smul_tmul]
          change φ ((Int.cast z : ℤ) • BalancedTensorProduct.tmul ℤ S m n) = _
          rw [Int.cast_smul_eq_zsmul ℤ, map_zsmul]
          rfl }
    sndPairing :=
      { toFun := fun n ↦
          { toFun := fun m ↦ ψ (BalancedTensorProduct.tmul ℤ R n m)
            map_add' := fun m₁ m₂ ↦ by rw [BalancedTensorProduct.tmul_add, map_add]
            map_smul' := fun z m ↦ by
              rw [BalancedTensorProduct.tmul_smul]
              change ψ ((Int.cast z : ℤ) • BalancedTensorProduct.tmul ℤ R n m) = _
              rw [Int.cast_smul_eq_zsmul ℤ, map_zsmul]
              rfl }
        map_add' := fun n₁ n₂ ↦ LinearMap.ext fun m ↦ by
          simp [BalancedTensorProduct.add_tmul]
        map_smul' := fun z n ↦ LinearMap.ext fun m ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
          rw [BalancedTensorProduct.smul_tmul]
          change ψ ((Int.cast z : ℤ) • BalancedTensorProduct.tmul ℤ R n m) = _
          rw [Int.cast_smul_eq_zsmul ℤ, map_zsmul]
          rfl }
    fstPairing_smul_left := hφ_left
    fstPairing_smul_right := hφ_right
    fstPairing_balance := fun s m n ↦ congrArg φ (BalancedTensorProduct.balance ℤ S s m n)
    sndPairing_smul_left := hψ_left
    sndPairing_smul_right := hψ_right
    sndPairing_balance := fun r n m ↦ congrArg ψ (BalancedTensorProduct.balance ℤ R r n m)
    fstPairing_smul_eq_sndPairing := hassoc₁
    sndPairing_smul_eq_fstPairing := hassoc₂ }

omit [SMulCommClass R Sᵐᵒᵖ M] [SMulCommClass S Rᵐᵒᵖ N] in
/-- Evaluation of `fstPairing` for `ofTensorMaps`. -/
@[simp, grind =]
theorem ofTensorMaps_fstPairing
    (φ : BalancedTensorProduct ℤ S M N →+ R)
    (hφ_left : ∀ (r : R) (m : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S (r • m) n) =
        r * φ (BalancedTensorProduct.tmul ℤ S m n))
    (hφ_right : ∀ (r : R) (m : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S m (op r • n)) =
        φ (BalancedTensorProduct.tmul ℤ S m n) * r)
    (ψ : BalancedTensorProduct ℤ R N M →+ S)
    (hψ_left : ∀ (s : S) (n : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R (s • n) m) =
        s * ψ (BalancedTensorProduct.tmul ℤ R n m))
    (hψ_right : ∀ (s : S) (n : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R n (op s • m)) =
        ψ (BalancedTensorProduct.tmul ℤ R n m) * s)
    (hassoc₁ : ∀ (m m₁ : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S m n) • m₁ =
        op (ψ (BalancedTensorProduct.tmul ℤ R n m₁)) • m)
    (hassoc₂ : ∀ (n n₁ : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R n m) • n₁ =
        op (φ (BalancedTensorProduct.tmul ℤ S m n₁)) • n)
    (m : M) (n : N) :
    (ofTensorMaps φ hφ_left hφ_right ψ hψ_left hψ_right hassoc₁ hassoc₂).fstPairing m n =
      φ (BalancedTensorProduct.tmul ℤ S m n) := by rfl

omit [SMulCommClass R Sᵐᵒᵖ M] [SMulCommClass S Rᵐᵒᵖ N] in
/-- Evaluation of `sndPairing` for `ofTensorMaps`. -/
@[simp, grind =]
theorem ofTensorMaps_sndPairing
    (φ : BalancedTensorProduct ℤ S M N →+ R)
    (hφ_left : ∀ (r : R) (m : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S (r • m) n) =
        r * φ (BalancedTensorProduct.tmul ℤ S m n))
    (hφ_right : ∀ (r : R) (m : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S m (op r • n)) =
        φ (BalancedTensorProduct.tmul ℤ S m n) * r)
    (ψ : BalancedTensorProduct ℤ R N M →+ S)
    (hψ_left : ∀ (s : S) (n : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R (s • n) m) =
        s * ψ (BalancedTensorProduct.tmul ℤ R n m))
    (hψ_right : ∀ (s : S) (n : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R n (op s • m)) =
        ψ (BalancedTensorProduct.tmul ℤ R n m) * s)
    (hassoc₁ : ∀ (m m₁ : M) (n : N),
      φ (BalancedTensorProduct.tmul ℤ S m n) • m₁ =
        op (ψ (BalancedTensorProduct.tmul ℤ R n m₁)) • m)
    (hassoc₂ : ∀ (n n₁ : N) (m : M),
      ψ (BalancedTensorProduct.tmul ℤ R n m) • n₁ =
        op (φ (BalancedTensorProduct.tmul ℤ S m n₁)) • n)
    (n : N) (m : M) :
    (ofTensorMaps φ hφ_left hφ_right ψ hψ_left hψ_right hassoc₁ hassoc₂).sndPairing n m =
      ψ (BalancedTensorProduct.tmul ℤ R n m) := by rfl

/-- If the `2 × 2` formal matrix multiplication `Algebra.MoritaPairing.blockMul φ ψ` on
`R × M × N × S` is associative, then `φ` and `ψ` automatically satisfy all bimodule linearity,
balancing, and mixed associativity laws, forming a Morita pairing
`Algebra.MoritaPairing ℤ R S M N`. -/
def moritaContextOfBlockMulAssoc (φ : M →+ N →+ R) (ψ : N →+ M →+ S)
    (hassoc : ∀ x y z : R × M × N × S,
      Algebra.MoritaPairing.blockMul φ ψ (Algebra.MoritaPairing.blockMul φ ψ x y) z =
        Algebra.MoritaPairing.blockMul φ ψ x (Algebra.MoritaPairing.blockMul φ ψ y z)) :
    Algebra.MoritaPairing ℤ R S M N :=
  Algebra.MoritaPairing.ofBlockMulAssoc φ ψ hassoc

omit [SMulCommClass R Sᵐᵒᵖ M] [SMulCommClass S Rᵐᵒᵖ N] in
/-- Explicit mixed associativity relations `(mn)m₁ = m(nm₁)` and `(nm)n₁ = n(mn₁)` deduced
directly from associativity of `Algebra.MoritaPairing.blockMul φ ψ`. -/
theorem blockMul_assoc_mixed_assoc (φ : M →+ N →+ R) (ψ : N →+ M →+ S)
    (hassoc : ∀ x y z : R × M × N × S,
      Algebra.MoritaPairing.blockMul φ ψ (Algebra.MoritaPairing.blockMul φ ψ x y) z =
        Algebra.MoritaPairing.blockMul φ ψ x (Algebra.MoritaPairing.blockMul φ ψ y z)) :
    (∀ m m₁ : M, ∀ n : N, φ m n • m₁ = op (ψ n m₁) • m) ∧
      (∀ n n₁ : N, ∀ m : M, ψ n m • n₁ = op (φ m n₁) • n) :=
  ⟨fun m m₁ n ↦ (moritaContextOfBlockMulAssoc φ ψ hassoc).fstPairing_smul_eq_sndPairing m m₁ n,
    fun n n₁ m ↦ (moritaContextOfBlockMulAssoc φ ψ hassoc).sndPairing_smul_eq_fstPairing n n₁ m⟩

/-- Canonical non-unital corner injection `r ↦ diag(r, 0)` into a `2 × 2` Morita matrix ring
`C.MatrixRing`. -/
def cornerEmbedFst (C : Algebra.MoritaPairing ℤ R S M N) : R →ₙ+* C.MatrixRing where
  toFun r := ⟨r, 0, 0, 0⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

@[simp, grind =]
theorem cornerEmbedFst_apply (C : Algebra.MoritaPairing ℤ R S M N) (r : R) :
    cornerEmbedFst C r = ⟨r, 0, 0, 0⟩ := by rfl

end MoritaConstruction

section TriangularSpecializations

/-- Setting the bottom-left bimodule to `0` (`PUnit`) yields the upper-triangular formal matrix
ring `FormalTriangular R S M` without requiring pairings. -/
def upperTriangularOfMorita (R S M : Type*) [Ring R] [Ring S] [AddCommGroup M]
    [Module R M] [Module Sᵐᵒᵖ M] :
    (Algebra.MoritaPairing.ofTriangular ℤ R S M).MatrixRing ≃+* FormalTriangular R S M :=
  Algebra.MoritaPairing.triangularMatrixRingEquiv ℤ R S M

@[simp, grind =]
theorem upperTriangularOfMorita_apply {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module R M] [Module Sᵐᵒᵖ M] (x : (Algebra.MoritaPairing.ofTriangular ℤ R S M).MatrixRing) :
    upperTriangularOfMorita R S M x = ⟨x.tl, x.tr, x.br⟩ := by rfl

@[simp, grind =]
theorem upperTriangularOfMorita_symm_apply {R S M : Type*} [Ring R] [Ring S] [AddCommGroup M]
    [Module R M] [Module Sᵐᵒᵖ M] (y : FormalTriangular R S M) :
    (upperTriangularOfMorita R S M).symm y = ⟨y.fst, y.offDiag, PUnit.unit, y.snd⟩ := by rfl

/-- Setting the top-right bimodule to `0` (`PUnit`) yields the lower-triangular formal matrix ring
`(ofTriangular ℤ S R N).symm.MatrixRing`. -/
def lowerTriangularOfMorita (R S N : Type*) [Ring R] [Ring S] [AddCommGroup N]
    [Module S N] [Module Rᵐᵒᵖ N] :
    (Algebra.MoritaPairing.ofTriangular ℤ S R N).symm.MatrixRing ≃+* FormalTriangular S R N where
  toFun x := ⟨x.br, x.bl, x.tl⟩
  invFun y := ⟨y.snd, PUnit.unit, y.offDiag, y.fst⟩
  left_inv x := by ext <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext <;> simp [add_comm]
  map_add' _ _ := rfl

@[simp, grind =]
theorem lowerTriangularOfMorita_apply {R S N : Type*} [Ring R] [Ring S] [AddCommGroup N]
    [Module S N] [Module Rᵐᵒᵖ N]
    (x : (Algebra.MoritaPairing.ofTriangular ℤ S R N).symm.MatrixRing) :
    lowerTriangularOfMorita R S N x = ⟨x.br, x.bl, x.tl⟩ := by rfl

@[simp, grind =]
theorem lowerTriangularOfMorita_symm_apply {R S N : Type*} [Ring R] [Ring S] [AddCommGroup N]
    [Module S N] [Module Rᵐᵒᵖ N] (y : FormalTriangular S R N) :
    (lowerTriangularOfMorita R S N).symm y = ⟨y.snd, PUnit.unit, y.offDiag, y.fst⟩ := by rfl

end TriangularSpecializations

section UnitsAndInvolutions

/-- In an associative unital ring `R`, any left inverse `x` of `v` equals any right inverse `y` of
`v`, so two-sided inverses are unique. -/
theorem unit_unique_inv {R : Type*} [Ring R] {v x y : R}
    (hx : x * v = 1) (hy : v * y = 1) : x = y := by
  calc x = x * (v * y) := by rw [hy, mul_one]
    _ = (x * v) * y := (mul_assoc x v y).symm
    _ = y := by rw [hx, one_mul]

/-- An element `v` of a ring `R` is an involution (`Ring.IsInvolutionElem v`, `v ^ 2 = 1`) iff
`v * v = 1`; every involution is a unit whose inverse equals `v`, and both `1` and `-1` are
involutions. -/
theorem involution_one_and_neg_one (R : Type*) [Ring R] :
    (∀ v : R, Ring.IsInvolutionElem v ↔ v * v = 1) ∧
      Ring.IsInvolutionElem (1 : R) ∧ Ring.IsInvolutionElem (-1 : R) ∧
      (∀ v : R, Ring.IsInvolutionElem v →
        ∃ hu : IsUnit v, ((hu.unit⁻¹ : Rˣ) : R) = v) :=
  ⟨fun _ ↦ Ring.isInvolutionElem_iff_mul_self, Ring.isInvolutionElem_one,
    Ring.isInvolutionElem_neg_one, fun _ hv ↦ ⟨hv.isUnit, hv.val_unit_inv⟩⟩

end UnitsAndInvolutions

end Papers.arxiv_2610_04709
