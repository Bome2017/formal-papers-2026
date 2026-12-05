module

/- Source paper attribution (adapted work):
   Adapted from: George Henderson-Walshe (G. Henderson-Walshe), "The Buckyball Spectrum",
   arXiv:2609.03292v1 (2026-09-03), https://arxiv.org/abs/2609.03292v1.
   Copyright (c) 2026 George Henderson-Walshe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import PaperLib.RepresentationTheory.Rep.EquivariantEndomorphism
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Papers.arxiv_2609_03292.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Algebra.MonoidAlgebra.Basis

/-!
# Equivariant Endomorphisms of the Regular Representation and FTA Graph Operators

This module formalizes the identification of `G`-equivariant endomorphisms of the left regular
representation `k[G]` with multiplication in `k[G]` and the conjugation bridge from graph
adjacency and Hückel matrices under a free, transitive action by graph automorphisms (`f.t.a.`)
to equivariant endomorphisms in `(Representation.leftRegular R G).endSubalgebra`, following
George Henderson-Walshe, *The Buckyball Spectrum* (`arXiv:2609.03292`,
`buckyball_collated.tex`, Section 2 Equations (6)–(9) and
Section 3). All proofs use only standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2609_03292`:

- **Identification of `End_G(k[G])` with `k[G]` and `k[G]ᵐᵒᵖ`**:
  - `mulRight_mem_leftRegular_endSubalgebra`, `leftRegularEvalOne`, `leftRegularEvalOne_def`,
    `leftRegularEvalOne_one`, `leftRegularEvalOne_zero`, `leftRegularEvalOne_add`,
    `leftRegularEvalOne_neg`, `leftRegularEvalOne_sub`, `leftRegularEvalOne_smul`,
    `leftRegularEvalOne_algebraMap`, `leftRegular_endSubalgebra_apply_eq_mul_leftRegularEvalOne`,
    `leftRegular_endSubalgebra_coe_eq_mulRight`, `leftRegularEvalOne_mul`,
    `leftRegularEvalOne_pow`.
  - `leftRegularEndEquiv`, `leftRegularEndEquiv_def`, `leftRegularEndEquiv_apply`,
    `leftRegularEndEquiv_symm_apply`, `leftRegularEndEquiv_symm_apply_apply`.
  - `leftRegularEndAlgEquivOp`, `leftRegularEndAlgEquivOp_def`,
    `leftRegularEndAlgEquivOp_apply`, `leftRegularEndAlgEquivOp_symm_apply`,
    `leftRegularEndAlgEquivOp_symm_apply_apply`.
- **Characteristic polynomial of `M` vs. left multiplication by `v(M)`**:
  - `charpoly_mulRight_eq_charpoly_mulLeft`, `charpoly_endSubalgebra_eq_charpoly_mulLeft`.
- **FTA graph operator bridge to the regular representation**:
  - `ftaFunEquiv`, `ftaFunEquiv_def`, `ftaFunEquiv_apply`, `ftaFunEquiv_apply_smul`,
    `ftaFunEquiv_single`, `ftaFunEquiv_symm_single`, `coeff_ftaFunEquiv_symm`,
    `ftaFunEquiv_symm_apply`, `ftaFunEquiv_congr_graph`.
  - `ftaAdjEnd`, `coe_ftaAdjEnd`, `ftaAdjEnd_apply_single`, `ftaAdjEnd_apply_one`,
    `ftaAdjEnd_apply_eq_mul`, `leftRegularEvalOne_ftaAdjEnd`,
    `charpoly_ftaAdjEnd_eq_charpoly_matrix`.
  - `ftaHuckelEnd`, `ftaHuckelEnd_def`, `coe_ftaHuckelEnd`, `coe_ftaHuckelEnd_eq_conj`,
    `ftaHuckelEnd_apply_one`, `ftaHuckelEnd_apply_eq_mul`, `leftRegularEvalOne_ftaHuckelEnd`,
    `charpoly_ftaHuckelEnd_eq_charpoly_matrix`.
  - `ftaTwoBondHuckelEnd`, `ftaTwoBondHuckelEnd_def`, `coe_ftaTwoBondHuckelEnd`,
    `coe_ftaTwoBondHuckelEnd_eq_conj`, `ftaTwoBondHuckelEnd_apply_one`,
    `ftaTwoBondHuckelEnd_apply_eq_mul`, `leftRegularEvalOne_ftaTwoBondHuckelEnd`,
    `charpoly_ftaTwoBondHuckelEnd_eq_charpoly_matrix`.

## Source correspondence

Corresponds to `buckyball_collated.tex`:
- Section 2 (`lines 150–162`, Equations (6)–(9)): conjugation of adjacency and Hückel operators
  to `G`-equivariant endomorphisms of `k[G]` via `ftaFunEquiv`, `ftaAdjEnd`, `ftaHuckelEnd`,
  `ftaTwoBondHuckelEnd`, and characteristic polynomial preservation.
- Section 3 (`lines 178–195`): evaluation at the identity `leftRegularEvalOne`, linear and
  opposite-algebra isomorphisms `leftRegularEndEquiv` and `leftRegularEndAlgEquivOp`, and
  characteristic polynomial equality `charpoly_mulRight_eq_charpoly_mulLeft`,
  `charpoly_endSubalgebra_eq_charpoly_mulLeft`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03292

open SimpleGraph Matrix Representation MonoidAlgebra
open scoped BigOperators Matrix Polynomial

/-! ### 1. Identification of `End_G(k[G])` with `k[G]` and `k[G]ᵐᵒᵖ` -/

section LeftRegularEnd

variable {k G : Type*} [CommRing k] [Monoid G]

private lemma leftRegular_apply_eq_single_mul (g : G) (y : MonoidAlgebra k G) :
    Representation.leftRegular k G g y = MonoidAlgebra.single g 1 * y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, mul_add]
  | single h r => simp [smul_eq_mul]

/-- Right multiplication by any element `y : MonoidAlgebra k G` is `G`-equivariant for the left
regular representation. -/
theorem mulRight_mem_leftRegular_endSubalgebra (y : MonoidAlgebra k G) :
    LinearMap.mulRight k y ∈ (Representation.leftRegular k G).endSubalgebra := by
  rw [Representation.mem_endSubalgebra_iff]
  intro g
  refine LinearMap.ext fun x ↦ ?_
  simp [leftRegular_apply_eq_single_mul, mul_assoc]

/-- Evaluation at the multiplicative identity `1 : MonoidAlgebra k G` of a `G`-equivariant
endomorphism of the left regular representation `Representation.leftRegular k G`. -/
noncomputable def leftRegularEvalOne
    (M : (Representation.leftRegular k G).endSubalgebra) : MonoidAlgebra k G :=
  M.1 1

/-- Definitional expansion of `leftRegularEvalOne`. -/
theorem leftRegularEvalOne_def (M : (Representation.leftRegular k G).endSubalgebra) :
    leftRegularEvalOne M = M.1 1 := by
  rfl

/-- `leftRegularEvalOne` sends the identity endomorphism `1` to `1`. -/
@[simp]
theorem leftRegularEvalOne_one :
    leftRegularEvalOne (1 : (Representation.leftRegular k G).endSubalgebra) = 1 := by
  simp [leftRegularEvalOne_def]

/-- `leftRegularEvalOne` sends `0` to `0`. -/
@[simp]
theorem leftRegularEvalOne_zero :
    leftRegularEvalOne (0 : (Representation.leftRegular k G).endSubalgebra) = 0 := by
  simp [leftRegularEvalOne_def]

/-- `leftRegularEvalOne` is additive. -/
@[simp]
theorem leftRegularEvalOne_add (M N : (Representation.leftRegular k G).endSubalgebra) :
    leftRegularEvalOne (M + N) = leftRegularEvalOne M + leftRegularEvalOne N := by
  simp [leftRegularEvalOne_def]

/-- `leftRegularEvalOne` preserves negation. -/
@[simp]
theorem leftRegularEvalOne_neg (M : (Representation.leftRegular k G).endSubalgebra) :
    leftRegularEvalOne (-M) = -leftRegularEvalOne M := by
  simp [leftRegularEvalOne_def]

/-- `leftRegularEvalOne` preserves subtraction. -/
@[simp]
theorem leftRegularEvalOne_sub (M N : (Representation.leftRegular k G).endSubalgebra) :
    leftRegularEvalOne (M - N) = leftRegularEvalOne M - leftRegularEvalOne N := by
  simp [leftRegularEvalOne_def]

/-- `leftRegularEvalOne` is `k`-homogeneous. -/
@[simp]
theorem leftRegularEvalOne_smul (c : k) (M : (Representation.leftRegular k G).endSubalgebra) :
    leftRegularEvalOne (c • M) = c • leftRegularEvalOne M := by
  simp [leftRegularEvalOne_def]

/-- `leftRegularEvalOne` preserves scalar elements `algebraMap k _ c`. -/
@[simp]
theorem leftRegularEvalOne_algebraMap (c : k) :
    leftRegularEvalOne (algebraMap k (Representation.leftRegular k G).endSubalgebra c) =
      algebraMap k (MonoidAlgebra k G) c := by
  rw [leftRegularEvalOne_def, Representation.coe_algebraMap_endSubalgebra_apply,
    Algebra.algebraMap_eq_smul_one]

/-- Every `G`-equivariant endomorphism `M` of the left regular representation acts as right
multiplication by `M(1) = leftRegularEvalOne M`. -/
theorem leftRegular_endSubalgebra_apply_eq_mul_leftRegularEvalOne
    (M : (Representation.leftRegular k G).endSubalgebra) (x : MonoidAlgebra k G) :
    (M : Module.End k (MonoidAlgebra k G)) x = x * leftRegularEvalOne M := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, add_mul]
  | single g r =>
    have hcomm := LinearMap.congr_fun ((Representation.mem_endSubalgebra_iff.mp M.2) g) 1
    have h1 : Representation.leftRegular k G g 1 = MonoidAlgebra.single g (1 : k) := by
      simp [leftRegular_apply_eq_single_mul]
    have h2 : M.1 (MonoidAlgebra.single g (1 : k)) =
        MonoidAlgebra.single g (1 : k) * leftRegularEvalOne M := by
      calc M.1 (MonoidAlgebra.single g (1 : k))
          = M.1 (Representation.leftRegular k G g 1) := by rw [h1]
        _ = Representation.leftRegular k G g (M.1 1) := hcomm
        _ = MonoidAlgebra.single g (1 : k) * leftRegularEvalOne M := by
            rw [leftRegular_apply_eq_single_mul, leftRegularEvalOne_def]
    have hsmul : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : k) := by
      simp
    rw [hsmul, map_smul, h2, smul_mul_assoc]

/-- Coercion of `M : (Representation.leftRegular k G).endSubalgebra` to a linear endomorphism
equals `LinearMap.mulRight k (leftRegularEvalOne M)`. -/
theorem leftRegular_endSubalgebra_coe_eq_mulRight
    (M : (Representation.leftRegular k G).endSubalgebra) :
    (M : Module.End k (MonoidAlgebra k G)) = LinearMap.mulRight k (leftRegularEvalOne M) :=
  LinearMap.ext (leftRegular_endSubalgebra_apply_eq_mul_leftRegularEvalOne M)

/-- Composition of equivariant endomorphisms corresponds to opposite multiplication under
`leftRegularEvalOne`. -/
@[simp]
theorem leftRegularEvalOne_mul (M N : (Representation.leftRegular k G).endSubalgebra) :
    leftRegularEvalOne (M * N) = leftRegularEvalOne N * leftRegularEvalOne M := by
  change M.1 (N.1 1) = leftRegularEvalOne N * leftRegularEvalOne M
  rw [leftRegular_endSubalgebra_apply_eq_mul_leftRegularEvalOne M,
    leftRegularEvalOne_def, leftRegularEvalOne_def]

/-- Powers of equivariant endomorphisms correspond to powers of `leftRegularEvalOne`. -/
@[simp]
theorem leftRegularEvalOne_pow (M : (Representation.leftRegular k G).endSubalgebra) (n : ℕ) :
    leftRegularEvalOne (M ^ n) = leftRegularEvalOne M ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, leftRegularEvalOne_mul, ih, pow_succ']

/-- Canonical `k`-linear isomorphism between `(Representation.leftRegular k G).endSubalgebra` and
`MonoidAlgebra k G`, sending `M` to `M(1)`. -/
noncomputable def leftRegularEndEquiv :
    (Representation.leftRegular k G).endSubalgebra ≃ₗ[k] MonoidAlgebra k G where
  toFun := leftRegularEvalOne
  invFun y := ⟨LinearMap.mulRight k y, mulRight_mem_leftRegular_endSubalgebra y⟩
  left_inv M := Subtype.ext (leftRegular_endSubalgebra_coe_eq_mulRight M).symm
  right_inv y := by simp [leftRegularEvalOne_def]
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Definitional expansion of `leftRegularEndEquiv`. -/
theorem leftRegularEndEquiv_def :
    (leftRegularEndEquiv (k := k) (G := G) :
      (Representation.leftRegular k G).endSubalgebra → MonoidAlgebra k G) =
      leftRegularEvalOne := by
  rfl

/-- Evaluation of `leftRegularEndEquiv`. -/
@[simp]
theorem leftRegularEndEquiv_apply (M : (Representation.leftRegular k G).endSubalgebra) :
    leftRegularEndEquiv M = leftRegularEvalOne M := by
  rfl

/-- Underlying endomorphism of `leftRegularEndEquiv.symm y`. -/
@[simp]
theorem leftRegularEndEquiv_symm_apply (y : MonoidAlgebra k G) :
    ((leftRegularEndEquiv (k := k) (G := G)).symm y : Module.End k (MonoidAlgebra k G)) =
      LinearMap.mulRight k y := by
  rfl

/-- Pointwise evaluation of `leftRegularEndEquiv.symm y`. -/
theorem leftRegularEndEquiv_symm_apply_apply (y x : MonoidAlgebra k G) :
    ((leftRegularEndEquiv (k := k) (G := G)).symm y : Module.End k (MonoidAlgebra k G)) x =
      x * y := by
  rfl

/-- Canonical `k`-algebra isomorphism between `(Representation.leftRegular k G).endSubalgebra` and
`(MonoidAlgebra k G)ᵐᵒᵖ`, sending `M` to `MulOpposite.op (M 1)`. -/
noncomputable def leftRegularEndAlgEquivOp :
    (Representation.leftRegular k G).endSubalgebra ≃ₐ[k] (MonoidAlgebra k G)ᵐᵒᵖ where
  toFun M := MulOpposite.op (leftRegularEvalOne M)
  invFun y := ⟨LinearMap.mulRight k y.unop, mulRight_mem_leftRegular_endSubalgebra y.unop⟩
  left_inv M := Subtype.ext (leftRegular_endSubalgebra_coe_eq_mulRight M).symm
  right_inv y := MulOpposite.unop_injective (by simp [leftRegularEvalOne_def])
  map_mul' M N := by simp
  map_add' _ _ := by simp
  commutes' c := by
    rw [leftRegularEvalOne_algebraMap, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one]

/-- Definitional expansion of `leftRegularEndAlgEquivOp`. -/
theorem leftRegularEndAlgEquivOp_def :
    (leftRegularEndAlgEquivOp (k := k) (G := G) :
      (Representation.leftRegular k G).endSubalgebra → (MonoidAlgebra k G)ᵐᵒᵖ) =
      fun M ↦ MulOpposite.op (leftRegularEvalOne M) := by
  rfl

/-- Evaluation of `leftRegularEndAlgEquivOp`. -/
@[simp]
theorem leftRegularEndAlgEquivOp_apply (M : (Representation.leftRegular k G).endSubalgebra) :
    leftRegularEndAlgEquivOp M = MulOpposite.op (leftRegularEvalOne M) := by
  rfl

/-- Underlying endomorphism of `leftRegularEndAlgEquivOp.symm y`. -/
@[simp]
theorem leftRegularEndAlgEquivOp_symm_apply (y : (MonoidAlgebra k G)ᵐᵒᵖ) :
    ((leftRegularEndAlgEquivOp (k := k) (G := G)).symm y : Module.End k (MonoidAlgebra k G)) =
      LinearMap.mulRight k y.unop := by
  rfl

/-- Pointwise evaluation of `leftRegularEndAlgEquivOp.symm y`. -/
theorem leftRegularEndAlgEquivOp_symm_apply_apply (y : (MonoidAlgebra k G)ᵐᵒᵖ)
    (x : MonoidAlgebra k G) :
    ((leftRegularEndAlgEquivOp (k := k) (G := G)).symm y : Module.End k (MonoidAlgebra k G)) x =
      x * y.unop := by
  rfl

end LeftRegularEnd

/-! ### 2. Characteristic Polynomial of `M` vs. Left Multiplication by `v(M)` -/

section Charpoly

variable {k G : Type*} [CommRing k] [Group G] [Finite G]

/-- In a finite group algebra, right multiplication and left multiplication by any element `x` have
the same characteristic polynomial: in the standard basis `e_g` and the inverted basis `e_{g⁻¹}`,
their matrices are transposes of each other. -/
theorem charpoly_mulRight_eq_charpoly_mulLeft (x : MonoidAlgebra k G) :
    (LinearMap.mulRight k x).charpoly = (LinearMap.mulLeft k x).charpoly := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let b := MonoidAlgebra.basis G k
  let b' := b.reindex (Equiv.inv G)
  have hmat :
      LinearMap.toMatrix b b (LinearMap.mulRight k x) =
        (LinearMap.toMatrix b' b' (LinearMap.mulLeft k x))ᵀ := by
    ext i j
    simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply, b, b', Module.Basis.reindex_apply,
      Module.Basis.repr_reindex_apply, Equiv.inv_symm, Equiv.inv_apply, MonoidAlgebra.basis_apply,
      MonoidAlgebra.basis_repr, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    simp [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply]
  rw [← LinearMap.charpoly_toMatrix (LinearMap.mulRight k x) b, hmat, Matrix.charpoly_transpose,
    LinearMap.charpoly_toMatrix]

/-- The characteristic polynomial of a `G`-equivariant endomorphism `M` of the left regular
representation equals the characteristic polynomial of left multiplication by `M(1)` on `k[G]`. -/
theorem charpoly_endSubalgebra_eq_charpoly_mulLeft
    (M : (Representation.leftRegular k G).endSubalgebra) :
    (M.1).charpoly = (LinearMap.mulLeft k (leftRegularEvalOne M)).charpoly := by
  rw [leftRegular_endSubalgebra_coe_eq_mulRight M, charpoly_mulRight_eq_charpoly_mulLeft]

end Charpoly

/-! ### 3. Adjacency and Hückel Operators on the Group Algebra -/

section RegularBridge

/-- Linear equivalence identifying `MonoidAlgebra R G` with `V → R` via the basepoint
bijection `IsFTAAction.basepointEquiv G X v₀`. -/
noncomputable def ftaFunEquiv (R G : Type*) {V : Type*} [Semiring R] [Group G] [Finite G]
    (X : SimpleGraph V) [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    MonoidAlgebra R G ≃ₗ[R] (V → R) :=
  (MonoidAlgebra.coeffLinearEquiv R).trans
    ((Finsupp.linearEquivFunOnFinite R R G).trans
      (LinearEquiv.funCongrLeft R R (IsFTAAction.basepointEquiv G X v₀).symm))

/-- Definitional expansion of `ftaFunEquiv`. -/
theorem ftaFunEquiv_def (R G : Type*) {V : Type*} [Semiring R] [Group G] [Finite G]
    (X : SimpleGraph V) [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    ftaFunEquiv R G X v₀ =
      (MonoidAlgebra.coeffLinearEquiv R).trans
        ((Finsupp.linearEquivFunOnFinite R R G).trans
          (LinearEquiv.funCongrLeft R R (IsFTAAction.basepointEquiv G X v₀).symm)) := by
  rfl

@[simp]
theorem ftaFunEquiv_apply {R G V : Type*} [Semiring R] [Group G] [Finite G]
    (X : SimpleGraph V) [MulAction G V] [IsFTAAction G X] (v₀ : V)
    (x : MonoidAlgebra R G) (v : V) :
    ftaFunEquiv R G X v₀ x v = x.coeff ((IsFTAAction.basepointEquiv G X v₀).symm v) := by
  rfl

/-- Evaluating `ftaFunEquiv R G X v₀ x` at `g • v₀` recovers the `g`-coefficient of `x`. -/
theorem ftaFunEquiv_apply_smul {R G V : Type*} [Semiring R] [Group G] [Finite G]
    (X : SimpleGraph V) [MulAction G V] [IsFTAAction G X] (v₀ : V)
    (x : MonoidAlgebra R G) (g : G) :
    ftaFunEquiv R G X v₀ x (g • v₀) = x.coeff g := by
  simp

@[simp]
theorem ftaFunEquiv_single {R G V : Type*} [Semiring R] [Group G] [Finite G] [DecidableEq V]
    (X : SimpleGraph V) [MulAction G V] [IsFTAAction G X] (v₀ : V) (g : G) (r : R) :
    ftaFunEquiv R G X v₀ (MonoidAlgebra.single g r) = Pi.single (g • v₀) r := by
  classical
  ext v
  simp only [ftaFunEquiv_apply, MonoidAlgebra.coeff_single, Pi.single_apply]
  by_cases hv : v = g • v₀
  · subst hv; simp
  · have hg : g ≠ (IsFTAAction.basepointEquiv G X v₀).symm v := fun h ↦ hv <| by
      simpa [← h] using (IsFTAAction.basepointEquiv_symm_apply_smul G X v₀ v).symm
    simp [hv, hg]

@[simp]
theorem ftaFunEquiv_symm_single {R G V : Type*} [Semiring R] [Group G] [Finite G] [DecidableEq V]
    (X : SimpleGraph V) [MulAction G V] [IsFTAAction G X] (v₀ : V) (g : G) (r : R) :
    (ftaFunEquiv R G X v₀).symm (Pi.single (g • v₀) r) = MonoidAlgebra.single g r := by
  apply (ftaFunEquiv R G X v₀).injective
  simp

@[simp]
theorem coeff_ftaFunEquiv_symm {R G V : Type*} [Semiring R] [Group G] [Finite G]
    (X : SimpleGraph V) [MulAction G V] [IsFTAAction G X] (v₀ : V) (f : V → R) (g : G) :
    ((ftaFunEquiv R G X v₀).symm f).coeff g = f (g • v₀) := by
  have h := congrFun ((ftaFunEquiv R G X v₀).apply_symm_apply f) (g • v₀)
  rwa [ftaFunEquiv_apply_smul] at h

/-- Expanding `(ftaFunEquiv R G X v₀).symm f` as a finite sum in `MonoidAlgebra R G`. -/
theorem ftaFunEquiv_symm_apply {R G V : Type*} [Semiring R] [Group G] [Fintype G]
    (X : SimpleGraph V) [MulAction G V] [IsFTAAction G X] (v₀ : V) (f : V → R) :
    (ftaFunEquiv R G X v₀).symm f = ∑ g : G, MonoidAlgebra.single g (f (g • v₀)) := by
  classical
  ext h
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- `ftaFunEquiv` depends only on the group action and basepoint, not on the graph `X`. -/
theorem ftaFunEquiv_congr_graph (R G : Type*) {V : Type*} [Semiring R] [Group G] [Finite G]
    (X₁ X₂ : SimpleGraph V) [MulAction G V] [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    ftaFunEquiv R G X₁ v₀ = ftaFunEquiv R G X₂ v₀ := by
  ext x v
  simp only [ftaFunEquiv_apply]
  have heq : IsFTAAction.basepointEquiv G X₁ v₀ = IsFTAAction.basepointEquiv G X₂ v₀ :=
    Equiv.ext fun _ ↦ by simp only [IsFTAAction.basepointEquiv_apply]
  rw [heq]

private theorem ftaAdjEnd_apply_single_aux (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) (g : G) :
    ((ftaFunEquiv R G X v₀).symm.conj (X.adjMatrix R).toLin') (MonoidAlgebra.single g 1) =
      ∑ h : G with X.Adj (g • v₀) (h • v₀), MonoidAlgebra.single h 1 := by
  classical
  ext h'
  simp [LinearEquiv.conj_apply_apply, adj_comm, MonoidAlgebra.coeff_sum, Finsupp.single_apply,
    Finset.sum_ite_eq']

/-- The adjacency operator on `MonoidAlgebra R G` obtained by conjugating `(X.adjMatrix R).toLin'`
through `ftaFunEquiv R G X v₀`, bundled as an element of
`(Representation.leftRegular R G).endSubalgebra`. -/
noncomputable def ftaAdjEnd (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (Representation.leftRegular R G).endSubalgebra :=
  ⟨(ftaFunEquiv R G X v₀).symm.conj (X.adjMatrix R).toLin',
    Representation.mem_endSubalgebra_iff.mpr fun k ↦ LinearMap.ext fun x ↦ by
      induction x using MonoidAlgebra.induction_on with
      | of g =>
        simp only [LinearMap.comp_apply, MonoidAlgebra.of_apply, Representation.ofMulAction_single,
          smul_eq_mul, ftaAdjEnd_apply_single_aux, map_sum, Finset.sum_filter]
        refine (Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun h ↦ ?_).symm
        change ((Representation.leftRegular R G) k)
            (if X.Adj (g • v₀) (h • v₀) then MonoidAlgebra.single h 1 else 0) =
          if X.Adj ((k * g) • v₀) ((k * h) • v₀) then MonoidAlgebra.single (k * h) 1 else 0
        simp only [mul_smul, IsFTAAction.map_adj_iff]
        split_ifs <;> simp
      | add a b ha hb => simp only [LinearMap.comp_apply, map_add] at ha hb ⊢; rw [ha, hb]
      | smul c a ha => simp only [LinearMap.comp_apply, map_smul] at ha ⊢; rw [ha]⟩

/-- Coercion of `ftaAdjEnd` to `Module.End R (MonoidAlgebra R G)`. -/
theorem coe_ftaAdjEnd (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (ftaAdjEnd R G X v₀ : Module.End R (MonoidAlgebra R G)) =
      (ftaFunEquiv R G X v₀).symm.conj (X.adjMatrix R).toLin' := by
  rfl

/-- Action of `ftaAdjEnd` on the basis vector `MonoidAlgebra.single g 1`. -/
theorem ftaAdjEnd_apply_single (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) (g : G) :
    (ftaAdjEnd R G X v₀ : Module.End R (MonoidAlgebra R G)) (MonoidAlgebra.single g 1) =
      ∑ h : G with X.Adj (g • v₀) (h • v₀), MonoidAlgebra.single h 1 :=
  ftaAdjEnd_apply_single_aux R G X v₀ g

/-- Evaluation of `ftaAdjEnd` at the identity `1 : MonoidAlgebra R G` equals the sum over the
generating set `ftaGenSet G X v₀`. -/
theorem ftaAdjEnd_apply_one (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (ftaAdjEnd R G X v₀ : Module.End R (MonoidAlgebra R G)) (1 : MonoidAlgebra R G) =
      ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet G X v₀), MonoidAlgebra.single h 1 := by
  rw [MonoidAlgebra.one_def, ftaAdjEnd_apply_single]
  refine Finset.sum_congr (Finset.filter_congr fun h _ ↦ ?_) fun _ _ ↦ rfl
  simp [one_smul, mem_ftaGenSet_iff]

/-- Evaluation of `leftRegularEvalOne` on `ftaAdjEnd` equals the sum over `ftaGenSet G X v₀`. -/
theorem leftRegularEvalOne_ftaAdjEnd (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    leftRegularEvalOne (ftaAdjEnd R G X v₀) =
      ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet G X v₀), MonoidAlgebra.single h 1 :=
  ftaAdjEnd_apply_one R G X v₀

/-- `ftaAdjEnd` acts on `MonoidAlgebra R G` as right multiplication by its value at `1`. -/
theorem ftaAdjEnd_apply_eq_mul (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) (x : MonoidAlgebra R G) :
    (ftaAdjEnd R G X v₀ : Module.End R (MonoidAlgebra R G)) x =
      x * (ftaAdjEnd R G X v₀ : Module.End R (MonoidAlgebra R G)) 1 := by
  rw [leftRegular_endSubalgebra_apply_eq_mul_leftRegularEvalOne, leftRegularEvalOne_def]

/-- Characteristic polynomial equality between `ftaAdjEnd` and `X.adjMatrix R`. -/
theorem charpoly_ftaAdjEnd_eq_charpoly_matrix (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (ftaAdjEnd R G X v₀ : Module.End R (MonoidAlgebra R G)).charpoly =
      (X.adjMatrix R).charpoly := by
  rw [coe_ftaAdjEnd, LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']

/-- The Hückel operator `α • 1 + β • ftaAdjEnd R G X v₀` in
`(Representation.leftRegular R G).endSubalgebra`. -/
noncomputable def ftaHuckelEnd (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (Representation.leftRegular R G).endSubalgebra :=
  α • 1 + β • ftaAdjEnd R G X v₀

/-- Definitional expansion of `ftaHuckelEnd`. -/
theorem ftaHuckelEnd_def (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    ftaHuckelEnd R G α β X v₀ = α • 1 + β • ftaAdjEnd R G X v₀ := by
  rfl

/-- Coercion of `ftaHuckelEnd` to `Module.End R (MonoidAlgebra R G)`. -/
theorem coe_ftaHuckelEnd (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (ftaHuckelEnd R G α β X v₀ : Module.End R (MonoidAlgebra R G)) =
      α • 1 + β • (ftaAdjEnd R G X v₀ : Module.End R (MonoidAlgebra R G)) := by
  rfl

/-- `ftaHuckelEnd` is the conjugate of `(huckelMatrix α β X).toLin'` along
`ftaFunEquiv R G X v₀`. -/
theorem coe_ftaHuckelEnd_eq_conj (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (ftaHuckelEnd R G α β X v₀ : Module.End R (MonoidAlgebra R G)) =
      (ftaFunEquiv R G X v₀).symm.conj (huckelMatrix α β X).toLin' := by
  simp only [coe_ftaHuckelEnd, coe_ftaAdjEnd, huckelMatrix_def, map_add, map_smul,
    Matrix.toLin'_one, LinearEquiv.conj_id, Module.End.one_eq_id]

/-- Evaluation of `ftaHuckelEnd` at `1 : MonoidAlgebra R G`. -/
theorem ftaHuckelEnd_apply_one (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (ftaHuckelEnd R G α β X v₀ : Module.End R (MonoidAlgebra R G)) (1 : MonoidAlgebra R G) =
      α • (1 : MonoidAlgebra R G) +
        β • ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet G X v₀), MonoidAlgebra.single h 1 := by
  simp [coe_ftaHuckelEnd, ftaAdjEnd_apply_one]

/-- Evaluation of `leftRegularEvalOne` on `ftaHuckelEnd`. -/
theorem leftRegularEvalOne_ftaHuckelEnd (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    leftRegularEvalOne (ftaHuckelEnd R G α β X v₀) =
      α • (1 : MonoidAlgebra R G) +
        β • ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet G X v₀), MonoidAlgebra.single h 1 :=
  ftaHuckelEnd_apply_one R G α β X v₀

/-- `ftaHuckelEnd` acts on `MonoidAlgebra R G` as right multiplication by its value at `1`. -/
theorem ftaHuckelEnd_apply_eq_mul (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) (x : MonoidAlgebra R G) :
    (ftaHuckelEnd R G α β X v₀ : Module.End R (MonoidAlgebra R G)) x =
      x * (ftaHuckelEnd R G α β X v₀ : Module.End R (MonoidAlgebra R G)) 1 := by
  rw [leftRegular_endSubalgebra_apply_eq_mul_leftRegularEvalOne, leftRegularEvalOne_def]

/-- Characteristic polynomial equality between `ftaHuckelEnd` and `huckelMatrix α β X`. -/
theorem charpoly_ftaHuckelEnd_eq_charpoly_matrix (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (α β : R) (X : SimpleGraph V) [DecidableRel X.Adj]
    [MulAction G V] [IsFTAAction G X] (v₀ : V) :
    (ftaHuckelEnd R G α β X v₀ : Module.End R (MonoidAlgebra R G)).charpoly =
      (huckelMatrix α β X).charpoly := by
  rw [coe_ftaHuckelEnd_eq_conj, LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']

/-- The two-bond Hückel operator `α • 1 + β • ftaAdjEnd R G X₁ v₀ + γ • ftaAdjEnd R G X₂ v₀` in
`(Representation.leftRegular R G).endSubalgebra`. -/
noncomputable def ftaTwoBondHuckelEnd (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (α β γ : R)
    (X₁ X₂ : SimpleGraph V) [DecidableRel X₁.Adj] [DecidableRel X₂.Adj]
    [MulAction G V] [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    (Representation.leftRegular R G).endSubalgebra :=
  α • 1 + β • ftaAdjEnd R G X₁ v₀ + γ • ftaAdjEnd R G X₂ v₀

/-- Definitional expansion of `ftaTwoBondHuckelEnd`. -/
theorem ftaTwoBondHuckelEnd_def (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] [MulAction G V]
    [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    ftaTwoBondHuckelEnd R G α β γ X₁ X₂ v₀ =
      α • 1 + β • ftaAdjEnd R G X₁ v₀ + γ • ftaAdjEnd R G X₂ v₀ := by
  rfl

/-- Coercion of `ftaTwoBondHuckelEnd` to `Module.End R (MonoidAlgebra R G)`. -/
theorem coe_ftaTwoBondHuckelEnd (R G : Type*) {V : Type*} [CommRing R] [Group G] [Fintype G]
    [Fintype V] [DecidableEq V] (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] [MulAction G V]
    [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    (ftaTwoBondHuckelEnd R G α β γ X₁ X₂ v₀ : Module.End R (MonoidAlgebra R G)) =
      α • 1 + β • (ftaAdjEnd R G X₁ v₀ : Module.End R (MonoidAlgebra R G)) +
        γ • (ftaAdjEnd R G X₂ v₀ : Module.End R (MonoidAlgebra R G)) := by
  rfl

/-- `ftaTwoBondHuckelEnd` is the conjugate of `(twoBondHuckelMatrix α β γ X₁ X₂).toLin'` along
`ftaFunEquiv R G X₁ v₀`. -/
theorem coe_ftaTwoBondHuckelEnd_eq_conj (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] [MulAction G V]
    [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    (ftaTwoBondHuckelEnd R G α β γ X₁ X₂ v₀ : Module.End R (MonoidAlgebra R G)) =
      (ftaFunEquiv R G X₁ v₀).symm.conj (twoBondHuckelMatrix α β γ X₁ X₂).toLin' := by
  simp only [coe_ftaTwoBondHuckelEnd, coe_ftaAdjEnd, ftaFunEquiv_congr_graph R G X₁ X₂ v₀,
    twoBondHuckelMatrix_def, map_add, map_smul, Matrix.toLin'_one, LinearEquiv.conj_id,
    Module.End.one_eq_id]

/-- Evaluation of `ftaTwoBondHuckelEnd` at `1 : MonoidAlgebra R G`. -/
theorem ftaTwoBondHuckelEnd_apply_one (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] [MulAction G V]
    [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    (ftaTwoBondHuckelEnd R G α β γ X₁ X₂ v₀ : Module.End R (MonoidAlgebra R G))
        (1 : MonoidAlgebra R G) =
      α • (1 : MonoidAlgebra R G) +
        β • ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet G X₁ v₀), MonoidAlgebra.single h 1 +
        γ • ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet G X₂ v₀), MonoidAlgebra.single h 1 := by
  simp [coe_ftaTwoBondHuckelEnd, ftaAdjEnd_apply_one]

/-- Evaluation of `leftRegularEvalOne` on `ftaTwoBondHuckelEnd`. -/
theorem leftRegularEvalOne_ftaTwoBondHuckelEnd (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] [MulAction G V]
    [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    leftRegularEvalOne (ftaTwoBondHuckelEnd R G α β γ X₁ X₂ v₀) =
      α • (1 : MonoidAlgebra R G) +
        β • ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet G X₁ v₀), MonoidAlgebra.single h 1 +
        γ • ∑ h ∈ Finset.univ.filter (· ∈ ftaGenSet G X₂ v₀), MonoidAlgebra.single h 1 :=
  ftaTwoBondHuckelEnd_apply_one R G α β γ X₁ X₂ v₀

/-- `ftaTwoBondHuckelEnd` acts on `MonoidAlgebra R G` as right multiplication by its value at
`1`. -/
theorem ftaTwoBondHuckelEnd_apply_eq_mul (R G : Type*) {V : Type*} [CommRing R] [Group G]
    [Fintype G] [Fintype V] [DecidableEq V] (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] [MulAction G V]
    [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) (x : MonoidAlgebra R G) :
    (ftaTwoBondHuckelEnd R G α β γ X₁ X₂ v₀ : Module.End R (MonoidAlgebra R G)) x =
      x * (ftaTwoBondHuckelEnd R G α β γ X₁ X₂ v₀ : Module.End R (MonoidAlgebra R G)) 1 := by
  rw [leftRegular_endSubalgebra_apply_eq_mul_leftRegularEvalOne, leftRegularEvalOne_def]

/-- Characteristic polynomial equality between `ftaTwoBondHuckelEnd` and
`twoBondHuckelMatrix α β γ X₁ X₂`. -/
theorem charpoly_ftaTwoBondHuckelEnd_eq_charpoly_matrix (R G : Type*) {V : Type*} [CommRing R]
    [Group G] [Fintype G] [Fintype V] [DecidableEq V] (α β γ : R) (X₁ X₂ : SimpleGraph V)
    [DecidableRel X₁.Adj] [DecidableRel X₂.Adj] [MulAction G V]
    [IsFTAAction G X₁] [IsFTAAction G X₂] (v₀ : V) :
    (ftaTwoBondHuckelEnd R G α β γ X₁ X₂ v₀ : Module.End R (MonoidAlgebra R G)).charpoly =
      (twoBondHuckelMatrix α β γ X₁ X₂).charpoly := by
  rw [coe_ftaTwoBondHuckelEnd_eq_conj, LinearEquiv.charpoly_conj, Matrix.charpoly_toLin']

end RegularBridge

end Papers.arxiv_2609_03292
