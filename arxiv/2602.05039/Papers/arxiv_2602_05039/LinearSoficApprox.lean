module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05039.Defs
public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Sofic Representations: Ultrapower Characterization and Amenable Existence

This module formalizes Section 3 of Benjamin Bachner, *Linear sofic representations of amenable
algebras* (`arXiv:2602.05039v3`):

1. **Induced ultrapower homomorphisms** (`inducedUltrapowerLinearMap`, `inducedUltrapowerMap`,
   `inducedUltrapowerAlgHom`): extends any sequence of `K`-linear maps
   `φ k : A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` to `(Filter.Germ (ω : Filter ℕ) K) ⊗[K] A`,
   proves that asymptotic homomorphisms induce `Filter.Germ (ω : Filter ℕ) K`-linear non-unital
   algebra homomorphisms into `Matrix.Ultraproduct ω n K`, and upgrades unital asymptotic
   homomorphisms to unital `Filter.Germ (ω : Filter ℕ) K`-algebra homomorphisms.
2. **Ultrapower characterization of linear sofic representations**
   (`isLinearSoficApprox_iff_ultrapower`, `isLinearSoficApprox_iff_of_adjoin_eq_top`): proves the
   equivalence between eventual `d`-approximations for every `d > 0` and maximal rank separation
   `(inducedUltrapowerMap ω hsub hω x).normRank = 1` on all nonzero `x ∈ K^ω ⊗_K A` along every
   strictly increasing subsequence, together with independence of the finite generating set `S`.
3. **Necessity of scalar extension to `K^ω ⊗_K A` over infinite fields** (`polyPointEvalAlgHom`,
   `not_isLinearSoficApprox_polyPointEval`, `exists_not_isLinearSoficApprox_of_infinite`):
   constructs the evaluation family `p ↦ p(α_k)` on `K[X]` into `Matrix (Fin 1) (Fin 1) K` along
   an injection `α : ℕ ↪ K`, proving that every nonzero `p ∈ K[X]` has normalized rank tending to
   `1` while `[α]_ω ⊗ₜ 1 - 1 ⊗ₜ X ≠ 0` lies in the kernel of `inducedUltrapowerAlgHom` and
   `(φ_k)` fails to be a `2`-approximation (whereas every `K`-linear map into `n × n` matrices is
   vacuously a `1`-approximation by `isDApprox_one`).
4. **Existence of linear sofic representations for amenable domains** (`exists_isDApprox`,
   `exists_isLinearSoficApprox`): proves that every amenable `K`-algebra without zero divisors
   admits a linear sofic representation with strictly positive matrix sizes.

All proofs rely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2602.05039».inducedUltrapowerLinearMap`,
  `Papers.«arxiv-2602.05039».inducedUltrapowerMap`,
  `Papers.«arxiv-2602.05039».inducedUltrapowerAlgHom`
- `Papers.«arxiv-2602.05039».isLinearSoficApprox_iff_ultrapower`,
  `Papers.«arxiv-2602.05039».isLinearSoficApprox_iff_of_adjoin_eq_top`
- `Papers.«arxiv-2602.05039».polyPointEvalAlgHom`, `Papers.«arxiv-2602.05039».isDApprox_one`,
  `Papers.«arxiv-2602.05039».isUnitalAsymptoticHom_polyPointEval`,
  `Papers.«arxiv-2602.05039».not_isLinearSoficApprox_polyPointEval`,
  `Papers.«arxiv-2602.05039».exists_not_isLinearSoficApprox_of_infinite`,
  `Papers.«arxiv-2602.05039».polyPointEval_text_elem_ne_zero`
- `Papers.«arxiv-2602.05039».exists_isDApprox`,
  `Papers.«arxiv-2602.05039».exists_isLinearSoficApprox`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- Section 3 (`\label{sec:LSA}`, lines 350–377): `inducedUltrapowerLinearMap`,
  `inducedUltrapowerMap`, `inducedUltrapowerAlgHom`.
- Section 3 (`\label{prop:Eq_LSA}`, lines 390–454): `isLinearSoficApprox_iff_ultrapower`,
  `isLinearSoficApprox_iff_of_adjoin_eq_top`.
- Section 3 (Remark, lines 455–457): `polyPointEvalAlgHom`, `isDApprox_one`,
  `not_isLinearSoficApprox_polyPointEval`, `exists_not_isLinearSoficApprox_of_infinite`,
  `polyPointEval_text_elem_ne_zero`.
- Section 3 (`\label{prop:exist}`, lines 462–501): `exists_isDApprox`,
  `exists_isLinearSoficApprox`.

## Formalization notes

- In the proof of Proposition (`\label{prop:exist}`, line 493), `m_x⁻¹(W) ∩ W` has dimension
  `dim(W)` when `x = 0 ∈ S^{2d}` whereas `W ∩ 0 · W = 0`; `exists_isDApprox` handles `x = 0`
  directly before using `m_x` injectivity for `x ≠ 0`.
- In the Remark at line 456, `φ_k(X) = α_k` into `M_1(K)` is vacuously a `1`-approximation since
  `1 - 1 / 1 = 0` (`isDApprox_one`); instead it fails to be a `2`-approximation of
  `(K[X], {1, X})` at every index `k` (`not_isLinearSoficApprox_polyPointEval`). Moreover,
  `[α]_ω ⊗ₜ X - 1 ⊗ₜ 1` maps to `[α^2 - 1]_ω` with `normRank = 1`
  (`polyPointEval_text_elem_ne_zero`), whereas the nonzero kernel element in `K^ω ⊗_K K[X]` is
  `[α]_ω ⊗ₜ 1 - 1 ⊗ₜ X`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix
open scoped TensorProduct Polynomial

/-! ### 1. Induced Ultrapower Homomorphisms on `K^ω ⊗_K A` -/

section InducedUltrapowerMap

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Coordinatewise `K`-linear map `A →ₗ[K] Matrix.Ultraproduct ω n K` sending `a` to
`Matrix.Ultraproduct.mk (fun k ↦ φ k a)`. -/
noncomputable def seqToUltraproductLinearMap (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    A →ₗ[K] Matrix.Ultraproduct ω n K where
  toFun a := Matrix.Ultraproduct.mk (fun k ↦ φ k a)
  map_add' a b := by
    rw [show (fun k ↦ φ k (a + b)) = (fun k ↦ φ k a) + fun k ↦ φ k b from
      funext fun k ↦ map_add (φ k) a b, map_add]
  map_smul' c a := by
    rw [RingHom.id_apply,
      show (fun k ↦ φ k (c • a)) = c • fun k ↦ φ k a from funext fun k ↦ map_smul (φ k) c a,
      Matrix.Ultraproduct.smul_mk]

/-- Evaluation of `seqToUltraproductLinearMap`. -/
@[simp, grind =]
theorem seqToUltraproductLinearMap_apply (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) (a : A) :
    seqToUltraproductLinearMap ω φ a = Matrix.Ultraproduct.mk (fun k ↦ φ k a) :=
  (rfl)

/-- The natural `K^ω`-linear map `(Filter.Germ (ω : Filter ℕ) K) ⊗[K] A →ₗ[Filter.Germ ω K]
Matrix.Ultraproduct ω n K` induced by a sequence of `K`-linear maps `φ k`. -/
noncomputable def inducedUltrapowerLinearMap (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    ((Filter.Germ (ω : Filter ℕ) K) ⊗[K] A) →ₗ[Filter.Germ (ω : Filter ℕ) K]
      Matrix.Ultraproduct ω n K :=
  (seqToUltraproductLinearMap ω φ).liftBaseChange (Filter.Germ (ω : Filter ℕ) K)

/-- Definitional unfolding of `inducedUltrapowerLinearMap`. -/
theorem inducedUltrapowerLinearMap_def (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    inducedUltrapowerLinearMap ω φ =
      (seqToUltraproductLinearMap ω φ).liftBaseChange (Filter.Germ (ω : Filter ℕ) K) :=
  (rfl)

/-- Evaluation of `inducedUltrapowerLinearMap` on pure tensors `c ⊗ₜ a`. -/
@[simp, grind =]
theorem inducedUltrapowerLinearMap_tmul (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K)
    (c : Filter.Germ (ω : Filter ℕ) K) (a : A) :
    inducedUltrapowerLinearMap ω φ (c ⊗ₜ[K] a) =
      c • Matrix.Ultraproduct.mk (fun k ↦ φ k a) :=
  (rfl)

/-- Evaluation of `inducedUltrapowerLinearMap` on `(f : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ a`. -/
@[grind =]
theorem inducedUltrapowerLinearMap_coe_tmul (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) (f : ℕ → K) (a : A) :
    inducedUltrapowerLinearMap ω φ ((f : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ[K] a) =
      Matrix.Ultraproduct.mk (fun k ↦ f k • φ k a) := by
  rw [inducedUltrapowerLinearMap_tmul, Matrix.Ultraproduct.coe_smul_mk]

/-- An asymptotic homomorphism preserves multiplication along any free ultrafilter `ω` after
passing to `Matrix.Ultraproduct ω n K`. -/
theorem IsAsymptoticHom.mk_mul_eq (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticHom n φ) (hω : ω.IsFree) (a b : A) :
    (Matrix.Ultraproduct.mk (fun k ↦ φ k (a * b)) : Matrix.Ultraproduct ω n K) =
      Matrix.Ultraproduct.mk (fun k ↦ φ k a) * Matrix.Ultraproduct.mk (fun k ↦ φ k b) := by
  rw [← map_mul Matrix.Ultraproduct.mk, Matrix.Ultraproduct.mk_eq_mk_iff]
  exact tendsto_nhds_unique (Matrix.Ultraproduct.tendsto_seqNormRank ω _)
    (((isAsymptoticHom_iff n φ).mp hφ a b).mono_left hω.le_atTop)

/-- Passing to a tending-to-top subsequence preserves `IsAsymptoticHom`. -/
theorem IsAsymptoticHom.comp_tendsto {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticHom n φ) {m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    IsAsymptoticHom (n ∘ m) (fun j ↦ φ (m j)) := by
  rw [isAsymptoticHom_iff] at hφ ⊢
  exact fun a b ↦ (hφ a b).comp hm

/-- Passing to a strictly increasing subsequence preserves `IsAsymptoticHom`. -/
theorem IsAsymptoticHom.comp_strictMono {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticHom n φ) {m : ℕ → ℕ} (hm : StrictMono m) :
    IsAsymptoticHom (n ∘ m) (fun j ↦ φ (m j)) :=
  hφ.comp_tendsto hm.tendsto_atTop

/-- If `φ` is an asymptotic homomorphism and `ω` is a free ultrafilter on `ℕ`, the induced map
into `Matrix.Ultraproduct ω n K` is a `Filter.Germ (ω : Filter ℕ) K`-linear non-unital algebra
homomorphism. -/
noncomputable def inducedUltrapowerMap (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticHom n φ) (hω : ω.IsFree) :
    ((Filter.Germ (ω : Filter ℕ) K) ⊗[K] A) →ₙₐ[Filter.Germ (ω : Filter ℕ) K]
      Matrix.Ultraproduct ω n K where
  toFun := inducedUltrapowerLinearMap ω φ
  map_smul' c x := (inducedUltrapowerLinearMap ω φ).map_smul c x
  map_zero' := (inducedUltrapowerLinearMap ω φ).map_zero
  map_add' x y := (inducedUltrapowerLinearMap ω φ).map_add x y
  map_mul' x y := by
    induction x using TensorProduct.inductionOn with
    | tmul c₁ a₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul c₂ a₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, inducedUltrapowerLinearMap_tmul,
          inducedUltrapowerLinearMap_tmul, inducedUltrapowerLinearMap_tmul,
          hφ.mk_mul_eq ω hω a₁ a₂, smul_mul_smul_comm]
      | add y₁ y₂ hy₁ hy₂ =>
        rw [mul_add, map_add, hy₁, hy₂, map_add, mul_add]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [add_mul, map_add, hx₁, hx₂, map_add, add_mul]

/-- Underlying function of `inducedUltrapowerMap` equals `inducedUltrapowerLinearMap`. -/
theorem coe_inducedUltrapowerMap (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticHom n φ) (hω : ω.IsFree) :
    ⇑(inducedUltrapowerMap ω hφ hω) = ⇑(inducedUltrapowerLinearMap ω φ) :=
  (rfl)

/-- Evaluation of `inducedUltrapowerMap` on pure tensors `c ⊗ₜ a`. -/
@[simp, grind =]
theorem inducedUltrapowerMap_tmul (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticHom n φ) (hω : ω.IsFree)
    (c : Filter.Germ (ω : Filter ℕ) K) (a : A) :
    inducedUltrapowerMap ω hφ hω (c ⊗ₜ[K] a) =
      c • Matrix.Ultraproduct.mk (fun k ↦ φ k a) :=
  (rfl)

/-- Evaluation of `inducedUltrapowerMap` on `(f : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ a`. -/
@[grind =]
theorem inducedUltrapowerMap_coe_tmul (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsAsymptoticHom n φ) (hω : ω.IsFree) (f : ℕ → K) (a : A) :
    inducedUltrapowerMap ω hφ hω ((f : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ[K] a) =
      Matrix.Ultraproduct.mk (fun k ↦ f k • φ k a) :=
  inducedUltrapowerLinearMap_coe_tmul ω φ f a

/-- When `φ` is a unital asymptotic homomorphism and `ω` is a free ultrafilter, the induced map
upgrades to a unital `Filter.Germ (ω : Filter ℕ) K`-algebra homomorphism. -/
noncomputable def inducedUltrapowerAlgHom (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsUnitalAsymptoticHom n φ) (hω : ω.IsFree) :
    ((Filter.Germ (ω : Filter ℕ) K) ⊗[K] A) →ₐ[Filter.Germ (ω : Filter ℕ) K]
      Matrix.Ultraproduct ω n K :=
  AlgHom.ofLinearMap (inducedUltrapowerLinearMap ω φ)
    (by
      rw [Algebra.TensorProduct.one_def, inducedUltrapowerLinearMap_tmul, one_smul]
      exact (hφ.isAsymptoticAlgHom hω).toAlgHom.map_one)
    (fun x y ↦ (inducedUltrapowerMap ω ((isUnitalAsymptoticHom_iff n φ).mp hφ).2 hω).map_mul x y)

/-- Underlying function of `inducedUltrapowerAlgHom` equals `inducedUltrapowerMap`. -/
theorem coe_inducedUltrapowerAlgHom (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsUnitalAsymptoticHom n φ) (hω : ω.IsFree) :
    ⇑(inducedUltrapowerAlgHom ω hφ hω) =
      ⇑(inducedUltrapowerMap ω ((isUnitalAsymptoticHom_iff n φ).mp hφ).2 hω) :=
  (rfl)

/-- Evaluation of `inducedUltrapowerAlgHom` on pure tensors `c ⊗ₜ a`. -/
@[simp, grind =]
theorem inducedUltrapowerAlgHom_tmul (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsUnitalAsymptoticHom n φ) (hω : ω.IsFree)
    (c : Filter.Germ (ω : Filter ℕ) K) (a : A) :
    inducedUltrapowerAlgHom ω hφ hω (c ⊗ₜ[K] a) =
      c • Matrix.Ultraproduct.mk (fun k ↦ φ k a) :=
  (rfl)

/-- Evaluation of `inducedUltrapowerAlgHom` on `(f : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ a`. -/
@[grind =]
theorem inducedUltrapowerAlgHom_coe_tmul (ω : Ultrafilter ℕ) {n : ℕ → ℕ}
    {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsUnitalAsymptoticHom n φ) (hω : ω.IsFree) (f : ℕ → K) (a : A) :
    inducedUltrapowerAlgHom ω hφ hω ((f : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ[K] a) =
      Matrix.Ultraproduct.mk (fun k ↦ f k • φ k a) :=
  inducedUltrapowerLinearMap_coe_tmul ω φ f a

end InducedUltrapowerMap

/-! ### 2. Ultrapower Characterization of Linear Sofic Approximations -/

section UltrapowerCharacterization

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Bilinear-induced `K`-linear map `(Filter.Germ (ω : Filter ℕ) K) ⊗[K] A →ₗ[K]
Filter.Germ (ω : Filter ℕ) A` sending `c ⊗ₜ a` to `c • const a`. -/
private noncomputable def tensorToGermLinearMap (ω : Ultrafilter ℕ) :
    ((Filter.Germ (ω : Filter ℕ) K) ⊗[K] A) →ₗ[K] Filter.Germ (ω : Filter ℕ) A :=
  TensorProduct.lift
    { toFun := fun c ↦
        { toFun := fun a ↦ Quotient.liftOn' c
            (fun f ↦ (fun k : ℕ ↦ f k • a : Filter.Germ (ω : Filter ℕ) A))
            (fun _ _ hfg ↦ Filter.Germ.coe_eq.mpr (hfg.mono fun _ hk ↦ congrArg (· • a) hk))
          map_add' := fun a₁ a₂ ↦ by
            induction c using Filter.Germ.inductionOn with | _ f =>
            change (fun k : ℕ ↦ f k • (a₁ + a₂) : Filter.Germ (ω : Filter ℕ) A) =
              (fun k : ℕ ↦ f k • a₁ : Filter.Germ (ω : Filter ℕ) A) +
                (fun k : ℕ ↦ f k • a₂ : Filter.Germ (ω : Filter ℕ) A)
            rw [← Filter.Germ.coe_add]
            exact Filter.Germ.coe_eq.mpr
              (Filter.Eventually.of_forall fun k ↦ smul_add (f k) a₁ a₂)
          map_smul' := fun r a ↦ by
            induction c using Filter.Germ.inductionOn with | _ f =>
            change (fun k : ℕ ↦ f k • (r • a) : Filter.Germ (ω : Filter ℕ) A) =
              r • (fun k : ℕ ↦ f k • a : Filter.Germ (ω : Filter ℕ) A)
            rw [← Filter.Germ.coe_smul]
            exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k ↦
              smul_comm (f k) r a) }
      map_add' := fun c₁ c₂ ↦ by
        ext a
        induction c₁, c₂ using Filter.Germ.inductionOn₂ with | _ f g =>
        rw [← Filter.Germ.coe_add]
        change (fun k : ℕ ↦ (f k + g k) • a : Filter.Germ (ω : Filter ℕ) A) =
          (fun k : ℕ ↦ f k • a : Filter.Germ (ω : Filter ℕ) A) +
            (fun k : ℕ ↦ g k • a : Filter.Germ (ω : Filter ℕ) A)
        rw [← Filter.Germ.coe_add]
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k ↦ add_smul (f k) (g k) a)
      map_smul' := fun r c ↦ by
        ext a
        induction c using Filter.Germ.inductionOn with | _ f =>
        rw [← Filter.Germ.coe_smul]
        change (fun k : ℕ ↦ (r • f k) • a : Filter.Germ (ω : Filter ℕ) A) =
          r • (fun k : ℕ ↦ f k • a : Filter.Germ (ω : Filter ℕ) A)
        rw [← Filter.Germ.coe_smul]
        exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun k ↦ smul_assoc r (f k) a) }

private lemma tensorToGermLinearMap_coe_tmul (ω : Ultrafilter ℕ) (f : ℕ → K) (a : A) :
    tensorToGermLinearMap ω ((f : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ[K] a) =
      (fun k : ℕ ↦ f k • a : Filter.Germ (ω : Filter ℕ) A) :=
  rfl

/-- Every nonzero element of `(Filter.Germ (ω : Filter ℕ) K) ⊗[K] A` is represented by an
`ω`-eventually nonzero sequence inside `wordSubmodule K S r` for some `r`. -/
private lemma exists_wordSubmodule_seq_of_tensor (ω : Ultrafilter ℕ) {S : Finset A}
    (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (x : (Filter.Germ (ω : Filter ℕ) K) ⊗[K] A) (hx : x ≠ 0) :
    ∃ (r : ℕ) (a : ℕ → A),
      (∀ k, a k ∈ wordSubmodule K S r) ∧
      (∀ᶠ k in (ω : Filter ℕ), a k ≠ 0) ∧
      ∀ {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
        inducedUltrapowerLinearMap ω φ x = Matrix.Ultraproduct.mk (fun k ↦ φ k (a k)) := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b x
  have hc_ne : c ≠ 0 := by
    rintro rfl
    exact hx (by simp)
  have hmem_word : ∀ i ∈ c.support, ∃ r : ℕ, (b i : A) ∈ wordSubmodule K S r :=
    fun i _ ↦ exists_mem_wordSubmodule K hS (b i)
  choose r_of hr_of using hmem_word
  let r : ℕ := c.support.attach.sup fun i ↦ r_of i.1 i.2
  have hbi_mem : ∀ i ∈ c.support, (b i : A) ∈ wordSubmodule K S r := by
    intro i hi
    exact wordSubmodule_mono K S
      (Finset.le_sup (f := fun j : c.support ↦ r_of j.1 j.2)
        (Finset.mem_attach c.support ⟨i, hi⟩))
      (hr_of i hi)
  let f : _ → ℕ → K := fun i ↦ Quotient.out (c i)
  have hf_coe : ∀ i, (f i : Filter.Germ (ω : Filter ℕ) K) = c i :=
    fun i ↦ Quotient.out_eq (c i)
  let a : ℕ → A := fun k ↦ ∑ i ∈ c.support, f i k • (b i : A)
  have ha_mem : ∀ k, a k ∈ wordSubmodule K S r := fun k ↦
    Submodule.sum_mem _ fun i hi ↦ (wordSubmodule K S r).smul_mem (f i k) (hbi_mem i hi)
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
  have hi₀_ne : c i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  have hfi₀_ev : ∀ᶠ k in (ω : Filter ℕ), f i₀ k ≠ 0 := by
    refine (ω.em fun k ↦ f i₀ k = 0).resolve_left fun h0 ↦ hi₀_ne ?_
    rw [← hf_coe i₀]
    exact Filter.Germ.coe_eq.mpr h0
  have ha_ev : ∀ᶠ k in (ω : Filter ℕ), a k ≠ 0 := by
    filter_upwards [hfi₀_ev] with k hk h0
    have hcoord := congrArg (b.coord i₀) h0
    simp only [map_zero, a, map_sum, map_smul, Module.Basis.coord_apply,
      Module.Basis.repr_self, smul_eq_mul] at hcoord
    rw [Finset.sum_eq_single i₀
      (fun j _ hj ↦ by rw [Finsupp.single_eq_of_ne hj.symm, mul_zero])
      (fun hnot ↦ absurd hi₀ hnot),
      Finsupp.single_eq_same, mul_one] at hcoord
    exact hk hcoord
  refine ⟨r, a, ha_mem, ha_ev, fun φ ↦ ?_⟩
  rw [Finsupp.sum, map_sum]
  have hsum_eq :
      (∑ i ∈ c.support, inducedUltrapowerLinearMap ω φ (c i ⊗ₜ[K] b i)) =
        ∑ i ∈ c.support, Matrix.Ultraproduct.mk (fun k ↦ f i k • φ k (b i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hf_coe i, inducedUltrapowerLinearMap_coe_tmul]
  rw [hsum_eq, ← map_sum Matrix.Ultraproduct.mk]
  refine congrArg Matrix.Ultraproduct.mk (funext fun k ↦ ?_)
  simp only [Finset.sum_apply, a, map_sum, map_smul]

/-- Finite-intersection dimension lower bound for kernels of linear maps on `Fin n → K`. -/
private lemma finrank_iInf_ker_ge {n : ℕ} {ι : Type*} (s : Finset ι)
    (T : ι → ((Fin n → K) →ₗ[K] (Fin n → K))) :
    n ≤ Module.finrank K ↥(⨅ i ∈ s, LinearMap.ker (T i)) +
      ∑ i ∈ s, Module.finrank K ↥(LinearMap.range (T i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), LinearMap.ker (T i)) = ⊤ := by simp
    rw [htop, finrank_top, Module.finrank_fin_fun, Finset.sum_empty, add_zero]
  | @insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha]
    let K_a := LinearMap.ker (T a)
    let K_s : Submodule K (Fin n → K) := ⨅ i ∈ s, LinearMap.ker (T i)
    have hKs_eq : Module.finrank K ↥K_s = Module.finrank K ↥(⨅ i ∈ s, LinearMap.ker (T i)) := rfl
    rw [← hKs_eq] at ih
    have hsup_inf := Submodule.finrank_sup_add_finrank_inf_eq K_a K_s
    have hsup_le : Module.finrank K ↥(K_a ⊔ K_s) ≤ n :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun K)
    have hrn := (T a).finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    have hKa_eq : Module.finrank K ↥K_a = Module.finrank K ↥(LinearMap.ker (T a)) := rfl
    rw [← hKa_eq] at hrn
    change n ≤ Module.finrank K ↥(K_a ⊓ K_s) +
      (Module.finrank K ↥(LinearMap.range (T a)) +
        ∑ i ∈ s, Module.finrank K ↥(LinearMap.range (T i)))
    omega

/-- Strict monotonicity subsequence extraction from `¬ ∀ᶠ k in atTop, P k`. -/
private lemma exists_strictMono_not {P : ℕ → Prop} (h : ¬ ∀ᶠ k in Filter.atTop, P k) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ j, ¬ P (m j) := by
  rw [Filter.eventually_atTop] at h
  push Not at h
  have hstep : ∀ N : ℕ, ∃ k ≥ N, ¬ P k := h
  choose next hge hnot using hstep
  let m : ℕ → ℕ := fun j ↦ Nat.rec (next 0) (fun _ prev ↦ next (prev + 1)) j
  have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (hge (m j + 1))
  refine ⟨m, hm_mono, fun j ↦ ?_⟩
  cases j with
  | zero => exact hnot 0
  | succ j => exact hnot (m j + 1)

/-- **Ultrapower characterization of linear sofic approximations**:
over a finitely generated nontrivial `K`-algebra `A` with generating set `S` and a free
ultrafilter `ω : Ultrafilter ℕ`, `(φ_k)` is a linear sofic approximation if and only if `(φ_k)` is
an asymptotic homomorphism and for every strictly increasing subsequence `m : ℕ → ℕ` and every
nonzero `x ∈ K^ω ⊗_K A`, `(inducedUltrapowerMap ω hsub hω x).normRank = 1`. -/
theorem isLinearSoficApprox_iff_ultrapower (ω : Ultrafilter ℕ) (hω : ω.IsFree)
    [Nontrivial A] {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsLinearSoficApprox K S φ ↔
      IsAsymptoticHom n φ ∧
        ∀ (m : ℕ → ℕ), StrictMono m →
          ∀ (hsub : IsAsymptoticHom (n ∘ m) (fun j ↦ φ (m j))),
            ∀ x : (Filter.Germ (ω : Filter ℕ) K) ⊗[K] A, x ≠ 0 →
              (inducedUltrapowerMap ω hsub hω x).normRank = 1 := by
  constructor
  · intro hLSA
    have hasymp : IsAsymptoticHom n φ :=
      ((isUnitalAsymptoticHom_iff n φ).mp (hLSA.isUnitalAsymptoticHom hS)).2
    refine ⟨hasymp, fun m hm hsub x hx ↦ ?_⟩
    have hLSA_sub : IsLinearSoficApprox K S (fun j ↦ φ (m j)) :=
      hLSA.comp_tendsto hm.tendsto_atTop
    obtain ⟨r, a, ha_mem, ha_ne, hmk_eq⟩ := exists_wordSubmodule_seq_of_tensor ω hS x hx
    rw [coe_inducedUltrapowerMap, hmk_eq (fun j ↦ φ (m j)), Matrix.Ultraproduct.normRank_mk]
    refine le_antisymm (Matrix.Ultraproduct.seqNormRank_le_one ω _) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨d0, hd0⟩ := exists_nat_one_div_lt hε
    let d : ℕ := max (d0 + 1) r
    have hd_pos : 0 < d := lt_of_lt_of_le (Nat.succ_pos d0) (le_max_left _ _)
    have hd_ev : ∀ᶠ j in (ω : Filter ℕ), IsDApprox K S d (φ (m j)) :=
      hω.le_atTop (((isLinearSoficApprox_iff K S _).mp hLSA_sub) d hd_pos)
    have hle_ev : ∀ᶠ j in (ω : Filter ℕ),
        1 - ε ≤ (φ (m j) (a j)).normRank := by
      filter_upwards [hd_ev, ha_ne] with j hj hj_ne
      obtain ⟨_, _, _, _, hrank⟩ := (isDApprox_iff K S d (φ (m j))).mp hj
      have haj_d : a j ∈ wordSubmodule K S d :=
        wordSubmodule_mono K S (le_max_right _ _) (ha_mem j)
      have h1d : (1 : ℝ) / (d : ℝ) < ε := by
        have hle_d : (1 : ℝ) / (d : ℝ) ≤ 1 / ((d0 : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_left (d0 + 1) r)
        exact hle_d.trans_lt (by simpa using hd0)
      linarith [hrank (a j) haj_d hj_ne]
    have hlim_ge : 1 - ε ≤ Matrix.Ultraproduct.seqNormRank ω (fun j ↦ φ (m j) (a j)) :=
      ge_of_tendsto (Matrix.Ultraproduct.tendsto_seqNormRank ω _) hle_ev
    linarith
  · rintro ⟨hasymp, hsep⟩
    rw [isLinearSoficApprox_iff]
    intro d hd
    classical
    let F : Finset (A × A) := wordFinset S d ×ˢ wordFinset S d
    have hF_card_pos : 0 < F.card :=
      Finset.card_pos.mpr ((wordFinset_nonempty S d).product (wordFinset_nonempty S d))
    let δ : ℝ := 1 / ((d : ℝ) * (F.card : ℝ))
    have hδ_pos : 0 < δ := by
      have : 0 < (d : ℝ) * (F.card : ℝ) := by positivity
      exact one_div_pos.mpr this
    -- Part 1: Eventual `d`-multiplicativity on a subspace `U_k` of dimension `≥ (1 - 1/d) n_k`.
    have hmul_ev : ∀ p : F, ∀ᶠ k in Filter.atTop,
        (φ k (p.1.1 * p.1.2) - φ k p.1.1 * φ k p.1.2).normRank < δ := by
      intro ⟨⟨a, b⟩, _⟩
      exact (((isAsymptoticHom_iff n φ).mp hasymp) a b).eventually (gt_mem_nhds hδ_pos)
    have hmul_all : ∀ᶠ k in Filter.atTop, ∀ p ∈ F,
        (φ k (p.1 * p.2) - φ k p.1 * φ k p.2).normRank < δ := by
      filter_upwards [Filter.eventually_all.mpr hmul_ev] with k hk p hp
      exact hk ⟨p, hp⟩
    -- Part 2: Eventual rank lower bound `≥ 1 - 1/d` on nonzero elements of `wordSubmodule K S d`.
    have hrank_ev : ∀ᶠ k in Filter.atTop,
        ∀ a ∈ wordSubmodule K S d, a ≠ 0 → 1 - 1 / (d : ℝ) ≤ (φ k a).normRank := by
      by_contra hnot
      obtain ⟨m, hm, hbad⟩ := exists_strictMono_not hnot
      have hbad' : ∀ j : ℕ, ∃ a ∈ wordSubmodule K S d,
          a ≠ 0 ∧ (φ (m j) a).normRank < 1 - 1 / (d : ℝ) := by
        intro j
        have hj := hbad j
        push Not at hj
        exact hj
      choose x_seq hx_mem hx_ne hx_lt using hbad'
      let V := wordSubmodule K S d
      let bV := Module.finBasis K V
      let c_germ : Fin (Module.finrank K V) → Filter.Germ (ω : Filter ℕ) K :=
        fun i ↦ (fun j ↦ bV.repr ⟨x_seq j, hx_mem j⟩ i : Filter.Germ (ω : Filter ℕ) K)
      let x_ten : (Filter.Germ (ω : Filter ℕ) K) ⊗[K] A :=
        ∑ i : Fin (Module.finrank K V), c_germ i ⊗ₜ[K] (bV i : A)
      have hx_repr : ∀ j : ℕ,
          ∑ i : Fin (Module.finrank K V),
            bV.repr ⟨x_seq j, hx_mem j⟩ i • (bV i : A) = x_seq j := by
        intro j
        have hrepr := congrArg V.subtype (bV.sum_repr ⟨x_seq j, hx_mem j⟩)
        simpa only [map_sum, LinearMap.map_smul, Submodule.subtype_apply] using hrepr
      have hx_ten_ne : x_ten ≠ 0 := by
        intro h0
        have hval0 : tensorToGermLinearMap ω x_ten = 0 := by rw [h0, map_zero]
        have hval_eq : tensorToGermLinearMap ω x_ten =
            (x_seq : Filter.Germ (ω : Filter ℕ) A) := by
          dsimp [x_ten, c_germ]
          rw [map_sum]
          simp only [tensorToGermLinearMap_coe_tmul]
          change (∑ i : Fin (Module.finrank K V),
            Filter.Germ.coeRingHom (ω : Filter ℕ)
              (fun j ↦ bV.repr ⟨x_seq j, hx_mem j⟩ i • (bV i : A))) = _
          rw [← map_sum (Filter.Germ.coeRingHom (ω : Filter ℕ))]
          refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun j ↦ ?_)
          simpa only [Finset.sum_apply] using hx_repr j
        rw [hval_eq] at hval0
        have hev0 : ∀ᶠ j in (ω : Filter ℕ), x_seq j = 0 :=
          Filter.Germ.coe_eq.mp hval0
        obtain ⟨j, hj0⟩ := hev0.exists
        exact hx_ne j hj0
      have hsub : IsAsymptoticHom (n ∘ m) (fun j ↦ φ (m j)) := hasymp.comp_strictMono hm
      have hrk1 := hsep m hm hsub x_ten hx_ten_ne
      have himg_eq : inducedUltrapowerMap ω hsub hω x_ten =
          Matrix.Ultraproduct.mk (fun j ↦ φ (m j) (x_seq j)) := by
        rw [coe_inducedUltrapowerMap]
        dsimp [x_ten, c_germ]
        rw [map_sum]
        simp only [inducedUltrapowerLinearMap_coe_tmul]
        rw [← map_sum Matrix.Ultraproduct.mk]
        refine congrArg Matrix.Ultraproduct.mk (funext fun j ↦ ?_)
        conv_rhs => rw [← hx_repr j, map_sum]
        simp only [Finset.sum_apply, map_smul]
      rw [himg_eq, Matrix.Ultraproduct.normRank_mk] at hrk1
      have hlim_le : Matrix.Ultraproduct.seqNormRank ω (fun j ↦ φ (m j) (x_seq j)) ≤
          1 - 1 / (d : ℝ) :=
        le_of_tendsto (Matrix.Ultraproduct.tendsto_seqNormRank ω _)
          (Filter.Eventually.of_forall fun j ↦ (hx_lt j).le)
      have hd_inv_pos : 0 < 1 / (d : ℝ) := by positivity
      linarith
    filter_upwards [hmul_all, hrank_ev] with k hmul_k hrank_k
    rw [isDApprox_iff]
    let T : (A × A) → ((Fin (n k) → K) →ₗ[K] (Fin (n k) → K)) :=
      fun p ↦ (φ k (p.1 * p.2) - φ k p.1 * φ k p.2).mulVecLin
    let U : Submodule K (Fin (n k) → K) := ⨅ p ∈ F, LinearMap.ker (T p)
    refine ⟨hd, U, ?_, ?_, hrank_k⟩
    · -- Extend multiplicativity from `wordFinset S d` to `wordSubmodule K S d` by linearity.
      intro x hx y hy u hu
      have hpair : ∀ a ∈ wordFinset S d, ∀ b ∈ wordFinset S d,
          φ k (a * b) *ᵥ u = (φ k a * φ k b) *ᵥ u := by
        intro a ha b hb
        have hu_mem : u ∈ LinearMap.ker (T (a, b)) := by
          have hp : (a, b) ∈ F := Finset.mem_product.mpr ⟨ha, hb⟩
          have hle : U ≤ LinearMap.ker (T (a, b)) := iInf₂_le (a, b) hp
          exact hle hu
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, sub_eq_zero] at hu_mem
        exact hu_mem
      rw [wordSubmodule_def] at hx hy
      induction hx using Submodule.span_induction with
      | mem a ha =>
        induction hy using Submodule.span_induction with
        | mem b hb => exact hpair a ha b hb
        | zero => simp
        | add y₁ y₂ _ _ hy₁ hy₂ =>
          rw [mul_add, map_add, Matrix.add_mulVec, hy₁, hy₂, map_add, Matrix.mul_add,
            Matrix.add_mulVec]
        | smul c y₀ _ hy₀ =>
          rw [mul_smul_comm, map_smul, Matrix.smul_mulVec, hy₀, map_smul, Matrix.mul_smul,
            Matrix.smul_mulVec]
      | zero => simp
      | add x₁ x₂ _ _ hx₁ hx₂ =>
        rw [add_mul, map_add, Matrix.add_mulVec, hx₁, hx₂, map_add, Matrix.add_mul,
          Matrix.add_mulVec]
      | smul c x₀ _ hx₀ =>
        rw [smul_mul_assoc, map_smul, Matrix.smul_mulVec, hx₀, map_smul, Matrix.smul_mul,
          Matrix.smul_mulVec]
    · -- Bound `finrank U` via `finrank_iInf_ker_ge`.
      have hineq := finrank_iInf_ker_ge (K := K) (n := n k) F T
      have hcast : (n k : ℝ) ≤ (Module.finrank K ↥U : ℝ) +
          ∑ p ∈ F, ((φ k (p.1 * p.2) - φ k p.1 * φ k p.2).rank : ℝ) := by
        exact_mod_cast hineq
      have hsum_le : (∑ p ∈ F, ((φ k (p.1 * p.2) - φ k p.1 * φ k p.2).rank : ℝ)) ≤
          (1 / (d : ℝ)) * (n k : ℝ) := by
        calc
          (∑ p ∈ F, ((φ k (p.1 * p.2) - φ k p.1 * φ k p.2).rank : ℝ)) ≤
              ∑ _p ∈ F, δ * (n k : ℝ) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            rcases Nat.eq_zero_or_pos (n k) with hn0 | hnpos
            · have hr0 : (φ k (p.1 * p.2) - φ k p.1 * φ k p.2).rank = 0 := by
                have hle := (φ k (p.1 * p.2) - φ k p.1 * φ k p.2).rank_le_width
                omega
              simp [hr0, hn0]
            · have hlt := hmul_k p hp
              rw [Matrix.normRank_def, div_lt_iff₀ (Nat.cast_pos.mpr hnpos)] at hlt
              exact hlt.le
          _ = (F.card : ℝ) * (δ * (n k : ℝ)) := by simp
          _ = (1 / (d : ℝ)) * (n k : ℝ) := by
            dsimp [δ]
            have hF_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF_card_pos.ne'
            field_simp [hF_ne]
      linarith [show (1 - 1 / (d : ℝ)) * (n k : ℝ) = (n k : ℝ) - (1 / (d : ℝ)) * (n k : ℝ) by
        ring]

/-- **Generating-set independence of `IsLinearSoficApprox`**: for any two finite generating sets
`S, S'` of `A`, `IsLinearSoficApprox K S φ ↔ IsLinearSoficApprox K S' φ`. -/
theorem isLinearSoficApprox_iff_of_adjoin_eq_top {S S' : Finset A}
    (hS : Algebra.adjoin K (S : Set A) = ⊤) (hS' : Algebra.adjoin K (S' : Set A) = ⊤)
    {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsLinearSoficApprox K S φ ↔ IsLinearSoficApprox K S' φ := by
  by_cases hnt : Nontrivial A
  · obtain ⟨ω, hω⟩ := Ultrafilter.exists_isFree_nat
    rw [isLinearSoficApprox_iff_ultrapower ω hω hS, isLinearSoficApprox_iff_ultrapower ω hω hS']
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have htrue : ∀ T : Finset A, IsLinearSoficApprox K T φ := by
      intro T
      rw [isLinearSoficApprox_iff]
      intro d hd
      refine Filter.Eventually.of_forall fun k ↦ ?_
      rw [isDApprox_iff]
      refine ⟨hd, ⊤, ?_, ?_, ?_⟩
      · intro x _ y _ u _
        rw [Subsingleton.elim x 0, Subsingleton.elim y 0, zero_mul, map_zero, Matrix.zero_mul,
          Matrix.zero_mulVec]
      · rw [finrank_top, Module.finrank_fin_fun]
        have : 1 - 1 / (d : ℝ) ≤ 1 := by
          have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
          linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (n k)]
      · intro a _ ha0
        exact False.elim (ha0 (Subsingleton.elim a 0))
    exact ⟨fun _ ↦ htrue S', fun _ ↦ htrue S⟩

end UltrapowerCharacterization

/-! ### 3. Counterexample Over Infinite Fields on `K[X]` -/

section PolynomialCounterexample

/-- Evaluation `K`-algebra homomorphism `K[X] →ₐ[K] Matrix (Fin 1) (Fin 1) K` at a point `x : K`.
-/
noncomputable def polyPointEvalAlgHom {K : Type*} [Field K] (x : K) :
    K[X] →ₐ[K] Matrix (Fin 1) (Fin 1) K :=
  (Algebra.ofId K (Matrix (Fin 1) (Fin 1) K)).comp (Polynomial.aeval x)

/-- Evaluation of `polyPointEvalAlgHom` on `p : K[X]`. -/
@[simp, grind =]
theorem polyPointEvalAlgHom_apply {K : Type*} [Field K] (x : K) (p : K[X]) :
    polyPointEvalAlgHom x p = Matrix.scalar (Fin 1) (p.eval x) := by
  change algebraMap K (Matrix (Fin 1) (Fin 1) K) (Polynomial.aeval x p) =
    Matrix.scalar (Fin 1) (p.eval x)
  rw [Polynomial.coe_aeval_eq_eval]
  rfl

/-- Normalized rank of `polyPointEvalAlgHom x p` when `p.eval x ≠ 0`. -/
theorem normRank_polyPointEvalAlgHom_of_ne_zero {K : Type*} [Field K] {x : K} {p : K[X]}
    (hp : p.eval x ≠ 0) :
    (polyPointEvalAlgHom x p).normRank = 1 := by
  rw [polyPointEvalAlgHom_apply]
  have heq : Matrix.scalar (Fin 1) (p.eval x) = p.eval x • (1 : Matrix (Fin 1) (Fin 1) K) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [heq, Matrix.normRank_smul hp, Matrix.normRank_one Nat.one_pos]

/-- Every `K`-linear map `φ : A →ₗ[K] Matrix (Fin n) (Fin n) K` is vacuously a `1`-approximation
for any finite subset `S`, since `1 - 1 / 1 = 0`. -/
theorem isDApprox_one {K A : Type*} [Field K] [Ring A] [Algebra K A] (S : Finset A) {n : ℕ}
    (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) :
    IsDApprox K S 1 φ := by
  rw [isDApprox_iff]
  refine ⟨Nat.one_pos, ⊥, ?_, ?_, ?_⟩
  · intro _ _ _ _ u hu
    rw [(Submodule.mem_bot K).mp hu, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · simp
  · intro a _ _
    have h0 : 1 - 1 / ((1 : ℕ) : ℝ) = 0 := by norm_num
    rw [h0]
    exact (φ a).normRank_nonneg

/-- The canonical finite generating set `{1, X}` of `K[X]`. -/
noncomputable def polyGenFinset (K : Type*) [Field K] : Finset K[X] := by
  classical
  exact {(1 : K[X]), Polynomial.X}

/-- Membership characterization for `polyGenFinset K`. -/
@[simp, grind =]
theorem mem_polyGenFinset_iff {K : Type*} [Field K] {p : K[X]} :
    p ∈ polyGenFinset K ↔ p = 1 ∨ p = Polynomial.X := by
  classical
  change p ∈ ({(1 : K[X]), Polynomial.X} : Finset K[X]) ↔ _
  simp

/-- `polyGenFinset K = {1, X}` generates `K[X]` as a `K`-algebra. -/
theorem adjoin_polyGenFinset_eq_top (K : Type*) [Field K] :
    Algebra.adjoin K (polyGenFinset K : Set K[X]) = ⊤ := by
  refine top_unique ?_
  rw [← Polynomial.adjoin_X (R := K)]
  refine Algebra.adjoin_mono ?_
  intro p hp
  rw [Set.mem_singleton_iff.mp hp]
  exact Finset.mem_coe.mpr (mem_polyGenFinset_iff.mpr (Or.inr rfl))

/-- Any family of `K`-algebra homomorphisms `(polyPointEvalAlgHom (x k)).toLinearMap` into
`Matrix (Fin 1) (Fin 1) K` is a unital asymptotic homomorphism. -/
theorem isUnitalAsymptoticHom_polyPointEval {K : Type*} [Field K] (x : ℕ → K) :
    IsUnitalAsymptoticHom (fun _ ↦ 1) (fun k ↦ (polyPointEvalAlgHom (x k)).toLinearMap) := by
  rw [isUnitalAsymptoticHom_iff, isAsymptoticHom_iff]
  exact ⟨by simp, fun a b ↦ by simp⟩

/-- Along any injection `α : ℕ ↪ K`, the sequence `k ↦ (polyPointEvalAlgHom (α k)).toLinearMap`:
1. satisfies `(φ k p).normRank → 1` as `k → ∞` for every nonzero `p ∈ K[X]`;
2. maps the nonzero element `[α]_ω ⊗ₜ 1 - 1 ⊗ₜ X ∈ K^ω ⊗_K K[X]` to `0` in
   `Matrix.Ultraproduct ω (fun _ ↦ 1) K` for every free ultrafilter `ω`;
3. fails to be a `2`-approximation of `(K[X], polyGenFinset K)` at every index `k`, and hence is
   **not** a linear sofic approximation of `K[X]`. -/
theorem not_isLinearSoficApprox_polyPointEval {K : Type*} [Field K] (α : ℕ ↪ K) :
    let φ : ℕ → K[X] →ₗ[K] Matrix (Fin 1) (Fin 1) K :=
      fun k ↦ (polyPointEvalAlgHom (α k)).toLinearMap
    (∀ p : K[X], p ≠ 0 →
      Filter.Tendsto (fun k ↦ (φ k p).normRank) Filter.atTop (nhds 1)) ∧
    (∀ (ω : Ultrafilter ℕ) (hω : ω.IsFree),
      let z : (Filter.Germ (ω : Filter ℕ) K) ⊗[K] K[X] :=
        ((α : ℕ → K) : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ[K] 1 - 1 ⊗ₜ[K] Polynomial.X
      z ≠ 0 ∧
        inducedUltrapowerAlgHom ω (isUnitalAsymptoticHom_polyPointEval α) hω z = 0) ∧
    (∀ k : ℕ, ¬ IsDApprox K (polyGenFinset K) 2 (φ k)) ∧
    ¬ IsLinearSoficApprox K (polyGenFinset K) φ := by
  intro φ
  have hnot_d2 : ∀ k : ℕ, ¬ IsDApprox K (polyGenFinset K) 2 (φ k) := by
    intro k hk
    obtain ⟨_, _, _, _, hrank⟩ := (isDApprox_iff K _ 2 (φ k)).mp hk
    let q : K[X] := Polynomial.X - Polynomial.C (α k)
    have hX : Polynomial.X ∈ wordSubmodule K (polyGenFinset K) 2 :=
      mem_wordSubmodule_of_mem K _ (mem_polyGenFinset_iff.mpr (Or.inr rfl)) (by omega)
    have hC : Polynomial.C (α k) ∈ wordSubmodule K (polyGenFinset K) 2 := by
      rw [show Polynomial.C (α k) = α k • (1 : K[X]) by rw [Algebra.smul_def, mul_one]; rfl]
      exact Submodule.smul_mem _ (α k) (one_mem_wordSubmodule K _ 2)
    have hr := hrank q (Submodule.sub_mem _ hX hC) (Polynomial.X_sub_C_ne_zero (α k))
    have hφq : φ k q = 0 := by
      change polyPointEvalAlgHom (α k) (Polynomial.X - Polynomial.C (α k)) = 0
      simp [polyPointEvalAlgHom_apply]
    rw [hφq, Matrix.normRank_zero] at hr
    norm_num at hr
  refine ⟨?_, ?_, hnot_d2, fun hLSA ↦ ?_⟩
  · intro p hp
    classical
    let R_set : Set ℕ := α ⁻¹' (p.roots.toFinset : Set K)
    have hR_atTop : R_setᶜ ∈ Filter.atTop :=
      Nat.cofinite_eq_atTop ▸ ((p.roots.toFinset.finite_toSet).preimage
        α.injective.injOn).compl_mem_cofinite
    refine tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ?_)
    filter_upwards [hR_atTop] with k hk
    change (polyPointEvalAlgHom (α k) p).normRank = 1
    refine normRank_polyPointEvalAlgHom_of_ne_zero fun heval0 ↦ hk ?_
    change α k ∈ (p.roots.toFinset : Set K)
    rwa [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp]
  · intro ω hω z
    refine ⟨fun hz0 ↦ ?_, ?_⟩
    · have hsub : ((α : ℕ → K) : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ[K] (1 : K[X]) =
          1 ⊗ₜ[K] Polynomial.X := sub_eq_zero.mp hz0
      let l : K[X] →ₗ[K] Filter.Germ (ω : Filter ℕ) K :=
        (Algebra.linearMap K (Filter.Germ (ω : Filter ℕ) K)).comp (Polynomial.lcoeff K 1)
      have h1 := congrArg (l.liftBaseChange (Filter.Germ (ω : Filter ℕ) K)) hsub
      simp only [LinearMap.liftBaseChange_tmul, l, LinearMap.comp_apply, Polynomial.lcoeff_apply,
        Polynomial.coeff_one, one_ne_zero, ↓reduceIte, map_zero, smul_zero,
        Polynomial.coeff_X_one, one_smul] at h1
      exact zero_ne_one h1
    · dsimp [z]
      rw [map_sub, inducedUltrapowerAlgHom_coe_tmul,
        show (1 : Filter.Germ (ω : Filter ℕ) K) =
          ((fun _ : ℕ ↦ (1 : K)) : Filter.Germ (ω : Filter ℕ) K) from rfl,
        inducedUltrapowerAlgHom_coe_tmul, ← map_sub Matrix.Ultraproduct.mk,
        Matrix.Ultraproduct.mk_eq_zero_iff]
      have hzero_seq : ((fun k ↦ α k • φ k 1) - fun k ↦ (1 : K) • φ k Polynomial.X) = 0 := by
        funext k
        rw [Pi.sub_apply, show φ k 1 = 1 from map_one (polyPointEvalAlgHom (α k)),
          show φ k Polynomial.X = Matrix.scalar (Fin 1) (α k) by
            simp [φ, polyPointEvalAlgHom_apply],
          one_smul, show α k • (1 : Matrix (Fin 1) (Fin 1) K) = Matrix.scalar (Fin 1) (α k) by
            rw [Algebra.smul_def, mul_one]; rfl,
          sub_self, Pi.zero_apply]
      rw [hzero_seq, Matrix.Ultraproduct.seqNormRank_zero]
  · obtain ⟨k, hk⟩ := (((isLinearSoficApprox_iff K _ φ).mp hLSA) 2 (by omega)).exists
    exact hnot_d2 k hk

/-- Over any infinite field `K`, there exists a sequence of `K`-algebra homomorphisms
`φ k : K[X] →ₐ[K] Matrix (Fin 1) (Fin 1) K` separating every nonzero `p ∈ K[X]` in normalized rank
(`(φ k p).normRank → 1`) that is not a linear sofic approximation of `K[X]`. -/
theorem exists_not_isLinearSoficApprox_of_infinite (K : Type*) [Field K] [Infinite K] :
    ∃ φ : ℕ → K[X] →ₐ[K] Matrix (Fin 1) (Fin 1) K,
      (∀ p : K[X], p ≠ 0 →
        Filter.Tendsto (fun k ↦ (φ k p).normRank) Filter.atTop (nhds 1)) ∧
      ¬ IsLinearSoficApprox K (polyGenFinset K) (fun k ↦ (φ k).toLinearMap) := by
  let α : ℕ ↪ K := Infinite.natEmbedding K
  obtain ⟨hsep, _, _, hnot⟩ := not_isLinearSoficApprox_polyPointEval α
  exact ⟨fun k ↦ polyPointEvalAlgHom (α k), hsep, hnot⟩

/-- Along any injection `α : ℕ ↪ K` and any free ultrafilter `ω : Ultrafilter ℕ`, the element
`[α]_ω ⊗ₜ X - 1 ⊗ₜ 1 ∈ K^ω ⊗_K K[X]` written in the source remark is mapped by
`inducedUltrapowerAlgHom` to an element of normalized rank `1` (hence nonzero), whereas
`[α]_ω ⊗ₜ 1 - 1 ⊗ₜ X` lies in the kernel. -/
theorem polyPointEval_text_elem_ne_zero {K : Type*} [Field K] (α : ℕ ↪ K)
    (ω : Ultrafilter ℕ) (hω : ω.IsFree) :
    let w : (Filter.Germ (ω : Filter ℕ) K) ⊗[K] K[X] :=
      ((α : ℕ → K) : Filter.Germ (ω : Filter ℕ) K) ⊗ₜ[K] Polynomial.X - 1 ⊗ₜ[K] (1 : K[X])
    let img := inducedUltrapowerAlgHom ω (isUnitalAsymptoticHom_polyPointEval α) hω w
    img.normRank = 1 ∧ img ≠ 0 := by
  intro w img
  have hmk : img =
      Matrix.Ultraproduct.mk (fun k ↦ Matrix.scalar (Fin 1) (α k ^ 2 - 1)) := by
    dsimp [img, w]
    rw [map_sub, inducedUltrapowerAlgHom_coe_tmul,
      show (1 : Filter.Germ (ω : Filter ℕ) K) =
        ((fun _ : ℕ ↦ (1 : K)) : Filter.Germ (ω : Filter ℕ) K) from rfl,
      inducedUltrapowerAlgHom_coe_tmul, ← map_sub Matrix.Ultraproduct.mk]
    refine congrArg Matrix.Ultraproduct.mk (funext fun k ↦ ?_)
    ext i j
    fin_cases i; fin_cases j
    simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.smul_apply, polyPointEvalAlgHom_apply,
      AlgHom.toLinearMap_apply, Polynomial.eval_X, Polynomial.eval_one, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul, one_mul]
    ring
  have hfin : ({k : ℕ | α k = 1 ∨ α k = -1} : Set ℕ).Finite :=
    ({(1 : K), (-1 : K)} : Set K).toFinite.preimage α.injective.injOn
  have hev_ne : ∀ᶠ k in (ω : Filter ℕ), α k ^ 2 - 1 ≠ 0 := by
    have hcomp : ({k : ℕ | α k = 1 ∨ α k = -1}ᶜ) ∈ Filter.atTop :=
      Nat.cofinite_eq_atTop ▸ hfin.compl_mem_cofinite
    have hev_comp : ∀ᶠ k in (ω : Filter ℕ), ¬ (α k = 1 ∨ α k = -1) := hω.le_atTop hcomp
    filter_upwards [hev_comp] with k hk hsq
    apply hk
    have hmul : (α k - 1) * (α k + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hev_rk : ∀ᶠ k in (ω : Filter ℕ),
      (Matrix.scalar (Fin 1) (α k ^ 2 - 1)).normRank = 1 :=
    hev_ne.mono fun k hk ↦ by
      have heq : Matrix.scalar (Fin 1) (α k ^ 2 - 1) =
          (α k ^ 2 - 1) • (1 : Matrix (Fin 1) (Fin 1) K) := by
        rw [Algebra.smul_def, mul_one]; rfl
      rw [heq, Matrix.normRank_smul hk, Matrix.normRank_one Nat.one_pos]
  have hrk1 : img.normRank = 1 := by
    rw [hmk, Matrix.Ultraproduct.normRank_mk]
    exact tendsto_nhds_unique (Matrix.Ultraproduct.tendsto_seqNormRank ω _)
      (tendsto_const_nhds.congr' (hev_rk.mono fun _ hk ↦ hk.symm))
  refine ⟨hrk1, fun h0 ↦ ?_⟩
  rw [h0, Matrix.Ultraproduct.normRank_zero] at hrk1
  exact zero_ne_one hrk1

end PolynomialCounterexample

/-! ### 4. Existence of Linear Sofic Approximations for Amenable Domains -/

section AmenableExistence

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Finite-intersection codimension subadditivity inside a finite-dimensional subspace `W`. -/
private lemma finrank_iInf_ge_of_le {ι : Type*} (s : Finset ι)
    (W : Submodule K A) [Module.Finite K W]
    (P : ι → Submodule K A) (hP : ∀ i ∈ s, P i ≤ W) :
    Module.finrank K W ≤
      Module.finrank K ↥(W ⊓ ⨅ i ∈ s, P i) +
        ∑ i ∈ s, (Module.finrank K W - Module.finrank K ↥(P i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), P i) = ⊤ := by simp
    rw [htop, inf_top_eq, Finset.sum_empty, add_zero]
  | @insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha]
    have haW : P a ≤ W := hP a (Finset.mem_insert_self a s)
    have hsW : ∀ i ∈ s, P i ≤ W := fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    have ih' := ih hsW
    let Q : Submodule K A := W ⊓ ⨅ i ∈ s, P i
    have hPa_fin : Module.Finite K ↥(P a) :=
      Module.Finite.of_injective (Submodule.inclusion haW) (Submodule.inclusion_injective haW)
    have hQ_fin : Module.Finite K ↥Q :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    have hsup_le : P a ⊔ Q ≤ W := sup_le haW inf_le_left
    have hsup_dim : Module.finrank K ↥(P a ⊔ Q) ≤ Module.finrank K W :=
      Submodule.finrank_mono hsup_le
    have hPa_dim : Module.finrank K ↥(P a) ≤ Module.finrank K W :=
      Submodule.finrank_mono haW
    have hsum_inf := Submodule.finrank_sup_add_finrank_inf_eq (P a) Q
    have hinf_eq : W ⊓ (P a ⊓ ⨅ i ∈ s, P i) = P a ⊓ Q := by
      ext x
      simp only [Q, Submodule.mem_inf]
      exact ⟨fun ⟨hxW, hxPa, hxS⟩ ↦ ⟨hxPa, hxW, hxS⟩,
        fun ⟨hxPa, hxW, hxS⟩ ↦ ⟨hxW, hxPa, hxS⟩⟩
    rw [hinf_eq]
    have hQ_eq : Module.finrank K ↥Q = Module.finrank K ↥(W ⊓ ⨅ i ∈ s, P i) := rfl
    rw [← hQ_eq] at ih'
    change Module.finrank K W ≤
      Module.finrank K ↥(P a ⊓ Q) +
        (Module.finrank K W - Module.finrank K ↥(P a) +
          ∑ i ∈ s, (Module.finrank K W - Module.finrank K ↥(P i)))
    omega

/-- Left multiplication `x ↦ a * x` as a `K`-linear map `A →ₗ[K] A`. -/
private def mulLeftLinearMap (a : A) : A →ₗ[K] A where
  toFun x := a * x
  map_add' := mul_add a
  map_smul' c x := mul_smul_comm c a x

/-- Every amenable `K`-algebra without zero divisors admits a `d`-approximation of positive
matrix size for every finite subset `S : Finset A` and every `d > 0`. -/
theorem exists_isDApprox [IsDomain A] (hA : IsAmenableAlgebra K A) (S : Finset A)
    {d : ℕ} (hd : 0 < d) :
    ∃ (n : ℕ) (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K),
      0 < n ∧ IsDApprox K S d φ := by
  classical
  let F2d : Finset A := wordFinset S (2 * d)
  have hF2d_pos : 0 < F2d.card := wordFinset_card_pos S (2 * d)
  let ε : ℝ := 1 / ((d : ℝ) * (F2d.card : ℝ))
  have hε_pos : 0 < ε := by
    have : 0 < (d : ℝ) * (F2d.card : ℝ) := by positivity
    exact one_div_pos.mpr this
  obtain ⟨W, hW_inv⟩ := hA.exists_invariant (wordSubmodule K S (2 * d)) hε_pos
  have hW_fin : Module.Finite K W := ((isSubspaceInvariant_iff K _ ε W).mp hW_inv).1
  have hVW_fin : Module.Finite K ↥(wordSubmodule K S (2 * d) * W) :=
    ((isSubspaceInvariant_iff K _ ε W).mp hW_inv).2.1
  have hVW_lt : (Module.finrank K ↥(wordSubmodule K S (2 * d) * W) : ℝ) <
      (1 + ε) * (Module.finrank K W : ℝ) :=
    ((isSubspaceInvariant_iff K _ ε W).mp hW_inv).2.2
  have hn_pos : 0 < Module.finrank K W := hW_inv.finrank_pos
  let n : ℕ := Module.finrank K W
  -- Choose a `K`-linear left inverse `p : A →ₗ[K] W` to `W.subtype : W →ₗ[K] A`.
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  have hp_mem : ∀ {x : A} (hx : x ∈ W), p x = ⟨x, hx⟩ := by
    intro x hx
    exact DFunLike.congr_fun hp ⟨x, hx⟩
  let bW : Module.Basis (Fin n) K W := Module.finBasis K W
  -- Define `ψ : A →ₗ[K] (W →ₗ[K] W)` by `ψ a w = p (a * w.1)` and `φ` as its matrix in `bW`.
  let ψ : A →ₗ[K] (W →ₗ[K] W) :=
    { toFun := fun a ↦ p.comp ((mulLeftLinearMap (K := K) a).comp W.subtype)
      map_add' := fun a₁ a₂ ↦ by
        ext w; simp [mulLeftLinearMap, add_mul]
      map_smul' := fun c a ↦ by
        ext w; simp [mulLeftLinearMap] }
  let e : W ≃ₗ[K] (Fin n → K) := bW.equivFun
  let φ : A →ₗ[K] Matrix (Fin n) (Fin n) K := (LinearMap.toMatrix bW bW).toLinearMap.comp ψ
  have hφ_mulVec : ∀ (a : A) (w : W), φ a *ᵥ e w = e (ψ a w) := by
    intro a w
    simpa [φ, e] using LinearMap.toMatrix_mulVec_repr bW bW (ψ a) w
  -- Define `U_W = {v ∈ W | ∀ x ∈ wordFinset S (2 * d), x * v ∈ W}` and transport to `Fin n → K`.
  let P : A → Submodule K A := fun x ↦ W ⊓ W.comap (mulLeftLinearMap (K := K) x)
  let U_W : Submodule K A := W ⊓ ⨅ x ∈ F2d, P x
  have hUW_le : U_W ≤ W := inf_le_left
  let U_sub : Submodule K W := U_W.comap W.subtype
  let U : Submodule K (Fin n → K) := U_sub.map e.toLinearMap
  have hUW_mul : ∀ {v : A}, v ∈ U_W → ∀ {r : ℕ}, r ≤ 2 * d →
      ∀ {z : A}, z ∈ wordSubmodule K S r → z * v ∈ W := by
    intro v hv r hr z hz
    have hv_F2d : ∀ y ∈ F2d, y * v ∈ W := by
      intro y hy
      have hle : (⨅ q ∈ F2d, P q) ≤ P y := iInf₂_le y hy
      exact (hle hv.2).2
    have hz' : z ∈ wordSubmodule K S (2 * d) := wordSubmodule_mono K S hr hz
    rw [wordSubmodule_def] at hz'
    refine Submodule.span_induction (p := fun z _ ↦ z * v ∈ W)
      (fun y hy ↦ hv_F2d y hy)
      (by rw [zero_mul]; exact W.zero_mem)
      (fun y₁ y₂ _ _ hy₁ hy₂ ↦ by rw [add_mul]; exact W.add_mem hy₁ hy₂)
      (fun c y₀ _ hy₀ ↦ by rw [smul_mul_assoc]; exact W.smul_mem c hy₀) hz'
  -- Bound `finrank K (P x)` for each `x ∈ F2d` (guarding `x = 0` via `by_cases hx0 : x = 0`).
  have hPx_codim : ∀ x ∈ F2d,
      ((Module.finrank K W - Module.finrank K ↥(P x) : ℕ) : ℝ) ≤ ε * (n : ℝ) := by
    intro x hxF
    by_cases hx0 : x = 0
    · have hPx_eq : P x = W := by
        subst hx0
        refine inf_eq_left.mpr fun w _ ↦ ?_
        change 0 * w ∈ W
        rw [zero_mul]
        exact W.zero_mem
      rw [hPx_eq, Nat.sub_self, Nat.cast_zero]
      positivity
    · let xW : Submodule K A := W.map (mulLeftLinearMap (K := K) x)
      have hx_inj : Function.Injective (mulLeftLinearMap (K := K) x) :=
        fun _ _ hy ↦ mul_left_cancel₀ hx0 hy
      have hxW_equiv := Submodule.equivMapOfInjective (mulLeftLinearMap (K := K) x) hx_inj W
      have hxW_dim : Module.finrank K ↥xW = n := hxW_equiv.finrank_eq.symm
      have hxW_fin : Module.Finite K ↥xW := Module.Finite.equiv hxW_equiv
      have hW_le_VW : W ≤ wordSubmodule K S (2 * d) * W := fun w hw ↦ by
        simpa only [one_mul] using Submodule.mul_mem_mul (one_mem_wordSubmodule K S (2 * d)) hw
      have hsup_dim : Module.finrank K ↥(W ⊔ xW) ≤
          Module.finrank K ↥(wordSubmodule K S (2 * d) * W) :=
        Submodule.finrank_mono (sup_le hW_le_VW (by
          rintro _ ⟨w, hw, rfl⟩
          exact Submodule.mul_mem_mul (mem_wordSubmodule_of_mem_wordFinset K S hxF) hw))
      let f_Px : ↥(P x) →ₗ[K] ↥(W ⊓ xW) :=
        { toFun := fun v ↦ ⟨x * v.1, ⟨v.2.2, ⟨v.1, v.2.1, rfl⟩⟩⟩
          map_add' := fun u v ↦ Subtype.ext (mul_add x u.1 v.1)
          map_smul' := fun c u ↦ Subtype.ext (mul_smul_comm c x u.1) }
      have hPx_dim : Module.finrank K ↥(P x) = Module.finrank K ↥(W ⊓ xW) :=
        (LinearEquiv.ofBijective f_Px
          ⟨fun _ _ huv ↦ Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val huv)),
            fun ⟨y, hyW, ⟨w, hwW, hxw⟩⟩ ↦ ⟨⟨w, hwW, by
              have hxw' : x * w = y := hxw; change x * w ∈ W; rwa [hxw']⟩,
              Subtype.ext hxw⟩⟩).finrank_eq
      have hsum_inf := Submodule.finrank_sup_add_finrank_inf_eq W xW
      rw [hxW_dim, ← hPx_dim] at hsum_inf
      have hPx_le : Module.finrank K ↥(P x) ≤ n := Submodule.finrank_mono inf_le_left
      have hnat : Module.finrank K W - Module.finrank K ↥(P x) ≤
          Module.finrank K ↥(wordSubmodule K S (2 * d) * W) - n := by
        change n - Module.finrank K ↥(P x) ≤ _
        omega
      have hreal : ((Module.finrank K W - Module.finrank K ↥(P x) : ℕ) : ℝ) ≤
          (Module.finrank K ↥(wordSubmodule K S (2 * d) * W) : ℝ) - (n : ℝ) :=
        (Nat.cast_le.mpr hnat).trans_eq (Nat.cast_sub (Submodule.finrank_mono hW_le_VW))
      linarith
  -- Deduce `dim U ≥ (1 - 1 / d) * n`.
  have hU_dim : (1 - 1 / (d : ℝ)) * (n : ℝ) ≤ (Module.finrank K ↥U : ℝ) := by
    have hU_eq_UW : Module.finrank K ↥U = Module.finrank K ↥U_W := by
      have heq1 := (Submodule.equivMapOfInjective e.toLinearMap e.injective U_sub).finrank_eq.symm
      have heq2 : Submodule.map W.subtype U_sub = U_W :=
        Submodule.map_comap_eq_self (W.range_subtype.symm ▸ hUW_le)
      exact heq1.trans ((Submodule.equivMapOfInjective W.subtype W.injective_subtype
        U_sub).finrank_eq.trans (by rw [heq2]))
    rw [hU_eq_UW]
    have hcast : (n : ℝ) ≤ (Module.finrank K ↥U_W : ℝ) +
        ∑ x ∈ F2d, ((Module.finrank K W - Module.finrank K ↥(P x) : ℕ) : ℝ) := by
      exact_mod_cast finrank_iInf_ge_of_le F2d W P (fun _ _ ↦ inf_le_left)
    have hsum_le : (∑ x ∈ F2d, ((Module.finrank K W - Module.finrank K ↥(P x) : ℕ) : ℝ)) ≤
        (1 / (d : ℝ)) * (n : ℝ) := by
      calc
        (∑ x ∈ F2d, ((Module.finrank K W - Module.finrank K ↥(P x) : ℕ) : ℝ)) ≤
            ∑ _x ∈ F2d, ε * (n : ℝ) := Finset.sum_le_sum hPx_codim
        _ = (F2d.card : ℝ) * (ε * (n : ℝ)) := by simp
        _ = (1 / (d : ℝ)) * (n : ℝ) := by
          dsimp [ε]
          have hF_ne : (F2d.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF2d_pos.ne'
          field_simp [hF_ne]
    linarith [show (1 - 1 / (d : ℝ)) * (n : ℝ) = (n : ℝ) - (1 / (d : ℝ)) * (n : ℝ) by ring]
  refine ⟨n, φ, hn_pos, ?_⟩
  rw [isDApprox_iff]
  refine ⟨hd, U, ?_, hU_dim, ?_⟩
  · -- `d`-multiplicativity on `U`.
    rintro x hx y hy _ ⟨w, hwU, rfl⟩
    change φ (x * y) *ᵥ e w = (φ x * φ y) *ᵥ e w
    have hyw_W : y * w.1 ∈ W := hUW_mul hwU (by omega) hy
    have hxyw_W : (x * y) * w.1 ∈ W :=
      hUW_mul hwU le_rfl ((show 2 * d = d + d by omega) ▸ mul_mem_wordSubmodule K hx hy)
    have hψ_y : ψ y w = ⟨y * w.1, hyw_W⟩ := hp_mem hyw_W
    have hψ_x : ψ x (ψ y w) = ⟨(x * y) * w.1, hxyw_W⟩ := by
      rw [hψ_y]
      change p (x * (y * w.1)) = _
      rw [← mul_assoc]
      exact hp_mem hxyw_W
    rw [← Matrix.mulVec_mulVec, hφ_mulVec y w, hφ_mulVec x (ψ y w), hφ_mulVec (x * y) w,
      show ψ (x * y) w = ⟨(x * y) * w.1, hxyw_W⟩ from hp_mem hxyw_W, hψ_x]
  · -- Rank lower bound `normRank (φ a) ≥ 1 - 1/d` for nonzero `a ∈ wordSubmodule K S d`.
    intro a ha ha0
    have hinj_U : Function.Injective ((φ a).mulVecLin.comp U.subtype) := by
      rintro ⟨_, w₁, hw₁, rfl⟩ ⟨_, w₂, hw₂, rfl⟩ heq
      change φ a *ᵥ e w₁ = φ a *ᵥ e w₂ at heq
      rw [hφ_mulVec, hφ_mulVec] at heq
      have haw₁_W : a * w₁.1 ∈ W := hUW_mul hw₁ (by omega) ha
      have haw₂_W : a * w₂.1 ∈ W := hUW_mul hw₂ (by omega) ha
      have hm_eq : (⟨a * w₁.1, haw₁_W⟩ : W) = ⟨a * w₂.1, haw₂_W⟩ := by
        rw [← hp_mem haw₁_W, ← hp_mem haw₂_W]
        exact e.injective heq
      exact Subtype.ext (congrArg e
        (Subtype.ext (mul_left_cancel₀ ha0 (congrArg Subtype.val hm_eq))))
    have hU_le_range : Module.finrank K ↥U ≤ (φ a).rank := by
      have hsub : LinearMap.range ((φ a).mulVecLin.comp U.subtype) ≤
          LinearMap.range (φ a).mulVecLin := by
        rintro _ ⟨v, rfl⟩; exact ⟨v.1, rfl⟩
      exact (LinearMap.finrank_range_of_inj hinj_U).symm.trans_le (Submodule.finrank_mono hsub)
    rw [Matrix.normRank_def, le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
    exact hU_dim.trans (Nat.cast_le.mpr hU_le_range)

/-- **Existence of linear sofic approximations**: every amenable `K`-algebra `A` without zero
divisors admits a sequence of positive dimensions `n : ℕ → ℕ` (`∀ k, 0 < n k`) and `K`-linear
maps `φ k : A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` forming a linear sofic approximation of
`(A, S)`. -/
theorem exists_isLinearSoficApprox [IsDomain A] (hA : IsAmenableAlgebra K A) (S : Finset A) :
    ∃ (n : ℕ → ℕ) (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K),
      (∀ k, 0 < n k) ∧ IsLinearSoficApprox K S φ := by
  have hstep : ∀ k : ℕ, ∃ (m : ℕ) (ψ : A →ₗ[K] Matrix (Fin m) (Fin m) K),
      0 < m ∧ IsDApprox K S (k + 1) ψ :=
    fun k ↦ exists_isDApprox hA S (Nat.succ_pos k)
  choose n φ hn hφ using hstep
  refine ⟨n, φ, hn, ?_⟩
  rw [isLinearSoficApprox_iff]
  intro d hd
  refine Filter.eventually_atTop.mpr ⟨d, fun k hk ↦ ?_⟩
  exact (hφ k).mono hd (by omega)

end AmenableExistence

end Papers.arxiv_2602_05039
