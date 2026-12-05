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

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Order.SupIndep
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2602_05039.Defs

import PaperLib.LinearAlgebra.LinearMap.LocallyLinearlyDependent
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Monotilings of Linear Sofic Representations and Invariant Subspaces

This module formalizes Section 4 (*Linear monotilings*, lines 521–633) of Benjamin Bachner,
*Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`):

1. **Root vectors and evaluation images (`evalAtVec`, `rootImage`, `IsRootVector`)**:
   for `φ : A →ₗ[K] Matrix (Fin n) (Fin n) K`, a vector `v : Fin n → K` is a `W`-root vector for
   `φ` at degree `d` if `φ` is `d`-multiplicative at `v` on `wordSubmodule K S d` and the linear
   map `w ↦ φ w *ᵥ v` is injective on `W`.
2. **Disjoint root-vector existence (`exists_isRootVector_disjoint`)**:
   given a `d`-approximation `φ`, a subspace `W ≤ wordSubmodule K S d`, and a subspace
   `E ≤ Fin n → K` with `finrank K E ≤ (1 - 2 / d) * n - finrank K W`, the
   Brešar–Meshulam–Šemrl theorem produces a `W`-root vector `v` with `rootImage φ W v` disjoint
   from `E`.
3. **Linear monotiling of `d`-approximations (`monotilingCount`, `exists_monotiling`)**:
   any `d`-approximation `φ` and nontrivial `W ≤ wordSubmodule K S d` admit a family of
   `monotilingCount d n (finrank K W)` independent root-vector images whose direct sum has
   dimension `monotilingCount d n (finrank K W) * finrank K W ≥ (1 - 2 / d) * n - finrank K W`.
   Because `monotilingCount` depends only on `d`, `n`, and `finrank K W`, any two
   `d`-approximations of the same matrix size `n` produce monotilings of equal dimension.
4. **Linear monotiling of invariant subspaces (`exists_subspace_monotiling`) and
   finite-dimensional obstruction (`not_exists_subspace_monotiling_cubicCounterexample`)**:
   for finitely generated domain algebras, any `(wordSubmodule K S (2 * d), ε / (3 * |S^{2d}|))`
   invariant subspace `W` can be `ε`-tiled by right translates `V · v_i` of a nontrivial subspace
   `V ≤ wordSubmodule K S d` whenever `A` is infinite-dimensional or
   `finrank K V ≤ (2 * ε / 3) * finrank K W`. Without that finite-dimensional guard, the
   three-dimensional field extension `ℚ[X] / (X^3 - 2)` provides an explicit counterexample at
   `d = 1` and `ε = 1 / 10`.

## Main declarations

- `Papers.«arxiv-2602.05039».evalAtVec`, `Papers.«arxiv-2602.05039».rootImage`,
  `Papers.«arxiv-2602.05039».IsRootVector`
- `Papers.«arxiv-2602.05039».finrank_rootImage_of_isRootVector`,
  `Papers.«arxiv-2602.05039».IsRootVector.mul_apply`
- `Papers.«arxiv-2602.05039».exists_isRootVector_disjoint`
- `Papers.«arxiv-2602.05039».monotilingCount`,
  `Papers.«arxiv-2602.05039».exists_monotiling`
- `Papers.«arxiv-2602.05039».exists_subspace_monotiling`
- `Papers.«arxiv-2602.05039».CubicCounterexample`,
  `Papers.«arxiv-2602.05039».not_exists_subspace_monotiling_cubicCounterexample`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`
(Section 4, lines 521–633):
- Lines 523–530: `evalAtVec`, `rootImage`, `IsRootVector`.
- Lemma `\label{lem:root}` (lines 534–561): `exists_isRootVector_disjoint`.
- Lemma `\label{lem:monotiling}` (lines 571–598): `monotilingCount`, `exists_monotiling`.
- Corollary `\label{cor:tiling}` (lines 604–615): `exists_subspace_monotiling` and the
  finite-dimensional counterexample `not_exists_subspace_monotiling_cubicCounterexample`.

## Formalization notes

- In lines 523–530, `W` is an arbitrary linear subspace rather than a subalgebra, whereas the main
  theorem proof (line 709) uses `φ(s * w) *ᵥ v = φ(s) * φ(w) *ᵥ v` for `s ∈ S` and `w ∈ W`;
  `IsRootVector` accordingly records `d`-multiplicativity on `wordSubmodule K S d` at `v` together
  with injectivity on `W`.
- Corollary `\label{cor:tiling}` (lines 604–615) requires the side condition
  `¬ FiniteDimensional K A ∨ finrank K V ≤ (2 * ε / 3) * finrank K W`: on the finite-dimensional
  domain `A = ℚ[X] / (X^3 - 2)` (`dim_ℚ A = 3`) with `S = {1, root}`, `d = 1`, `ε = 1 / 10`,
  `V = span_ℚ {1, root}` (`dim_ℚ V = 2`), and `W = ⊤` (`dim_ℚ W = 3`), `W` is `(A_{≤ 2}, ε')`-
  invariant for every `ε' > 0` because `A_{≤ 2} * W = W`, yet every independent family of right
  translates `V · v_i` inside `W` has total dimension `0` or `2`, leaving codimension `3` or `1`,
  both strictly larger than `ε * dim_ℚ W = 3 / 10`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix Polynomial

/-! ### 1. Root Vectors and Evaluation Subspaces -/

section RootVector

/-- Given `φ : A →ₗ[K] Matrix (Fin n) (Fin n) K` and a vector `v : Fin n → K`, `evalAtVec φ v` is
the `K`-linear map `a ↦ φ a *ᵥ v`. -/
def evalAtVec {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) (v : Fin n → K) : A →ₗ[K] (Fin n → K) where
  toFun a := φ a *ᵥ v
  map_add' a b := by rw [map_add, Matrix.add_mulVec]
  map_smul' c a := by rw [map_smul, Matrix.smul_mulVec, RingHom.id_apply]

/-- Definitional unfolding of `evalAtVec`. -/
theorem evalAtVec_def {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    ⇑(evalAtVec φ v) = fun a ↦ φ a *ᵥ v :=
  (rfl)

/-- Pointwise evaluation of `evalAtVec`. -/
@[simp]
theorem evalAtVec_apply {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) (v : Fin n → K) (a : A) :
    evalAtVec φ v a = φ a *ᵥ v :=
  (rfl)

/-- The image subspace `φ(W) v ≤ K^n` of a submodule `W ≤ A` at a vector `v : Fin n → K`. -/
def rootImage {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) (W : Submodule K A) (v : Fin n → K) :
    Submodule K (Fin n → K) :=
  W.map (evalAtVec φ v)

/-- Definitional unfolding of `rootImage`. -/
theorem rootImage_def {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) (W : Submodule K A) (v : Fin n → K) :
    rootImage φ W v = W.map (evalAtVec φ v) :=
  (rfl)

/-- Membership characterization for `rootImage`. -/
@[simp]
theorem mem_rootImage_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} {W : Submodule K A} {v x : Fin n → K} :
    x ∈ rootImage φ W v ↔ ∃ w ∈ W, φ w *ᵥ v = x :=
  Submodule.mem_map

/-- Monotonicity of `rootImage` in the submodule `W`. -/
theorem rootImage_mono {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) {W₁ W₂ : Submodule K A} (hW : W₁ ≤ W₂)
    (v : Fin n → K) :
    rootImage φ W₁ v ≤ rootImage φ W₂ v :=
  Submodule.map_mono hW

/-- A vector `v : Fin n → K` is a *`W`-root vector* for `φ` at word degree `d` if `φ` is
`d`-multiplicative at `v` on `wordSubmodule K S d` and `w ↦ φ w *ᵥ v` is injective on `W`. -/
def IsRootVector (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (d : ℕ) {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K)
    (W : Submodule K A) (v : Fin n → K) : Prop :=
  (∀ x ∈ wordSubmodule K S d, ∀ y ∈ wordSubmodule K S d, φ (x * y) *ᵥ v = (φ x * φ y) *ᵥ v) ∧
    Function.Injective (fun w : W ↦ φ (w : A) *ᵥ v)

/-- Definitional unfolding of `IsRootVector`. -/
theorem isRootVector_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (d : ℕ) {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K)
    (W : Submodule K A) (v : Fin n → K) :
    IsRootVector K S d φ W v =
      ((∀ x ∈ wordSubmodule K S d, ∀ y ∈ wordSubmodule K S d,
          φ (x * y) *ᵥ v = (φ x * φ y) *ᵥ v) ∧
        Function.Injective (fun w : W ↦ φ (w : A) *ᵥ v)) :=
  (rfl)

/-- Logical characterization of `IsRootVector`. -/
@[simp]
theorem isRootVector_iff (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (d : ℕ) {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K)
    (W : Submodule K A) (v : Fin n → K) :
    IsRootVector K S d φ W v ↔
      (∀ x ∈ wordSubmodule K S d, ∀ y ∈ wordSubmodule K S d,
        φ (x * y) *ᵥ v = (φ x * φ y) *ᵥ v) ∧
      Function.Injective (fun w : W ↦ φ (w : A) *ᵥ v) :=
  Iff.rfl

/-- `d`-multiplicativity of `φ` at a `W`-root vector `v` on `wordSubmodule K S d`. -/
theorem IsRootVector.mul_apply {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d n : ℕ} {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} {W : Submodule K A}
    {v : Fin n → K} (hv : IsRootVector K S d φ W v)
    {x y : A} (hx : x ∈ wordSubmodule K S d) (hy : y ∈ wordSubmodule K S d) :
    φ (x * y) *ᵥ v = (φ x * φ y) *ᵥ v :=
  hv.1 x hx y hy

/-- Injectivity of `(evalAtVec φ v).comp W.subtype` for a `W`-root vector `v`. -/
theorem IsRootVector.injective {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d n : ℕ} {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} {W : Submodule K A}
    {v : Fin n → K} (hv : IsRootVector K S d φ W v) :
    Function.Injective ((evalAtVec φ v).comp W.subtype) :=
  hv.2

/-- Monotonicity of `IsRootVector` in the degree `d` and subspace `W`. -/
theorem IsRootVector.mono {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d₁ d₂ n : ℕ} (hd : d₁ ≤ d₂) {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K}
    {W₁ W₂ : Submodule K A} (hW : W₁ ≤ W₂) {v : Fin n → K}
    (hv : IsRootVector K S d₂ φ W₂ v) :
    IsRootVector K S d₁ φ W₁ v := by
  refine ⟨fun x hx y hy ↦ hv.1 x (wordSubmodule_mono K S hd hx) y (wordSubmodule_mono K S hd hy),
    hv.2.comp (Submodule.inclusion_injective hW)⟩

/-- Linear equivalence `W ≃ₗ[K] rootImage φ W v` induced by a `W`-root vector `v`. -/
noncomputable def IsRootVector.linearEquivRootImage {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d n : ℕ} {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} {W : Submodule K A}
    {v : Fin n → K} (hv : IsRootVector K S d φ W v) :
    W ≃ₗ[K] rootImage φ W v :=
  (LinearEquiv.ofInjective ((evalAtVec φ v).comp W.subtype) hv.2).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_comp, Submodule.range_subtype, rootImage_def]))

/-- Pointwise evaluation of `IsRootVector.linearEquivRootImage`. -/
@[simp]
theorem IsRootVector.coe_linearEquivRootImage_apply {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d n : ℕ} {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} {W : Submodule K A}
    {v : Fin n → K} (hv : IsRootVector K S d φ W v) (w : W) :
    (hv.linearEquivRootImage w : Fin n → K) = φ (w : A) *ᵥ v :=
  (rfl)

/-- If `v` is a `W`-root vector for `φ`, then `W` is finite-dimensional over `K`. -/
theorem IsRootVector.finite {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d n : ℕ} {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} {W : Submodule K A}
    {v : Fin n → K} (hv : IsRootVector K S d φ W v) :
    Module.Finite K W :=
  Module.Finite.of_injective ((evalAtVec φ v).comp W.subtype) hv.2

/-- If `v` is a `W`-root vector for `φ`, then `finrank K (rootImage φ W v) = finrank K W`. -/
theorem finrank_rootImage_of_isRootVector {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d n : ℕ} {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} {W : Submodule K A}
    {v : Fin n → K} (hv : IsRootVector K S d φ W v) :
    Module.finrank K ↥(rootImage φ W v) = Module.finrank K ↥W :=
  hv.linearEquivRootImage.symm.finrank_eq

end RootVector

/-! ### 2. Disjoint Root Vectors (`lem:root`) -/

section DisjointRootVector

/-- Restricting a linear map `f : V →ₗ[K] Q` to a subspace `U ≤ V` drops rank by at most the
codimension `finrank K V - finrank K U`. -/
private lemma finrank_le_finrank_range_comp_subtype_add {K V Q : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [AddCommGroup Q] [Module K Q]
    (f : V →ₗ[K] Q) (U : Submodule K V) :
    Module.finrank K ↥(LinearMap.range f) + Module.finrank K ↥U ≤
      Module.finrank K ↥(LinearMap.range (f.comp U.subtype)) + Module.finrank K V := by
  have hrn_f := f.finrank_range_add_finrank_ker
  have hrn_U := (f.comp U.subtype).finrank_range_add_finrank_ker
  have hker_le : Module.finrank K ↥(LinearMap.ker (f.comp U.subtype)) ≤
      Module.finrank K ↥(LinearMap.ker f) := by
    let g : LinearMap.ker (f.comp U.subtype) →ₗ[K] LinearMap.ker f :=
      { toFun := fun v ↦ ⟨v.1.1, LinearMap.mem_ker.mp v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hg : Function.Injective g := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f ↦ z.1) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hg
  omega

/-- Postcomposing a linear map `g : U →ₗ[K] V` with `E.mkQ : V →ₗ[K] V ⧸ E` drops rank by at most
`finrank K E`. -/
private lemma finrank_range_le_finrank_range_mkQ_comp_add {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (g : U →ₗ[K] V) (E : Submodule K V) :
    Module.finrank K ↥(LinearMap.range g) ≤
      Module.finrank K ↥(LinearMap.range (E.mkQ.comp g)) + Module.finrank K ↥E := by
  let q : LinearMap.range g →ₗ[K] V ⧸ E := E.mkQ.comp (LinearMap.range g).subtype
  have hrn := q.finrank_range_add_finrank_ker
  have hrange_eq : LinearMap.range q = LinearMap.range (E.mkQ.comp g) := by
    ext z
    simp only [q, LinearMap.mem_range, LinearMap.comp_apply, Submodule.subtype_apply]
    constructor
    · rintro ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨g u, ⟨u, rfl⟩⟩, rfl⟩
  have hker_le : Module.finrank K ↥(LinearMap.ker q) ≤ Module.finrank K ↥E := by
    let ι : LinearMap.ker q →ₗ[K] E :=
      { toFun := fun x ↦ ⟨x.1.1, (Submodule.Quotient.mk_eq_zero E).mp (LinearMap.mem_ker.mp x.2)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hι : Function.Injective ι := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : E ↦ z.1) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hι
  rw [hrange_eq] at hrn
  omega

/-- Given operators `T : Fin m → (U →ₗ[K] Q)` where `Q = V ⧸ E` and a point `u : U` at which
`fun i ↦ E.mkQ (S i u)` is linearly independent for `S : Fin m → (U →ₗ[K] V)` indexed by a basis
`b : Basis (Fin m) K W`, the induced map `w ↦ ...` is injective on `W` and its image is disjoint
from `E`. -/
private lemma injective_and_disjoint_of_linearIndependent_mkQ {K W V : Type*} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K W) (ev : W →ₗ[K] V) (E : Submodule K V)
    (hli : LinearIndependent K (fun i : Fin m ↦ E.mkQ (ev (b i)))) :
    Function.Injective ev ∧ Disjoint (LinearMap.range ev) E := by
  have hker_comp : LinearMap.ker (E.mkQ.comp ev) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro w₁ w₂ heq
    have h0 : (E.mkQ.comp ev) (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero]; exact heq
    set w := w₁ - w₂
    have hw_sum : w = ∑ i : Fin m, b.repr w i • b i := (b.sum_repr w).symm
    have hcomb : ∑ i : Fin m, b.repr w i • E.mkQ (ev (b i)) = 0 := by
      calc ∑ i : Fin m, b.repr w i • E.mkQ (ev (b i))
          = (E.mkQ.comp ev) (∑ i : Fin m, b.repr w i • b i) := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (map_smul (E.mkQ.comp ev) _ _).symm
        _ = (E.mkQ.comp ev) w := by rw [← hw_sum]
        _ = 0 := h0
    have hrepr0 : ∀ i : Fin m, b.repr w i = 0 :=
      Fintype.linearIndependent_iff.mp hli (fun i ↦ b.repr w i) hcomb
    have hw0 : w = 0 := by
      rw [hw_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hrepr0 i, zero_smul]
    exact sub_eq_zero.mp hw0
  refine ⟨fun w₁ w₂ heq ↦ ?_, disjoint_iff.mpr ?_⟩
  · apply LinearMap.ker_eq_bot.mp hker_comp
    simp [LinearMap.comp_apply, heq]
  · refine eq_bot_iff.mpr ?_
    rintro _ ⟨⟨w, rfl⟩, hwE⟩
    have hmk0 : w ∈ LinearMap.ker (E.mkQ.comp ev) := by
      simpa [LinearMap.mem_ker, LinearMap.comp_apply] using
        (Submodule.Quotient.mk_eq_zero E).mpr hwE
    have hw0 : w = 0 := (Submodule.mem_bot K).mp (hker_comp ▸ hmk0)
    simp [hw0]

/-- **Disjoint root-vector lemma** (`lem:root`): if `φ : A →ₗ[K] Matrix (Fin n) (Fin n) K` is a
`d`-approximation, `W ≤ wordSubmodule K S d`, and `E ≤ Fin n → K` has dimension at most
`(1 - 2 / d) * n - finrank K W`, then there exists a `W`-root vector `v : Fin n → K` for `φ` such
that `rootImage φ W v` is disjoint from `E`. -/
theorem exists_isRootVector_disjoint {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d n : ℕ} {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K}
    (hφ : IsDApprox K S d φ) {W : Submodule K A} (hW : W ≤ wordSubmodule K S d)
    (E : Submodule K (Fin n → K))
    (hE : (Module.finrank K ↥E : ℝ) ≤
      (1 - 2 / (d : ℝ)) * (n : ℝ) - (Module.finrank K ↥W : ℝ)) :
    ∃ v : Fin n → K, IsRootVector K S d φ W v ∧ Disjoint (rootImage φ W v) E := by
  classical
  have hW_fin : Module.Finite K W :=
    Module.Finite.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  obtain ⟨hd, U, hmul, hU_dim, hrank⟩ := (isDApprox_iff K S d φ).mp hφ
  set m := Module.finrank K ↥W
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hW_bot : W = ⊥ := Submodule.finrank_eq_zero.mp hm0
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy
      exact hmul x hx y hy 0 U.zero_mem
    · subst hW_bot
      intro w₁ w₂ _
      exact Subsingleton.elim w₁ w₂
    · subst hW_bot
      rw [rootImage_def, Submodule.map_bot]
      exact disjoint_bot_left
  · let b : Module.Basis (Fin m) K W := Module.finBasis K W
    let T : Fin m → (U →ₗ[K] (Fin n → K) ⧸ E) :=
      fun i ↦ E.mkQ.comp ((φ (b i : A)).mulVecLin.comp U.subtype)
    have hnot_lld : ¬ LinearMap.IsLocallyLinearlyDependent T := by
      intro hlld
      obtain ⟨α, hα, _, hdim_le⟩ :=
        LinearMap.exists_finrank_range_le_of_isLocallyLinearlyDependent hlld
      let w : W := ∑ i : Fin m, α i • b i
      have hw_ne : (w : A) ≠ 0 := by
        intro hw0
        have hw0' : w = 0 := Subtype.ext hw0
        apply hα
        ext i
        exact Fintype.linearIndependent_iff.mp b.linearIndependent α hw0' i
      have hw_mem : (w : A) ∈ wordSubmodule K S d := hW w.2
      have hT_sum : (∑ i : Fin m, α i • T i) =
          E.mkQ.comp ((φ (w : A)).mulVecLin.comp U.subtype) := by
        ext u
        simp only [T, w, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
          Matrix.mulVecLin_apply]
      have hφw_norm : 1 - 1 / (d : ℝ) ≤ (φ (w : A)).normRank := hrank (w : A) hw_mem hw_ne
      have hn_pos : 0 < n := by
        by_contra hn0
        have hn0' : n = 0 := Nat.eq_zero_of_not_pos hn0
        subst hn0'
        have hE_nonneg : (0 : ℝ) ≤ (Module.finrank K ↥E : ℝ) := Nat.cast_nonneg _
        have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
        simp only [CharP.cast_eq_zero, mul_zero, zero_sub] at hE
        linarith
      have hφw_rank : (1 - 1 / (d : ℝ)) * (n : ℝ) ≤
          (Module.finrank K ↥(LinearMap.range (φ (w : A)).mulVecLin) : ℝ) := by
        rw [Matrix.normRank_def] at hφw_norm
        have h1 := (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mp hφw_norm
        exact h1
      have hres_nat := finrank_le_finrank_range_comp_subtype_add (φ (w : A)).mulVecLin U
      rw [Module.finrank_fin_fun] at hres_nat
      have hres_real : (Module.finrank K ↥(LinearMap.range (φ (w : A)).mulVecLin) : ℝ) +
          (Module.finrank K ↥U : ℝ) ≤
          (Module.finrank K ↥(LinearMap.range ((φ (w : A)).mulVecLin.comp U.subtype)) : ℝ) +
          (n : ℝ) := by exact_mod_cast hres_nat
      have hquot_nat :=
        finrank_range_le_finrank_range_mkQ_comp_add ((φ (w : A)).mulVecLin.comp U.subtype) E
      have hquot_real :
          (Module.finrank K ↥(LinearMap.range ((φ (w : A)).mulVecLin.comp U.subtype)) : ℝ) ≤
          (Module.finrank K ↥(LinearMap.range
            (E.mkQ.comp ((φ (w : A)).mulVecLin.comp U.subtype))) : ℝ) +
          (Module.finrank K ↥E : ℝ) := by exact_mod_cast hquot_nat
      rw [hT_sum] at hdim_le
      have hdim_real :
          (Module.finrank K ↥(LinearMap.range
            (E.mkQ.comp ((φ (w : A)).mulVecLin.comp U.subtype))) : ℝ) ≤
          ((m : ℝ) - 1) := by
        have hadd : Module.finrank K ↥(LinearMap.range
            (E.mkQ.comp ((φ (w : A)).mulVecLin.comp U.subtype))) + 1 ≤ m := by omega
        have hadd_real : (Module.finrank K ↥(LinearMap.range
            (E.mkQ.comp ((φ (w : A)).mulVecLin.comp U.subtype))) : ℝ) + 1 ≤ (m : ℝ) := by
          exact_mod_cast hadd
        linarith
      have hident : (1 - 1 / (d : ℝ)) * (n : ℝ) + (1 - 1 / (d : ℝ)) * (n : ℝ) - (n : ℝ) =
          (1 - 2 / (d : ℝ)) * (n : ℝ) := by ring
      linarith
    rw [LinearMap.isLocallyLinearlyDependent_def] at hnot_lld
    push Not at hnot_lld
    obtain ⟨u, hu_li⟩ := hnot_lld
    have hpair :=
      injective_and_disjoint_of_linearIndependent_mkQ b ((evalAtVec φ u.1).comp W.subtype) E
        hu_li
    refine ⟨u.1, ⟨fun x hx y hy ↦ hmul x hx y hy u.1 u.2, hpair.1⟩, ?_⟩
    have hrange : LinearMap.range ((evalAtVec φ u.1).comp W.subtype) = rootImage φ W u.1 := by
      rw [LinearMap.range_comp, Submodule.range_subtype, rootImage_def]
    exact hrange ▸ hpair.2

end DisjointRootVector

/-! ### 3. Linear Monotiling of `d`-Approximations (`lem:monotiling`) -/

section MonotilingApprox

/-- Deterministic monotile count `⌈((1 - 2 / d) * n - dimW) / dimW⌉₊` for Lemma `lem:monotiling`,
depending only on `d`, `n`, and `dimW` (and independent of the `d`-approximation `φ`). -/
noncomputable def monotilingCount (d n dimW : ℕ) : ℕ :=
  Nat.ceil (((1 - 2 / (d : ℝ)) * (n : ℝ) - (dimW : ℝ)) / (dimW : ℝ))

/-- Definitional unfolding of `monotilingCount`. -/
theorem monotilingCount_def (d n dimW : ℕ) :
    monotilingCount d n dimW =
      Nat.ceil (((1 - 2 / (d : ℝ)) * (n : ℝ) - (dimW : ℝ)) / (dimW : ℝ)) :=
  (rfl)

/-- Lower bound `(1 - 2 / d) * n - dimW ≤ monotilingCount d n dimW * dimW` for `0 < dimW`. -/
theorem le_monotilingCount_mul (d n : ℕ) {dimW : ℕ} (hW : 0 < dimW) :
    (1 - 2 / (d : ℝ)) * (n : ℝ) - (dimW : ℝ) ≤ (monotilingCount d n dimW : ℝ) * (dimW : ℝ) := by
  have hW_pos : (0 : ℝ) < (dimW : ℝ) := Nat.cast_pos.mpr hW
  rw [← div_le_iff₀ hW_pos, monotilingCount_def]
  exact Nat.le_ceil _

/-- Adding one disjoint summand to an independent finite family of submodules on `Fin r` produces
an independent family on `Fin (r + 1)`. -/
private lemma iSupIndep_snoc {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} {F : Fin r → Submodule K V} (hF : iSupIndep F)
    {G : Submodule K V} (hdisj : Disjoint G (⨆ i, F i)) :
    iSupIndep (Fin.snoc F G) := by
  classical
  rw [iSupIndep_iff_supIndep_univ] at hF ⊢
  have huniv_succ :
      (Finset.univ : Finset (Fin (r + 1))) =
        insert (Fin.last r) ((Finset.univ : Finset (Fin r)).map Fin.castSuccEmb) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
      true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, trivial, rfl⟩) j
  have hmap : ((Finset.univ : Finset (Fin r)).map Fin.castSuccEmb).SupIndep (Fin.snoc F G) := by
    rw [Finset.supIndep_map]
    convert hF using 1
    ext i
    simp
  have hsup_eq :
      ((Finset.univ : Finset (Fin r)).map Fin.castSuccEmb).sup (Fin.snoc F G) = ⨆ i, F i := by
    rw [Finset.sup_map, Finset.sup_univ_eq_iSup]
    refine iSup_congr fun i ↦ ?_
    simp
  rw [huniv_succ]
  refine hmap.insert ?_
  rw [Fin.snoc_last, hsup_eq]
  exact hdisj

/-- Dimension of the supremum of an independent `Fin r`-indexed family of finite-dimensional
submodules equals the sum of their dimensions. -/
theorem finrank_iSup_of_iSupIndep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {r : ℕ} (F : Fin r → Submodule K V) [∀ i, Module.Finite K ↥(F i)]
    (hF : iSupIndep F) :
    Module.finrank K ↥(⨆ i, F i) = ∑ i, Module.finrank K ↥(F i) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    let F₀ : Fin r → Submodule K V := fun i ↦ F i.castSucc
    have hF₀ : iSupIndep F₀ := hF.comp (Fin.castSucc_injective r)
    have hdisj : Disjoint (F (Fin.last r)) (⨆ i : Fin r, F₀ i) := by
      refine (hF (Fin.last r)).mono_right ?_
      refine iSup_le fun i ↦ ?_
      exact le_iSup₂_of_le i.castSucc (Fin.castSucc_ne_last i) le_rfl
    have hsup_split : (⨆ i : Fin (r + 1), F i) = (⨆ i : Fin r, F₀ i) ⊔ F (Fin.last r) := by
      refine le_antisymm ?_
        (sup_le (iSup_le fun i ↦ le_iSup F i.castSucc) (le_iSup F (Fin.last r)))
      refine iSup_le fun i ↦ ?_
      exact Fin.lastCases le_sup_right (fun j ↦ le_sup_of_le_left (le_iSup F₀ j)) i
    have hfin₀ : Module.Finite K ↥(⨆ i : Fin r, F₀ i) := by
      classical
      have heq : (⨆ i : Fin r, F₀ i) = Finset.univ.sup F₀ := (Finset.sup_univ_eq_iSup F₀).symm
      rw [heq]
      refine Module.Finite.iff_fg.mpr ?_
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty => simpa using Submodule.fg_bot
      | insert j s _ hs =>
        rw [Finset.sup_insert]
        exact (Module.Finite.iff_fg.mp inferInstance).sup hs
    have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq (⨆ i : Fin r, F₀ i) (F (Fin.last r))
    rw [hdisj.symm.eq_bot, finrank_bot, add_zero] at hsum_dim
    rw [hsup_split, hsum_dim, ih F₀ hF₀, Fin.sum_univ_castSucc]

/-- **Linear monotiling lemma** (`lem:monotiling`): for any `d`-approximation `φ` and any
nontrivial subspace `W ≤ wordSubmodule K S d`, there exist `ℓ = monotilingCount d n (finrank K W)`
`W`-root vectors `v : Fin ℓ → Fin n → K` such that the subspaces `rootImage φ W (v i)` are
independent, their supremum has exact dimension `ℓ * finrank K W`, and
`(1 - 2 / d) * n - finrank K W ≤ finrank K (⨆ i, rootImage φ W (v i))`. -/
theorem exists_monotiling {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {S : Finset A} {d n : ℕ} {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K}
    (hφ : IsDApprox K S d φ) {W : Submodule K A} (hW : W ≤ wordSubmodule K S d)
    (hW_ne : W ≠ ⊥) :
    ∃ v : Fin (monotilingCount d n (Module.finrank K ↥W)) → Fin n → K,
      (∀ i, IsRootVector K S d φ W (v i)) ∧
      iSupIndep (fun i ↦ rootImage φ W (v i)) ∧
      Module.finrank K ↥(⨆ i, rootImage φ W (v i)) =
        monotilingCount d n (Module.finrank K ↥W) * Module.finrank K ↥W ∧
      (1 - 2 / (d : ℝ)) * (n : ℝ) - (Module.finrank K ↥W : ℝ) ≤
        (Module.finrank K ↥(⨆ i, rootImage φ W (v i)) : ℝ) := by
  have hW_fin : Module.Finite K W :=
    Module.Finite.of_injective (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  set dimW := Module.finrank K ↥W
  have hdimW_pos : 0 < dimW := Submodule.one_le_finrank_iff.mpr hW_ne
  set ℓ := monotilingCount d n dimW
  suffices hind : ∀ r : ℕ, r ≤ ℓ →
      ∃ v : Fin r → Fin n → K,
        (∀ i, IsRootVector K S d φ W (v i)) ∧
        iSupIndep (fun i ↦ rootImage φ W (v i)) ∧
        Module.finrank K ↥(⨆ i, rootImage φ W (v i)) = r * dimW by
    obtain ⟨v, hroot, hindep, hdim_eq⟩ := hind ℓ le_rfl
    refine ⟨v, hroot, hindep, hdim_eq, ?_⟩
    rw [hdim_eq, Nat.cast_mul]
    exact le_monotilingCount_mul d n hdimW_pos
  intro r hr
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, iSupIndep_subsingleton _, ?_⟩
    simp
  | succ r ih =>
    obtain ⟨v, hroot, hindep, hdim_eq⟩ := ih (Nat.le_of_succ_le hr)
    let E : Submodule K (Fin n → K) := ⨆ i, rootImage φ W (v i)
    have hr_lt : r < ℓ := Nat.lt_of_succ_le hr
    have hE_le : (Module.finrank K ↥E : ℝ) ≤
        (1 - 2 / (d : ℝ)) * (n : ℝ) - (dimW : ℝ) := by
      have hceil_lt : (r : ℝ) <
          (((1 - 2 / (d : ℝ)) * (n : ℝ) - (dimW : ℝ)) / (dimW : ℝ)) := by
        by_contra hge
        have hle_ceil : ℓ ≤ r := Nat.ceil_le.mpr (not_lt.mp hge)
        omega
      have hmul := (lt_div_iff₀ (Nat.cast_pos.mpr hdimW_pos)).mp hceil_lt
      have hEdim : (Module.finrank K ↥E : ℝ) = (r : ℝ) * (dimW : ℝ) := by
        exact_mod_cast hdim_eq
      linarith
    obtain ⟨u, hu_root, hu_disj⟩ := exists_isRootVector_disjoint hφ hW E hE_le
    let v' : Fin (r + 1) → Fin n → K := Fin.snoc v u
    have hroot' : ∀ i, IsRootVector K S d φ W (v' i) := by
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [v'] using hu_root
      · simpa [v'] using hroot j
    have hindep' : iSupIndep (fun i ↦ rootImage φ W (v' i)) := by
      have hfn : (fun i ↦ rootImage φ W (v' i)) =
          Fin.snoc (fun j ↦ rootImage φ W (v j)) (rootImage φ W u) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [v']
      rw [hfn]
      exact iSupIndep_snoc hindep hu_disj
    refine ⟨v', hroot', hindep', ?_⟩
    rw [finrank_iSup_of_iSupIndep _ hindep']
    have hterm : ∀ i, Module.finrank K ↥(rootImage φ W (v' i)) = dimW :=
      fun i ↦ finrank_rootImage_of_isRootVector (hroot' i)
    simp [hterm]

end MonotilingApprox

/-! ### 4. Linear Monotiling of Invariant Subspaces (`cor:tiling`) -/

section SubspaceMonotiling

/-- For a nonzero finite-dimensional submodule `W ≤ A` of an infinite-dimensional domain `A`
generated by `S`, the filtration multiples `wordSubmodule K S k * W` grow strictly in dimension at
every step `k`: `finrank K W + k ≤ finrank K (wordSubmodule K S k * W)`. -/
private lemma add_le_finrank_wordSubmodule_mul_of_not_finiteDimensional {K A : Type*} [Field K]
    [Ring A] [IsDomain A] [Algebra K A] {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    (hinf : ¬ FiniteDimensional K A) {W : Submodule K A} [Module.Finite K W] (hW_ne : W ≠ ⊥)
    (k : ℕ) :
    Module.finrank K ↥W + k ≤ Module.finrank K ↥(wordSubmodule K S k * W) := by
  induction k with
  | zero =>
    have h0 : wordSubmodule K S 0 * W = W := by
      refine le_antisymm ?_ (fun w hw ↦ ?_)
      · rw [wordSubmodule_def, wordFinset_zero, Finset.coe_singleton, Submodule.mul_le]
        rintro x hx w hw
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simpa [Algebra.smul_def] using W.smul_mem c hw
      · simpa [one_mul] using Submodule.mul_mem_mul (one_mem_wordSubmodule K S 0) hw
    rw [h0, Nat.add_zero]
  | succ k ih =>
    let Wk : Submodule K A := wordSubmodule K S k * W
    let Wk1 : Submodule K A := wordSubmodule K S (k + 1) * W
    have hWk_fin : Module.Finite K ↥Wk := finite_mul_submodule (wordSubmodule K S k) W
    have hWk1_fin : Module.Finite K ↥Wk1 := finite_mul_submodule (wordSubmodule K S (k + 1)) W
    have hle : Wk ≤ Wk1 := by
      rw [Submodule.mul_le]
      exact fun x hx w hw ↦ Submodule.mul_mem_mul (wordSubmodule_mono K S (Nat.le_succ k) hx) hw
    have hne : Wk ≠ Wk1 := by
      intro heq
      have hS_stab : ∀ s ∈ S, ∀ z ∈ Wk, s * z ∈ Wk := by
        intro s hs z hz
        rw [heq]
        refine Submodule.mul_induction_on hz ?_ ?_
        · intro x hx w hw
          have hsx : s * x ∈ wordSubmodule K S (k + 1) := by
            simpa [Nat.add_comm] using
              mul_mem_wordSubmodule K (mem_wordSubmodule_of_mem K S hs (le_refl 1)) hx
          rw [← mul_assoc]
          exact Submodule.mul_mem_mul hsx hw
        · intro x y hx hy
          rw [mul_add]
          exact Wk1.add_mem hx hy
      have hr_stab : ∀ r : ℕ, ∀ x ∈ wordFinset S r, ∀ z ∈ Wk, x * z ∈ Wk := by
        intro r
        induction r with
        | zero =>
          intro x hx z hz
          rw [mem_wordFinset_zero] at hx
          simpa [hx] using hz
        | succ r ihr =>
          intro x hx z hz
          rcases (mem_wordFinset_succ S r).mp hx with hxr | ⟨s, hs, u, hu, rfl⟩
          · exact ihr x hxr z hz
          · rw [mul_assoc]
            exact hS_stab s hs (u * z) (ihr u hu z hz)
      have hsub_stab : ∀ r : ℕ, ∀ y ∈ wordSubmodule K S r, ∀ z ∈ Wk, y * z ∈ Wk := by
        intro r y hy z hz
        rw [wordSubmodule_def] at hy
        refine Submodule.span_induction (fun x hx ↦ hr_stab r x hx z hz)
          (by simp) (fun a b _ _ ha hb ↦ by rw [add_mul]; exact Wk.add_mem ha hb)
          (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact Wk.smul_mem c ha) hy
      obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      have hw₀_Wk : w₀ ∈ Wk := by
        simpa [one_mul] using Submodule.mul_mem_mul (one_mem_wordSubmodule K S k) hw₀_mem
      let f : A →ₗ[K] Wk :=
        { toFun := fun a ↦ ⟨a * w₀,
            let ⟨r, hr⟩ := exists_mem_wordSubmodule K hS a
            hsub_stab r a hr w₀ hw₀_Wk⟩
          map_add' := fun a b ↦ Subtype.ext (add_mul a b w₀)
          map_smul' := fun c a ↦ Subtype.ext (smul_mul_assoc c a w₀) }
      have hf_inj : Function.Injective f := fun a b hab ↦
        mul_right_cancel₀ hw₀_ne (congrArg Subtype.val hab)
      exact hinf (Module.Finite.of_injective f hf_inj)
    have hlt_dim : Module.finrank K ↥Wk < Module.finrank K ↥Wk1 :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
    change Module.finrank K ↥W + k ≤ Module.finrank K ↥Wk at ih
    change Module.finrank K ↥W + (k + 1) ≤ Module.finrank K ↥Wk1
    omega

/-- Lower bound on `finrank K (W ⊓ W.comap (LinearMap.mulLeft K x))` when `1 ∈ V`, `x ∈ V`, and
`W` is `(V, δ)`-invariant over a domain `A`. -/
private lemma le_finrank_inf_comap_mulLeft {K A : Type*} [Field K] [Ring A] [IsDomain A]
    [Algebra K A] {V W : Submodule K A} [Module.Finite K W] [Module.Finite K ↥(V * W)]
    (h1 : (1 : A) ∈ V) {δ : ℝ}
    (hinv : (Module.finrank K ↥(V * W) : ℝ) < (1 + δ) * (Module.finrank K ↥W : ℝ))
    (hδ_nonneg : 0 ≤ δ) {x : A} (hx : x ∈ V) :
    (1 - δ) * (Module.finrank K ↥W : ℝ) ≤
      (Module.finrank K ↥(W ⊓ W.comap (LinearMap.mulLeft K x)) : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have hcomap : W.comap (LinearMap.mulLeft K (0 : A)) = ⊤ := by
      ext w; simp
    rw [hcomap, inf_top_eq]
    have hW_nonneg : (0 : ℝ) ≤ (Module.finrank K ↥W : ℝ) := Nat.cast_nonneg _
    nlinarith
  · let mx : A →ₗ[K] A := LinearMap.mulLeft K x
    have hmx_inj : Function.Injective mx := mul_right_injective₀ hx0
    let xW : Submodule K A := W.map mx
    have hxW_fin : Module.Finite K ↥xW := Module.Finite.map W mx
    have hxW_dim : Module.finrank K ↥xW = Module.finrank K ↥W :=
      (Submodule.equivMapOfInjective mx hmx_inj W).symm.finrank_eq
    have hsup_le : W ⊔ xW ≤ V * W := by
      refine sup_le ?_ ?_
      · intro w hw
        simpa [one_mul] using Submodule.mul_mem_mul h1 hw
      · rintro _ ⟨w, hw, rfl⟩
        exact Submodule.mul_mem_mul hx hw
    have hsup_dim : Module.finrank K ↥(W ⊔ xW) ≤ Module.finrank K ↥(V * W) :=
      Submodule.finrank_mono hsup_le
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W xW
    have hinf_eq :
        Module.finrank K ↥(W ⊓ W.comap mx) = Module.finrank K ↥(W ⊓ xW) := by
      have himg : Submodule.map mx (W ⊓ W.comap mx) = xW ⊓ W := by
        ext z
        simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap, xW]
        constructor
        · rintro ⟨w, ⟨hw, hxw⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, hxw⟩
        · rintro ⟨⟨w, hw, rfl⟩, hxw⟩
          exact ⟨w, ⟨hw, hxw⟩, rfl⟩
      have heq1 := (Submodule.equivMapOfInjective mx hmx_inj (W ⊓ W.comap mx)).finrank_eq
      rw [heq1, himg, inf_comm]
    have hmod_real :
        (Module.finrank K ↥(W ⊔ xW) : ℝ) + (Module.finrank K ↥(W ⊓ xW) : ℝ) =
          (Module.finrank K ↥W : ℝ) + (Module.finrank K ↥xW : ℝ) := by
      exact_mod_cast hmod
    have hsup_real : (Module.finrank K ↥(W ⊔ xW) : ℝ) ≤ (Module.finrank K ↥(V * W) : ℝ) :=
      Nat.cast_le.mpr hsup_dim
    have hxW_real : (Module.finrank K ↥xW : ℝ) = (Module.finrank K ↥W : ℝ) :=
      Nat.cast_inj.mpr hxW_dim
    have hinf_real :
        (Module.finrank K ↥(W ⊓ W.comap mx) : ℝ) = (Module.finrank K ↥(W ⊓ xW) : ℝ) :=
      Nat.cast_inj.mpr hinf_eq
    linarith

/-- Lower bound on the intersection `⨅ x ∈ B, (W ⊓ P x)` inside a finite-dimensional subspace `W`
when each `W ⊓ P x` has dimension at least `(1 - δ) * finrank K W`. -/
private lemma le_finrank_biInf_inf {K A ι : Type*} [Field K] [AddCommGroup A] [Module K A]
    (W : Submodule K A) [Module.Finite K W] (B : Finset ι) (P : ι → Submodule K A)
    {δ : ℝ} (hP : ∀ x ∈ B, (1 - δ) * (Module.finrank K ↥W : ℝ) ≤
      (Module.finrank K ↥(W ⊓ P x) : ℝ)) :
    (1 - (B.card : ℝ) * δ) * (Module.finrank K ↥W : ℝ) ≤
      (Module.finrank K ↥(W ⊓ ⨅ x ∈ B, P x) : ℝ) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have htop : (⨅ x ∈ (∅ : Finset ι), P x) = ⊤ := by simp
    rw [htop, inf_top_eq]
    simp
  | insert a s ha ih =>
    have hsplit : W ⊓ (⨅ x ∈ insert a s, P x) = (W ⊓ P a) ⊓ (W ⊓ ⨅ x ∈ s, P x) := by
      ext z
      simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_insert]
      constructor
      · rintro ⟨hzW, hz⟩
        exact ⟨⟨hzW, hz a (Or.inl rfl)⟩, ⟨hzW, fun x hx ↦ hz x (Or.inr hx)⟩⟩
      · rintro ⟨⟨hzW, hza⟩, ⟨_, hzs⟩⟩
        refine ⟨hzW, fun x hx ↦ ?_⟩
        rcases hx with rfl | hxs
        · exact hza
        · exact hzs x hxs
    have hfin1 : Module.Finite K ↥(W ⊓ P a) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    have hfin2 : Module.Finite K ↥(W ⊓ ⨅ x ∈ s, P x) :=
      Module.Finite.of_injective (Submodule.inclusion inf_le_left)
        (Submodule.inclusion_injective inf_le_left)
    have hsup_le : (W ⊓ P a) ⊔ (W ⊓ ⨅ x ∈ s, P x) ≤ W := sup_le inf_le_left inf_le_left
    have hsup_dim :
        (Module.finrank K ↥((W ⊓ P a) ⊔ (W ⊓ ⨅ x ∈ s, P x)) : ℝ) ≤
          (Module.finrank K ↥W : ℝ) :=
      Nat.cast_le.mpr (Submodule.finrank_mono hsup_le)
    have hmod :
        (Module.finrank K ↥((W ⊓ P a) ⊔ (W ⊓ ⨅ x ∈ s, P x)) : ℝ) +
          (Module.finrank K ↥((W ⊓ P a) ⊓ (W ⊓ ⨅ x ∈ s, P x)) : ℝ) =
          (Module.finrank K ↥(W ⊓ P a) : ℝ) + (Module.finrank K ↥(W ⊓ ⨅ x ∈ s, P x) : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ P a) (W ⊓ ⨅ x ∈ s, P x)
    have ha_dim := hP a (Finset.mem_insert_self a s)
    have hs_dim := ih (fun x hx ↦ hP x (Finset.mem_insert_of_mem hx))
    rw [hsplit, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hident :
        (1 - ((s.card : ℝ) + 1) * δ) * (Module.finrank K ↥W : ℝ) =
          (1 - δ) * (Module.finrank K ↥W : ℝ) +
            (1 - (s.card : ℝ) * δ) * (Module.finrank K ↥W : ℝ) -
            (Module.finrank K ↥W : ℝ) := by ring
    linarith

/-- One-step disjoint right-translate lemma inside an invariant subspace `W`: if `U ≤ W` satisfies
`V * U ≤ W`, `V ≠ ⊥`, and `finrank K E ≤ finrank K U - finrank K V`, then there exists `u ∈ U`
such that `V.map (mulRight K u) ≤ W`, `finrank K (V.map (mulRight K u)) = finrank K V`, and
`Disjoint (V.map (mulRight K u)) E`. -/
private lemma exists_mulRight_disjoint_of_le {K A : Type*} [Field K] [Ring A] [IsDomain A]
    [Algebra K A] {V W U E : Submodule K A} [Module.Finite K V] [Module.Finite K W]
    (hV_ne : V ≠ ⊥) (hUW : U ≤ W) (hEW : E ≤ W)
    (hVU : ∀ v ∈ V, ∀ u ∈ U, v * u ∈ W)
    (hE_dim : Module.finrank K ↥E + Module.finrank K ↥V ≤ Module.finrank K ↥U) :
    ∃ u : A,
      V.map (LinearMap.mulRight K u) ≤ W ∧
      Module.finrank K ↥(V.map (LinearMap.mulRight K u)) = Module.finrank K ↥V ∧
      Disjoint (V.map (LinearMap.mulRight K u)) E := by
  classical
  have hU_fin : Module.Finite K U :=
    Module.Finite.of_injective (Submodule.inclusion hUW) (Submodule.inclusion_injective hUW)
  have hE_fin : Module.Finite K E :=
    Module.Finite.of_injective (Submodule.inclusion hEW) (Submodule.inclusion_injective hEW)
  set m := Module.finrank K ↥V
  have hm_pos : 0 < m := Submodule.one_le_finrank_iff.mpr hV_ne
  let E' : Submodule K W := E.comap W.subtype
  have hE'_eq : Submodule.map W.subtype E' = E :=
    Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hEW)
  have hE'_dim : Module.finrank K ↥E' = Module.finrank K ↥E := by
    have heq := (Submodule.equivMapOfInjective W.subtype Subtype.val_injective E').finrank_eq
    rwa [hE'_eq] at heq
  let b : Module.Basis (Fin m) K V := Module.finBasis K V
  let mulW : V → U →ₗ[K] W := fun v ↦
    { toFun := fun u ↦ ⟨v.1 * u.1, hVU v.1 v.2 u.1 u.2⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (mul_add v.1 u₁.1 u₂.1)
      map_smul' := fun c u ↦ Subtype.ext (mul_smul_comm c v.1 u.1) }
  let T : Fin m → (U →ₗ[K] W ⧸ E') := fun i ↦ E'.mkQ.comp (mulW (b i))
  have hnot_lld : ¬ LinearMap.IsLocallyLinearlyDependent T := by
    intro hlld
    obtain ⟨α, hα, _, hdim_le⟩ :=
      LinearMap.exists_finrank_range_le_of_isLocallyLinearlyDependent hlld
    let v₀ : V := ∑ i : Fin m, α i • b i
    have hv₀_ne : (v₀ : A) ≠ 0 := by
      intro h0
      apply hα
      ext i
      exact Fintype.linearIndependent_iff.mp b.linearIndependent α (Subtype.ext h0) i
    have hT_sum : (∑ i : Fin m, α i • T i) = E'.mkQ.comp (mulW v₀) := by
      ext u
      simp only [T, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      have h1 : ∑ i : Fin m, α i • E'.mkQ (mulW (b i) u) =
          E'.mkQ (∑ i : Fin m, α i • mulW (b i) u) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (map_smul E'.mkQ (α i) _).symm
      rw [h1]
      congr 1
      ext
      simp [mulW, v₀, Finset.sum_mul]
    have hmulW_inj : Function.Injective (mulW v₀) := fun u₁ u₂ heq ↦
      Subtype.ext (mul_left_cancel₀ hv₀_ne (congrArg Subtype.val heq))
    have hrange_U : Module.finrank K ↥(LinearMap.range (mulW v₀)) = Module.finrank K ↥U :=
      (LinearEquiv.ofInjective (mulW v₀) hmulW_inj).symm.finrank_eq
    have hquot := finrank_range_le_finrank_range_mkQ_comp_add (mulW v₀) E'
    rw [hrange_U, hE'_dim, ← hT_sum] at hquot
    omega
  rw [LinearMap.isLocallyLinearlyDependent_def] at hnot_lld
  push Not at hnot_lld
  obtain ⟨u, hu_li⟩ := hnot_lld
  let evW : V →ₗ[K] W :=
    { toFun := fun v ↦ ⟨v.1 * u.1, hVU v.1 v.2 u.1 u.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (add_mul v₁.1 v₂.1 u.1)
      map_smul' := fun c v ↦ Subtype.ext (smul_mul_assoc c v.1 u.1) }
  have hli' : LinearIndependent K (fun i : Fin m ↦ E'.mkQ (evW (b i))) := hu_li
  have hpair := injective_and_disjoint_of_linearIndependent_mkQ b evW E' hli'
  refine ⟨u.1, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact hVU v hv u.1 u.2
  · have hu_ne : u.1 ≠ 0 := by
      intro hu0
      obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
      have heq0 : evW ⟨v₁, hv₁⟩ = evW 0 := by
        ext; simp [evW, hu0]
      exact hv₁0 (congrArg Subtype.val (hpair.1 heq0))
    exact (Submodule.equivMapOfInjective (LinearMap.mulRight K u.1)
      (mul_left_injective₀ hu_ne) V).symm.finrank_eq
  · rw [disjoint_iff]
    refine eq_bot_iff.mpr ?_
    rintro z ⟨⟨v, hv, rfl⟩, hzE⟩
    have hzW : v * u.1 ∈ W := hVU v hv u.1 u.2
    have hmem_inf : (⟨v * u.1, hzW⟩ : W) ∈ LinearMap.range evW ⊓ E' :=
      ⟨⟨⟨v, hv⟩, rfl⟩, hzE⟩
    have hbot : LinearMap.range evW ⊓ E' = ⊥ := disjoint_iff.mp hpair.2
    rw [hbot, Submodule.mem_bot] at hmem_inf
    exact (Submodule.mem_bot K).mpr (congrArg Subtype.val hmem_inf)

/-- **Linear monotiling of invariant subspaces** (`cor:tiling`, amended): let `A` be a `K`-algebra
without zero divisors generated by `S : Finset A`, let `0 < ε`, let `V ≤ wordSubmodule K S d` be a
nontrivial subspace, and let `W ≤ A` be
`(wordSubmodule K S (2 * d), ε / (3 * |(wordFinset S (2 * d)).card|))`-invariant. Assuming either
`¬ FiniteDimensional K A` or `finrank K V ≤ (2 * ε / 3) * finrank K W`, there exist `ℓ : ℕ` and
vectors `v : Fin ℓ → A` such that the right-translate subspaces
`V.map (LinearMap.mulRight K (v i))` are independent, contained in `W`, and have codimension at
most `ε * finrank K W` in `W`. -/
theorem exists_subspace_monotiling {K A : Type*} [Field K] [Ring A] [IsDomain A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    {V W : Submodule K A} (hV : V ≤ wordSubmodule K S d) (hV_ne : V ≠ ⊥)
    (hW : IsSubspaceInvariant K (wordSubmodule K S (2 * d))
      (ε / (3 * ((wordFinset S (2 * d)).card : ℝ))) W)
    (hguard : ¬ FiniteDimensional K A ∨
      (Module.finrank K ↥V : ℝ) ≤ (2 * ε / 3) * (Module.finrank K ↥W : ℝ)) :
    ∃ (ℓ : ℕ) (v : Fin ℓ → A),
      iSupIndep (fun i ↦ V.map (LinearMap.mulRight K (v i))) ∧
      (⨆ i, V.map (LinearMap.mulRight K (v i))) ≤ W ∧
      (Module.finrank K ↥W : ℝ) -
        (Module.finrank K ↥(⨆ i, V.map (LinearMap.mulRight K (v i))) : ℝ) ≤
        ε * (Module.finrank K ↥W : ℝ) := by
  classical
  have hW_ne : W ≠ ⊥ := hW.ne_bot
  have hW_pos_nat : 0 < Module.finrank K ↥W := hW.finrank_pos
  obtain ⟨hW_fin, hVW_fin, hW_inv⟩ := (isSubspaceInvariant_iff K _ _ W).mp hW
  have hV_fin : Module.Finite K V :=
    Module.Finite.of_injective (Submodule.inclusion hV) (Submodule.inclusion_injective hV)
  by_cases hε1 : 1 ≤ ε
  · refine ⟨0, Fin.elim0, iSupIndep_subsingleton _, by simp, ?_⟩
    have hbot : (⨆ i : Fin 0, V.map (LinearMap.mulRight K (Fin.elim0 i))) = ⊥ := by simp
    rw [hbot, finrank_bot, Nat.cast_zero, sub_zero]
    have hW_nonneg : (0 : ℝ) ≤ (Module.finrank K ↥W : ℝ) := Nat.cast_nonneg _
    nlinarith
  push Not at hε1
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hV_eq : V = Submodule.span K {(1 : A)} := by
      have hsub : wordSubmodule K S 0 = Submodule.span K {(1 : A)} := by
        rw [wordSubmodule_def, wordFinset_zero, Finset.coe_singleton]
      have hdim1 : Module.finrank K ↥(Submodule.span K {(1 : A)}) = 1 :=
        finrank_span_singleton one_ne_zero
      have hV_pos : 1 ≤ Module.finrank K ↥V := Submodule.one_le_finrank_iff.mpr hV_ne
      have hle' : V ≤ Submodule.span K {(1 : A)} := hsub ▸ hV
      exact Submodule.eq_of_le_of_finrank_le hle' (by omega)
    set mW := Module.finrank K ↥W
    let bW : Module.Basis (Fin mW) K W := Module.finBasis K W
    refine ⟨mW, fun i ↦ (bW i : A), ?_, ?_, ?_⟩
    · have hmap_eq : (fun i : Fin mW ↦ V.map (LinearMap.mulRight K (bW i : A))) =
          fun i : Fin mW ↦ Submodule.map W.subtype (Submodule.span K {bW i}) := by
        ext i x
        rw [hV_eq, Submodule.map_span, Submodule.map_span, Set.image_singleton,
          Set.image_singleton]
        simp
      rw [hmap_eq]
      exact LinearMap.iSupIndep_map W.subtype Subtype.val_injective
        bW.linearIndependent.iSupIndep_span_singleton
    · refine iSup_le fun i ↦ ?_
      rw [hV_eq, Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      simp
    · have hsup_eq : (⨆ i : Fin mW, V.map (LinearMap.mulRight K (bW i : A))) = W := by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun i ↦ ?_
          rw [hV_eq, Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
          simp
        · intro w hw
          have hw' : (⟨w, hw⟩ : W) = ∑ i : Fin mW, bW.repr ⟨w, hw⟩ i • bW i :=
            (bW.sum_repr ⟨w, hw⟩).symm
          have hval : w = ∑ i : Fin mW, bW.repr ⟨w, hw⟩ i • (bW i : A) := by
            have h1 := congrArg (W.subtype) hw'
            simpa only [Submodule.subtype_apply, map_sum, map_smul] using h1
          rw [hval]
          refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
          refine Submodule.mem_iSup_of_mem i ?_
          exact ⟨1, hV_eq ▸ Submodule.subset_span rfl, one_mul _⟩
      rw [hsup_eq, sub_self]
      positivity
  · set B : Finset A := wordFinset S (2 * d)
    have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr (wordFinset_card_pos S (2 * d))
    set δ : ℝ := ε / (3 * (B.card : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hV_bound : (Module.finrank K ↥V : ℝ) ≤ (2 * ε / 3) * (Module.finrank K ↥W : ℝ) := by
      rcases hguard with hinf | hle
      · have hgrow := add_le_finrank_wordSubmodule_mul_of_not_finiteDimensional hS hinf
          hW_ne (2 * d)
        have hgrow_real : (Module.finrank K ↥W : ℝ) + (2 * (d : ℝ)) ≤
            (Module.finrank K ↥(wordSubmodule K S (2 * d) * W) : ℝ) := by
          exact_mod_cast hgrow
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
        have h2_lt : (2 : ℝ) < δ * (Module.finrank K ↥W : ℝ) := by linarith
        have hB_lt : (B.card : ℝ) < (ε / 6) * (Module.finrank K ↥W : ℝ) := by
          have hmul := mul_lt_mul_of_pos_left h2_lt hB_pos
          have hident : (B.card : ℝ) * (δ * (Module.finrank K ↥W : ℝ)) =
              (ε / 3) * (Module.finrank K ↥W : ℝ) := by
            dsimp [δ]
            field_simp [hB_pos.ne']
          linarith
        have hV_le_B : (Module.finrank K ↥V : ℝ) ≤ (B.card : ℝ) := by
          have h1 : Module.finrank K ↥V ≤ Module.finrank K ↥(wordSubmodule K S (2 * d)) :=
            Submodule.finrank_mono (hV.trans (wordSubmodule_mono K S (by omega)))
          have h2 : Module.finrank K ↥(wordSubmodule K S (2 * d)) ≤ B.card :=
            finrank_wordSubmodule_le_card K S (2 * d)
          exact_mod_cast h1.trans h2
        have hW_pos : (0 : ℝ) < (Module.finrank K ↥W : ℝ) := Nat.cast_pos.mpr hW_pos_nat
        linarith
      · exact hle
    let U : Submodule K A := W ⊓ ⨅ x ∈ B, W.comap (LinearMap.mulLeft K x)
    have hUW : U ≤ W := inf_le_left
    have hU_dim : (1 - ε / 3) * (Module.finrank K ↥W : ℝ) ≤ (Module.finrank K ↥U : ℝ) := by
      have hstep := le_finrank_biInf_inf W B (fun x ↦ W.comap (LinearMap.mulLeft K x)) (δ := δ)
        fun x hx ↦ le_finrank_inf_comap_mulLeft (one_mem_wordSubmodule K S (2 * d)) hW_inv
          hδ_pos.le (mem_wordSubmodule_of_mem_wordFinset K S hx)
      have hcard_δ : (B.card : ℝ) * δ = ε / 3 := by
        dsimp [δ]
        field_simp [hB_pos.ne']
      rwa [hcard_δ] at hstep
    have h2d_U : ∀ y ∈ wordSubmodule K S (2 * d), ∀ u ∈ U, y * u ∈ W := by
      intro y hy u hu
      rw [wordSubmodule_def] at hy
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [smul_mul_assoc]; exact W.smul_mem c ha) hy
      intro x hx
      have hmem := (Submodule.mem_inf.mp hu).2
      rw [Submodule.mem_iInf] at hmem
      have hx' := hmem x
      rw [Submodule.mem_iInf] at hx'
      exact hx' hx
    have hVU : ∀ v ∈ V, ∀ u ∈ U, v * u ∈ W := fun v hv u hu ↦
      h2d_U v (wordSubmodule_mono K S (by omega) (hV hv)) u hu
    set dimV := Module.finrank K ↥V
    have hdimV_pos : 0 < dimV := Submodule.one_le_finrank_iff.mpr hV_ne
    set dimU := Module.finrank K ↥U
    let ℓ₀ : ℕ := Nat.ceil (((dimU : ℝ) - (dimV : ℝ)) / (dimV : ℝ))
    suffices hind : ∀ r : ℕ, r ≤ ℓ₀ →
        ∃ v : Fin r → A,
          iSupIndep (fun i ↦ V.map (LinearMap.mulRight K (v i))) ∧
          (⨆ i, V.map (LinearMap.mulRight K (v i))) ≤ W ∧
          Module.finrank K ↥(⨆ i, V.map (LinearMap.mulRight K (v i))) = r * dimV by
      obtain ⟨v, hindep, hle_W, hdim_eq⟩ := hind ℓ₀ le_rfl
      refine ⟨ℓ₀, v, hindep, hle_W, ?_⟩
      have hceil : ((dimU : ℝ) - (dimV : ℝ)) / (dimV : ℝ) ≤ (ℓ₀ : ℝ) := Nat.le_ceil _
      have hmul : (dimU : ℝ) - (dimV : ℝ) ≤ (ℓ₀ : ℝ) * (dimV : ℝ) :=
        (div_le_iff₀ (Nat.cast_pos.mpr hdimV_pos)).mp hceil
      have htot : (Module.finrank K ↥(⨆ i, V.map (LinearMap.mulRight K (v i))) : ℝ) =
          (ℓ₀ : ℝ) * (dimV : ℝ) := by exact_mod_cast hdim_eq
      linarith
    intro r hr
    induction r with
    | zero =>
      refine ⟨Fin.elim0, iSupIndep_subsingleton _, by simp, by simp⟩
    | succ r ih =>
      obtain ⟨v, hindep, hle_W, hdim_eq⟩ := ih (Nat.le_of_succ_le hr)
      let E : Submodule K A := ⨆ i, V.map (LinearMap.mulRight K (v i))
      have hr_lt : r < ℓ₀ := Nat.lt_of_succ_le hr
      have hE_dim : Module.finrank K ↥E + dimV ≤ dimU := by
        have hceil_lt : (r : ℝ) < ((dimU : ℝ) - (dimV : ℝ)) / (dimV : ℝ) := by
          by_contra hge
          have hle_ceil : ℓ₀ ≤ r := Nat.ceil_le.mpr (not_lt.mp hge)
          omega
        have hmul := (lt_div_iff₀ (Nat.cast_pos.mpr hdimV_pos)).mp hceil_lt
        have hEdim : (Module.finrank K ↥E : ℝ) = (r : ℝ) * (dimV : ℝ) := by
          exact_mod_cast hdim_eq
        have hreal : (Module.finrank K ↥E : ℝ) + (dimV : ℝ) < (dimU : ℝ) := by linarith
        have hnat : Module.finrank K ↥E + dimV < dimU := by exact_mod_cast hreal
        exact hnat.le
      obtain ⟨u, hu_le, hu_dim, hu_disj⟩ :=
        exists_mulRight_disjoint_of_le hV_ne hUW hle_W hVU hE_dim
      let v' : Fin (r + 1) → A := Fin.snoc v u
      have hindep' : iSupIndep (fun i ↦ V.map (LinearMap.mulRight K (v' i))) := by
        have hfn : (fun i ↦ V.map (LinearMap.mulRight K (v' i))) =
            Fin.snoc (fun j ↦ V.map (LinearMap.mulRight K (v j)))
              (V.map (LinearMap.mulRight K u)) := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [v']
        rw [hfn]
        exact iSupIndep_snoc hindep hu_disj
      have hle_W' : (⨆ i, V.map (LinearMap.mulRight K (v' i))) ≤ W := by
        refine iSup_le fun i ↦ ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [v'] using hu_le
        · simpa [v'] using le_iSup_of_le j le_rfl |>.trans hle_W
      refine ⟨v', hindep', hle_W', ?_⟩
      have hfin_each : ∀ i, Module.Finite K ↥(V.map (LinearMap.mulRight K (v' i))) :=
        fun i ↦ Module.Finite.map V (LinearMap.mulRight K (v' i))
      rw [finrank_iSup_of_iSupIndep _ hindep']
      have hsum_split :
          (∑ i : Fin (r + 1), Module.finrank K ↥(V.map (LinearMap.mulRight K (v' i)))) =
          (∑ j : Fin r, Module.finrank K ↥(V.map (LinearMap.mulRight K (v j)))) +
            Module.finrank K ↥(V.map (LinearMap.mulRight K u)) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          exact congrArg (fun x ↦ Module.finrank K ↥(V.map (LinearMap.mulRight K x)))
            (by simp [v'])
        · exact congrArg (fun x ↦ Module.finrank K ↥(V.map (LinearMap.mulRight K x)))
            (by simp [v'])
      have hprev :
          (∑ j : Fin r, Module.finrank K ↥(V.map (LinearMap.mulRight K (v j)))) = r * dimV := by
        have hfin_prev : ∀ j, Module.Finite K ↥(V.map (LinearMap.mulRight K (v j))) :=
          fun j ↦ Module.Finite.map V (LinearMap.mulRight K (v j))
        rw [← finrank_iSup_of_iSupIndep _ hindep]
        exact hdim_eq
      rw [hsum_split, hprev, hu_dim]
      ring

end SubspaceMonotiling

/-! ### 5. Finite-Dimensional Counterexample to Unguarded `cor:tiling` (`ℚ[X] / (X^3 - 2)`) -/

section CubicCounterexample

/-- If `2 ∣ z ^ 3` in `ℤ`, then `2 ∣ z`. -/
private lemma two_dvd_of_two_dvd_pow_three {z : ℤ} (h : (2 : ℤ) ∣ z ^ 3) : (2 : ℤ) ∣ z := by
  by_contra hnot
  have h1 : z % 2 = 1 := by omega
  have hcube : z ^ 3 = 2 * ((z / 2) * (4 * (z / 2) ^ 2 + 6 * (z / 2) + 3)) + 1 := by
    have hz : z = 2 * (z / 2) + 1 := by omega
    conv_lhs => rw [hz]
    ring
  obtain ⟨c, hc⟩ := h
  omega

/-- No rational number has cube equal to `2`. -/
private lemma rat_pow_three_ne_two (q : ℚ) : q ^ 3 ≠ 2 := by
  intro hq
  have hnum_den : (q.num : ℚ) ^ 3 = 2 * (q.den : ℚ) ^ 3 := by
    have h1 := congrArg (fun x : ℚ ↦ x * (q.den : ℚ) ^ 3) hq
    have hq_eq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    calc (q.num : ℚ) ^ 3 = (q * (q.den : ℚ)) ^ 3 := by rw [hq_eq]
      _ = q ^ 3 * (q.den : ℚ) ^ 3 := by ring
      _ = 2 * (q.den : ℚ) ^ 3 := h1
  have hint : q.num ^ 3 = 2 * (q.den : ℤ) ^ 3 := by exact_mod_cast hnum_den
  obtain ⟨k, hk⟩ := two_dvd_of_two_dvd_pow_three ⟨(q.den : ℤ) ^ 3, hint⟩
  have h4 : (q.den : ℤ) ^ 3 = 2 * (2 * k ^ 3) := by
    have h8 : 8 * k ^ 3 = 2 * (q.den : ℤ) ^ 3 := by
      calc 8 * k ^ 3 = (2 * k) ^ 3 := by ring
        _ = q.num ^ 3 := by rw [← hk]
        _ = 2 * (q.den : ℤ) ^ 3 := hint
    linarith
  have h2_dvd_den_z : (2 : ℤ) ∣ (q.den : ℤ) := two_dvd_of_two_dvd_pow_three ⟨2 * k ^ 3, h4⟩
  have h2_dvd_den : 2 ∣ q.den := Int.ofNat_dvd.mp h2_dvd_den_z
  have h2_dvd_natAbs : 2 ∣ q.num.natAbs := Int.natCast_dvd.mp ⟨k, hk⟩
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h2_dvd_1 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2_dvd_natAbs h2_dvd_den
  omega

/-- The polynomial `X ^ 3 - 2 : ℚ[X]` is irreducible over `ℚ`. -/
theorem irreducible_X_pow_three_sub_two : Irreducible (X ^ 3 - C (2 : ℚ) : ℚ[X]) :=
  irreducible_X_pow_sub_C_of_prime Nat.prime_three rat_pow_three_ne_two

/-- The cubic extension `ℚ[X] / (X^3 - 2)` serving as the finite-dimensional domain counterexample
for unguarded `cor:tiling`. -/
abbrev CubicCounterexample : Type :=
  AdjoinRoot (X ^ 3 - C (2 : ℚ) : ℚ[X])

/-- `CubicCounterexample` is an integral domain (`Prop`-valued, avoiding any `CommRing`
diamond). -/
local instance CubicCounterexample.instIsDomain : IsDomain CubicCounterexample :=
  AdjoinRoot.isDomain_of_prime irreducible_X_pow_three_sub_two.prime

/-- `CubicCounterexample` is finite-dimensional over `ℚ`. -/
local instance CubicCounterexample.instFiniteDimensional :
    FiniteDimensional ℚ CubicCounterexample :=
  (Polynomial.monic_X_pow_sub_C (2 : ℚ) (by omega)).finite_adjoinRoot

/-- `finrank ℚ CubicCounterexample = 3`. -/
theorem finrank_cubicCounterexample : Module.finrank ℚ CubicCounterexample = 3 := by
  have hne : (X ^ 3 - C (2 : ℚ) : ℚ[X]) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (by omega) (2 : ℚ)
  rw [PowerBasis.finrank (AdjoinRoot.powerBasis hne), AdjoinRoot.powerBasis_dim hne]
  exact Polynomial.natDegree_X_pow_sub_C (2 : ℚ)

/-- Generating set `S = {1, root}` of `CubicCounterexample`. -/
noncomputable def cubicGenFinset : Finset CubicCounterexample := by
  classical
  exact {1, AdjoinRoot.root (X ^ 3 - C (2 : ℚ) : ℚ[X])}

/-- `cubicGenFinset` generates `CubicCounterexample` as a `ℚ`-algebra. -/
theorem adjoin_cubicGenFinset_eq_top :
    Algebra.adjoin ℚ (cubicGenFinset : Set CubicCounterexample) = ⊤ := by
  classical
  refine top_unique ?_
  rw [← AdjoinRoot.adjoinRoot_eq_top (f := (X ^ 3 - C (2 : ℚ) : ℚ[X]))]
  refine Algebra.adjoin_mono ?_
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  simp [cubicGenFinset]

/-- Two-dimensional tile subspace `V = span_ℚ {1, root} ≤ CubicCounterexample`. -/
noncomputable def cubicTileSubmodule : Submodule ℚ CubicCounterexample :=
  Submodule.span ℚ ({1, AdjoinRoot.root (X ^ 3 - C (2 : ℚ) : ℚ[X])} : Set CubicCounterexample)

/-- Definitional unfolding of `cubicTileSubmodule`. -/
theorem cubicTileSubmodule_def :
    cubicTileSubmodule =
      Submodule.span ℚ
        ({1, AdjoinRoot.root (X ^ 3 - C (2 : ℚ) : ℚ[X])} : Set CubicCounterexample) :=
  (rfl)

/-- `cubicTileSubmodule` has `finrank ℚ` equal to `2`. -/
theorem finrank_cubicTileSubmodule : Module.finrank ℚ ↥cubicTileSubmodule = 2 := by
  have hne : (X ^ 3 - C (2 : ℚ) : ℚ[X]) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (by omega) (2 : ℚ)
  have hdeg : (X ^ 3 - C (2 : ℚ) : ℚ[X]).natDegree = 3 :=
    Polynomial.natDegree_X_pow_sub_C (2 : ℚ)
  let pb := AdjoinRoot.powerBasis hne
  let f : Fin 2 → Fin pb.dim := fun i ↦ ⟨i.1, by rw [AdjoinRoot.powerBasis_dim hne, hdeg]; omega⟩
  have hf_inj : Function.Injective f :=
    fun i j hij ↦ Fin.ext (congrArg (fun x : Fin pb.dim ↦ x.1) hij)
  have hli : LinearIndependent ℚ (fun i : Fin 2 ↦ pb.basis (f i)) :=
    pb.basis.linearIndependent.comp f hf_inj
  have h0 : pb.basis (f 0) = 1 := by
    rw [pb.basis_eq_pow (f 0)]
    simp [f]
  have h1 : pb.basis (f 1) = AdjoinRoot.root (X ^ 3 - C (2 : ℚ) : ℚ[X]) := by
    rw [pb.basis_eq_pow (f 1)]
    simp [pb, f]
  have hrange : Set.range (fun i : Fin 2 ↦ pb.basis (f i)) =
      ({1, AdjoinRoot.root (X ^ 3 - C (2 : ℚ) : ℚ[X])} : Set CubicCounterexample) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl h0
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  rw [cubicTileSubmodule_def, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- `cubicTileSubmodule` is nontrivial (`≠ ⊥`) and contained in
`wordSubmodule ℚ cubicGenFinset 1`. -/
theorem cubicTileSubmodule_le_and_ne_bot :
    cubicTileSubmodule ≤ wordSubmodule ℚ cubicGenFinset 1 ∧ cubicTileSubmodule ≠ ⊥ := by
  refine ⟨?_, ?_⟩
  · rw [cubicTileSubmodule_def, Submodule.span_le]
    intro x hx
    rcases hx with rfl | hx_root
    · exact one_mem_wordSubmodule ℚ cubicGenFinset 1
    · rw [Set.mem_singleton_iff] at hx_root
      subst hx_root
      refine mem_wordSubmodule_of_mem ℚ cubicGenFinset ?_ (le_refl 1)
      classical
      simp [cubicGenFinset]
  · intro hbot
    have hdim := finrank_cubicTileSubmodule
    rw [hbot, finrank_bot] at hdim
    omega

/-- The ambient subspace `W = ⊤ : Submodule ℚ CubicCounterexample` is `(V', ε')`-invariant for
every submodule `V'` and every `ε' > 0`. -/
theorem isSubspaceInvariant_top_cubicCounterexample
    (V' : Submodule ℚ CubicCounterexample) {ε' : ℝ} (hε' : 0 < ε') :
    IsSubspaceInvariant ℚ V' ε' (⊤ : Submodule ℚ CubicCounterexample) := by
  rw [isSubspaceInvariant_iff]
  have htop_fin : Module.Finite ℚ ↥(⊤ : Submodule ℚ CubicCounterexample) := inferInstance
  have hmul_fin : Module.Finite ℚ ↥(V' * ⊤) :=
    Module.Finite.of_injective (Submodule.inclusion le_top) (Submodule.inclusion_injective le_top)
  refine ⟨htop_fin, hmul_fin, ?_⟩
  have hle : Module.finrank ℚ ↥(V' * ⊤) ≤
      Module.finrank ℚ ↥(⊤ : Submodule ℚ CubicCounterexample) :=
    Submodule.finrank_mono le_top
  have htop_dim : Module.finrank ℚ ↥(⊤ : Submodule ℚ CubicCounterexample) = 3 := by
    rw [finrank_top, finrank_cubicCounterexample]
  have hle3 : Module.finrank ℚ ↥(V' * ⊤) ≤ 3 := hle.trans_eq htop_dim
  have hle_real : (Module.finrank ℚ ↥(V' * ⊤) : ℝ) ≤ 3 := by exact_mod_cast hle3
  rw [htop_dim]
  push_cast
  linarith

/-- **Counterexample to unguarded `cor:tiling`**: on the finite-dimensional domain
`CubicCounterexample = ℚ[X] / (X^3 - 2)` with generating set `cubicGenFinset = {1, root}`,
`d = 1`, `ε = 1 / 10`, nontrivial subspace `V = cubicTileSubmodule ≤ A_{≤ 1}`, and `W = ⊤`, all
hypotheses of the unamended `cor:tiling` hold (`Algebra.adjoin ℚ S = ⊤`, `0 < ε`,
`V ≤ wordSubmodule ℚ S 1`, `V ≠ ⊥`, and `W` is
`(wordSubmodule ℚ S 2, ε / (3 * |(wordFinset S 2).card|))`-invariant), yet NO independent family
`(v : Fin ℓ → CubicCounterexample)` of right translates of `V` inside `W` has codimension at most
`ε * finrank ℚ W`. -/
theorem not_exists_subspace_monotiling_cubicCounterexample :
    let S := cubicGenFinset
    let d : ℕ := 1
    let ε : ℝ := 1 / 10
    let V := cubicTileSubmodule
    let W : Submodule ℚ CubicCounterexample := ⊤
    Algebra.adjoin ℚ (S : Set CubicCounterexample) = ⊤ ∧
    0 < ε ∧
    V ≤ wordSubmodule ℚ S d ∧
    V ≠ ⊥ ∧
    IsSubspaceInvariant ℚ (wordSubmodule ℚ S (2 * d))
      (ε / (3 * ((wordFinset S (2 * d)).card : ℝ))) W ∧
    ¬ ∃ (ℓ : ℕ) (v : Fin ℓ → CubicCounterexample),
        iSupIndep (fun i ↦ V.map (LinearMap.mulRight ℚ (v i))) ∧
        (⨆ i, V.map (LinearMap.mulRight ℚ (v i))) ≤ W ∧
        (Module.finrank ℚ ↥W : ℝ) -
          (Module.finrank ℚ ↥(⨆ i, V.map (LinearMap.mulRight ℚ (v i))) : ℝ) ≤
          ε * (Module.finrank ℚ ↥W : ℝ) := by
  intro S d ε V W
  have hε : 0 < ε := by norm_num [ε]
  have hB_pos : (0 : ℝ) < ((wordFinset S (2 * d)).card : ℝ) :=
    Nat.cast_pos.mpr (wordFinset_card_pos S (2 * d))
  refine ⟨adjoin_cubicGenFinset_eq_top, hε, cubicTileSubmodule_le_and_ne_bot.1,
    cubicTileSubmodule_le_and_ne_bot.2,
    isSubspaceInvariant_top_cubicCounterexample _ (by positivity), ?_⟩
  rintro ⟨ℓ, v, hindep, _, hcodim⟩
  have hW_dim : Module.finrank ℚ ↥W = 3 := by
    rw [show W = ⊤ from rfl, finrank_top, finrank_cubicCounterexample]
  have hfin_each : ∀ i : Fin ℓ, Module.Finite ℚ ↥(V.map (LinearMap.mulRight ℚ (v i))) :=
    fun i ↦ Module.Finite.map V (LinearMap.mulRight ℚ (v i))
  have hsum_eq := finrank_iSup_of_iSupIndep (fun i ↦ V.map (LinearMap.mulRight ℚ (v i))) hindep
  have heven : ∀ i : Fin ℓ,
      Module.finrank ℚ ↥(V.map (LinearMap.mulRight ℚ (v i))) = 0 ∨
      Module.finrank ℚ ↥(V.map (LinearMap.mulRight ℚ (v i))) = 2 := by
    intro i
    rcases eq_or_ne (v i) 0 with hv0 | hv_ne
    · left
      have hbot : V.map (LinearMap.mulRight ℚ (v i)) = ⊥ := by
        rw [hv0]
        ext x
        simp
      rw [hbot, finrank_bot]
    · right
      have hinj : Function.Injective (LinearMap.mulRight ℚ (v i)) := mul_left_injective₀ hv_ne
      rw [(Submodule.equivMapOfInjective (LinearMap.mulRight ℚ (v i)) hinj V).symm.finrank_eq]
      exact finrank_cubicTileSubmodule
  have hdvd2 : 2 ∣ ∑ i : Fin ℓ, Module.finrank ℚ ↥(V.map (LinearMap.mulRight ℚ (v i))) := by
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases heven i with h0 | h2 <;> omega
  have hsup_le_3 :
      Module.finrank ℚ ↥(⨆ i, V.map (LinearMap.mulRight ℚ (v i))) ≤ 3 := by
    have hle := Submodule.finrank_le (⨆ i, V.map (LinearMap.mulRight ℚ (v i)))
    rwa [finrank_cubicCounterexample] at hle
  set M := Module.finrank ℚ ↥(⨆ i, V.map (LinearMap.mulRight ℚ (v i)))
  have hM_dvd : 2 ∣ M := hsum_eq ▸ hdvd2
  have hM_le_2 : M ≤ 2 := by omega
  have hM_real : (M : ℝ) ≤ 2 := by exact_mod_cast hM_le_2
  rw [hW_dim] at hcodim
  norm_num [ε] at hcodim
  linarith

end CubicCounterexample

end Papers.arxiv_2602_05039
