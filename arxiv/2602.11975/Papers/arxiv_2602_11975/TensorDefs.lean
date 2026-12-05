module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Subadditive
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# Core Multi-Mode Tensor Definitions, Rank, Border Rank, and Asymptotic Rank

This module establishes the foundational definitions and basic algebraic properties for multi-mode
tensors, set-multilinear polynomials, Kronecker products and powers, projections, equivalences,
restrictions, conciseness, tensor rank, border rank, and asymptotic rank (via Fekete's lemma).
-/

public section

namespace Papers.arxiv_2602_11975

open scoped BigOperators Topology
open Finset Filter

/-! ### Multi-mode tensors and set-multilinear polynomials -/

/-- A multi-mode tensor over `F` with mode index set `ι` and mode index types `X i`. -/
abbrev Tensor (F : Type*) {ι : Type*} (X : ι → Type*) :=
  (∀ i, X i) → F

/-- A `d`-mode tensor with every mode of dimension `n`, representing `(F ^ n) ^ (⊗ d)`. -/
abbrev UniformTensor (F : Type*) (d n : ℕ) :=
  Tensor F (fun _ : Fin d => Fin n)

/-- The set-multilinear monomial in `MvPolynomial (Σ i, X i) F` indexed by `idx : ∀ i, X i`. -/
@[expose] noncomputable def setMultilinearMonomial {ι : Type*} [Fintype ι]
    {X : ι → Type*} (idx : ∀ i, X i) : (Σ i, X i) →₀ ℕ :=
  ∑ i : ι, Finsupp.single ⟨i, idx i⟩ 1

theorem setMultilinearMonomial_eq_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    (idx : ∀ i, X i) :
    setMultilinearMonomial idx = ∑ i : ι, Finsupp.single ⟨i, idx i⟩ 1 := rfl

theorem setMultilinearMonomial_apply {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, DecidableEq (X i)] (idx : ∀ i, X i) (i : ι) (x : X i) :
    setMultilinearMonomial idx ⟨i, x⟩ = if idx i = x then 1 else 0 := by
  classical
  have hsum : ∀ s : Finset ι,
      (∑ j ∈ s, Finsupp.single (⟨j, idx j⟩ : Σ k, X k) (1 : ℕ)) ⟨i, x⟩ =
        ∑ j ∈ s, (Finsupp.single (⟨j, idx j⟩ : Σ k, X k) (1 : ℕ)) ⟨i, x⟩ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [setMultilinearMonomial, hsum, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, eq_comm]
  · intro j _ hji
    have hne : (⟨j, idx j⟩ : Σ k, X k) ≠ ⟨i, x⟩ := fun h => hji (congrArg Sigma.fst h)
    exact Finsupp.single_eq_of_ne hne.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem setMultilinearMonomial_injective {ι : Type*} [Fintype ι] {X : ι → Type*} :
    Function.Injective (setMultilinearMonomial (X := X)) := by
  classical
  intro idx₁ idx₂ h
  funext i
  have hi := congrArg (fun f => f ⟨i, idx₁ i⟩) h
  rw [setMultilinearMonomial_apply, setMultilinearMonomial_apply] at hi
  simp only [↓reduceIte] at hi
  by_contra hne
  have hne' : idx₂ i ≠ idx₁ i := Ne.symm hne
  simp only [hne', ↓reduceIte] at hi
  exact one_ne_zero hi

/-- The set-multilinear polynomial `∑ idx, T idx * ∏ i, X ⟨i, idx i⟩` associated with `T`. -/
@[expose] noncomputable def Tensor.toMvPolynomial {F : Type*} [CommSemiring F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    MvPolynomial (Σ i, X i) F :=
  ∑ idx : (∀ i, X i), MvPolynomial.C (T idx) * ∏ i : ι, MvPolynomial.X ⟨i, idx i⟩

theorem Tensor.toMvPolynomial_eq_sum {F : Type*} [CommSemiring F] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    T.toMvPolynomial =
      ∑ idx : (∀ i, X i), MvPolynomial.C (T idx) * ∏ i : ι, MvPolynomial.X ⟨i, idx i⟩ := rfl

theorem prod_X_eq_monomial {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} (idx : ∀ i, X i) :
    (∏ i : ι, (MvPolynomial.X ⟨i, idx i⟩ : MvPolynomial (Σ i, X i) F)) =
      MvPolynomial.monomial (setMultilinearMonomial idx) (1 : F) := by
  classical
  have h : ∀ s : Finset ι,
      (∏ i ∈ s, (MvPolynomial.X ⟨i, idx i⟩ : MvPolynomial (Σ i, X i) F)) =
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single ⟨i, idx i⟩ 1) (1 : F) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact h Finset.univ

theorem Tensor.coeff_toMvPolynomial {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (T : Tensor F X) (idx : ∀ i, X i) :
    T.toMvPolynomial.coeff (setMultilinearMonomial idx) = T idx := by
  classical
  have hsum : T.toMvPolynomial.coeff (setMultilinearMonomial idx) =
      ∑ idx' : (∀ i, X i),
        (MvPolynomial.C (T idx') *
          ∏ i : ι, (MvPolynomial.X (⟨i, idx' i⟩ : Σ k, X k) : MvPolynomial (Σ k, X k) F)).coeff
          (setMultilinearMonomial idx) :=
    map_sum (MvPolynomial.coeffAddMonoidHom (setMultilinearMonomial idx)) _ _
  rw [hsum, Finset.sum_eq_single idx]
  · rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    simp
  · intro idx' _ hne
    rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    have hneq : setMultilinearMonomial idx' ≠ setMultilinearMonomial idx :=
      fun heq => hne (setMultilinearMonomial_injective heq)
    simp [hneq]
  · intro hmem
    exact absurd (Finset.mem_univ idx) hmem

theorem Tensor.toMvPolynomial_injective {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] :
    Function.Injective (Tensor.toMvPolynomial (F := F) (X := X)) := by
  intro S T h
  funext idx
  have := congrArg (fun p : MvPolynomial (Σ i, X i) F => p.coeff (setMultilinearMonomial idx)) h
  simpa only [Tensor.coeff_toMvPolynomial] using this

theorem Tensor.toMvPolynomial_zero {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] :
    Tensor.toMvPolynomial (0 : Tensor F X) = 0 := by
  simp [Tensor.toMvPolynomial]

theorem Tensor.toMvPolynomial_add {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (S T : Tensor F X) :
    Tensor.toMvPolynomial (S + T) = S.toMvPolynomial + T.toMvPolynomial := by
  simp [Tensor.toMvPolynomial, add_mul, Finset.sum_add_distrib]

theorem Tensor.toMvPolynomial_smul {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (c : F) (T : Tensor F X) :
    Tensor.toMvPolynomial (c • T) = MvPolynomial.C c * T.toMvPolynomial := by
  simp [Tensor.toMvPolynomial, Finset.mul_sum, mul_assoc]

/-! ### Kronecker product, Kronecker powers, and rank-one tensors -/

/-- The Kronecker product `S ⊗ T` of two tensors sharing mode index set `ι`. -/
@[expose] def Tensor.kron {F : Type*} [Mul F] {ι : Type*} {X Y : ι → Type*}
    (S : Tensor F X) (T : Tensor F Y) : Tensor F (fun i => X i × Y i) :=
  fun idx => S (fun i => (idx i).1) * T (fun i => (idx i).2)

theorem Tensor.kron_apply {F : Type*} [Mul F] {ι : Type*} {X Y : ι → Type*}
    (S : Tensor F X) (T : Tensor F Y) (idx : ∀ i, X i × Y i) :
    (S.kron T) idx = S (fun i => (idx i).1) * T (fun i => (idx i).2) := rfl

/-- The `k`-th Kronecker power `T^{\otimes k}` of a tensor `T`. -/
@[expose] def Tensor.kronPow {F : Type*} [CommMonoid F] {ι : Type*} {X : ι → Type*}
    (T : Tensor F X) (k : ℕ) : Tensor F (fun i => Fin k → X i) :=
  fun idx => ∏ t : Fin k, T (fun i => idx i t)

theorem Tensor.kronPow_apply {F : Type*} [CommMonoid F] {ι : Type*} {X : ι → Type*}
    (T : Tensor F X) (k : ℕ) (idx : ∀ i, Fin k → X i) :
    (T.kronPow k) idx = ∏ t : Fin k, T (fun i => idx i t) := rfl

/-- The rank-one tensor formed as the outer product of mode vectors `v i : X i → F`. -/
@[expose] def Tensor.rankOne {F : Type*} [CommMonoid F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} (v : ∀ i, X i → F) : Tensor F X :=
  fun idx => ∏ i : ι, v i (idx i)

theorem Tensor.rankOne_apply {F : Type*} [CommMonoid F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} (v : ∀ i, X i → F) (idx : ∀ i, X i) :
    Tensor.rankOne v idx = ∏ i : ι, v i (idx i) := rfl

theorem Tensor.rankOne_kron {F : Type*} [CommMonoid F] {ι : Type*} [Fintype ι]
    {X Y : ι → Type*} (u : ∀ i, X i → F) (v : ∀ i, Y i → F) :
    (Tensor.rankOne u).kron (Tensor.rankOne v) =
      Tensor.rankOne (fun i p => u i p.1 * v i p.2) := by
  funext idx
  simp [Tensor.kron, Tensor.rankOne, Finset.prod_mul_distrib]

/-! ### Projections, equivalences, and restrictions -/

/-- A simple substitution `σ : (Σ j, Y j) → F ⊕ (Σ i, X i)` assigning each indeterminate in `Y`
either a scalar constant in `F` or an indeterminate in `X`. -/
abbrev SimpleSub (F : Type*) {ι κ : Type*} (X : ι → Type*) (Y : κ → Type*) :=
  (Σ j, Y j) → F ⊕ (Σ i, X i)

/-- Apply a simple substitution `σ` to a polynomial `P : MvPolynomial (Σ j, Y j) F`. -/
@[expose] noncomputable def applySimpleSub {F : Type*} [CommSemiring F] {ι κ : Type*}
    {X : ι → Type*} {Y : κ → Type*} (σ : SimpleSub F X Y)
    (P : MvPolynomial (Σ j, Y j) F) : MvPolynomial (Σ i, X i) F :=
  MvPolynomial.eval₂ MvPolynomial.C (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (σ v)) P

theorem applySimpleSub_eq_eval₂ {F : Type*} [CommSemiring F] {ι κ : Type*}
    {X : ι → Type*} {Y : κ → Type*} (σ : SimpleSub F X Y)
    (P : MvPolynomial (Σ j, Y j) F) :
    applySimpleSub σ P =
      MvPolynomial.eval₂ MvPolynomial.C
        (fun v => Sum.elim MvPolynomial.C MvPolynomial.X (σ v)) P := rfl

/-- A simple substitution is mode-respecting if the image of each mode `Y j` intersects at most
one mode `X i`. -/
@[expose] def SimpleSub.RespectsModes {F : Type*} {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    (σ : SimpleSub F X Y) : Prop :=
  ∀ (j : κ) (y₁ y₂ : Y j) (i₁ : ι) (x₁ : X i₁) (i₂ : ι) (x₂ : X i₂),
    σ ⟨j, y₁⟩ = Sum.inr ⟨i₁, x₁⟩ → σ ⟨j, y₂⟩ = Sum.inr ⟨i₂, x₂⟩ → i₁ = i₂

/-- Tensor `S` is a projection of tensor `T` (`S ⪯_pro T`) if `S = T^σ` as polynomials for some
mode-respecting simple substitution `σ`. -/
@[expose] def IsProjection {F : Type*} [CommSemiring F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {X : ι → Type*} {Y : κ → Type*} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    (S : Tensor F X) (T : Tensor F Y) : Prop :=
  ∃ σ : SimpleSub F X Y, σ.RespectsModes ∧ applySimpleSub σ T.toMvPolynomial = S.toMvPolynomial

/-- Tensors `S` and `T` are equivalent (`S ≅ T`) if there is a bijection on modes and bijections
on each mode's index set matching their coordinates. -/
@[expose] def IsEquiv {F : Type*} {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    (S : Tensor F X) (T : Tensor F Y) : Prop :=
  ∃ (e : κ ≃ ι) (f : ∀ j : κ, Y j ≃ X (e j)),
    ∀ idx : (∀ i, X i), S idx = T (fun j => (f j).symm (idx (e j)))

/-- Restricting a tensor `T` along mode linear maps `M i : Y i → X i → F`, corresponding to the
substitution `y ↦ ∑ x, M i y x * x`. -/
@[expose] def Tensor.restrict {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (Y i)] (M : ∀ i, Y i → X i → F) (T : Tensor F Y) :
    Tensor F X :=
  fun idx => ∑ u : (∀ i, Y i), T u * ∏ i : ι, M i (u i) (idx i)

theorem Tensor.restrict_apply {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (Y i)]
    (M : ∀ i, Y i → X i → F) (T : Tensor F Y) (idx : ∀ i, X i) :
    (T.restrict M) idx = ∑ u : (∀ i, Y i), T u * ∏ i : ι, M i (u i) (idx i) := rfl

/-- Tensor `S` is a restriction of tensor `T` (`S ≤ T`) if `S = T.restrict M` for some family of
mode linear maps `M`. -/
@[expose] def IsRestriction {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (Y i)] (S : Tensor F X) (T : Tensor F Y) : Prop :=
  ∃ M : ∀ i, Y i → X i → F, S = T.restrict M

theorem toMvPolynomial_restrict {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (M : ∀ i, Y i → X i → F) (T : Tensor F Y) :
    (T.restrict M).toMvPolynomial =
      MvPolynomial.aeval
        (fun v : Σ i, Y i =>
          ∑ x : X v.1, MvPolynomial.C (M v.1 v.2 x) *
            (MvPolynomial.X ⟨v.1, x⟩ : MvPolynomial (Σ i, X i) F))
        T.toMvPolynomial := by
  classical
  simp only [Tensor.toMvPolynomial, Tensor.restrict, map_sum, map_mul, map_prod,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
  have hprod : ∀ u : (∀ i, Y i),
      (∏ i : ι, ∑ x : X i, MvPolynomial.C (M i (u i) x) *
          (MvPolynomial.X ⟨i, x⟩ : MvPolynomial (Σ i, X i) F)) =
        ∑ idx : (∀ i, X i),
          MvPolynomial.C (∏ i : ι, M i (u i) (idx i)) *
            ∏ i : ι, (MvPolynomial.X ⟨i, idx i⟩ : MvPolynomial (Σ i, X i) F) := by
    intro u
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]
  simp_rw [hprod, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_prod]

theorem IsEquiv.refl {F : Type*} {ι : Type*} {X : ι → Type*} (T : Tensor F X) :
    IsEquiv T T :=
  ⟨Equiv.refl ι, fun _ => Equiv.refl _, fun _ => rfl⟩

theorem IsEquiv.symm {F : Type*} {ι κ : Type*} {X : ι → Type*} {Y : κ → Type*}
    {S : Tensor F X} {T : Tensor F Y} (h : IsEquiv S T) : IsEquiv T S := by
  rcases h with ⟨e, f, hST⟩
  let g : ∀ i : ι, X i ≃ Y (e.symm i) :=
    fun i => (Equiv.cast (congrArg X (e.apply_symm_apply i).symm)).trans (f (e.symm i)).symm
  refine ⟨e.symm, g, fun idxY => ?_⟩
  have hEq := hST (fun i => (g i).symm (idxY (e.symm i)))
  rw [hEq]
  congr 1
  funext j
  have hj : e.symm (e j) = j := e.symm_apply_apply j
  have hcast :
      (g (e j)).symm (idxY (e.symm (e j))) = f j (idxY j) := by
    simp only [g, Equiv.symm_trans_apply, Equiv.symm_symm]
    generalize_proofs hp
    revert hp
    rw [hj]
    intro hp
    rfl
  rw [hcast, Equiv.symm_apply_apply]

theorem IsEquiv.trans {F : Type*} {ι κ μ : Type*} {X : ι → Type*} {Y : κ → Type*}
    {Z : μ → Type*} {R : Tensor F X} {S : Tensor F Y} {T : Tensor F Z}
    (h1 : IsEquiv R S) (h2 : IsEquiv S T) : IsEquiv R T := by
  rcases h1 with ⟨e1, f1, hRS⟩
  rcases h2 with ⟨e2, f2, hST⟩
  refine ⟨e2.trans e1, fun m => (f2 m).trans (f1 (e2 m)), fun idx => ?_⟩
  rw [hRS, hST]
  rfl

theorem IsEquiv.kron {F : Type*} [Mul F] {ι : Type*}
    {X₁ Y₁ X₂ Y₂ : ι → Type*}
    {S₁ : Tensor F X₁} {T₁ : Tensor F Y₁} {S₂ : Tensor F X₂} {T₂ : Tensor F Y₂}
    (h1 : ∃ f : ∀ i, Y₁ i ≃ X₁ i, ∀ idx, S₁ idx = T₁ (fun i => (f i).symm (idx i)))
    (h2 : ∃ f : ∀ i, Y₂ i ≃ X₂ i, ∀ idx, S₂ idx = T₂ (fun i => (f i).symm (idx i))) :
    IsEquiv (S₁.kron S₂) (T₁.kron T₂) := by
  rcases h1 with ⟨f₁, hf₁⟩
  rcases h2 with ⟨f₂, hf₂⟩
  refine ⟨Equiv.refl ι, fun i => Equiv.prodCongr (f₁ i) (f₂ i), fun idx => ?_⟩
  simp only [Tensor.kron, Equiv.refl_apply, Equiv.prodCongr_symm]
  rw [hf₁, hf₂]
  rfl

theorem IsEquiv.isProjection {F : Type*} [CommSemiring F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {X : ι → Type*} {Y : κ → Type*} [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    {S : Tensor F X} {T : Tensor F Y} (h : IsEquiv S T) : IsProjection S T := by
  classical
  rcases h with ⟨e, f, hST⟩
  refine ⟨fun ⟨j, y⟩ => Sum.inr ⟨e j, f j y⟩, ?_, ?_⟩
  · intro j y₁ y₂ i₁ x₁ i₂ x₂ h₁ h₂
    have hi₁ : e j = i₁ := congrArg Sigma.fst (Sum.inr.inj h₁)
    have hi₂ : e j = i₂ := congrArg Sigma.fst (Sum.inr.inj h₂)
    exact hi₁.symm.trans hi₂
  · simp only [applySimpleSub, Tensor.toMvPolynomial, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X]
    let φ : (∀ j, Y j) ≃ (∀ i, X i) :=
      { toFun := fun u i =>
          (Equiv.cast (congrArg X (e.apply_symm_apply i))) (f (e.symm i) (u (e.symm i)))
        invFun := fun v j => (f j).symm (v (e j))
        left_inv := fun u => by
          funext j
          have hj : e.symm (e j) = j := e.symm_apply_apply j
          have hc :
              (Equiv.cast (congrArg X (e.apply_symm_apply (e j))))
                (f (e.symm (e j)) (u (e.symm (e j)))) = f j (u j) := by
            generalize_proofs hp
            revert hp
            rw [hj]
            intro hp
            rfl
          dsimp only
          rw [hc, Equiv.symm_apply_apply]
        right_inv := fun v => by
          funext i
          simp only [Equiv.apply_symm_apply]
          generalize_proofs hp
          revert hp
          rw [e.apply_symm_apply i]
          intro hp
          rfl }
    refine Fintype.sum_equiv φ _ _ fun u => ?_
    congr 1
    · congr 1
      rw [hST (φ u)]
      congr 1
      exact (φ.left_inv u).symm
    · refine Fintype.prod_equiv e _ _ fun j => ?_
      rw [Sum.elim_inr]
      congr 1
      have hj : e.symm (e j) = j := e.symm_apply_apply j
      have hc :
          (Equiv.cast (congrArg X (e.apply_symm_apply (e j))))
            (f (e.symm (e j)) (u (e.symm (e j)))) = f j (u j) := by
        generalize_proofs hp
        revert hp
        rw [hj]
        intro hp
        rfl
      exact congrArg (Sigma.mk (e j)) hc.symm

theorem IsProjection.refl {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) : IsProjection T T :=
  (IsEquiv.refl T).isProjection

theorem IsProjection.trans {F : Type*} [CommSemiring F] {ι κ μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    {X : ι → Type*} {Y : κ → Type*} {Z : μ → Type*}
    [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)] [∀ k, Fintype (Z k)]
    {R : Tensor F X} {S : Tensor F Y} {T : Tensor F Z}
    (hRS : IsProjection R S) (hST : IsProjection S T) : IsProjection R T := by
  rcases hRS with ⟨σ₁, h₁, heq₁⟩
  rcases hST with ⟨σ₂, h₂, heq₂⟩
  let σ : SimpleSub F X Z := fun v =>
    match σ₂ v with
    | Sum.inl c => Sum.inl c
    | Sum.inr u => σ₁ u
  refine ⟨σ, ?_, ?_⟩
  · intro k z₁ z₂ i₁ x₁ i₂ x₂ hz₁ hz₂
    simp only [σ] at hz₁ hz₂
    cases hσ₂1 : σ₂ ⟨k, z₁⟩ with
    | inl c => simp [hσ₂1] at hz₁
    | inr u₁ =>
      cases hσ₂2 : σ₂ ⟨k, z₂⟩ with
      | inl c => simp [hσ₂2] at hz₂
      | inr u₂ =>
        rw [hσ₂1] at hz₁
        rw [hσ₂2] at hz₂
        rcases u₁ with ⟨j₁, y₁⟩
        rcases u₂ with ⟨j₂, y₂⟩
        have hj : j₁ = j₂ := h₂ k z₁ z₂ j₁ y₁ j₂ y₂ hσ₂1 hσ₂2
        subst hj
        exact h₁ j₁ y₁ y₂ i₁ x₁ i₂ x₂ hz₁ hz₂
  · rw [← heq₁, ← heq₂]
    have hcomp : ∀ P : MvPolynomial (Σ k, Z k) F,
        applySimpleSub σ P = applySimpleSub σ₁ (applySimpleSub σ₂ P) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp [applySimpleSub]
      | add p q hp hq =>
        simp only [applySimpleSub, MvPolynomial.eval₂_add] at hp hq ⊢
        rw [hp, hq]
      | mul_X p v hp =>
        simp only [applySimpleSub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, σ] at hp ⊢
        rw [hp]
        cases σ₂ v with
        | inl c => simp [MvPolynomial.eval₂_C]
        | inr u => simp [MvPolynomial.eval₂_X]
    exact hcomp T.toMvPolynomial

theorem IsRestriction.refl {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) : IsRestriction T T := by
  classical
  refine ⟨fun i y x => if y = x then 1 else 0, ?_⟩
  funext idx
  simp only [Tensor.restrict]
  rw [Finset.sum_eq_single idx]
  · simp
  · intro u _ hne
    have : ∃ i, u i ≠ idx i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases this with ⟨i, hi⟩
    have hprod : (∏ j : ι, if u j = idx j then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ idx) hmem

theorem IsRestriction.trans {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y Z : ι → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    {R : Tensor F X} {S : Tensor F Y} {T : Tensor F Z}
    (h1 : IsRestriction R S) (h2 : IsRestriction S T) : IsRestriction R T := by
  rcases h1 with ⟨M₁, rfl⟩
  rcases h2 with ⟨M₂, rfl⟩
  refine ⟨fun i z x => ∑ y : Y i, M₂ i z y * M₁ i y x, ?_⟩
  funext idx
  simp only [Tensor.restrict]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem IsRestriction.kron {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X₁ Y₁ X₂ Y₂ : ι → Type*} [∀ i, Fintype (Y₁ i)] [∀ i, Fintype (Y₂ i)]
    {S₁ : Tensor F X₁} {T₁ : Tensor F Y₁} {S₂ : Tensor F X₂} {T₂ : Tensor F Y₂}
    (h1 : IsRestriction S₁ T₁) (h2 : IsRestriction S₂ T₂) :
    IsRestriction (S₁.kron S₂) (T₁.kron T₂) := by
  rcases h1 with ⟨M₁, rfl⟩
  rcases h2 with ⟨M₂, rfl⟩
  refine ⟨fun i y x => M₁ i y.1 x.1 * M₂ i y.2 x.2, ?_⟩
  funext idx
  simp only [Tensor.kron, Tensor.restrict]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e : (∀ i, Y₁ i × Y₂ i) ≃ (∀ i, Y₁ i) × (∀ i, Y₂ i) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e.symm _ _ fun p => ?_
  simp only [e, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]
  ring

theorem IsRestriction.kronPow {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : ι → Type*} [∀ i, Fintype (Y i)]
    {S : Tensor F X} {T : Tensor F Y} (h : IsRestriction S T) (k : ℕ) :
    IsRestriction (S.kronPow k) (T.kronPow k) := by
  rcases h with ⟨M, rfl⟩
  refine ⟨fun i y x => ∏ t : Fin k, M i (y t) (x t), ?_⟩
  funext idx
  simp only [Tensor.kronPow, Tensor.restrict]
  rw [Fintype.prod_sum]
  let e : (Fin k → ∀ i, Y i) ≃ (∀ i, Fin k → Y i) := Equiv.piComm (fun _ i => Y i)
  refine Fintype.sum_equiv e _ _ fun f => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_comm

theorem IsEquiv.kronPow_add {F : Type*} [CommMonoid F] {ι : Type*} {X : ι → Type*}
    (T : Tensor F X) (k l : ℕ) :
    IsEquiv (T.kronPow (k + l)) ((T.kronPow k).kron (T.kronPow l)) := by
  refine ⟨Equiv.refl ι, fun i => (Equiv.sumArrowEquivProdArrow (Fin k) (Fin l) (X i)).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl (X i))), fun idx => ?_⟩
  simp only [Tensor.kronPow, Tensor.kron, Equiv.refl_apply]
  rw [Fin.prod_univ_add]
  rfl

/-! ### Conciseness -/

/-- The `i`-th flattening of a tensor `T : Tensor F X`, viewing mode `i` as rows and all
remaining modes `{j // j ≠ i}` as columns. -/
@[expose] def Tensor.flattening {F : Type*} {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (T : Tensor F X) (i : ι) (x : X i) (rest : ∀ j : {j : ι // j ≠ i}, X j.1) : F :=
  T fun j => if h : j = i then h ▸ x else rest ⟨j, h⟩

theorem Tensor.flattening_apply {F : Type*} {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (T : Tensor F X) (i : ι) (x : X i) (rest : ∀ j : {j : ι // j ≠ i}, X j.1) :
    T.flattening i x rest = T fun j => if h : j = i then h ▸ x else rest ⟨j, h⟩ := rfl

/-- A tensor is concise if every single-mode flattening has linearly independent rows. -/
@[expose] def Tensor.IsConcise {F : Type*} [Semiring F] {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (T : Tensor F X) : Prop :=
  ∀ i : ι, LinearIndependent F (T.flattening i)

/-! ### Tensor rank, border rank, asymptotic rank, and rank exponent -/

/-- `T` has tensor rank at most `r` if `T` is a sum of `r` scaled rank-one tensors. For nonempty
mode sets `ι`, scalars can be absorbed into any mode (`hasRankLe_iff_noScalar`). -/
@[expose] def HasRankLe {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] {X : ι → Type*}
    (T : Tensor F X) (r : ℕ) : Prop :=
  ∃ (c : Fin r → F) (v : Fin r → (∀ i, X i → F)),
    T = ∑ k : Fin r, c k • Tensor.rankOne (v k)

theorem hasRankLe_iff_noScalar {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [Nonempty ι] {X : ι → Type*} {T : Tensor F X} {r : ℕ} :
    HasRankLe T r ↔ ∃ v : Fin r → (∀ i, X i → F), T = ∑ k : Fin r, Tensor.rankOne (v k) := by
  classical
  constructor
  · rintro ⟨c, v, rfl⟩
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun k i x => if i = i₀ then c k * v k i x else v k i x, ?_⟩
    funext idx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun i => v k i (idx i)) (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun i => if i = i₀ then c k * v k i (idx i) else v k i (idx i)) (Finset.mem_univ i₀)]
    simp only [↓reduceIte, mul_assoc]
    congr 2
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    simp [hne]
  · rintro ⟨v, rfl⟩
    exact ⟨fun _ => 1, v, by simp⟩

theorem HasRankLe.mono {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] {X : ι → Type*}
    {T : Tensor F X} {r₁ r₂ : ℕ} (h : HasRankLe T r₁) (hle : r₁ ≤ r₂) : HasRankLe T r₂ := by
  rcases h with ⟨c, v, rfl⟩
  refine ⟨fun k => if hk : k.1 < r₁ then c ⟨k.1, hk⟩ else 0,
    fun k i x => if hk : k.1 < r₁ then v ⟨k.1, hk⟩ i x else 0, ?_⟩
  funext idx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
  · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hle h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.2]
  · intro k _ hk
    have hge : ¬ k.1 < r₁ := fun hlt =>
      hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hge]

theorem hasRankLe_zero {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] {X : ι → Type*} :
    HasRankLe (0 : Tensor F X) 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp⟩

theorem HasRankLe.add {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] {X : ι → Type*}
    {S T : Tensor F X} {r₁ r₂ : ℕ} (hS : HasRankLe S r₁) (hT : HasRankLe T r₂) :
    HasRankLe (S + T) (r₁ + r₂) := by
  rcases hS with ⟨c₁, v₁, rfl⟩
  rcases hT with ⟨c₂, v₂, rfl⟩
  refine ⟨Fin.append c₁ c₂, Fin.append v₁ v₂, ?_⟩
  funext idx
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne]
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> simp

theorem HasRankLe.smul {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] {X : ι → Type*}
    {T : Tensor F X} {r : ℕ} (a : F) (h : HasRankLe T r) : HasRankLe (a • T) r := by
  rcases h with ⟨c, v, rfl⟩
  refine ⟨fun k => a * c k, v, ?_⟩
  funext idx
  simp [Finset.mul_sum, mul_assoc]

theorem HasRankLe.kron {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X Y : ι → Type*} {S : Tensor F X} {T : Tensor F Y} {r₁ r₂ : ℕ}
    (hS : HasRankLe S r₁) (hT : HasRankLe T r₂) :
    HasRankLe (S.kron T) (r₁ * r₂) := by
  rcases hS with ⟨c₁, v₁, rfl⟩
  rcases hT with ⟨c₂, v₂, rfl⟩
  let e := finProdFinEquiv (m := r₁) (n := r₂)
  refine ⟨fun k => c₁ (e.symm k).1 * c₂ (e.symm k).2,
    fun k i p => v₁ (e.symm k).1 i p.1 * v₂ (e.symm k).2 i p.2, ?_⟩
  funext idx
  simp only [Tensor.kron, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun p => ?_
  simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
  ring

theorem HasRankLe.of_isRestriction {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (Y i)]
    {S : Tensor F X} {T : Tensor F Y} {r : ℕ}
    (hST : IsRestriction S T) (hT : HasRankLe T r) : HasRankLe S r := by
  rcases hST with ⟨M, rfl⟩
  rcases hT with ⟨c, v, rfl⟩
  refine ⟨c, fun k i x => ∑ y : Y i, v k i y * M i y x, ?_⟩
  funext idx
  simp only [Tensor.restrict, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

theorem HasRankLe.of_isEquiv {F : Type*} [CommSemiring F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {X : ι → Type*} {Y : κ → Type*} {S : Tensor F X} {T : Tensor F Y} {r : ℕ}
    (hST : IsEquiv S T) (hT : HasRankLe T r) : HasRankLe S r := by
  rcases hST with ⟨e, f, hEq⟩
  rcases hT with ⟨c, v, rfl⟩
  refine ⟨c, fun k i x =>
    v k (e.symm i) ((f (e.symm i)).symm ((Equiv.cast (congrArg X (e.apply_symm_apply i).symm)) x)),
    ?_⟩
  funext idx
  rw [hEq]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Fintype.prod_equiv e _ _ fun j => ?_
  have hj : e.symm (e j) = j := e.symm_apply_apply j
  have hc :
      v k (e.symm (e j))
        ((f (e.symm (e j))).symm
          ((Equiv.cast (congrArg X (e.apply_symm_apply (e j)).symm)) (idx (e j)))) =
      v k j ((f j).symm (idx (e j))) := by
    generalize_proofs hp
    revert hp
    rw [hj]
    intro hp
    rfl
  exact hc.symm

/-- Every finite tensor has finite rank bounded by `∏ i, Fintype.card (X i)`. -/
theorem hasRankLe_card {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    HasRankLe T (Fintype.card (∀ i, X i)) := by
  classical
  let e := Fintype.equivFin (∀ i, X i)
  refine ⟨fun k => T (e.symm k), fun k i x => if x = e.symm k i then 1 else 0, ?_⟩
  funext idx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne]
  rw [Finset.sum_eq_single (e idx)]
  · simp
  · intro k _ hkne
    have hne : idx ≠ e.symm k := fun h => hkne (by simp [h])
    have hex : ∃ i, idx i ≠ e.symm k i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨i, hi⟩
    have hprod : (∏ j : ι, if idx j = e.symm k j then (1 : F) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    rw [hprod, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_univ (e idx)) hmem

/-- Dropping one mode `i₀` bounds the rank by `∏ i ≠ i₀, |X i|`. -/
theorem hasRankLe_card_compl {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (i₀ : ι) (T : Tensor F X) :
    HasRankLe T (Fintype.card (∀ j : {j : ι // j ≠ i₀}, X j.1)) := by
  classical
  let e := Fintype.equivFin (∀ j : {j : ι // j ≠ i₀}, X j.1)
  refine ⟨fun _ => 1, fun k i x =>
    if h : i = i₀ then
      T.flattening i₀ (h ▸ x) (e.symm k)
    else
      if x = e.symm k ⟨i, h⟩ then 1 else 0, ?_⟩
  funext idx
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Tensor.rankOne]
  let rest : ∀ j : {j : ι // j ≠ i₀}, X j.1 := fun j => idx j.1
  rw [Finset.sum_eq_single (e rest)]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceDIte, Equiv.symm_apply_apply]
    have hrest :
        (∏ j ∈ Finset.univ.erase i₀,
          if h : j = i₀ then T.flattening i₀ (h ▸ idx j) rest
          else if idx j = rest ⟨j, h⟩ then (1 : F) else 0) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp [hne, rest]
    rw [hrest, mul_one]
    simp only [Tensor.flattening, rest]
    congr 1
    funext j
    split_ifs with h
    · subst h; rfl
    · rfl
  · intro k _ hkne
    have hne : rest ≠ e.symm k := fun h => hkne (by simp [h])
    have hex : ∃ j : {j : ι // j ≠ i₀}, rest j ≠ e.symm k j := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    rcases hex with ⟨⟨j, hj⟩, hneq⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp only [hj, ↓reduceDIte]
    exact ite_eq_right_iff.mpr fun h => absurd h hneq
  · intro hmem
    exact absurd (Finset.mem_univ (e rest)) hmem

/-- The tensor rank `R(T)` of `T`, defined as the smallest `r` with `HasRankLe T r`. -/
noncomputable def tensorRank {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} (T : Tensor F X) : ℕ :=
  sInf {r : ℕ | HasRankLe T r}

theorem hasRankLe_tensorRank {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) :
    HasRankLe T (tensorRank T) := by
  classical
  let _ : ∀ i, Fintype (X i) := fun i => Fintype.ofFinite (X i)
  exact Nat.sInf_mem (⟨_, hasRankLe_card T⟩ : {r : ℕ | HasRankLe T r}.Nonempty)

theorem tensorRank_le_iff {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) (r : ℕ) :
    tensorRank T ≤ r ↔ HasRankLe T r :=
  ⟨fun h => (hasRankLe_tensorRank T).mono h, fun h => Nat.sInf_le h⟩

theorem tensorRank_le_of_hasRankLe {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} {T : Tensor F X} {r : ℕ} (h : HasRankLe T r) :
    tensorRank T ≤ r :=
  Nat.sInf_le h

theorem tensorRank_zero {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} : tensorRank (0 : Tensor F X) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le hasRankLe_zero)

theorem tensorRank_eq_zero_iff {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) :
    tensorRank T = 0 ↔ T = 0 := by
  constructor
  · intro h
    have h0 := hasRankLe_tensorRank T
    rw [h] at h0
    rcases h0 with ⟨_, _, rfl⟩
    simp
  · rintro rfl
    exact tensorRank_zero

theorem tensorRank_pos_of_ne_zero {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] {T : Tensor F X} (h : T ≠ 0) :
    0 < tensorRank T :=
  Nat.pos_of_ne_zero (fun h0 => h ((tensorRank_eq_zero_iff T).mp h0))

theorem tensorRank_kron_le {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X Y : ι → Type*} [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
    (S : Tensor F X) (T : Tensor F Y) :
    tensorRank (S.kron T) ≤ tensorRank S * tensorRank T :=
  tensorRank_le_of_hasRankLe ((hasRankLe_tensorRank S).kron (hasRankLe_tensorRank T))

theorem tensorRank_le_of_isRestriction {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (Y i)] {S : Tensor F X} {T : Tensor F Y}
    (h : IsRestriction S T) : tensorRank S ≤ tensorRank T :=
  tensorRank_le_of_hasRankLe ((hasRankLe_tensorRank T).of_isRestriction h)

theorem tensorRank_eq_of_isEquiv {F : Type*} [CommSemiring F] {ι κ : Type*}
    [Fintype ι] [Fintype κ] {X : ι → Type*} {Y : κ → Type*}
    [∀ i, Finite (X i)] [∀ j, Finite (Y j)]
    {S : Tensor F X} {T : Tensor F Y} (h : IsEquiv S T) :
    tensorRank S = tensorRank T :=
  le_antisymm
    (tensorRank_le_of_hasRankLe ((hasRankLe_tensorRank T).of_isEquiv h))
    (tensorRank_le_of_hasRankLe ((hasRankLe_tensorRank S).of_isEquiv h.symm))

theorem tensorRank_uniform_le {F : Type*} [CommSemiring F] {d n : ℕ} (hd : 1 ≤ d)
    (T : UniformTensor F d n) : tensorRank T ≤ n ^ (d - 1) := by
  have h := tensorRank_le_of_hasRankLe (hasRankLe_card_compl (⟨0, hd⟩ : Fin d) T)
  refine h.trans (le_of_eq ?_)
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  have hcard : Fintype.card {j : Fin d // j ≠ ⟨0, hd⟩} = d - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  rw [hcard]

/-- Flattening lower bound: for any mode `i`, a rank-`r` tensor has flattening rows in an
`r`-dimensional subspace, hence conciseness implies `|X i| ≤ R(T)`. -/
theorem card_le_tensorRank_of_isConcise {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    {T : Tensor F X} (hT : T.IsConcise) (i : ι) :
    Fintype.card (X i) ≤ tensorRank T := by
  classical
  obtain ⟨c, v, hEq⟩ := hasRankLe_tensorRank T
  let g : Fin (tensorRank T) → (∀ j : {j : ι // j ≠ i}, X j.1) → F :=
    fun k rest => ∏ j : {j : ι // j ≠ i}, v k j.1 (rest j)
  let S : Submodule F ((∀ j : {j : ι // j ≠ i}, X j.1) → F) := Submodule.span F (Set.range g)
  have hmem : ∀ x : X i, T.flattening i x ∈ S := by
    intro x
    have hflat : T.flattening i x = ∑ k : Fin (tensorRank T), (c k * v k i x) • g k := by
      funext rest
      simp only [Tensor.flattening, hEq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Tensor.rankOne, g]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceDIte, mul_assoc]
      congr 2
      have hprod :
          (∏ j ∈ Finset.univ.erase i, v k j (if h : j = i then h ▸ x else rest ⟨j, h⟩)) =
            ∏ j : {j : ι // j ≠ i}, v k j.1 (rest j) := by
        refine Finset.prod_bij (fun j hj => (⟨j, (Finset.mem_erase.mp hj).1⟩ : {j : ι // j ≠ i}))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => ?_)
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hne]
      exact hprod
    rw [hflat]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let fS : X i → S := fun x => ⟨T.flattening i x, hmem x⟩
  have hli : LinearIndependent F fS := by
    have hcomp : S.subtype ∘ fS = T.flattening i := rfl
    exact LinearIndependent.of_comp S.subtype (hcomp ▸ hT i)
  have hle1 : Fintype.card (X i) ≤ Module.finrank F S := by
    have hfin : Module.Finite F S := Module.Finite.span_of_finite F (Set.finite_range g)
    exact hli.fintype_card_le_finrank
  have hle2 : Module.finrank F S ≤ tensorRank T := by
    have hcard : (Set.range g).toFinset.card ≤ tensorRank T := by
      simpa [Fintype.card_fin] using Finset.card_image_le (s := Finset.univ) (f := g)
    have hsp : Module.finrank F S ≤ (Set.range g).toFinset.card := by
      have := finrank_span_le_card (R := F) (s := Set.range g)
      simpa [Set.toFinset_card] using this
    exact hsp.trans hcard
  exact hle1.trans hle2

/-- `T` has border rank at most `r` (`R̲(T) ≤ r`) if `ε^h T + O(ε^{h+1})` is a sum of `r`
scaled rank-one tensors over `F[ε]`. -/
@[expose] def HasBorderRankLe {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] {X : ι → Type*}
    (T : Tensor F X) (r : ℕ) : Prop :=
  ∃ (h : ℕ) (c : Fin r → Polynomial F) (v : Fin r → (∀ i, X i → Polynomial F)),
    (∀ idx : (∀ i, X i), ∀ m < h, (∑ k : Fin r, c k * ∏ i : ι, v k i (idx i)).coeff m = 0) ∧
    (∀ idx : (∀ i, X i), (∑ k : Fin r, c k * ∏ i : ι, v k i (idx i)).coeff h = T idx)

/-- The border rank `R̲(T)` of `T`. -/
noncomputable def borderRank {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} (T : Tensor F X) : ℕ :=
  sInf {r : ℕ | HasBorderRankLe T r}

theorem HasBorderRankLe.of_hasRankLe {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} {T : Tensor F X} {r : ℕ} (h : HasRankLe T r) : HasBorderRankLe T r := by
  rcases h with ⟨c, v, rfl⟩
  refine ⟨0, fun k => Polynomial.C (c k), fun k i x => Polynomial.C (v k i x),
    fun _ _ hm => (Nat.not_lt_zero _ hm).elim, fun idx => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Tensor.rankOne,
    ← map_prod, ← map_mul, ← map_sum, Polynomial.coeff_C_zero]

theorem borderRank_le_tensorRank {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) :
    borderRank T ≤ tensorRank T :=
  Nat.sInf_le (HasBorderRankLe.of_hasRankLe (hasRankLe_tensorRank T))

theorem HasBorderRankLe.mono {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} {T : Tensor F X} {r₁ r₂ : ℕ}
    (h : HasBorderRankLe T r₁) (hle : r₁ ≤ r₂) : HasBorderRankLe T r₂ := by
  rcases h with ⟨d, c, v, hlow, htop⟩
  refine ⟨d, fun k => if hk : k.1 < r₁ then c ⟨k.1, hk⟩ else 0,
    fun k i x => if hk : k.1 < r₁ then v ⟨k.1, hk⟩ i x else 0, ?_, ?_⟩
  · intro idx m hm
    have heq :
        (∑ k : Fin r₂, (if hk : k.1 < r₁ then c ⟨k.1, hk⟩ else 0) *
          ∏ i : ι, if hk : k.1 < r₁ then v ⟨k.1, hk⟩ i (idx i) else 0) =
        ∑ k : Fin r₁, c k * ∏ i : ι, v k i (idx i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hle h)]
        refine Finset.sum_congr rfl fun k _ => by simp [k.2]
      · intro k _ hk
        have hge : ¬ k.1 < r₁ := fun hlt =>
          hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [hge]
    rw [heq]
    exact hlow idx m hm
  · intro idx
    have heq :
        (∑ k : Fin r₂, (if hk : k.1 < r₁ then c ⟨k.1, hk⟩ else 0) *
          ∏ i : ι, if hk : k.1 < r₁ then v ⟨k.1, hk⟩ i (idx i) else 0) =
        ∑ k : Fin r₁, c k * ∏ i : ι, v k i (idx i) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hle)))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hle h)]
        refine Finset.sum_congr rfl fun k _ => by simp [k.2]
      · intro k _ hk
        have hge : ¬ k.1 < r₁ := fun hlt =>
          hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [hge]
    rw [heq]
    exact htop idx

theorem HasBorderRankLe.of_isRestriction {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Y : ι → Type*} [∀ i, Fintype (Y i)]
    {S : Tensor F X} {T : Tensor F Y} {r : ℕ}
    (hST : IsRestriction S T) (hT : HasBorderRankLe T r) : HasBorderRankLe S r := by
  rcases hST with ⟨M, rfl⟩
  rcases hT with ⟨d, c, v, hlow, htop⟩
  refine ⟨d, c, fun k i x => ∑ y : Y i, v k i y * Polynomial.C (M i y x), ?_, ?_⟩
  · intro idx m hm
    have hsum :
        (∑ k : Fin r, c k * ∏ i : ι, ∑ y : Y i, v k i y * Polynomial.C (M i y (idx i))) =
        ∑ u : (∀ i, Y i),
          (∑ k : Fin r, c k * ∏ i : ι, v k i (u i)) *
            Polynomial.C (∏ i : ι, M i (u i) (idx i)) := by
      simp_rw [Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_mul_distrib, map_prod, mul_assoc]
    rw [hsum, show (∑ u : (∀ i, Y i),
        (∑ k : Fin r, c k * ∏ i : ι, v k i (u i)) *
          Polynomial.C (∏ i : ι, M i (u i) (idx i))).coeff m =
        ∑ u : (∀ i, Y i), ((∑ k : Fin r, c k * ∏ i : ι, v k i (u i)) *
          Polynomial.C (∏ i : ι, M i (u i) (idx i))).coeff m from
        map_sum (Polynomial.lcoeff F m) _ _]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [Polynomial.coeff_mul_C, hlow u m hm, zero_mul]
  · intro idx
    have hsum :
        (∑ k : Fin r, c k * ∏ i : ι, ∑ y : Y i, v k i y * Polynomial.C (M i y (idx i))) =
        ∑ u : (∀ i, Y i),
          (∑ k : Fin r, c k * ∏ i : ι, v k i (u i)) *
            Polynomial.C (∏ i : ι, M i (u i) (idx i)) := by
      simp_rw [Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.prod_mul_distrib, map_prod, mul_assoc]
    rw [hsum, show (∑ u : (∀ i, Y i),
        (∑ k : Fin r, c k * ∏ i : ι, v k i (u i)) *
          Polynomial.C (∏ i : ι, M i (u i) (idx i))).coeff d =
        ∑ u : (∀ i, Y i), ((∑ k : Fin r, c k * ∏ i : ι, v k i (u i)) *
          Polynomial.C (∏ i : ι, M i (u i) (idx i))).coeff d from
        map_sum (Polynomial.lcoeff F d) _ _]
    simp only [Polynomial.coeff_mul_C, htop, Tensor.restrict]

theorem HasBorderRankLe.kron {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X Y : ι → Type*} {S : Tensor F X} {T : Tensor F Y} {r₁ r₂ : ℕ}
    (hS : HasBorderRankLe S r₁) (hT : HasBorderRankLe T r₂) :
    HasBorderRankLe (S.kron T) (r₁ * r₂) := by
  rcases hS with ⟨d₁, c₁, v₁, hlow₁, htop₁⟩
  rcases hT with ⟨d₂, c₂, v₂, hlow₂, htop₂⟩
  let e := finProdFinEquiv (m := r₁) (n := r₂)
  refine ⟨d₁ + d₂, fun k => c₁ (e.symm k).1 * c₂ (e.symm k).2,
    fun k i p => v₁ (e.symm k).1 i p.1 * v₂ (e.symm k).2 i p.2, ?_, ?_⟩
  · intro idx m hm
    have hprod :
        (∑ k : Fin (r₁ * r₂),
          (c₁ (e.symm k).1 * c₂ (e.symm k).2) *
            ∏ i : ι, v₁ (e.symm k).1 i (idx i).1 * v₂ (e.symm k).2 i (idx i).2) =
        (∑ k₁ : Fin r₁, c₁ k₁ * ∏ i : ι, v₁ k₁ i (idx i).1) *
        (∑ k₂ : Fin r₂, c₂ k₂ * ∏ i : ι, v₂ k₂ i (idx i).2) := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
      simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
      ring
    rw [hprod, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases h1 : p.1 < d₁
    · rw [hlow₁ _ _ h1, zero_mul]
    · have h2 : p.2 < d₂ := by omega
      rw [hlow₂ _ _ h2, mul_zero]
  · intro idx
    have hprod :
        (∑ k : Fin (r₁ * r₂),
          (c₁ (e.symm k).1 * c₂ (e.symm k).2) *
            ∏ i : ι, v₁ (e.symm k).1 i (idx i).1 * v₂ (e.symm k).2 i (idx i).2) =
        (∑ k₁ : Fin r₁, c₁ k₁ * ∏ i : ι, v₁ k₁ i (idx i).1) *
        (∑ k₂ : Fin r₂, c₂ k₂ * ∏ i : ι, v₂ k₂ i (idx i).2) := by
      rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
      simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
      ring
    rw [hprod, Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
    · rw [htop₁, htop₂]; rfl
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : p.1 < d₁
      · rw [hlow₁ _ _ h1, zero_mul]
      · have h2 : p.2 < d₂ := by
          rcases p with ⟨a, b⟩
          simp only [ne_eq, Prod.mk.injEq] at hne
          omega
        rw [hlow₂ _ _ h2, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : (d₁, d₂).1 + (d₁, d₂).2 = d₁ + d₂)) hmem

/-- The asymptotic rank `R̃(T) = inf_{k ≥ 1} R(T^{⊗ k})^{1/k}`, proved below to equal
`lim_{k → ∞} R(T^{⊗ k})^{1/k}` by Fekete's lemma. -/
noncomputable def asympRank {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} (T : Tensor F X) : ℝ :=
  sInf ((fun k : ℕ => (tensorRank (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹) '' Set.Ici 1)

theorem tensorRank_kronPow_submultiplicative {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) :
    Submultiplicative (fun k : ℕ => (tensorRank (T.kronPow k) : ℝ)) := by
  intro k l
  dsimp only
  have h1 : tensorRank (T.kronPow (k + l)) = tensorRank ((T.kronPow k).kron (T.kronPow l)) :=
    tensorRank_eq_of_isEquiv (IsEquiv.kronPow_add T k l)
  have h2 := tensorRank_kron_le (T.kronPow k) (T.kronPow l)
  rw [← h1] at h2
  exact_mod_cast h2

/-- Fekete convergence for asymptotic rank: `R(T^{⊗ k})^{1/k} → R̃(T)` as `k → ∞`. -/
theorem tendsto_asympRank {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) :
    Tendsto (fun k : ℕ => (tensorRank (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹) atTop (𝓝 (asympRank T)) :=
  (tensorRank_kronPow_submultiplicative T).tendsto_lim (fun _ => Nat.cast_nonneg _)

theorem asympRank_le_rpow {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) {k : ℕ} (hk : k ≠ 0) :
    asympRank T ≤ (tensorRank (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ :=
  (tensorRank_kronPow_submultiplicative T).lim_le_rpow (fun _ => Nat.cast_nonneg _) hk

theorem asympRank_nonneg {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, Finite (X i)] (T : Tensor F X) : 0 ≤ asympRank T :=
  ge_of_tendsto (tendsto_asympRank T)
    (Eventually.of_forall fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem asympRank_le_of_isRestriction {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X Y : ι → Type*} [∀ i, Finite (X i)] [∀ i, Fintype (Y i)]
    {S : Tensor F X} {T : Tensor F Y} (h : IsRestriction S T) :
    asympRank S ≤ asympRank T := by
  refine le_of_tendsto_of_tendsto (tendsto_asympRank S) (tendsto_asympRank T) ?_
  filter_upwards with k
  have hle : (tensorRank (S.kronPow k) : ℝ) ≤ (tensorRank (T.kronPow k) : ℝ) := by
    exact_mod_cast tensorRank_le_of_isRestriction (h.kronPow k)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)

theorem asympRank_kron_le {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X Y : ι → Type*} [∀ i, Finite (X i)] [∀ i, Finite (Y i)]
    (S : Tensor F X) (T : Tensor F Y) :
    asympRank (S.kron T) ≤ asympRank S * asympRank T := by
  refine le_of_tendsto_of_tendsto (tendsto_asympRank (S.kron T))
    ((tendsto_asympRank S).mul (tendsto_asympRank T)) ?_
  filter_upwards with k
  have heq : IsEquiv ((S.kron T).kronPow k) ((S.kronPow k).kron (T.kronPow k)) := by
    refine ⟨Equiv.refl ι, fun i =>
      { toFun := fun p t => (p.1 t, p.2 t)
        invFun := fun f => (fun t => (f t).1, fun t => (f t).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }, fun idx => ?_⟩
    simp only [Tensor.kron, Tensor.kronPow, Equiv.refl_apply, Finset.prod_mul_distrib]
    rfl
  have hr : (tensorRank ((S.kron T).kronPow k) : ℝ) ≤
      (tensorRank (S.kronPow k) : ℝ) * (tensorRank (T.kronPow k) : ℝ) := by
    rw [tensorRank_eq_of_isEquiv heq]
    exact_mod_cast tensorRank_kron_le (S.kronPow k) (T.kronPow k)
  calc (tensorRank ((S.kron T).kronPow k) : ℝ) ^ (k : ℝ)⁻¹
      ≤ ((tensorRank (S.kronPow k) : ℝ) * (tensorRank (T.kronPow k) : ℝ)) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hr (by positivity)
    _ = (tensorRank (S.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ *
          (tensorRank (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ :=
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)


end Papers.arxiv_2602_11975
