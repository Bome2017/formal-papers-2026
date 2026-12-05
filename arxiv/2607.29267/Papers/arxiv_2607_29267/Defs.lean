/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lotz, Abhiram Natarajan,
   "Khovanskii's Bezout-type Theorem for Pfaffian Functions: A Self-Contained Proof, and
   Applications", arXiv:2607.29267, https://arxiv.org/abs/2607.29267. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Pfaffian Functions: Core Definitions and Differential API

This module defines Pfaffian chains, Pfaffian functions and maps (Definition 2.1 of
`arXiv:2607.29267`), regular (non-degenerate) solutions, coordinate dependence, monotonicity
of formats (Remark 2.2), real-analyticity and smoothness (Remark 2.4), and the multivariable
chain rule for evaluating polynomials along a Pfaffian chain.
-/

public section

open Set Function MvPolynomial

namespace Papers.arxiv_2607_29267

/-! ### Partial Derivatives, Gradients, and Jacobian Matrices -/

/-- The `j`-th partial derivative of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def partialDeriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

theorem partialDeriv_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) :
    partialDeriv f j x = fderiv ℝ f x (Pi.single j 1) := by
  rfl

/-- The gradient vector `∇f(x) = (∂f/∂x₁(x), …, ∂f/∂xₙ(x))` of `f : (Fin n → ℝ) → ℝ`. -/
noncomputable def gradientVec {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ partialDeriv f j x

@[simp]
theorem gradientVec_apply {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin n) :
    gradientVec f x j = partialDeriv f j x := by
  rfl

/-- The `m × n` Jacobian matrix `(∂Fᵢ/∂xⱼ(x))` of `F : (Fin n → ℝ) → (Fin m → ℝ)`. -/
noncomputable def jacobianMatrix {m n : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ partialDeriv (fun z ↦ F z i) j x

@[simp]
theorem jacobianMatrix_apply {m n : ℕ} (F : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) (i : Fin m) (j : Fin n) :
    jacobianMatrix F x i j = partialDeriv (fun z ↦ F z i) j x := by
  rfl

/-- A point `x ∈ ℝⁿ` is a regular (non-degenerate) solution of `F(x) = y` if `F(x) = y` and the
differential `dF(x)` is surjective (maximal rank). -/
def IsRegularSolution {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (y x : Fin n → ℝ) : Prop :=
  F x = y ∧ Function.Surjective (fderiv ℝ F x)

@[simp]
theorem isRegularSolution_iff {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (y x : Fin n → ℝ) :
    IsRegularSolution F y x ↔ F x = y ∧ Function.Surjective (fderiv ℝ F x) := by
  rfl

/-- The set of regular solutions of `F(x) = y`. -/
def regularSolutions {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (y : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x | IsRegularSolution F y x}

@[simp]
theorem mem_regularSolutions {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (y x : Fin n → ℝ) :
    x ∈ regularSolutions F y ↔ IsRegularSolution F y x := by
  rfl

theorem fderiv_apply_eq_dotProduct_gradientVec {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ f x v = dotProduct (gradientVec f x) v := by
  have hv : v = ∑ j : Fin n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, gradientVec_apply, partialDeriv_def]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem hasFDerivAt_of_differentiableAt_pi {m n : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} (hF : ∀ i : Fin m, DifferentiableAt ℝ (fun z ↦ F z i) x) :
    HasFDerivAt F ((jacobianMatrix F x).mulVecLin.toContinuousLinearMap) x := by
  have hdiff : DifferentiableAt ℝ F x := differentiableAt_pi.mpr hF
  convert hdiff.hasFDerivAt using 1
  ext v i
  have hcomp : fderiv ℝ (fun z ↦ F z i) x =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp (fderiv ℝ F x) := by
    have hfun : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i) ∘ F) =
        fun z ↦ F z i := rfl
    rw [← hfun]
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt.comp
      x hdiff.hasFDerivAt).fderiv
  have h1 : fderiv ℝ F x v i = fderiv ℝ (fun z ↦ F z i) x v := by
    rw [hcomp]
    rfl
  rw [h1, fderiv_apply_eq_dotProduct_gradientVec]
  simp [Matrix.mulVec, dotProduct, jacobianMatrix]

theorem fderiv_eq_jacobianMatrix {m n : ℕ} {F : (Fin n → ℝ) → (Fin m → ℝ)} {x : Fin n → ℝ}
    (hF : ∀ i : Fin m, DifferentiableAt ℝ (fun z ↦ F z i) x) :
    fderiv ℝ F x = (jacobianMatrix F x).mulVecLin.toContinuousLinearMap :=
  (hasFDerivAt_of_differentiableAt_pi hF).fderiv

theorem surjective_fderiv_iff_det_ne_zero {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} (hF : ∀ i : Fin n, DifferentiableAt ℝ (fun z ↦ F z i) x) :
    Function.Surjective (fderiv ℝ F x) ↔ (jacobianMatrix F x).det ≠ 0 := by
  rw [fderiv_eq_jacobianMatrix hF]
  change Function.Surjective (jacobianMatrix F x).mulVecLin ↔ _
  rw [← LinearMap.injective_iff_surjective]
  change Function.Injective (jacobianMatrix F x).mulVec ↔ _
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

theorem isRegularSolution_iff_det_ne_zero {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {y x : Fin n → ℝ} (hF : ∀ i : Fin n, DifferentiableAt ℝ (fun z ↦ F z i) x) :
    IsRegularSolution F y x ↔ F x = y ∧ (jacobianMatrix F x).det ≠ 0 := by
  rw [isRegularSolution_iff, surjective_fderiv_iff_det_ne_zero hF]

/-! ### Polynomial Total-Degree Helpers -/

theorem totalDegree_sum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i ↦ (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

theorem totalDegree_prod_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Differentiating a multivariate polynomial decreases its total degree by at least `1`
(in `ℕ`, `(pderiv v P).totalDegree ≤ P.totalDegree - 1`). -/
theorem totalDegree_pderiv_le_sub_one {σ R : Type*} [CommSemiring R]
    (v : σ) (P : MvPolynomial σ R) :
    (pderiv v P).totalDegree ≤ P.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  have hne : (pderiv v P).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_pderiv] at hne
  have hP : P.coeff (d + Finsupp.single v 1) ≠ 0 := by
    intro h0
    simp [h0] at hne
  have hle : (d + Finsupp.single v 1).sum (fun _ e ↦ e) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP)
  have hsum : (d + Finsupp.single v 1).sum (fun _ e ↦ e) = d.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl]
  omega

theorem totalDegree_aeval_le_mul {σ τ R : Type*} [CommSemiring R] (B : ℕ)
    (g : σ → MvPolynomial τ R) (hg : ∀ v, (g v).totalDegree ≤ B)
    (P : MvPolynomial σ R) :
    (aeval g P).totalDegree ≤ P.totalDegree * B := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P, map_sum]
  refine (totalDegree_sum_le _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [aeval_monomial, algebraMap_eq]
  have hle : d.sum (fun _ e ↦ e) ≤ P.totalDegree := MvPolynomial.le_totalDegree hd
  calc (C (P.coeff d) * ∏ i ∈ d.support, g i ^ d i).totalDegree
      ≤ (C (P.coeff d)).totalDegree + (∏ i ∈ d.support, g i ^ d i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = (∏ i ∈ d.support, g i ^ d i).totalDegree := by simp
    _ ≤ ∑ i ∈ d.support, (g i ^ d i).totalDegree := totalDegree_prod_le _ _
    _ ≤ ∑ i ∈ d.support, d i * (g i).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ d.support, d i * B :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hg i)
    _ = (d.sum fun _ e ↦ e) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ P.totalDegree * B := Nat.mul_le_mul_right B hle

/-! ### Definition 2.1: Pfaffian Chains and Pfaffian Functions -/

/-- Evaluate a polynomial `P ∈ ℝ[X₁,…,Xₙ, Y₁,…,Yₛ]` along a tuple `q = (q₁,…,qₛ)` at `x`. -/
noncomputable def evalWithChain {n s : ℕ} (q : Fin s → (Fin n → ℝ) → ℝ)
    (P : MvPolynomial (Fin n ⊕ Fin s) ℝ) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim x fun i ↦ q i x) P

@[simp]
theorem evalWithChain_apply {n s : ℕ} (q : Fin s → (Fin n → ℝ) → ℝ)
    (P : MvPolynomial (Fin n ⊕ Fin s) ℝ) (x : Fin n → ℝ) :
    evalWithChain q P x = MvPolynomial.eval (Sum.elim x fun i ↦ q i x) P := by
  rfl

/-- Evaluate a triangular chain polynomial `P ∈ ℝ[X₁,…,Xₙ, Y₁,…,Yᵢ]` along `(q₁,…,qᵢ)` at `x`. -/
noncomputable def evalPrefixChain {n s : ℕ} (q : Fin s → (Fin n → ℝ) → ℝ) (i : Fin s)
    (P : MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim x fun l : Fin (i.1 + 1) ↦ q ⟨l.1, by omega⟩ x) P

@[simp]
theorem evalPrefixChain_apply {n s : ℕ} (q : Fin s → (Fin n → ℝ) → ℝ) (i : Fin s)
    (P : MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ) (x : Fin n → ℝ) :
    evalPrefixChain q i P x =
      MvPolynomial.eval (Sum.elim x fun l : Fin (i.1 + 1) ↦ q ⟨l.1, by omega⟩ x) P := by
  rfl

/-- Definition 2.1: a **Pfaffian chain** of order `s` and chain-degree `α > 0` over an open set
`U ⊆ ℝⁿ`. -/
structure PfaffianChain {n : ℕ} (U : Set (Fin n → ℝ)) (α s : ℕ) where
  /-- The domain `U` is open in `ℝⁿ`. -/
  isOpen : IsOpen U
  /-- The chain-degree `α` is positive (`α ∈ ℕ_{>0}`). -/
  alpha_pos : 0 < α
  /-- The chain functions `q₁, …, qₛ : ℝⁿ → ℝ`. -/
  q : Fin s → (Fin n → ℝ) → ℝ
  /-- Each `qᵢ` is real-analytic on `U`. -/
  analytic : ∀ i : Fin s, AnalyticOnNhd ℝ (q i) U
  /-- The triangular chain polynomials `P_{i,j} ∈ ℝ[X₁,…,Xₙ, Y₁,…,Yᵢ]`. -/
  chainPoly : (i : Fin s) → Fin n → MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ
  /-- Every chain polynomial has total degree at most `α`. -/
  chainPoly_deg : ∀ (i : Fin s) (j : Fin n), (chainPoly i j).totalDegree ≤ α
  /-- The triangular PDE system `∂qᵢ/∂xⱼ(x) = P_{i,j}(x, q₁(x), …, qᵢ(x))` on `U`. -/
  pderiv_eq : ∀ (i : Fin s) (j : Fin n) (x : Fin n → ℝ), x ∈ U →
    partialDeriv (q i) j x = evalPrefixChain q i (chainPoly i j) x

/-- A Pfaffian chain depends only on the first `k` variables `x₁, …, xₖ`. -/
def PfaffianChain.DependsOnFirst {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (k : ℕ) : Prop :=
  ∀ (i : Fin s) (x y : Fin n → ℝ), (∀ j : Fin n, j.1 < k → x j = y j) → c.q i x = c.q i y

@[simp]
theorem PfaffianChain.dependsOnFirst_iff {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (k : ℕ) :
    c.DependsOnFirst k ↔
      ∀ (i : Fin s) (x y : Fin n → ℝ),
        (∀ j : Fin n, j.1 < k → x j = y j) → c.q i x = c.q i y := by
  rfl

/-- A Pfaffian chain depends only on the variables in a subset `S ⊆ Fin n`. -/
def PfaffianChain.DependsOnVars {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (S : Finset (Fin n)) : Prop :=
  ∀ (i : Fin s) (x y : Fin n → ℝ), (∀ j ∈ S, x j = y j) → c.q i x = c.q i y

@[simp]
theorem PfaffianChain.dependsOnVars_iff {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (S : Finset (Fin n)) :
    c.DependsOnVars S ↔
      ∀ (i : Fin s) (x y : Fin n → ℝ), (∀ j ∈ S, x j = y j) → c.q i x = c.q i y := by
  rfl

/-- Definition 2.1: `g ∈ Pfaff_{q, β}(U)` — `g` is Pfaffian on `U` with chain `c` and
degree at most `β`. -/
def IsPfaffianWithChain {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (β : ℕ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial (Fin n ⊕ Fin s) ℝ,
    P.totalDegree ≤ β ∧ ∀ x ∈ U, g x = evalWithChain c.q P x

@[simp]
theorem isPfaffianWithChain_iff {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (β : ℕ) (g : (Fin n → ℝ) → ℝ) :
    IsPfaffianWithChain c β g ↔
      ∃ P : MvPolynomial (Fin n ⊕ Fin s) ℝ,
        P.totalDegree ≤ β ∧ ∀ x ∈ U, g x = evalWithChain c.q P x := by
  rfl

/-- Definition 2.1: `g ∈ Pfaff_{α, β, s}(U)` — `g` is Pfaffian on `U` of format `(α, β, s)`. -/
def IsPfaffian {n : ℕ} (U : Set (Fin n → ℝ)) (α β s : ℕ) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ c : PfaffianChain U α s, IsPfaffianWithChain c β g

@[simp]
theorem isPfaffian_iff {n : ℕ} (U : Set (Fin n → ℝ)) (α β s : ℕ) (g : (Fin n → ℝ) → ℝ) :
    IsPfaffian U α β s g ↔ ∃ c : PfaffianChain U α s, IsPfaffianWithChain c β g := by
  rfl

/-- Definition 2.1: `g ∈ Pfaff_{α, β, s}(U; ℝᵐ)` — every component of `g` lies in
`Pfaff_{α, β, s}(U)`. -/
def IsPfaffianMap {n m : ℕ} (U : Set (Fin n → ℝ)) (α β s : ℕ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) : Prop :=
  ∀ r : Fin m, IsPfaffian U α β s (fun x ↦ g x r)

@[simp]
theorem isPfaffianMap_iff {n m : ℕ} (U : Set (Fin n → ℝ)) (α β s : ℕ)
    (g : (Fin n → ℝ) → (Fin m → ℝ)) :
    IsPfaffianMap U α β s g ↔ ∀ r : Fin m, IsPfaffian U α β s (fun x ↦ g x r) := by
  rfl

/-! ### Remark 2.4: Real-Analyticity and Smoothness -/

theorem analyticOnNhd_evalWithChain {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (P : MvPolynomial (Fin n ⊕ Fin s) ℝ) :
    AnalyticOnNhd ℝ (evalWithChain c.q P) U := by
  have hmap : AnalyticOnNhd ℝ (fun x : Fin n → ℝ ↦ Sum.elim x fun i ↦ c.q i x) U := by
    intro x hx
    refine AnalyticAt.pi fun v ↦ ?_
    cases v with
    | inl j => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).analyticAt x
    | inr i => exact c.analytic i x hx
  have hP : AnalyticOnNhd ℝ (fun y : Fin n ⊕ Fin s → ℝ ↦ MvPolynomial.eval y P) Set.univ := by
    have hfam := TauCeti.analyticOnNhd_eval_family (𝕜 := ℝ) (fun _ : Unit ↦ P)
    intro y _
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit ↦ ℝ) ()).analyticAt _
      |>.comp (hfam y trivial)
  intro x hx
  exact (hP _ trivial).comp (hmap x hx)

theorem IsPfaffianWithChain.analyticOnNhd {n α s β : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) :
    AnalyticOnNhd ℝ g U := by
  obtain ⟨P, _, hP⟩ := hg
  intro x hx
  exact (analyticOnNhd_evalWithChain c P x hx).congr
    (Filter.eventually_of_mem (c.isOpen.mem_nhds hx) fun y hy ↦ (hP y hy).symm)

theorem IsPfaffian.analyticOnNhd {n α β s : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : IsPfaffian U α β s g) :
    AnalyticOnNhd ℝ g U := by
  obtain ⟨c, hc⟩ := hg
  exact hc.analyticOnNhd

theorem IsPfaffianWithChain.contDiff_univ {n α s β : ℕ}
    {c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s} {g : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) :
    ContDiff ℝ (⊤ : ℕ∞) g :=
  contDiffOn_univ.mp (hg.analyticOnNhd.contDiffOn uniqueDiffOn_univ)

theorem PfaffianChain.differentiableAt {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (i : Fin s) {x : Fin n → ℝ} (hx : x ∈ U) :
    DifferentiableAt ℝ (c.q i) x :=
  (c.analytic i x hx).differentiableAt

/-! ### Chain Rule for `evalWithChain` -/

/-- Lift a prefix chain polynomial `P_{i,j} ∈ ℝ[X₁,…,Xₙ, Y₁,…,Yᵢ]` into `ℝ[X₁,…,Xₙ, Y₁,…,Yₛ]`. -/
noncomputable def liftPrefixPoly {n s : ℕ} (i : Fin s)
    (P : MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ) : MvPolynomial (Fin n ⊕ Fin s) ℝ :=
  rename (Sum.map id fun l : Fin (i.1 + 1) ↦ (⟨l.1, by omega⟩ : Fin s)) P

theorem liftPrefixPoly_def {n s : ℕ} (i : Fin s)
    (P : MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ) :
    liftPrefixPoly i P =
      rename (Sum.map id fun l : Fin (i.1 + 1) ↦ (⟨l.1, by omega⟩ : Fin s)) P := by
  rfl

@[simp]
theorem liftPrefixPoly_zero {n s : ℕ} (i : Fin s) :
    liftPrefixPoly (n := n) (s := s) i 0 = 0 := by
  simp [liftPrefixPoly]

theorem evalWithChain_liftPrefixPoly {n s : ℕ} (q : Fin s → (Fin n → ℝ) → ℝ) (i : Fin s)
    (P : MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ) (x : Fin n → ℝ) :
    evalWithChain q (liftPrefixPoly i P) x = evalPrefixChain q i P x := by
  simp only [evalWithChain_apply, liftPrefixPoly, evalPrefixChain_apply, MvPolynomial.eval_rename]
  congr 2
  funext v
  cases v <;> rfl

theorem totalDegree_liftPrefixPoly_le {n s : ℕ} (i : Fin s)
    (P : MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ) :
    (liftPrefixPoly i P).totalDegree ≤ P.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ P

/-- The representing polynomial for `∂/∂xⱼ (P(x, q(x)))` along a Pfaffian chain `c`. -/
noncomputable def pderivPoly {n α s : ℕ} {U : Set (Fin n → ℝ)} (c : PfaffianChain U α s)
    (j : Fin n) (P : MvPolynomial (Fin n ⊕ Fin s) ℝ) : MvPolynomial (Fin n ⊕ Fin s) ℝ :=
  pderiv (Sum.inl j) P +
    ∑ l : Fin s, pderiv (Sum.inr l) P * liftPrefixPoly l (c.chainPoly l j)

theorem pderivPoly_def {n α s : ℕ} {U : Set (Fin n → ℝ)} (c : PfaffianChain U α s)
    (j : Fin n) (P : MvPolynomial (Fin n ⊕ Fin s) ℝ) :
    pderivPoly c j P =
      pderiv (Sum.inl j) P +
        ∑ l : Fin s, pderiv (Sum.inr l) P * liftPrefixPoly l (c.chainPoly l j) := by
  rfl

theorem partialDeriv_evalWithChain {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (j : Fin n) (P : MvPolynomial (Fin n ⊕ Fin s) ℝ)
    {x : Fin n → ℝ} (hx : x ∈ U) :
    partialDeriv (evalWithChain c.q P) j x = evalWithChain c.q (pderivPoly c j P) x := by
  let φ : (Fin n → ℝ) → (Fin n ⊕ Fin s → ℝ) := fun z ↦ Sum.elim z fun l ↦ c.q l z
  let Lφ : (Fin n → ℝ) →L[ℝ] (Fin n ⊕ Fin s → ℝ) :=
    ContinuousLinearMap.pi fun v ↦
      Sum.casesOn v
        (fun r ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r)
        (fun l ↦ fderiv ℝ (c.q l) x)
  have hφ : HasFDerivAt φ Lφ x := by
    refine hasFDerivAt_pi.mpr fun v ↦ ?_
    cases v with
    | inl r =>
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).hasFDerivAt
    | inr l => exact (c.differentiableAt l hx).hasFDerivAt
  have hcomp := (MvPolynomial.hasFDerivAt_eval P (φ x)).comp x hφ
  have hfderiv : fderiv ℝ (evalWithChain c.q P) x =
      (∑ v : Fin n ⊕ Fin s, MvPolynomial.eval (φ x) (pderiv v P) •
        (ContinuousLinearMap.proj (R := ℝ) v : (Fin n ⊕ Fin s → ℝ) →L[ℝ] ℝ)).comp Lφ :=
    hcomp.fderiv
  rw [partialDeriv_def, hfderiv, ContinuousLinearMap.comp_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Fintype.sum_sum_type]
  have hleft : ∑ r : Fin n,
      MvPolynomial.eval (φ x) (pderiv (Sum.inl r) P) *
        Lφ (Pi.single j (1 : ℝ)) (Sum.inl r) =
      MvPolynomial.eval (φ x) (pderiv (Sum.inl j) P) := by
    rw [Finset.sum_eq_single j]
    · simp [Lφ]
    · intro r _ hr
      simp [Lφ, Pi.single_eq_of_ne hr]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hleft]
  simp only [pderivPoly, evalWithChain_apply, map_add, map_sum, map_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hl := c.pderiv_eq l j x hx
  rw [partialDeriv_def] at hl
  have hL : Lφ (Pi.single j (1 : ℝ)) (Sum.inr l) = fderiv ℝ (c.q l) x (Pi.single j 1) := rfl
  rw [hL, hl, ← evalWithChain_liftPrefixPoly]
  rfl

theorem totalDegree_pderivPoly_le {n α s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (j : Fin n) (P : MvPolynomial (Fin n ⊕ Fin s) ℝ) :
    (pderivPoly c j P).totalDegree ≤ α + P.totalDegree - 1 := by
  have hα := c.alpha_pos
  unfold pderivPoly
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_pderiv_le_sub_one _ P).trans (by omega)
  · refine (totalDegree_sum_le _ _).trans (Finset.sup_le fun l _ ↦ ?_)
    by_cases hP : P.totalDegree = 0
    · have hp0 : pderiv (Sum.inr l) P = 0 := by
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hP]
        simp
      simp [hp0]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 := totalDegree_pderiv_le_sub_one (Sum.inr l) P
      have h2 := (totalDegree_liftPrefixPoly_le l (c.chainPoly l j)).trans (c.chainPoly_deg l j)
      omega

/-! ### Remark 2.2: Monotonicity of Formats -/

/-- Pad a Pfaffian chain `(q₁, …, qₛ)` of format `(α, s)` to format `(α', s')` for `α ≤ α'`
by appending zero functions. -/
noncomputable def PfaffianChain.mono {n α α' s : ℕ} {U : Set (Fin n → ℝ)}
    (c : PfaffianChain U α s) (hα : α ≤ α') (s' : ℕ) : PfaffianChain U α' s' where
  isOpen := c.isOpen
  alpha_pos := lt_of_lt_of_le c.alpha_pos hα
  q := fun i ↦ if h : i.1 < s then c.q ⟨i.1, h⟩ else fun _ ↦ 0
  analytic := fun i ↦ by
    split_ifs with h
    · exact c.analytic ⟨i.1, h⟩
    · exact analyticOnNhd_const
  chainPoly := fun i j ↦
    if h : i.1 < s then c.chainPoly ⟨i.1, h⟩ j else 0
  chainPoly_deg := fun i j ↦ by
    split_ifs with h
    · exact (c.chainPoly_deg ⟨i.1, h⟩ j).trans hα
    · simp
  pderiv_eq := fun i j x hx ↦ by
    split_ifs with h
    · rw [c.pderiv_eq ⟨i.1, h⟩ j x hx]
      simp only [evalPrefixChain_apply]
      congr 2
      funext v
      cases v with
      | inl r => rfl
      | inr l =>
        have hl : l.1 < s := by omega
        simp [hl]
    · simp [partialDeriv_def, evalPrefixChain_apply]

theorem IsPfaffianWithChain.mono_deg {n α s β β' : ℕ} {U : Set (Fin n → ℝ)}
    {c : PfaffianChain U α s} {g : (Fin n → ℝ) → ℝ}
    (hg : IsPfaffianWithChain c β g) (hβ : β ≤ β') :
    IsPfaffianWithChain c β' g := by
  obtain ⟨P, hPdeg, hPeq⟩ := hg
  exact ⟨P, hPdeg.trans hβ, hPeq⟩

/-- Remark 2.2: if `g ∈ Pfaff_{α, β, s}(U)`, then `g ∈ Pfaff_{α', β', s'}(U)` whenever
`α ≤ α'`, `β ≤ β'`, `s ≤ s'`. -/
theorem IsPfaffian.mono {n α α' β β' s s' : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : IsPfaffian U α β s g)
    (hα : α ≤ α') (hβ : β ≤ β') (hs : s ≤ s') :
    IsPfaffian U α' β' s' g := by
  obtain ⟨c, P, hPdeg, hPeq⟩ := hg
  refine ⟨c.mono hα s',
    rename (Sum.map id fun i : Fin s ↦ (⟨i.1, lt_of_lt_of_le i.2 hs⟩ : Fin s')) P,
    (MvPolynomial.totalDegree_rename_le _ P).trans (hPdeg.trans hβ), fun x hx ↦ ?_⟩
  rw [hPeq x hx, evalWithChain_apply, evalWithChain_apply, MvPolynomial.eval_rename]
  congr 2
  funext v
  cases v with
  | inl r => rfl
  | inr i =>
    simp [PfaffianChain.mono, i.2]

/-! ### Normalization of Variable Dependence and Coordinate Operations -/

/-- If a global Pfaffian chain `c` depends only on the first `k` coordinates, then we may replace
its chain polynomials `P_{i,j}` by `0` for `j ≥ k` without changing the chain functions `c.q` or
the chain degree `α`. -/
noncomputable def PfaffianChain.normalizeDependsOnFirst {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) (hk : c.DependsOnFirst k) :
    PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s where
  isOpen := isOpen_univ
  alpha_pos := c.alpha_pos
  q := c.q
  analytic := c.analytic
  chainPoly := fun i j ↦
    if j.1 < k then
      aeval (fun v : Fin n ⊕ Fin (i.1 + 1) ↦
        match v with
        | Sum.inl r => if r.1 < k then X (Sum.inl r) else (0 : MvPolynomial _ ℝ)
        | Sum.inr l => X (Sum.inr l)) (c.chainPoly i j)
    else 0
  chainPoly_deg := fun i j ↦ by
    split_ifs with hj
    · have h1 : (aeval (fun v : Fin n ⊕ Fin (i.1 + 1) ↦
          match v with
          | Sum.inl r => if r.1 < k then X (Sum.inl r) else (0 : MvPolynomial _ ℝ)
          | Sum.inr l => X (Sum.inr l)) (c.chainPoly i j)).totalDegree ≤
          (c.chainPoly i j).totalDegree * 1 := by
        refine totalDegree_aeval_le_mul 1 _ (fun v ↦ ?_) (c.chainPoly i j)
        cases v with
        | inl r =>
          change (if r.1 < k then (X (Sum.inl r) : MvPolynomial _ ℝ) else 0).totalDegree ≤ 1
          split_ifs
          · simp [MvPolynomial.totalDegree_X]
          · simp
        | inr l => simp [MvPolynomial.totalDegree_X]
      exact h1.trans (by simpa using c.chainPoly_deg i j)
    · simp
  pderiv_eq := fun i j x _ ↦ by
    split_ifs with hj
    · let trunc : (Fin n → ℝ) → (Fin n → ℝ) := fun z r ↦ if r.1 < k then z r else 0
      have hq_eq : ∀ z, c.q i (trunc z) = c.q i z := fun z ↦
        hk i (trunc z) z fun r hr ↦ by simp [trunc, hr]
      have htrunc_lin : HasFDerivAt trunc
          (ContinuousLinearMap.pi fun r ↦
            if r.1 < k then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r else 0)
          x := by
        refine hasFDerivAt_pi.mpr fun r ↦ ?_
        split_ifs
        · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) r).hasFDerivAt
        · exact hasFDerivAt_const 0 x
      have hcomp := (c.differentiableAt i trivial).hasFDerivAt.comp x htrunc_lin
      have hfun_eq : (c.q i ∘ trunc) = c.q i := funext hq_eq
      rw [hfun_eq] at hcomp
      have hpd : partialDeriv (c.q i) j x = partialDeriv (c.q i) j (trunc x) := by
        rw [partialDeriv_def, partialDeriv_def, hcomp.fderiv]
        simp only [ContinuousLinearMap.comp_apply]
        congr 1
        funext r
        simp only [ContinuousLinearMap.pi_apply]
        split_ifs with hr
        · simp
        · have hrj : r ≠ j := fun h ↦ hr (h ▸ hj)
          simp [Pi.single_eq_of_ne hrj]
      rw [hpd, c.pderiv_eq i j (trunc x) trivial]
      simp only [evalPrefixChain_apply]
      let f : Fin n ⊕ Fin (i.1 + 1) → MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ :=
        fun v ↦ match v with
          | Sum.inl r => if r.1 < k then X (Sum.inl r) else 0
          | Sum.inr l => X (Sum.inr l)
      have hev : ∀ P : MvPolynomial (Fin n ⊕ Fin (i.1 + 1)) ℝ,
          MvPolynomial.eval (Sum.elim x fun l : Fin (i.1 + 1) ↦ c.q ⟨l.1, by omega⟩ x)
            (aeval f P) =
          MvPolynomial.eval (Sum.elim (trunc x) fun l : Fin (i.1 + 1) ↦
            c.q ⟨l.1, by omega⟩ (trunc x)) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp =>
          simp only [map_mul, aeval_X, eval_X, hp]
          congr 1
          cases v with
          | inl r =>
            simp only [f, Sum.elim_inl]
            split_ifs with hr <;> simp [trunc, hr]
          | inr l =>
            simp only [f, Sum.elim_inr, eval_X]
            exact (hk ⟨l.1, by omega⟩ (trunc x) x fun r hr ↦ by simp [trunc, hr]).symm
      exact (hev (c.chainPoly i j)).symm
    · let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
      have hconst : ∀ t : ℝ, c.q i (x + t • ej) = c.q i x := fun t ↦
        hk i _ x fun r hr ↦ by
          have hrj : r ≠ j := fun h ↦ hj (h ▸ hr)
          simp [ej, Pi.single_eq_of_ne hrj]
      let γ : ℝ → (Fin n → ℝ) := fun t ↦ x + t • ej
      have hγ : HasDerivAt γ ej 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t • ej) ((1 : ℝ) • ej) 0 :=
          (hasDerivAt_id' (0 : ℝ)).smul_const ej
        simpa [γ] using h1.const_add x
      have hcomp : HasDerivAt (c.q i ∘ γ) (fderiv ℝ (c.q i) (γ 0) ej) 0 :=
        (c.differentiableAt i (x := γ 0) trivial).hasFDerivAt.comp_hasDerivAt 0 hγ
      have hγ0 : γ 0 = x := by simp [γ]
      have hcomp0 : HasDerivAt (c.q i ∘ γ) 0 0 := by
        have hfun : (c.q i ∘ γ) = fun _ ↦ c.q i x := funext hconst
        rw [hfun]
        exact hasDerivAt_const 0 (c.q i x)
      have hzero : fderiv ℝ (c.q i) x ej = 0 := by
        have h := hcomp.unique hcomp0
        rwa [hγ0] at h
      simp [partialDeriv_def, ej, hzero, evalPrefixChain_apply]

@[simp]
theorem PfaffianChain.normalizeDependsOnFirst_q {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) (hk : c.DependsOnFirst k) :
    (c.normalizeDependsOnFirst hk).q = c.q := by
  rfl

theorem PfaffianChain.normalizeDependsOnFirst_chainPoly_eq_zero {n α s k : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) (hk : c.DependsOnFirst k)
    (i : Fin s) (j : Fin n) (hj : k ≤ j.1) :
    (c.normalizeDependsOnFirst hk).chainPoly i j = 0 := by
  change (if j.1 < k then _ else 0) = 0
  simp [Nat.not_lt.mpr hj]

/-- Permuting coordinates `x ↦ x ∘ e` preserves a global Pfaffian chain and its format. -/
noncomputable def PfaffianChain.permuteCoords {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) (e : Fin n ≃ Fin n) :
    PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s where
  isOpen := isOpen_univ
  alpha_pos := c.alpha_pos
  q := fun i x ↦ c.q i (x ∘ e)
  analytic := fun i ↦ by
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun r ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (e r)
    intro x _
    have hfun : (fun z : Fin n → ℝ ↦ c.q i (z ∘ e)) = c.q i ∘ L := rfl
    rw [hfun]
    exact (c.analytic i (L x) trivial).comp (L.analyticAt x)
  chainPoly := fun i j ↦
    rename (Sum.map e id) (c.chainPoly i (e.symm j))
  chainPoly_deg := fun i j ↦
    (MvPolynomial.totalDegree_rename_le _ _).trans (c.chainPoly_deg i (e.symm j))
  pderiv_eq := fun i j x _ ↦ by
    let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun r ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) (e r)
    have hcomp := (c.differentiableAt i (x := L x) trivial).hasFDerivAt.comp x L.hasFDerivAt
    have hLsingle : L (Pi.single j (1 : ℝ)) = Pi.single (e.symm j) 1 := by
      ext r
      simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.single_apply]
      by_cases h : e r = j
      · have : r = e.symm j := by rw [← h, e.symm_apply_apply]
        simp [this]
      · have : r ≠ e.symm j := fun hr ↦ h (by rw [hr, e.apply_symm_apply])
        simp [h, this]
    have hfun : (fun z : Fin n → ℝ ↦ c.q i (z ∘ e)) = c.q i ∘ L := rfl
    rw [partialDeriv_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply, hLsingle]
    have hpd := c.pderiv_eq i (e.symm j) (L x) trivial
    rw [partialDeriv_def] at hpd
    rw [hpd, evalPrefixChain_apply, evalPrefixChain_apply, MvPolynomial.eval_rename]
    congr 2
    funext v
    cases v <;> rfl

/-- Drop the last function `qₛ` of a global Pfaffian chain of order `s + 1` on `ℝⁿ` and view
`(q₁, …, qₛ)` as a Pfaffian chain of order `s` on `ℝⁿ⁺¹` (independent of the last coordinate). -/
noncomputable def PfaffianChain.initLift {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) :
    PfaffianChain (Set.univ : Set (Fin (n + 1) → ℝ)) α s where
  isOpen := isOpen_univ
  alpha_pos := c.alpha_pos
  q := fun i z ↦ c.q i.castSucc (fun r ↦ z r.castSucc)
  analytic := fun i ↦ by
    let π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun r ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc
    intro z _
    have hfun : (fun w : Fin (n + 1) → ℝ ↦ c.q i.castSucc (fun r ↦ w r.castSucc)) =
        c.q i.castSucc ∘ π := rfl
    rw [hfun]
    exact (c.analytic i.castSucc (π z) trivial).comp (π.analyticAt z)
  chainPoly := fun i j ↦
    Fin.lastCases 0 (fun r ↦
      rename (Sum.map Fin.castSucc id) (c.chainPoly i.castSucc r)) j
  chainPoly_deg := fun i j ↦ by
    refine Fin.lastCases (by simp) (fun r ↦ ?_) j
    simp only [Fin.lastCases_castSucc]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (c.chainPoly_deg i.castSucc r)
  pderiv_eq := fun i j z _ ↦ by
    let π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun r ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc
    have hcomp :=
      (c.differentiableAt i.castSucc (x := π z) trivial).hasFDerivAt.comp z π.hasFDerivAt
    have hfun : (fun w : Fin (n + 1) → ℝ ↦ c.q i.castSucc (fun r ↦ w r.castSucc)) =
        c.q i.castSucc ∘ π := rfl
    rw [partialDeriv_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · have hπ0 : π (Pi.single (Fin.last n) (1 : ℝ)) = 0 := by
        ext t
        simp [π]
      simp [hπ0, evalPrefixChain_apply]
    · have hπr : π (Pi.single r.castSucc (1 : ℝ)) = Pi.single r 1 := by
        ext t
        simp [π, Pi.single_apply, Fin.castSucc_inj]
      rw [hπr]
      have hpd := c.pderiv_eq i.castSucc r (π z) trivial
      rw [partialDeriv_def] at hpd
      rw [hpd]
      simp only [Fin.lastCases_castSucc, evalPrefixChain_apply, MvPolynomial.eval_rename]
      congr 2
      funext v
      cases v <;> rfl

/-- Embed a global Pfaffian chain of order `s` on `ℝⁿ` into `ℝⁿ⁺¹` (independent of the last
coordinate `x_{n+1}`). -/
noncomputable def PfaffianChain.liftDim {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) :
    PfaffianChain (Set.univ : Set (Fin (n + 1) → ℝ)) α s where
  isOpen := isOpen_univ
  alpha_pos := c.alpha_pos
  q := fun i z ↦ c.q i (fun r ↦ z r.castSucc)
  analytic := fun i ↦ by
    let π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun r ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc
    intro z _
    have hfun : (fun w : Fin (n + 1) → ℝ ↦ c.q i (fun r ↦ w r.castSucc)) = c.q i ∘ π := rfl
    rw [hfun]
    exact (c.analytic i (π z) trivial).comp (π.analyticAt z)
  chainPoly := fun i j ↦
    Fin.lastCases 0 (fun r ↦ rename (Sum.map Fin.castSucc id) (c.chainPoly i r)) j
  chainPoly_deg := fun i j ↦ by
    refine Fin.lastCases (by simp) (fun r ↦ ?_) j
    simp only [Fin.lastCases_castSucc]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans (c.chainPoly_deg i r)
  pderiv_eq := fun i j z _ ↦ by
    let π : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.pi fun r ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) r.castSucc
    have hcomp := (c.differentiableAt i (x := π z) trivial).hasFDerivAt.comp z π.hasFDerivAt
    have hfun : (fun w : Fin (n + 1) → ℝ ↦ c.q i (fun r ↦ w r.castSucc)) = c.q i ∘ π := rfl
    rw [partialDeriv_def, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
    refine Fin.lastCases ?_ (fun r ↦ ?_) j
    · have hπ0 : π (Pi.single (Fin.last n) (1 : ℝ)) = 0 := by
        ext t
        simp [π]
      simp [hπ0, evalPrefixChain_apply]
    · have hπr : π (Pi.single r.castSucc (1 : ℝ)) = Pi.single r 1 := by
        ext t
        simp [π, Pi.single_apply, Fin.castSucc_inj]
      rw [hπr]
      have hpd := c.pderiv_eq i r (π z) trivial
      rw [partialDeriv_def] at hpd
      rw [hpd]
      simp only [Fin.lastCases_castSucc, evalPrefixChain_apply, MvPolynomial.eval_rename]
      congr 2
      funext v
      cases v <;> rfl

@[simp]
theorem PfaffianChain.permuteCoords_q {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) (e : Fin n ≃ Fin n)
    (i : Fin s) (x : Fin n → ℝ) :
    (c.permuteCoords e).q i x = c.q i (x ∘ e) := by
  rfl

@[simp]
theorem PfaffianChain.initLift_q {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1))
    (i : Fin s) (z : Fin (n + 1) → ℝ) :
    c.initLift.q i z = c.q i.castSucc (fun r ↦ z r.castSucc) := by
  rfl

@[simp]
theorem PfaffianChain.initLift_chainPoly_last {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (i : Fin s) :
    c.initLift.chainPoly i (Fin.last n) = 0 := by
  simp [PfaffianChain.initLift]

@[simp]
theorem PfaffianChain.initLift_chainPoly_castSucc {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)) (i : Fin s) (r : Fin n) :
    c.initLift.chainPoly i r.castSucc =
      rename (Sum.map Fin.castSucc id) (c.chainPoly i.castSucc r) := by
  simp [PfaffianChain.initLift]

@[simp]
theorem PfaffianChain.liftDim_q {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s)
    (i : Fin s) (z : Fin (n + 1) → ℝ) :
    c.liftDim.q i z = c.q i (fun r ↦ z r.castSucc) := by
  rfl

@[simp]
theorem PfaffianChain.liftDim_chainPoly_last {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) (i : Fin s) :
    c.liftDim.chainPoly i (Fin.last n) = 0 := by
  simp [PfaffianChain.liftDim]

@[simp]
theorem PfaffianChain.liftDim_chainPoly_castSucc {n α s : ℕ}
    (c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s) (i : Fin s) (r : Fin n) :
    c.liftDim.chainPoly i r.castSucc =
      rename (Sum.map Fin.castSucc id) (c.chainPoly i r) := by
  simp [PfaffianChain.liftDim]

theorem PfaffianChain.initLift_dependsOnFirst {n α s k : ℕ}
    {c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α (s + 1)}
    (hk : c.DependsOnFirst k) :
    c.initLift.DependsOnFirst k := by
  intro i x y hxy
  exact hk i.castSucc (fun r ↦ x r.castSucc) (fun r ↦ y r.castSucc) fun r hr ↦
    hxy r.castSucc (by simpa using hr)

theorem PfaffianChain.liftDim_dependsOnFirst {n α s k : ℕ}
    {c : PfaffianChain (Set.univ : Set (Fin n → ℝ)) α s}
    (hk : c.DependsOnFirst k) :
    c.liftDim.DependsOnFirst k := by
  intro i x y hxy
  exact hk i (fun r ↦ x r.castSucc) (fun r ↦ y r.castSucc) fun r hr ↦
    hxy r.castSucc (by simpa using hr)

end Papers.arxiv_2607_29267
