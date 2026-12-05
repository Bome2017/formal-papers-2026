/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Kostic, "Multidimensional
   vector-valued $Z$-transform and its applications", arXiv:2602.13381,
   https://arxiv.org/abs/2602.13381v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.CesaroKernel
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_4.Holomorphic
public import PaperLib.Analysis.LocallyConvex.SeqCompleteIntegral
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Core Definitions for Multidimensional Vector-Valued $Z$-Transform (`arXiv:2602.13381`)

This module defines the core predicates and constructions for the multidimensional vector-valued
$Z$-transform, multivariable holomorphicity, generalized Weyl fractional derivatives, and discrete
convolution products inside `namespace Papers.arxiv_2602_13381`.
-/

public noncomputable section

namespace Papers.arxiv_2602_13381

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators Pointwise fwdDiff

section MultiIndex

/-- Coordinatewise well-definedness guard for `z ^ a` (`0 ^ (-k)` is forbidden for `k > 0`,
while `0 ^ 0 = 1` and `0 ^ k = 0` for `k ≥ 1`). Matches L382 of the paper. -/
def ZPowDefined {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) : Prop :=
  ∀ i : Fin n, z i = 0 → 0 ≤ a i

@[simp]
theorem zPowDefined_iff {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) :
    ZPowDefined z a ↔ ∀ i : Fin n, z i = 0 → 0 ≤ a i := by
  rfl

theorem zPowDefined_zero {n : ℕ} (z : Fin n → ℂ) : ZPowDefined z 0 :=
  fun _ _ ↦ le_rfl

theorem zPowDefined_of_ne_zero {n : ℕ} {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) (a : Fin n → ℤ) :
    ZPowDefined z a :=
  fun i hzi ↦ absurd hzi (hz i)

theorem ZPowDefined.add {n : ℕ} {z : Fin n → ℂ} {a b : Fin n → ℤ}
    (ha : ZPowDefined z a) (hb : ZPowDefined z b) : ZPowDefined z (a + b) :=
  fun i hzi ↦ add_nonneg (ha i hzi) (hb i hzi)

/-- Multidimensional integer power `z ^ a = ∏ i, z i ^ a i`. -/
def mvZPow {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) : ℂ :=
  ∏ i : Fin n, z i ^ a i

theorem mvZPow_def {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) :
    mvZPow z a = ∏ i : Fin n, z i ^ a i := by
  rfl

@[simp]
theorem mvZPow_zero_right {n : ℕ} (z : Fin n → ℂ) : mvZPow z 0 = 1 := by
  simp [mvZPow]

/-- Norm modulus of multidimensional integer power `∏ i, ‖z i‖ ^ a i`. -/
def mvNormZPow {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) : ℝ :=
  ∏ i : Fin n, ‖z i‖ ^ a i

theorem mvNormZPow_def {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) :
    mvNormZPow z a = ∏ i : Fin n, ‖z i‖ ^ a i := by
  rfl

@[simp]
theorem mvNormZPow_zero_right {n : ℕ} (z : Fin n → ℂ) : mvNormZPow z 0 = 1 := by
  simp [mvNormZPow]

theorem mvNormZPow_nonneg {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) : 0 ≤ mvNormZPow z a := by
  rw [mvNormZPow_def]
  exact Finset.prod_nonneg fun i _ ↦ zpow_nonneg (norm_nonneg (z i)) (a i)

@[simp]
theorem norm_mvZPow {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) :
    ‖mvZPow z a‖ = mvNormZPow z a := by
  simp [mvZPow, mvNormZPow, norm_prod, norm_zpow]

private lemma complex_zpow_add_of_nonneg {w : ℂ} {u v : ℤ}
    (h : w ≠ 0 ∨ (0 ≤ u ∧ 0 ≤ v)) : w ^ (u + v) = w ^ u * w ^ v := by
  rcases h with hw | ⟨hu, hv⟩
  · exact zpow_add₀ hw u v
  · lift u to ℕ using hu
    lift v to ℕ using hv
    norm_cast
    exact pow_add w u v

theorem mvZPow_add {n : ℕ} {z : Fin n → ℂ} {a b : Fin n → ℤ}
    (ha : ZPowDefined z a) (hb : ZPowDefined z b) :
    mvZPow z (a + b) = mvZPow z a * mvZPow z b := by
  simp only [mvZPow, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine complex_zpow_add_of_nonneg ?_
  by_cases hzi : z i = 0
  · exact Or.inr ⟨ha i hzi, hb i hzi⟩
  · exact Or.inl hzi

theorem mvNormZPow_add {n : ℕ} {z : Fin n → ℂ} {a b : Fin n → ℤ}
    (ha : ZPowDefined z a) (hb : ZPowDefined z b) :
    mvNormZPow z (a + b) = mvNormZPow z a * mvNormZPow z b := by
  rw [← norm_mvZPow, mvZPow_add ha hb, norm_mul, norm_mvZPow, norm_mvZPow]

theorem mvZPow_neg {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) :
    mvZPow z (-a) = (mvZPow z a)⁻¹ := by
  simp [mvZPow, zpow_neg, Finset.prod_inv_distrib]

theorem mvNormZPow_neg {n : ℕ} (z : Fin n → ℂ) (a : Fin n → ℤ) :
    mvNormZPow z (-a) = (mvNormZPow z a)⁻¹ := by
  simp [mvNormZPow, zpow_neg, Finset.prod_inv_distrib]

/-- Multidimensional natural-power monomial `∏ i, z i ^ k i`. -/
def mvMonomial {n : ℕ} (z : Fin n → ℂ) (k : Fin n → ℕ) : ℂ :=
  ∏ i : Fin n, z i ^ k i

theorem mvMonomial_def {n : ℕ} (z : Fin n → ℂ) (k : Fin n → ℕ) :
    mvMonomial z k = ∏ i : Fin n, z i ^ k i := by
  rfl

@[simp]
theorem mvMonomial_zero_right {n : ℕ} (z : Fin n → ℂ) : mvMonomial z 0 = 1 := by
  simp [mvMonomial]

/-- Nonnegative integer orthant `ℕ₀ⁿ ⊆ ℤⁿ`. -/
def natOrthant (n : ℕ) : Set (Fin n → ℤ) :=
  {k | ∀ i : Fin n, 0 ≤ k i}

@[simp]
theorem mem_natOrthant {n : ℕ} {k : Fin n → ℤ} :
    k ∈ natOrthant n ↔ ∀ i : Fin n, 0 ≤ k i := by
  rfl

/-- Nonpositive integer orthant `-ℕ₀ⁿ ⊆ ℤⁿ`. -/
def negNatOrthant (n : ℕ) : Set (Fin n → ℤ) :=
  {k | ∀ i : Fin n, k i ≤ 0}

@[simp]
theorem mem_negNatOrthant {n : ℕ} {k : Fin n → ℤ} :
    k ∈ negNatOrthant n ↔ ∀ i : Fin n, k i ≤ 0 := by
  rfl

/-- Open polydisc `L(λ, ε)` in `ℂⁿ` (L244). -/
def polydisc {n : ℕ} (lam : Fin n → ℂ) (ε : ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ i : Fin n, ‖z i - lam i‖ < ε}

@[simp]
theorem mem_polydisc {n : ℕ} {lam z : Fin n → ℂ} {ε : ℝ} :
    z ∈ polydisc lam ε ↔ ∀ i : Fin n, ‖z i - lam i‖ < ε := by
  rfl

theorem polydisc_eq_pi {n : ℕ} (lam : Fin n → ℂ) (ε : ℝ) :
    polydisc lam ε = Set.pi Set.univ fun i ↦ Metric.ball (lam i) ε := by
  ext z
  simp [polydisc, Metric.mem_ball, Complex.dist_eq]

theorem isOpen_polydisc {n : ℕ} (lam : Fin n → ℂ) (ε : ℝ) : IsOpen (polydisc lam ε) := by
  rw [polydisc_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball

/-- Closed polydisc `{z | ∀ i, ‖z i - λ i‖ ≤ r i}` in `ℂⁿ`. -/
def closedPolydisc {n : ℕ} (lam : Fin n → ℂ) (r : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ i : Fin n, ‖z i - lam i‖ ≤ r i}

@[simp]
theorem mem_closedPolydisc {n : ℕ} {lam z : Fin n → ℂ} {r : Fin n → ℝ} :
    z ∈ closedPolydisc lam r ↔ ∀ i : Fin n, ‖z i - lam i‖ ≤ r i := by
  rfl

theorem closedPolydisc_eq_pi {n : ℕ} (lam : Fin n → ℂ) (r : Fin n → ℝ) :
    closedPolydisc lam r = Set.pi Set.univ fun i ↦ Metric.closedBall (lam i) (r i) := by
  ext z
  simp [closedPolydisc, Metric.mem_closedBall, Complex.dist_eq]

theorem isCompact_closedPolydisc {n : ℕ} (lam : Fin n → ℂ) (r : Fin n → ℝ) :
    IsCompact (closedPolydisc lam r) := by
  rw [closedPolydisc_eq_pi]
  exact isCompact_univ_pi fun i ↦ isCompact_closedBall (lam i) (r i)

/-- Multidimensional torus `{z | ∀ i, ‖z i‖ = r i}` in `ℂⁿ`. -/
def torus {n : ℕ} (r : Fin n → ℝ) : Set (Fin n → ℂ) :=
  {z | ∀ i : Fin n, ‖z i‖ = r i}

@[simp]
theorem mem_torus {n : ℕ} {z : Fin n → ℂ} {r : Fin n → ℝ} :
    z ∈ torus r ↔ ∀ i : Fin n, ‖z i‖ = r i := by
  rfl

theorem torus_eq_pi {n : ℕ} (r : Fin n → ℝ) :
    torus r = Set.pi Set.univ fun i ↦ Metric.sphere (0 : ℂ) (r i) := by
  ext z
  simp only [torus, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
    Metric.mem_sphere, dist_zero_right]

theorem isCompact_torus {n : ℕ} (r : Fin n → ℝ) : IsCompact (torus r) := by
  rw [torus_eq_pi]
  exact isCompact_univ_pi fun i ↦ isCompact_sphere (0 : ℂ) (r i)

end MultiIndex

section ZTransform

/-- Pointwise absolute seminorm summability and power well-definedness `\eqref{est12}` at `z`. -/
def HasZTransformAt {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Set (Fin n → ℤ)) (f : (Fin n → ℤ) → X) (z : Fin n → ℂ) : Prop :=
  (∀ k ∈ D, ZPowDefined z (-k)) ∧
    ∀ p : Seminorm ℂ X, Continuous p →
      Summable fun k : D ↦ p (f k.1) * mvNormZPow z (-k.1)

theorem hasZTransformAt_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Set (Fin n → ℤ)) (f : (Fin n → ℤ) → X) (z : Fin n → ℂ) :
    HasZTransformAt D f z ↔
      (∀ k ∈ D, ZPowDefined z (-k)) ∧
        ∀ p : Seminorm ℂ X, Continuous p →
          Summable fun k : D ↦ p (f k.1) * mvNormZPow z (-k.1) := by
  rfl

/-- Well-definedness of the multidimensional $Z$-transform of `f` on `D` in `Ω` (Definition
`manule`, `\eqref{est12}`). -/
def HasZTransformOn {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Set (Fin n → ℤ)) (Ω : Set (Fin n → ℂ))
    (f : (Fin n → ℤ) → X) : Prop :=
  D.Nonempty ∧ Ω.Nonempty ∧ ∀ z ∈ Ω, HasZTransformAt D f z

theorem hasZTransformOn_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Set (Fin n → ℤ)) (Ω : Set (Fin n → ℂ)) (f : (Fin n → ℤ) → X) :
    HasZTransformOn D Ω f ↔ D.Nonempty ∧ Ω.Nonempty ∧ ∀ z ∈ Ω, HasZTransformAt D f z := by
  rfl

/-- Multidimensional vector-valued $Z$-transform `F_f(z)` (`\eqref{est121}`). -/
def zTransform {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Set (Fin n → ℤ)) (f : (Fin n → ℤ) → X) (z : Fin n → ℂ) : X :=
  ∑' k : D, mvZPow z (-k.1) • f k.1

theorem zTransform_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D : Set (Fin n → ℤ)) (f : (Fin n → ℤ) → X) (z : Fin n → ℂ) :
    zTransform D f z = ∑' k : D, mvZPow z (-k.1) • f k.1 := by
  rfl

theorem HasZTransformAt.summable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] [SeqCompleteSpace X] {n : ℕ} {D : Set (Fin n → ℤ)}
    {f : (Fin n → ℤ) → X} {z : Fin n → ℂ} (h : HasZTransformAt D f z) :
    Summable fun k : D ↦ mvZPow z (-k.1) • f k.1 := by
  refine LocallyConvex.summable_of_countable_of_continuous_seminorm fun p hp ↦ ?_
  simpa only [map_smul_eq_mul, norm_mvZPow, mul_comm] using
    ((hasZTransformAt_def D f z).1 h).2 p hp

/-- Scalar specialization of `HasZTransformOn` matching `\eqref{pr1}` and `Prop. linear1`. -/
def HasScalarZTransformOn {n : ℕ} (D : Set (Fin n → ℤ)) (Ω : Set (Fin n → ℂ))
    (a : (Fin n → ℤ) → ℂ) : Prop :=
  D.Nonempty ∧ Ω.Nonempty ∧
    (∀ z ∈ Ω, ∀ k ∈ D, ZPowDefined z (-k)) ∧
    ∀ z ∈ Ω, Summable fun k : D ↦ ‖a k.1‖ * mvNormZPow z (-k.1)

theorem hasScalarZTransformOn_def {n : ℕ} (D : Set (Fin n → ℤ)) (Ω : Set (Fin n → ℂ))
    (a : (Fin n → ℤ) → ℂ) :
    HasScalarZTransformOn D Ω a ↔
      D.Nonempty ∧ Ω.Nonempty ∧
        (∀ z ∈ Ω, ∀ k ∈ D, ZPowDefined z (-k)) ∧
        ∀ z ∈ Ω, Summable fun k : D ↦ ‖a k.1‖ * mvNormZPow z (-k.1) := by
  rfl

theorem hasZTransformOn_complex_iff {n : ℕ} (D : Set (Fin n → ℤ)) (Ω : Set (Fin n → ℂ))
    (a : (Fin n → ℤ) → ℂ) :
    HasZTransformOn D Ω a ↔ HasScalarZTransformOn D Ω a := by
  constructor
  · rintro ⟨hD, hΩ, hz⟩
    refine ⟨hD, hΩ, fun z hzm ↦ (hz z hzm).1, fun z hzm ↦ ?_⟩
    have hns := (hz z hzm).2 (normSeminorm ℂ ℂ) continuous_norm
    simpa only [coe_normSeminorm] using hns
  · rintro ⟨hD, hΩ, hzp, hs⟩
    refine ⟨hD, hΩ, fun z hzm ↦ ⟨hzp z hzm, fun p _ ↦ ?_⟩⟩
    have hp_eq (w : ℂ) : p w = ‖w‖ * p 1 := by
      conv_lhs => rw [← mul_one w, ← smul_eq_mul, map_smul_eq_mul]
    have heq : (fun k : D ↦ p (a k.1) * mvNormZPow z (-k.1)) =
        fun k : D ↦ ‖a k.1‖ * mvNormZPow z (-k.1) * p 1 :=
      funext fun k ↦ by rw [hp_eq (a k.1), mul_right_comm]
    rw [heq]
    exact (hs z hzm).mul_right (p 1)

/-- Scalar multidimensional $Z$-transform. -/
def scalarZTransform {n : ℕ} (D : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∑' k : D, a k.1 * mvZPow z (-k.1)

theorem scalarZTransform_apply {n : ℕ} (D : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (z : Fin n → ℂ) :
    scalarZTransform D a z = ∑' k : D, a k.1 * mvZPow z (-k.1) := by
  rfl

theorem scalarZTransform_eq_zTransform {n : ℕ} (D : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ)
    (z : Fin n → ℂ) :
    scalarZTransform D a z = zTransform D a z := by
  simp [scalarZTransform, zTransform, smul_eq_mul, mul_comm]

/-- One-dimensional $Z$-transform convergence on `D ⊆ ℤ` in `Ω ⊆ ℂ`. -/
def HasZTransform1DOn {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D : Set ℤ) (Ω : Set ℂ) (f : ℤ → X) : Prop :=
  D.Nonempty ∧ Ω.Nonempty ∧
    (∀ z ∈ Ω, ∀ k ∈ D, z = 0 → k ≤ 0) ∧
    ∀ p : Seminorm ℂ X, Continuous p → ∀ z ∈ Ω,
      Summable fun k : D ↦ p (f k.1) * ‖z‖ ^ (-k.1)

theorem hasZTransform1DOn_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D : Set ℤ) (Ω : Set ℂ) (f : ℤ → X) :
    HasZTransform1DOn D Ω f ↔
      D.Nonempty ∧ Ω.Nonempty ∧
        (∀ z ∈ Ω, ∀ k ∈ D, z = 0 → k ≤ 0) ∧
        ∀ p : Seminorm ℂ X, Continuous p → ∀ z ∈ Ω,
          Summable fun k : D ↦ p (f k.1) * ‖z‖ ^ (-k.1) := by
  rfl

/-- One-dimensional vector-valued $Z$-transform. -/
def zTransform1D {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D : Set ℤ) (f : ℤ → X) (z : ℂ) : X :=
  ∑' k : D, z ^ (-k.1) • f k.1

theorem zTransform1D_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D : Set ℤ) (f : ℤ → X) (z : ℂ) :
    zTransform1D D f z = ∑' k : D, z ^ (-k.1) • f k.1 := by
  rfl

/-- One-dimensional scalar $Z$-transform convergence on `D ⊆ ℤ` in `Ω ⊆ ℂ`. -/
def HasScalarZTransform1DOn (D : Set ℤ) (Ω : Set ℂ) (a : ℤ → ℂ) : Prop :=
  D.Nonempty ∧ Ω.Nonempty ∧
    (∀ z ∈ Ω, ∀ k ∈ D, z = 0 → k ≤ 0) ∧
    ∀ z ∈ Ω, Summable fun k : D ↦ ‖a k.1‖ * ‖z‖ ^ (-k.1)

theorem hasScalarZTransform1DOn_def (D : Set ℤ) (Ω : Set ℂ) (a : ℤ → ℂ) :
    HasScalarZTransform1DOn D Ω a ↔
      D.Nonempty ∧ Ω.Nonempty ∧
        (∀ z ∈ Ω, ∀ k ∈ D, z = 0 → k ≤ 0) ∧
        ∀ z ∈ Ω, Summable fun k : D ↦ ‖a k.1‖ * ‖z‖ ^ (-k.1) := by
  rfl

/-- One-dimensional scalar $Z$-transform. -/
def scalarZTransform1D (D : Set ℤ) (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : D, a k.1 * z ^ (-k.1)

theorem scalarZTransform1D_apply (D : Set ℤ) (a : ℤ → ℂ) (z : ℂ) :
    scalarZTransform1D D a z = ∑' k : D, a k.1 * z ^ (-k.1) := by
  rfl

private def fin1ℤEquiv (D : Set ℤ) : {k : Fin 1 → ℤ // k 0 ∈ D} ≃ D where
  toFun k := ⟨k.1 0, k.2⟩
  invFun k := ⟨fun _ ↦ k.1, k.2⟩
  left_inv k := Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
  right_inv _ := rfl

theorem hasZTransform1DOn_iff_mv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D : Set ℤ) (Ω : Set ℂ) (f : ℤ → X) :
    HasZTransform1DOn D Ω f ↔
      HasZTransformOn ((fun k : Fin 1 → ℤ ↦ k 0) ⁻¹' D) ((fun z : Fin 1 → ℂ ↦ z 0) ⁻¹' Ω)
        (fun k ↦ f (k 0)) := by
  let eℤ := fin1ℤEquiv D
  constructor
  · rintro ⟨⟨k₀, hk₀⟩, ⟨z₀, hz₀⟩, hzp, hs⟩
    refine ⟨⟨fun _ ↦ k₀, hk₀⟩, ⟨fun _ ↦ z₀, hz₀⟩, fun z hz ↦ ⟨fun k hk i hzi ↦ ?_, fun p hp ↦ ?_⟩⟩
    · fin_cases i
      exact Int.neg_nonneg.2 (hzp (z 0) hz (k 0) hk hzi)
    · have heq : (fun k : {k : Fin 1 → ℤ // k 0 ∈ D} ↦
          p (f (k.1 0)) * mvNormZPow z (-k.1)) =
          (fun k : D ↦ p (f k.1) * ‖z 0‖ ^ (-k.1)) ∘ eℤ :=
        funext fun k ↦ by simp [mvNormZPow, eℤ, fin1ℤEquiv]
      change Summable fun k : {k : Fin 1 → ℤ // k 0 ∈ D} ↦ p (f (k.1 0)) * mvNormZPow z (-k.1)
      rw [heq, eℤ.summable_iff]
      exact hs p hp (z 0) hz
  · rintro ⟨⟨k₀, hk₀⟩, ⟨z₀, hz₀⟩, h⟩
    refine ⟨⟨k₀ 0, hk₀⟩, ⟨z₀ 0, hz₀⟩, fun z hz k hk hz0 ↦ ?_, fun p hp z hz ↦ ?_⟩
    · have h0 := (h (fun _ ↦ z) hz).1 (fun _ ↦ k) hk 0 hz0
      simpa using h0
    · have hmv := (h (fun _ ↦ z) hz).2 p hp
      change Summable fun k : {k : Fin 1 → ℤ // k 0 ∈ D} ↦
          p (f (k.1 0)) * mvNormZPow (fun _ ↦ z) (-k.1) at hmv
      have heq : (fun k : {k : Fin 1 → ℤ // k 0 ∈ D} ↦
          p (f (k.1 0)) * mvNormZPow (fun _ ↦ z) (-k.1)) =
          (fun k : D ↦ p (f k.1) * ‖z‖ ^ (-k.1)) ∘ eℤ :=
        funext fun k ↦ by simp [mvNormZPow, eℤ, fin1ℤEquiv]
      rw [heq, eℤ.summable_iff] at hmv
      exact hmv

theorem zTransform1D_eq_zTransform {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (D : Set ℤ) (f : ℤ → X) (z : ℂ) :
    zTransform1D D f z = zTransform ((fun k : Fin 1 → ℤ ↦ k 0) ⁻¹' D) (fun k ↦ f (k 0))
      (fun _ ↦ z) := by
  let eℤ := fin1ℤEquiv D
  rw [zTransform1D, zTransform, ← eℤ.tsum_eq (fun k : D ↦ z ^ (-k.1) • f k.1)]
  refine tsum_congr fun k ↦ ?_
  simp [mvZPow, eℤ, fin1ℤEquiv]

end ZTransform

section HolomorphicMV

/-- Holomorphicity of `F : Ω → X` via local polydisc power series (L244–L252). -/
def IsHolomorphicOnMV {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (F : (Fin n → ℂ) → X) (Ω : Set (Fin n → ℂ)) : Prop :=
  IsOpen Ω ∧ ∀ lam ∈ Ω, ∃ ε > 0, polydisc lam ε ⊆ Ω ∧
    ∃ a : (Fin n → ℕ) → X,
      (∀ p : Seminorm ℂ X, Continuous p → ∀ r ∈ Set.Ico (0 : ℝ) ε,
        Summable fun k : Fin n → ℕ ↦ p (a k) * r ^ (∑ i, k i)) ∧
      ∀ z ∈ polydisc lam ε,
        HasSum (fun k : Fin n → ℕ ↦ mvMonomial (z - lam) k • a k) (F z)

theorem isHolomorphicOnMV_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (F : (Fin n → ℂ) → X) (Ω : Set (Fin n → ℂ)) :
    IsHolomorphicOnMV F Ω ↔
      IsOpen Ω ∧ ∀ lam ∈ Ω, ∃ ε > 0, polydisc lam ε ⊆ Ω ∧
        ∃ a : (Fin n → ℕ) → X,
          (∀ p : Seminorm ℂ X, Continuous p → ∀ r ∈ Set.Ico (0 : ℝ) ε,
            Summable fun k : Fin n → ℕ ↦ p (a k) * r ^ (∑ i, k i)) ∧
          ∀ z ∈ polydisc lam ε,
            HasSum (fun k : Fin n → ℕ ↦ mvMonomial (z - lam) k • a k) (F z) := by
  rfl

/-- Joint weak holomorphicity of `F : Ω → X` (`∀ ℓ ∈ X^*, ℓ ∘ F` is `DifferentiableOn` `Ω`,
L253). -/
def IsWeaklyHolomorphicOnMV {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (F : (Fin n → ℂ) → X) (Ω : Set (Fin n → ℂ)) : Prop :=
  IsOpen Ω ∧ ∀ ℓ : StrongDual ℂ X, DifferentiableOn ℂ (fun z ↦ ℓ (F z)) Ω

theorem isWeaklyHolomorphicOnMV_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (F : (Fin n → ℂ) → X) (Ω : Set (Fin n → ℂ)) :
    IsWeaklyHolomorphicOnMV F Ω ↔
      IsOpen Ω ∧ ∀ ℓ : StrongDual ℂ X, DifferentiableOn ℂ (fun z ↦ ℓ (F z)) Ω := by
  rfl

/-- Coordinatewise weak holomorphicity for Osgood's lemma (`Remark pokazna`, L258). -/
def IsSeparatelyWeaklyHolomorphicOnMV {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} (F : (Fin n → ℂ) → X) (Ω : Set (Fin n → ℂ)) : Prop :=
  IsOpen Ω ∧ ∀ ℓ : StrongDual ℂ X, ∀ i : Fin n, ∀ z ∈ Ω,
    DifferentiableAt ℂ (fun w ↦ ℓ (F (Function.update z i w))) (z i)

theorem isSeparatelyWeaklyHolomorphicOnMV_def {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] {n : ℕ} (F : (Fin n → ℂ) → X) (Ω : Set (Fin n → ℂ)) :
    IsSeparatelyWeaklyHolomorphicOnMV F Ω ↔
      IsOpen Ω ∧ ∀ ℓ : StrongDual ℂ X, ∀ i : Fin n, ∀ z ∈ Ω,
        DifferentiableAt ℂ (fun w ↦ ℓ (F (Function.update z i w))) (z i) := by
  rfl

/-- Higher-order complex partial derivative `∂^v F(z)` defined recursively along coordinates. -/
def partialDeriv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] :
    {n : ℕ} → (Fin n → ℕ) → ((Fin n → ℂ) → X) → (Fin n → ℂ) → X
  | 0, _, F, _ => F Fin.elim0
  | _ + 1, v, F, z =>
    LocallyConvex.iteratedComplexDeriv (v 0)
      (fun ζ₀ ↦ partialDeriv (Fin.tail v) (fun ζ' ↦ F (Fin.cons ζ₀ ζ')) (Fin.tail z))
      (z 0)

@[simp]
theorem partialDeriv_zero {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {v : Fin 0 → ℕ} {F : (Fin 0 → ℂ) → X} {z : Fin 0 → ℂ} :
    partialDeriv v F z = F Fin.elim0 := by
  rfl

theorem partialDeriv_succ {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (v : Fin (n + 1) → ℕ) (F : (Fin (n + 1) → ℂ) → X) (z : Fin (n + 1) → ℂ) :
    partialDeriv v F z =
      LocallyConvex.iteratedComplexDeriv (v 0)
        (fun ζ₀ ↦ partialDeriv (Fin.tail v) (fun ζ' ↦ F (Fin.cons ζ₀ ζ')) (Fin.tail z))
        (z 0) := by
  rfl

/-- Iterated vector-valued contour integral along circles centered at `c` with radii `r`. -/
def iteratedCircleIntegralAt {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] :
    {n : ℕ} → (Fin n → ℂ) → (Fin n → ℝ) → ((Fin n → ℂ) → X) → X
  | 0, _, _, F => F Fin.elim0
  | _ + 1, c, r, F =>
    LocallyConvex.lcsContourIntegral
      (fun ζ₀ ↦ iteratedCircleIntegralAt (Fin.tail c) (Fin.tail r)
        (fun ζ' ↦ F (Fin.cons ζ₀ ζ')))
      (circleMap (c 0) (r 0)) 0 (2 * Real.pi)

@[simp]
theorem iteratedCircleIntegralAt_zero {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] (c : Fin 0 → ℂ) (r : Fin 0 → ℝ) (F : (Fin 0 → ℂ) → X) :
    iteratedCircleIntegralAt c r F = F Fin.elim0 := by
  rfl

theorem iteratedCircleIntegralAt_succ {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] {n : ℕ} (c : Fin (n + 1) → ℂ) (r : Fin (n + 1) → ℝ)
    (F : (Fin (n + 1) → ℂ) → X) :
    iteratedCircleIntegralAt c r F =
      LocallyConvex.lcsContourIntegral
        (fun ζ₀ ↦ iteratedCircleIntegralAt (Fin.tail c) (Fin.tail r)
          (fun ζ' ↦ F (Fin.cons ζ₀ ζ')))
        (circleMap (c 0) (r 0)) 0 (2 * Real.pi) := by
  rfl

/-- Iterated vector-valued circle integral around the origin with radii `r`. -/
def iteratedCircleIntegral {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] {n : ℕ} (r : Fin n → ℝ) (F : (Fin n → ℂ) → X) : X :=
  iteratedCircleIntegralAt 0 r F

theorem iteratedCircleIntegral_def {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] {n : ℕ} (r : Fin n → ℝ) (F : (Fin n → ℂ) → X) :
    iteratedCircleIntegral r F = iteratedCircleIntegralAt 0 r F := by
  rfl

theorem iteratedCircleIntegral_zero {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] (r : Fin 0 → ℝ) (F : (Fin 0 → ℂ) → X) :
    iteratedCircleIntegral r F = F Fin.elim0 := by
  rfl

theorem iteratedCircleIntegral_succ {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] [UniformSpace X] [IsUniformAddGroup X] [ContinuousSMul ℂ X]
    [LocallyConvexSpace ℝ X] {n : ℕ} (r : Fin (n + 1) → ℝ) (F : (Fin (n + 1) → ℂ) → X) :
    iteratedCircleIntegral r F =
      LocallyConvex.lcsContourIntegral
        (fun ζ₀ ↦ iteratedCircleIntegral (Fin.tail r) (fun ζ' ↦ F (Fin.cons ζ₀ ζ')))
        (circleMap 0 (r 0)) 0 (2 * Real.pi) := by
  rfl

end HolomorphicMV

section WeylFractional

/-- Cesàro sequence `(c^α(k))_{k ∈ ℕ₀}` (`\eqref{cesaro}`, L263–L266). -/
def cesaroSeq (α : ℝ) (k : ℕ) : ℂ :=
  (DiscreteFractional.cesaroKernel α k : ℂ)

theorem cesaroSeq_apply (α : ℝ) (k : ℕ) :
    cesaroSeq α k = (DiscreteFractional.cesaroKernel α k : ℂ) := by
  rfl

/-- Absolute convergence of `∑_{s=0}^∞ a(s) f(k - s)` for all `k ∈ ℤ` (L275). -/
def HasWeylDeriv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (f : ℤ → X) : Prop :=
  ∀ p : Seminorm ℂ X, Continuous p → ∀ k : ℤ,
    Summable fun s : ℕ ↦ ‖a s‖ * p (f (k - s))

theorem hasWeylDeriv_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (f : ℤ → X) :
    HasWeylDeriv a f ↔
      ∀ p : Seminorm ℂ X, Continuous p → ∀ k : ℤ,
        Summable fun s : ℕ ↦ ‖a s‖ * p (f (k - s)) := by
  rfl

/-- Generalized Weyl sum `(Δ_{W,a} f)(k) = ∑_{s=0}^∞ a(s) f(k - s)` (L277). -/
def weylDeriv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (f : ℤ → X) (k : ℤ) : X :=
  ∑' s : ℕ, a s • f (k - s)

theorem weylDeriv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (f : ℤ → X) (k : ℤ) :
    weylDeriv a f k = ∑' s : ℕ, a s • f (k - s) := by
  rfl

/-- Generalized Weyl `(a, m)`-fractional derivative `(Δ_{W,a,m} f)(k) = (Δ^m Δ_{W,a} f)(k)`
(L281). -/
def weylFracDeriv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (m : ℕ) (f : ℤ → X) : ℤ → X :=
  (fwdDiff (1 : ℤ))^[m] (weylDeriv a f)

theorem weylFracDeriv_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (m : ℕ) (f : ℤ → X) :
    weylFracDeriv a m f = (fwdDiff (1 : ℤ))^[m] (weylDeriv a f) := by
  rfl

theorem weylFracDeriv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    (a : ℕ → ℂ) (m : ℕ) (f : ℤ → X) (k : ℤ) :
    weylFracDeriv a m f k = (fwdDiff (1 : ℤ))^[m] (weylDeriv a f) k := by
  rfl

end WeylFractional

section DiscreteConvolutions

/-- Pointwise absolute convergence of `(a *_{(D', D'')} b)(k)` (`Def. dcp`, L482). -/
def HasDiscreteConvAt {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X)
    (k : Fin n → ℤ) : Prop :=
  ∀ p : Seminorm ℂ X, Continuous p →
    Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} ↦ ‖a (k - l.1)‖ * p (b l.1)

theorem hasDiscreteConvAt_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X)
    (k : Fin n → ℤ) :
    HasDiscreteConvAt D' D'' a b k ↔
      ∀ p : Seminorm ℂ X, Continuous p →
        Summable fun l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'} ↦ ‖a (k - l.1)‖ * p (b l.1) := by
  rfl

/-- Well-definedness of `(a *_{(D', D'')} b)` on `D' + D''` (`Def. dcp`). -/
def HasDiscreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) : Prop :=
  ∀ k ∈ D' + D'', HasDiscreteConvAt D' D'' a b k

theorem hasDiscreteConv_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) :
    HasDiscreteConv D' D'' a b ↔ ∀ k ∈ D' + D'', HasDiscreteConvAt D' D'' a b k := by
  rfl

/-- Multidimensional discrete convolution `(a *_{(D', D'')} b)(k)` (`Def. dcp`, `\eqref{pr}`). -/
def discreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X)
    (k : Fin n → ℤ) : X :=
  ∑' l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'}, a (k - l.1) • b l.1

theorem discreteConv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (D' D'' : Set (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X)
    (k : Fin n → ℤ) :
    discreteConv D' D'' a b k =
      ∑' l : {l : Fin n → ℤ // l ∈ D'' ∧ k - l ∈ D'}, a (k - l.1) • b l.1 := by
  rfl

/-- Faltung discrete convolution `a *_0 b` on `ℕ₀ⁿ × ℕ₀ⁿ` (L457). -/
def faltungConv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) : (Fin n → ℤ) → X :=
  discreteConv (natOrthant n) (natOrthant n) a b

theorem faltungConv_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) :
    faltungConv a b = discreteConv (natOrthant n) (natOrthant n) a b := by
  rfl

theorem faltungConv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    faltungConv a b k = discreteConv (natOrthant n) (natOrthant n) a b k := by
  rfl

/-- Weyl discrete convolution `a ∘ b` on `ℕ₀ⁿ × ℤⁿ` (L463). -/
def weylConv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) : (Fin n → ℤ) → X :=
  discreteConv (natOrthant n) Set.univ a b

theorem weylConv_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) :
    weylConv a b = discreteConv (natOrthant n) Set.univ a b := by
  rfl

theorem weylConv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    weylConv a b k = discreteConv (natOrthant n) Set.univ a b k := by
  rfl

/-- Bilateral discrete convolution `a * b` on `ℤⁿ × ℤⁿ` (L473). -/
def bilateralConv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) : (Fin n → ℤ) → X :=
  discreteConv Set.univ Set.univ a b

theorem bilateralConv_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) :
    bilateralConv a b = discreteConv Set.univ Set.univ a b := by
  rfl

theorem bilateralConv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n : ℕ} (a : (Fin n → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    bilateralConv a b k = discreteConv Set.univ Set.univ a b k := by
  rfl

/-- `β`-shift `f_β` restricted to `D'` (L532). -/
def shiftSeq {X : Type*} [Zero X] {n : ℕ} (D' : Set (Fin n → ℤ)) (f : (Fin n → ℤ) → X)
    (β k : Fin n → ℤ) : X :=
  @ite X (k + β ∈ D') (Classical.propDecidable _) (f (k + β)) 0

@[simp]
theorem shiftSeq_of_mem {X : Type*} [Zero X] {n : ℕ} {D' : Set (Fin n → ℤ)}
    {f : (Fin n → ℤ) → X} {β k : Fin n → ℤ} (hk : k + β ∈ D') :
    shiftSeq D' f β k = f (k + β) := by
  rw [shiftSeq]
  split_ifs
  rfl

@[simp]
theorem shiftSeq_of_not_mem {X : Type*} [Zero X] {n : ℕ} {D' : Set (Fin n → ℤ)}
    {f : (Fin n → ℤ) → X} {β k : Fin n → ℤ} (hk : k + β ∉ D') :
    shiftSeq D' f β k = 0 := by
  rw [shiftSeq]
  split_ifs
  rfl

/-- Coordinate replacement `(k_1, ..., w_{j_1}, ..., w_{j_l}, ..., k_n)` along an order
embedding `ι : Fin l ↪o Fin n` (`Def. dcplj`, L544). -/
def sliceReplace {n l : ℕ} (ι : Fin l ↪o Fin n) (k : Fin n → ℤ) (w : Fin l → ℤ) :
    Fin n → ℤ :=
  Function.extend ι w k

theorem sliceReplace_def {n l : ℕ} (ι : Fin l ↪o Fin n) (k : Fin n → ℤ) (w : Fin l → ℤ) :
    sliceReplace ι k w = Function.extend ι w k := by
  rfl

@[simp]
theorem sliceReplace_apply_mem {n l : ℕ} (ι : Fin l ↪o Fin n) (k : Fin n → ℤ) (w : Fin l → ℤ)
    (r : Fin l) : sliceReplace ι k w (ι r) = w r :=
  ι.injective.extend_apply w k r

@[simp]
theorem sliceReplace_apply_not_mem {n l : ℕ} (ι : Fin l ↪o Fin n) (k : Fin n → ℤ)
    (w : Fin l → ℤ) {i : Fin n} (hi : i ∉ Set.range ι) : sliceReplace ι k w i = k i :=
  Function.extend_apply' w k i hi

/-- Fiber `S_{k, D, l, j}` in Definition `dcplj` (L552). -/
def sliceConvFiber {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ))
    (D'' : Set (Fin n → ℤ)) (k : Fin n → ℤ) : Set (Fin l → ℤ) :=
  {w | (k ∘ ι) - w ∈ D' ∧ sliceReplace ι k w ∈ D''}

@[simp]
theorem mem_sliceConvFiber_iff {n l : ℕ} {ι : Fin l ↪o Fin n} {D' : Set (Fin l → ℤ)}
    {D'' : Set (Fin n → ℤ)} {k : Fin n → ℤ} {w : Fin l → ℤ} :
    w ∈ sliceConvFiber ι D' D'' k ↔ (k ∘ ι) - w ∈ D' ∧ sliceReplace ι k w ∈ D'' := by
  rfl

/-- Domain `D(a *^{l,j}_D b)` in Definition `dcplj` (L541–L545). -/
def sliceConvDom {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ))
    (D'' : Set (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  {k | (sliceConvFiber ι D' D'' k).Nonempty}

@[simp]
theorem mem_sliceConvDom_iff {n l : ℕ} {ι : Fin l ↪o Fin n} {D' : Set (Fin l → ℤ)}
    {D'' : Set (Fin n → ℤ)} {k : Fin n → ℤ} :
    k ∈ sliceConvDom ι D' D'' ↔ (sliceConvFiber ι D' D'' k).Nonempty := by
  rfl

/-- Pointwise absolute convergence of `(a *^{l,j}_D b)(k)` (`Def. dcplj`). -/
def HasSliceDiscreteConvAt {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ)) (D'' : Set (Fin n → ℤ))
    (a : (Fin l → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) : Prop :=
  ∀ p : Seminorm ℂ X, Continuous p →
    Summable fun w : sliceConvFiber ι D' D'' k ↦
      ‖a ((k ∘ ι) - w.1)‖ * p (b (sliceReplace ι k w.1))

theorem hasSliceDiscreteConvAt_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ)) (D'' : Set (Fin n → ℤ))
    (a : (Fin l → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    HasSliceDiscreteConvAt ι D' D'' a b k ↔
      ∀ p : Seminorm ℂ X, Continuous p →
        Summable fun w : sliceConvFiber ι D' D'' k ↦
          ‖a ((k ∘ ι) - w.1)‖ * p (b (sliceReplace ι k w.1)) := by
  rfl

/-- Well-definedness of `a *^{l,j}_D b` on `D(a *^{l,j}_D b)`. -/
def HasSliceDiscreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ)) (D'' : Set (Fin n → ℤ))
    (a : (Fin l → ℤ) → ℂ) (b : (Fin n → ℤ) → X) : Prop :=
  ∀ k ∈ sliceConvDom ι D' D'', HasSliceDiscreteConvAt ι D' D'' a b k

theorem hasSliceDiscreteConv_def {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ)) (D'' : Set (Fin n → ℤ))
    (a : (Fin l → ℤ) → ℂ) (b : (Fin n → ℤ) → X) :
    HasSliceDiscreteConv ι D' D'' a b ↔
      ∀ k ∈ sliceConvDom ι D' D'', HasSliceDiscreteConvAt ι D' D'' a b k := by
  rfl

/-- Partial-variable discrete convolution `(a *^{l,j}_D b)(k)` (`Def. dcplj`, L549–L550). -/
def sliceDiscreteConv {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ)) (D'' : Set (Fin n → ℤ))
    (a : (Fin l → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) : X :=
  ∑' w : sliceConvFiber ι D' D'' k, a ((k ∘ ι) - w.1) • b (sliceReplace ι k w.1)

theorem sliceDiscreteConv_apply {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {n l : ℕ} (ι : Fin l ↪o Fin n) (D' : Set (Fin l → ℤ)) (D'' : Set (Fin n → ℤ))
    (a : (Fin l → ℤ) → ℂ) (b : (Fin n → ℤ) → X) (k : Fin n → ℤ) :
    sliceDiscreteConv ι D' D'' a b k =
      ∑' w : sliceConvFiber ι D' D'' k, a ((k ∘ ι) - w.1) • b (sliceReplace ι k w.1) := by
  rfl

end DiscreteConvolutions

end Papers.arxiv_2602_13381
