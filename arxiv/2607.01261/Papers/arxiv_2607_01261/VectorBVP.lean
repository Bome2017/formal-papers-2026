module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Fabiano, Zouaoui Bekri, "A
   Restatement of Fixed Point Existence: From Banach to Singh Contractions", arXiv:2607.01261,
   https://arxiv.org/abs/2607.01261v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01261.GreenOperator
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Existence and Uniqueness for Derivative-Dependent Dirichlet BVPs via Singh Contractions

This module formalizes the existence and uniqueness theorems for the second-order
derivative-dependent Dirichlet boundary value problem
$\psi''(\tau) = -j(\tau, \psi(\tau), \psi'(\tau))$, $\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$
from Nicola Fabiano and Zouaoui Bekri, *A Restatement of Fixed Point Existence: From Banach to
Singh Contractions* (`arXiv:2607.01261v1`):

* Lifting `vectorGreenOp` to the weighted Banach space
  `Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))` and identifying fixed points with
  classical $C^2[\zeta, \eta]$ solutions (`IsVectorBVPSolution`).
* Theorem 6 (`existsUnique_isVectorBVPSolution_of_isSinghContraction`,
  `existsUnique_isVectorBVPSolution_of_isSinghContraction'`, and
  `existsUnique_isVectorBVPSolution_of_weighted_isSinghContraction`): Singh-type existence and
  uniqueness for the vector BVP.
* Theorem 7 (`existsUnique_isVectorBVPSolution_of_isKannanContraction`): Kannan contraction
  existence and uniqueness deduced at iterate order $p = 1$.
* Section 4 contraction estimates (`dist_toContinuousMap_vectorGreenOp_le`,
  `dist_derivMap_vectorGreenOp_le`, `dist_weightedVectorGreenOp_le`,
  `dist_vectorGreenOp_le_four_term`, `dist_vectorGreenOp_le_max`) and Theorem 1
  (`existsUnique_isVectorBVPSolution_of_lipschitz`).
* Corollary 11 (`lipschitz_of_abs_partial_deriv_le`, `cor_singh_sufficient_31_weighted`,
  `cor_singh_sufficient_31_unweighted`, and `exists_counterexample_cor_singh_sufficient_31`):
  mean-value Lipschitz bridge, weighted and unweighted repairs, and an explicit counterexample
  for every order $p \ge 1$ showing that $\mu^p < 1/3$ does not imply the unweighted $C^1$ Singh
  inequality.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_01261

open Filter MeasureTheory Topology
open scoped NNReal

/-! ### 1. Weighted Green Operator and Fixed-Point Correspondence -/

/-- Positivity of the value-norm weight $\frac{8}{(\eta - \zeta)^2}$ for $\zeta < \eta$. -/
theorem weight_val_pos {ζ η : ℝ} (hζη : ζ < η) : 0 < 8 / (η - ζ) ^ 2 :=
  div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hζη))

/-- Positivity of the derivative-norm weight $\frac{2}{\eta - \zeta}$ for $\zeta < \eta$. -/
theorem weight_deriv_pos {ζ η : ℝ} (hζη : ζ < η) : 0 < 2 / (η - ζ) :=
  div_pos (by norm_num) (sub_pos.mpr hζη)

/-- Lift of `vectorGreenOp` to the weighted $C^1[\zeta, \eta]$ Banach space with weights
$w_1 = \frac{8}{(\eta - \zeta)^2}$ and $w_2 = \frac{2}{\eta - \zeta}$. -/
noncomputable def weightedVectorGreenOp (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (hj : Continuous j)
    (x : Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))
      (weight_val_pos hζη) (weight_deriv_pos hζη) ζ η hζη ℝ) :
    Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))
      (weight_val_pos hζη) (weight_deriv_pos hζη) ζ η hζη ℝ :=
  Calculus.WeightedC1IccMap.ofC1 (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj x.toC1)

/-- Definitional formula for `weightedVectorGreenOp`. -/
theorem weightedVectorGreenOp_def (ζ η : ℝ) (hζη : ζ < η) (ξ₁ ξ₂ : ℝ)
    (j : Set.Icc ζ η × ℝ × ℝ → ℝ) (hj : Continuous j)
    (x : Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))
      (weight_val_pos hζη) (weight_deriv_pos hζη) ζ η hζη ℝ) :
    weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj x =
      Calculus.WeightedC1IccMap.ofC1 (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj x.toC1) := by
  rw [weightedVectorGreenOp]

/-- Underlying `C1IccMap` of `weightedVectorGreenOp x`. -/
@[simp]
theorem weightedVectorGreenOp_toC1 {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} {hj : Continuous j}
    (x : Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))
      (weight_val_pos hζη) (weight_deriv_pos hζη) ζ η hζη ℝ) :
    (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj x).toC1 =
      vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj x.toC1 := by
  rw [weightedVectorGreenOp_def, Calculus.WeightedC1IccMap.toC1_ofC1]

/-- Iterates of `weightedVectorGreenOp` commute with projection to `C1IccMap`. -/
@[simp]
theorem iterate_weightedVectorGreenOp_toC1 {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} {hj : Continuous j} (n : ℕ)
    (x : Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))
      (weight_val_pos hζη) (weight_deriv_pos hζη) ζ η hζη ℝ) :
    ((weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[n] x).toC1 =
      (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[n] x.toC1 := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      ih, weightedVectorGreenOp_toC1]

/-- Fixed points of `weightedVectorGreenOp` correspond to fixed points of `vectorGreenOp`. -/
theorem isFixedPt_weightedVectorGreenOp_iff {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} {hj : Continuous j}
    {x : Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))
      (weight_val_pos hζη) (weight_deriv_pos hζη) ζ η hζη ℝ} :
    Function.IsFixedPt (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj) x ↔
      Function.IsFixedPt (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj) x.toC1 := by
  simp only [Function.IsFixedPt]
  refine ⟨fun h ↦ by simpa using congrArg Calculus.WeightedC1IccMap.toC1 h, fun h ↦ ?_⟩
  exact Calculus.WeightedC1IccMap.ext (by simpa using h)

/-- Unique classical $C^2[\zeta, \eta]$ solvability of the vector BVP is equivalent to unique
fixed-point solvability of `vectorGreenOp` in `C1IccMap`. -/
theorem existsUnique_isVectorBVPSolution_iff_existsUnique_isFixedPt {ζ η : ℝ} {hζη : ζ < η}
    {ξ₁ ξ₂ : ℝ} {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) :
    (∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ) ↔
      ∃! ψ : Calculus.C1IccMap ζ η hζη ℝ,
        Function.IsFixedPt (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj) ψ := by
  constructor
  · rintro ⟨φ₀, hφ₀, hφ₀_uniq⟩
    obtain ⟨ψ₀, hψ₀_coe, hψ₀_fp⟩ :=
      exists_isFixedPt_vectorGreenOp_of_isVectorBVPSolution hj hφ₀
    refine ⟨ψ₀, hψ₀_fp, fun ψ₁ hψ₁_fp ↦ ?_⟩
    have hψ₁_sol := isVectorBVPSolution_of_isFixedPt_vectorGreenOp hψ₁_fp
    have hcoe_eq : (⇑ψ₁ : Set.Icc ζ η → ℝ) = ⇑ψ₀ :=
      (hφ₀_uniq ψ₁ hψ₁_sol).trans hψ₀_coe.symm
    exact DFunLike.coe_injective hcoe_eq
  · rintro ⟨ψ₀, hψ₀_fp, hψ₀_uniq⟩
    refine ⟨ψ₀, isVectorBVPSolution_of_isFixedPt_vectorGreenOp hψ₀_fp, fun φ hφ ↦ ?_⟩
    obtain ⟨ψ₁, hψ₁_coe, hψ₁_fp⟩ :=
      exists_isFixedPt_vectorGreenOp_of_isVectorBVPSolution hj hφ
    rw [← hψ₁_coe, hψ₀_uniq ψ₁ hψ₁_fp]

private theorem existsUnique_isVectorBVPSolution_of_existsUnique_weighted_isFixedPt
    {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ} {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j)
    (hfp : ∃! x : Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))
      (weight_val_pos hζη) (weight_deriv_pos hζη) ζ η hζη ℝ,
      Function.IsFixedPt (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj) x) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ := by
  rw [existsUnique_isVectorBVPSolution_iff_existsUnique_isFixedPt hj]
  obtain ⟨x₀, hx₀_fp, hx₀_uniq⟩ := hfp
  refine ⟨x₀.toC1, isFixedPt_weightedVectorGreenOp_iff.mp hx₀_fp, fun ψ₁ hψ₁_fp ↦ ?_⟩
  have hof : Function.IsFixedPt (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)
      (Calculus.WeightedC1IccMap.ofC1 ψ₁) := by
    rw [isFixedPt_weightedVectorGreenOp_iff, Calculus.WeightedC1IccMap.toC1_ofC1]
    exact hψ₁_fp
  simpa using congrArg Calculus.WeightedC1IccMap.toC1 (hx₀_uniq _ hof)

/-! ### 2. Theorems 6 and 7: Singh and Kannan Existence for the Vector BVP -/

/-- Theorem 6 (`FixedPoint.IsSinghContraction` form): if `vectorGreenOp` is a Singh contraction on
$C^1[\zeta, \eta]$, then the derivative-dependent Dirichlet BVP has a unique classical
$C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isVectorBVPSolution_of_isSinghContraction' {ζ η : ℝ} {hζη : ζ < η}
    {ξ₁ ξ₂ : ℝ} {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {p : ℕ} {a : ℝ}
    (hT : FixedPoint.IsSinghContraction p a (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ :=
  (existsUnique_isVectorBVPSolution_iff_existsUnique_isFixedPt hj).mpr hT.existsUnique_fixedPt

/-- Theorem 6 (Singh-type existence for the vector case): if there exist $p \in \mathbb{N}$ with
$p > 0$ and $a \in (0, 1/2)$ such that $T^{[p]}$ satisfies the Singh contraction inequality in the
$C^1[\zeta, \eta]$ norm, then the BVP $\psi''(\tau) = -j(\tau, \psi(\tau), \psi'(\tau))$,
$\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$ has a unique classical $C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isVectorBVPSolution_of_isSinghContraction {ζ η : ℝ} {hζη : ζ < η}
    {ξ₁ ξ₂ : ℝ} {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {p : ℕ} {a : ℝ}
    (hp : 0 < p) (ha₀ : 0 < a) (ha₁ : a < 1 / 2)
    (hT : ∀ ψ φ : Calculus.C1IccMap ζ η hζη ℝ,
      dist ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] ψ)
          ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] φ) ≤
        a * (dist ψ ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] ψ) +
          dist φ ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] φ))) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ :=
  existsUnique_isVectorBVPSolution_of_isSinghContraction' hj
    (FixedPoint.isSinghContraction_iff.mpr ⟨hp, ha₀.le, ha₁, hT⟩)

/-- Weighted-norm variant of Theorem 6: if `weightedVectorGreenOp` is a Singh contraction on
`WeightedC1IccMap`, then the vector BVP has a unique classical $C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isVectorBVPSolution_of_weighted_isSinghContraction {ζ η : ℝ}
    {hζη : ζ < η} {ξ₁ ξ₂ : ℝ} {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j)
    {p : ℕ} {a : ℝ}
    (hT : FixedPoint.IsSinghContraction p a (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ :=
  existsUnique_isVectorBVPSolution_of_existsUnique_weighted_isFixedPt hj hT.existsUnique_fixedPt

/-- Theorem 7 (Kannan contraction case): if there exists $\alpha \in (0, 1/2)$ such that
`vectorGreenOp` satisfies Kannan's contraction inequality in the $C^1[\zeta, \eta]$ norm, then
the derivative-dependent Dirichlet BVP has a unique classical $C^2[\zeta, \eta]$ solution.
Deduced directly from $p = 1$ of Theorem 6. -/
theorem existsUnique_isVectorBVPSolution_of_isKannanContraction {ζ η : ℝ} {hζη : ζ < η}
    {ξ₁ ξ₂ : ℝ} {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1 / 2)
    (hT : ∀ ψ φ : Calculus.C1IccMap ζ η hζη ℝ,
      dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ) (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ) ≤
        α * (dist ψ (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ) +
          dist φ (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ))) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ :=
  existsUnique_isVectorBVPSolution_of_isSinghContraction hj Nat.one_pos hα₀ hα₁
    (by simpa only [Function.iterate_one] using hT)

/-! ### 3. Section 4 Contraction Estimates and Theorem 1 -/

private lemma integrand_sub_abs_le {ζ η : ℝ} {hζη : ζ < η}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hLip : ∀ (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ),
      |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂|)
    (ψ φ : Calculus.C1IccMap ζ η hζη ℝ) (s : ℝ) :
    |j (Set.projIcc ζ η hζη.le s, ψ (Set.projIcc ζ η hζη.le s),
          ψ.derivMap (Set.projIcc ζ η hζη.le s)) -
        j (Set.projIcc ζ η hζη.le s, φ (Set.projIcc ζ η hζη.le s),
          φ.derivMap (Set.projIcc ζ η hζη.le s))| ≤
      M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap := by
  let p : Set.Icc ζ η := Set.projIcc ζ η hζη.le s
  have h1 : |ψ p - φ p| ≤ dist ψ.toContinuousMap φ.toContinuousMap := by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist p
      (f := ψ.toContinuousMap) (g := φ.toContinuousMap)
  have h2 : |ψ.derivMap p - φ.derivMap p| ≤ dist ψ.derivMap φ.derivMap := by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist p
      (f := ψ.derivMap) (g := φ.derivMap)
  exact (hLip p (ψ p) (ψ.derivMap p) (φ p) (φ.derivMap p)).trans
    (add_le_add (mul_le_mul_of_nonneg_left h1 hM) (mul_le_mul_of_nonneg_left h2 hN))

/-- Section 4 uniform value-distance estimate for `vectorGreenOp` under global $(M, N)$-Lipschitz
regularity of $j$. -/
theorem dist_toContinuousMap_vectorGreenOp_le {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hLip : ∀ (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ),
      |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂|)
    (ψ φ : Calculus.C1IccMap ζ η hζη ℝ) :
    dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ).toContinuousMap
        (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ).toContinuousMap ≤
      ((η - ζ) ^ 2 / 8) *
        (M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap) := by
  set C : ℝ := M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hM dist_nonneg) (mul_nonneg hN dist_nonneg)
  rw [ContinuousMap.dist_le (mul_nonneg (by positivity) hC)]
  intro τ
  rw [Calculus.C1IccMap.toContinuousMap_apply, Calculus.C1IccMap.toContinuousMap_apply,
    Real.dist_eq, vectorGreenOp_apply, vectorGreenOp_apply]
  let fψ : ℝ → ℝ := fun s ↦ greenKernel ζ η τ.1 s *
    j (Set.projIcc ζ η hζη.le s, ψ (Set.projIcc ζ η hζη.le s),
      ψ.derivMap (Set.projIcc ζ η hζη.le s))
  let fφ : ℝ → ℝ := fun s ↦ greenKernel ζ η τ.1 s *
    j (Set.projIcc ζ η hζη.le s, φ (Set.projIcc ζ η hζη.le s),
      φ.derivMap (Set.projIcc ζ η hζη.le s))
  have hfψ_cont : Continuous fψ := (continuous_greenKernel_right ζ η τ.1).mul
    (hj.comp ((continuous_projIcc (h := hζη.le)).prodMk
      ((ψ.continuous.comp (continuous_projIcc (h := hζη.le))).prodMk
        (ψ.continuous_derivMap.comp (continuous_projIcc (h := hζη.le))))))
  have hfφ_cont : Continuous fφ := (continuous_greenKernel_right ζ η τ.1).mul
    (hj.comp ((continuous_projIcc (h := hζη.le)).prodMk
      ((φ.continuous.comp (continuous_projIcc (h := hζη.le))).prodMk
        (φ.continuous_derivMap.comp (continuous_projIcc (h := hζη.le))))))
  have hsub_eq :
      (ξ₁ * ((η - τ.1) / (η - ζ)) + ξ₂ * ((τ.1 - ζ) / (η - ζ)) + ∫ s in ζ..η, fψ s) -
        (ξ₁ * ((η - τ.1) / (η - ζ)) + ξ₂ * ((τ.1 - ζ) / (η - ζ)) + ∫ s in ζ..η, fφ s) =
      ∫ s in ζ..η, (fψ s - fφ s) := by
    rw [add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hfψ_cont.intervalIntegrable ζ η)
        (hfφ_cont.intervalIntegrable ζ η)]
  rw [hsub_eq]
  have hint_mono :
      ∫ s in ζ..η, |fψ s - fφ s| ≤ ∫ s in ζ..η, |greenKernel ζ η τ.1 s| * C := by
    refine intervalIntegral.integral_mono_on hζη.le
      ((hfψ_cont.sub hfφ_cont).abs.intervalIntegrable ζ η)
      ((intervalIntegrable_abs_greenKernel ζ η τ.1 ζ η).mul_const C) fun s _ ↦ ?_
    dsimp only [fψ, fφ]
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (integrand_sub_abs_le hM hN hLip ψ φ s) (abs_nonneg _)
  calc
    |∫ s in ζ..η, (fψ s - fφ s)|
        ≤ ∫ s in ζ..η, |fψ s - fφ s| := intervalIntegral.abs_integral_le_integral_abs hζη.le
    _ ≤ ∫ s in ζ..η, |greenKernel ζ η τ.1 s| * C := hint_mono
    _ = (∫ s in ζ..η, |greenKernel ζ η τ.1 s|) * C := intervalIntegral.integral_mul_const C _
    _ ≤ ((η - ζ) ^ 2 / 8) * C :=
        mul_le_mul_of_nonneg_right (integral_abs_greenKernel_le hζη τ.property) hC

/-- Section 4 uniform derivative-distance estimate for `vectorGreenOp` under global
$(M, N)$-Lipschitz regularity of $j$. -/
theorem dist_derivMap_vectorGreenOp_le {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hLip : ∀ (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ),
      |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂|)
    (ψ φ : Calculus.C1IccMap ζ η hζη ℝ) :
    dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ).derivMap
        (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ).derivMap ≤
      ((η - ζ) / 2) *
        (M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap) := by
  set C : ℝ := M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap
  have hC : 0 ≤ C := add_nonneg (mul_nonneg hM dist_nonneg) (mul_nonneg hN dist_nonneg)
  rw [ContinuousMap.dist_le (mul_nonneg (by linarith) hC)]
  intro τ
  rw [Real.dist_eq, derivMap_vectorGreenOp_apply, derivMap_vectorGreenOp_apply]
  let gψ : ℝ → ℝ := fun s ↦
    j (Set.projIcc ζ η hζη.le s, ψ (Set.projIcc ζ η hζη.le s),
      ψ.derivMap (Set.projIcc ζ η hζη.le s))
  let gφ : ℝ → ℝ := fun s ↦
    j (Set.projIcc ζ η hζη.le s, φ (Set.projIcc ζ η hζη.le s),
      φ.derivMap (Set.projIcc ζ η hζη.le s))
  have hgψ_cont : Continuous gψ :=
    hj.comp ((continuous_projIcc (h := hζη.le)).prodMk
      ((ψ.continuous.comp (continuous_projIcc (h := hζη.le))).prodMk
        (ψ.continuous_derivMap.comp (continuous_projIcc (h := hζη.le)))))
  have hgφ_cont : Continuous gφ :=
    hj.comp ((continuous_projIcc (h := hζη.le)).prodMk
      ((φ.continuous.comp (continuous_projIcc (h := hζη.le))).prodMk
        (φ.continuous_derivMap.comp (continuous_projIcc (h := hζη.le)))))
  have hint_ψ := intervalIntegrable_greenKernelDeriv_mul hgψ_cont ζ η τ.1 ζ η
  have hint_φ := intervalIntegrable_greenKernelDeriv_mul hgφ_cont ζ η τ.1 ζ η
  have hsub_eq :
      ((ξ₂ - ξ₁) / (η - ζ) + ∫ s in ζ..η, greenKernelDeriv ζ η τ.1 s * gψ s) -
        ((ξ₂ - ξ₁) / (η - ζ) + ∫ s in ζ..η, greenKernelDeriv ζ η τ.1 s * gφ s) =
      ∫ s in ζ..η, (greenKernelDeriv ζ η τ.1 s * gψ s - greenKernelDeriv ζ η τ.1 s * gφ s) := by
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint_ψ hint_φ]
  rw [hsub_eq]
  have hint_mono :
      ∫ s in ζ..η, |greenKernelDeriv ζ η τ.1 s * gψ s - greenKernelDeriv ζ η τ.1 s * gφ s| ≤
        ∫ s in ζ..η, |greenKernelDeriv ζ η τ.1 s| * C := by
    refine intervalIntegral.integral_mono_on hζη.le (hint_ψ.sub hint_φ).norm
      ((intervalIntegrable_abs_greenKernelDeriv ζ η τ.1 ζ η).mul_const C) fun s _ ↦ ?_
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (integrand_sub_abs_le hM hN hLip ψ φ s) (abs_nonneg _)
  calc
    |∫ s in ζ..η, (greenKernelDeriv ζ η τ.1 s * gψ s - greenKernelDeriv ζ η τ.1 s * gφ s)|
        ≤ ∫ s in ζ..η,
            |greenKernelDeriv ζ η τ.1 s * gψ s - greenKernelDeriv ζ η τ.1 s * gφ s| :=
          intervalIntegral.abs_integral_le_integral_abs hζη.le
    _ ≤ ∫ s in ζ..η, |greenKernelDeriv ζ η τ.1 s| * C := hint_mono
    _ = (∫ s in ζ..η, |greenKernelDeriv ζ η τ.1 s|) * C :=
          intervalIntegral.integral_mul_const C _
    _ ≤ ((η - ζ) / 2) * C :=
          mul_le_mul_of_nonneg_right (integral_abs_greenKernelDeriv_le hζη τ.property) hC

/-- Weighted contraction bound on `WeightedC1IccMap`: `weightedVectorGreenOp` has exact Lipschitz
constant $\frac{M(\eta - \zeta)^2}{8} + \frac{N(\eta - \zeta)}{2}$. -/
theorem dist_weightedVectorGreenOp_le {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hLip : ∀ (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ),
      |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂|)
    (x y : Calculus.WeightedC1IccMap (8 / (η - ζ) ^ 2) (2 / (η - ζ))
      (weight_val_pos hζη) (weight_deriv_pos hζη) ζ η hζη ℝ) :
    dist (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj x)
        (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj y) ≤
      (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2) * dist x y := by
  have hne : η - ζ ≠ 0 := sub_ne_zero.mpr hζη.ne'
  have h1 :
      dist x.toC1.toContinuousMap y.toC1.toContinuousMap ≤ ((η - ζ) ^ 2 / 8) * dist x y := by
    have h := Calculus.WeightedC1IccMap.norm_toContinuousMap_le (x - y)
    rw [Calculus.WeightedC1IccMap.toC1_sub, Calculus.C1IccMap.toContinuousMap_sub,
      ← dist_eq_norm, ← dist_eq_norm] at h
    exact h.trans_eq (by field_simp [hne])
  have h2 : dist x.toC1.derivMap y.toC1.derivMap ≤ ((η - ζ) / 2) * dist x y := by
    have h := Calculus.WeightedC1IccMap.norm_derivMap_le (x - y)
    rw [Calculus.WeightedC1IccMap.toC1_sub, Calculus.C1IccMap.derivMap_sub,
      ← dist_eq_norm, ← dist_eq_norm] at h
    exact h.trans_eq (by field_simp [hne])
  have hC :
      M * dist x.toC1.toContinuousMap y.toC1.toContinuousMap +
          N * dist x.toC1.derivMap y.toC1.derivMap ≤
        (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2) * dist x y := by
    calc
      M * dist x.toC1.toContinuousMap y.toC1.toContinuousMap +
          N * dist x.toC1.derivMap y.toC1.derivMap
          ≤ M * (((η - ζ) ^ 2 / 8) * dist x y) + N * (((η - ζ) / 2) * dist x y) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hM) (mul_le_mul_of_nonneg_left h2 hN)
      _ = (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2) * dist x y := by ring
  rw [Calculus.WeightedC1IccMap.dist_eq_max, weightedVectorGreenOp_toC1,
    weightedVectorGreenOp_toC1, max_le_iff]
  refine ⟨?_, ?_⟩
  · calc
      (8 / (η - ζ) ^ 2) *
          dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj x.toC1).toContinuousMap
            (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj y.toC1).toContinuousMap
          ≤ (8 / (η - ζ) ^ 2) * (((η - ζ) ^ 2 / 8) *
              (M * dist x.toC1.toContinuousMap y.toC1.toContinuousMap +
                N * dist x.toC1.derivMap y.toC1.derivMap)) :=
            mul_le_mul_of_nonneg_left
              (dist_toContinuousMap_vectorGreenOp_le hj hM hN hLip x.toC1 y.toC1)
              (weight_val_pos hζη).le
      _ = M * dist x.toC1.toContinuousMap y.toC1.toContinuousMap +
            N * dist x.toC1.derivMap y.toC1.derivMap := by field_simp [hne]
      _ ≤ (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2) * dist x y := hC
  · calc
      (2 / (η - ζ)) *
          dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj x.toC1).derivMap
            (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj y.toC1).derivMap
          ≤ (2 / (η - ζ)) * (((η - ζ) / 2) *
              (M * dist x.toC1.toContinuousMap y.toC1.toContinuousMap +
                N * dist x.toC1.derivMap y.toC1.derivMap)) :=
            mul_le_mul_of_nonneg_left
              (dist_derivMap_vectorGreenOp_le hj hM hN hLip x.toC1 y.toC1)
              (weight_deriv_pos hζη).le
      _ = M * dist x.toC1.toContinuousMap y.toC1.toContinuousMap +
            N * dist x.toC1.derivMap y.toC1.derivMap := by field_simp [hne]
      _ ≤ (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2) * dist x y := hC

/-- Four-term unweighted $C^1[\zeta, \eta]$ distance estimate (Section 4). -/
theorem dist_vectorGreenOp_le_four_term {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hLip : ∀ (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ),
      |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂|)
    (ψ φ : Calculus.C1IccMap ζ η hζη ℝ) :
    dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ) (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ) ≤
      (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) ^ 2 / 8 + M * (η - ζ) / 2 + N * (η - ζ) / 2) *
        dist ψ φ := by
  have h1 : dist ψ.toContinuousMap φ.toContinuousMap ≤ dist ψ φ := by
    rw [Calculus.C1IccMap.dist_eq_add]
    exact le_add_of_nonneg_right dist_nonneg
  have h2 : dist ψ.derivMap φ.derivMap ≤ dist ψ φ := by
    rw [Calculus.C1IccMap.dist_eq_add]
    exact le_add_of_nonneg_left dist_nonneg
  have hC :
      M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap ≤
        (M + N) * dist ψ φ := by
    calc
      M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap
          ≤ M * dist ψ φ + N * dist ψ φ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 hM) (mul_le_mul_of_nonneg_left h2 hN)
      _ = (M + N) * dist ψ φ := by ring
  rw [Calculus.C1IccMap.dist_eq_add]
  calc
    dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ).toContinuousMap
          (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ).toContinuousMap +
        dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ).derivMap
          (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ).derivMap
        ≤ ((η - ζ) ^ 2 / 8) *
              (M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap) +
            ((η - ζ) / 2) *
              (M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap) :=
          add_le_add (dist_toContinuousMap_vectorGreenOp_le hj hM hN hLip ψ φ)
            (dist_derivMap_vectorGreenOp_le hj hM hN hLip ψ φ)
    _ = ((η - ζ) ^ 2 / 8 + (η - ζ) / 2) *
          (M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap) := by
          ring
    _ ≤ ((η - ζ) ^ 2 / 8 + (η - ζ) / 2) * ((M + N) * dist ψ φ) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
    _ = (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) ^ 2 / 8 + M * (η - ζ) / 2 + N * (η - ζ) / 2) *
          dist ψ φ := by ring

/-- Sharp unweighted $C^1[\zeta, \eta]$ distance estimate with constant
$\bigl(\frac{(\eta - \zeta)^2}{8} + \frac{\eta - \zeta}{2}\bigr) \max(M, N)$. -/
theorem dist_vectorGreenOp_le_max {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hLip : ∀ (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ),
      |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂|)
    (ψ φ : Calculus.C1IccMap ζ η hζη ℝ) :
    dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ) (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ) ≤
      (((η - ζ) ^ 2 / 8 + (η - ζ) / 2) * max M N) * dist ψ φ := by
  have hC :
      M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap ≤
        max M N * dist ψ φ := by
    rw [Calculus.C1IccMap.dist_eq_add, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left M N) dist_nonneg)
      (mul_le_mul_of_nonneg_right (le_max_right M N) dist_nonneg)
  rw [Calculus.C1IccMap.dist_eq_add]
  calc
    dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ).toContinuousMap
          (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ).toContinuousMap +
        dist (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj ψ).derivMap
          (vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj φ).derivMap
        ≤ ((η - ζ) ^ 2 / 8) *
              (M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap) +
            ((η - ζ) / 2) *
              (M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap) :=
          add_le_add (dist_toContinuousMap_vectorGreenOp_le hj hM hN hLip ψ φ)
            (dist_derivMap_vectorGreenOp_le hj hM hN hLip ψ φ)
    _ = ((η - ζ) ^ 2 / 8 + (η - ζ) / 2) *
          (M * dist ψ.toContinuousMap φ.toContinuousMap + N * dist ψ.derivMap φ.derivMap) := by
          ring
    _ ≤ ((η - ζ) ^ 2 / 8 + (η - ζ) / 2) * (max M N * dist ψ φ) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
    _ = (((η - ζ) ^ 2 / 8 + (η - ζ) / 2) * max M N) * dist ψ φ := by ring

/-- Banach `ContractingWith` witness for `weightedVectorGreenOp` under Theorem 1's smallness
condition $\frac{M(\eta - \zeta)^2}{8} + \frac{N(\eta - \zeta)}{2} < 1$. -/
theorem contractingWith_weightedVectorGreenOp {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hLip : ∀ (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ),
      |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂|)
    (hk : M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2 < 1) :
    ContractingWith
      (⟨M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2, by positivity⟩ : ℝ≥0)
      (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj) :=
  ⟨NNReal.coe_lt_coe.mp hk,
    lipschitzWith_iff_dist_le_mul.mpr (dist_weightedVectorGreenOp_le hj hM hN hLip)⟩

/-- Theorem 1 (Fixed Point via Banach Contraction): if $j$ is globally $(M, N)$-Lipschitz with
$M > 0$, $N \ge 0$, and $\frac{M(\eta - \zeta)^2}{8} + \frac{N(\eta - \zeta)}{2} < 1$, then the
Dirichlet BVP $\psi'' = -j(\tau, \psi, \psi')$, $\psi(\zeta) = \xi_1$, $\psi(\eta) = \xi_2$ has
a unique classical $C^2[\zeta, \eta]$ solution. -/
theorem existsUnique_isVectorBVPSolution_of_lipschitz {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 < M) (hN : 0 ≤ N)
    (hLip : ∀ (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ),
      |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂|)
    (hk : M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2 < 1) :
    ∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ := by
  obtain ⟨_, _, hSingh, _⟩ := FixedPoint.IsSinghContraction.exists_of_contractingWith
    (contractingWith_weightedVectorGreenOp hj hM.le hN hLip hk)
  exact existsUnique_isVectorBVPSolution_of_existsUnique_weighted_isFixedPt hj
    hSingh.existsUnique_fixedPt

/-! ### 4. Corollary 11: Mean-Value Bridge, Repairs, and Counterexample -/

/-- Mean-value Lipschitz bridge: uniform bounds $|\partial_u j| \le M$ and $|\partial_v j| \le N$
for partial derivatives imply global $(M, N)$-Lipschitz continuity in $(u, v)$. -/
theorem lipschitz_of_abs_partial_deriv_le {ζ η : ℝ} {j : Set.Icc ζ η × ℝ × ℝ → ℝ}
    {M N : ℝ}
    (hu : ∀ (τ : Set.Icc ζ η) (v : ℝ), Differentiable ℝ (fun u : ℝ ↦ j (τ, u, v)))
    (hv : ∀ (τ : Set.Icc ζ η) (u : ℝ), Differentiable ℝ (fun v : ℝ ↦ j (τ, u, v)))
    (hM_bound : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |deriv (fun u' : ℝ ↦ j (τ, u', v)) u| ≤ M)
    (hN_bound : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |deriv (fun v' : ℝ ↦ j (τ, u, v')) v| ≤ N)
    (τ : Set.Icc ζ η) (u₁ v₁ u₂ v₂ : ℝ) :
    |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤ M * |u₁ - u₂| + N * |v₁ - v₂| := by
  have h1 : |j (τ, u₁, v₁) - j (τ, u₂, v₁)| ≤ M * |u₁ - u₂| := by
    simpa [Real.norm_eq_abs] using
      (convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun u _ ↦ hu τ v₁ u)
        (fun u _ ↦ by simpa [Real.norm_eq_abs] using hM_bound τ u v₁)
        (Set.mem_univ u₂) (Set.mem_univ u₁))
  have h2 : |j (τ, u₂, v₁) - j (τ, u₂, v₂)| ≤ N * |v₁ - v₂| := by
    simpa [Real.norm_eq_abs] using
      (convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun v _ ↦ hv τ u₂ v)
        (fun v _ ↦ by simpa [Real.norm_eq_abs] using hN_bound τ u₂ v)
        (Set.mem_univ v₂) (Set.mem_univ v₁))
  have htri : |j (τ, u₁, v₁) - j (τ, u₂, v₂)| ≤
      |j (τ, u₁, v₁) - j (τ, u₂, v₁)| + |j (τ, u₂, v₁) - j (τ, u₂, v₂)| := by
    simpa using abs_sub_le (j (τ, u₁, v₁)) (j (τ, u₂, v₁)) (j (τ, u₂, v₂))
  exact htri.trans (add_le_add h1 h2)

/-- Weighted repair of Corollary 11: under the exact condition
$\bigl(\frac{M(\eta - \zeta)^2}{8} + \frac{N(\eta - \zeta)}{2}\bigr)^p < \frac{1}{3}$,
`weightedVectorGreenOp` is a Singh contraction of order $p$ with parameter $a \in (0, 1/2)$ and
the vector BVP admits a unique classical $C^2[\zeta, \eta]$ solution. -/
theorem cor_singh_sufficient_31_weighted {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hu : ∀ (τ : Set.Icc ζ η) (v : ℝ), Differentiable ℝ (fun u : ℝ ↦ j (τ, u, v)))
    (hv : ∀ (τ : Set.Icc ζ η) (u : ℝ), Differentiable ℝ (fun v : ℝ ↦ j (τ, u, v)))
    (hM_bound : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |deriv (fun u' : ℝ ↦ j (τ, u', v)) u| ≤ M)
    (hN_bound : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |deriv (fun v' : ℝ ↦ j (τ, u, v')) v| ≤ N)
    {p : ℕ} (hp : 0 < p)
    (hμp : (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2) ^ p < 1 / 3) :
    (∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧
        FixedPoint.IsSinghContraction p a (weightedVectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)) ∧
      (∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ) := by
  have hLip := lipschitz_of_abs_partial_deriv_le hu hv hM_bound hN_bound
  have hμ_pos : 0 < M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2 := by
    have : 0 < η - ζ := sub_pos.mpr hζη
    positivity
  obtain ⟨ha_pos, hSingh⟩ := FixedPoint.IsSinghContraction.of_dist_le_mul_pos hp hμ_pos hμp
    (dist_weightedVectorGreenOp_le hj hM.le hN.le hLip)
  exact ⟨⟨_, ha_pos, hSingh.lt_half, hSingh⟩,
    existsUnique_isVectorBVPSolution_of_weighted_isSinghContraction hj hSingh⟩

/-- Unweighted repair of Corollary 11: under the sharp unweighted condition
$\bigl(\bigl(\frac{(\eta - \zeta)^2}{8} + \frac{\eta - \zeta}{2}\bigr) \max(M, N)\bigr)^p <
\frac{1}{3}$, `vectorGreenOp` satisfies the unweighted Singh inequality on $C^1[\zeta, \eta]$ for
some $a \in (0, 1/2)$ and the vector BVP has a unique classical $C^2[\zeta, \eta]$ solution. -/
theorem cor_singh_sufficient_31_unweighted {ζ η : ℝ} {hζη : ζ < η} {ξ₁ ξ₂ : ℝ}
    {j : Set.Icc ζ η × ℝ × ℝ → ℝ} (hj : Continuous j) {M N : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hu : ∀ (τ : Set.Icc ζ η) (v : ℝ), Differentiable ℝ (fun u : ℝ ↦ j (τ, u, v)))
    (hv : ∀ (τ : Set.Icc ζ η) (u : ℝ), Differentiable ℝ (fun v : ℝ ↦ j (τ, u, v)))
    (hM_bound : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |deriv (fun u' : ℝ ↦ j (τ, u', v)) u| ≤ M)
    (hN_bound : ∀ (τ : Set.Icc ζ η) (u v : ℝ), |deriv (fun v' : ℝ ↦ j (τ, u, v')) v| ≤ N)
    {p : ℕ} (hp : 0 < p)
    (hμp : (((η - ζ) ^ 2 / 8 + (η - ζ) / 2) * max M N) ^ p < 1 / 3) :
    (∃ a : ℝ, 0 < a ∧ a < 1 / 2 ∧
        ∀ ψ φ : Calculus.C1IccMap ζ η hζη ℝ,
          dist ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] ψ)
              ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] φ) ≤
            a * (dist ψ ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] ψ) +
              dist φ ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] φ))) ∧
      (∃! ψ : Set.Icc ζ η → ℝ, IsVectorBVPSolution ζ η hζη ξ₁ ξ₂ j ψ) := by
  have hLip := lipschitz_of_abs_partial_deriv_le hu hv hM_bound hN_bound
  have hmax_pos : 0 < max M N := lt_of_lt_of_le hM (le_max_left M N)
  have hμ_pos : 0 < ((η - ζ) ^ 2 / 8 + (η - ζ) / 2) * max M N := by
    have : 0 < η - ζ := sub_pos.mpr hζη
    positivity
  obtain ⟨ha_pos, hSingh⟩ := FixedPoint.IsSinghContraction.of_dist_le_mul_pos hp hμ_pos hμp
    (dist_vectorGreenOp_le_max hj hM.le hN.le hLip)
  exact ⟨⟨_, ha_pos, hSingh.lt_half, (FixedPoint.isSinghContraction_iff.mp hSingh).2.2.2⟩,
    existsUnique_isVectorBVPSolution_of_isSinghContraction' hj hSingh⟩

/-! #### Explicit Counterexample to the Unweighted Corollary 11 Statement -/

private noncomputable def linearStateForcing (ζ η M : ℝ) : Set.Icc ζ η × ℝ × ℝ → ℝ :=
  fun q ↦ M * q.2.1

private lemma continuous_linearStateForcing (ζ η M : ℝ) :
    Continuous (linearStateForcing ζ η M) :=
  continuous_const.mul (continuous_fst.comp continuous_snd)

private lemma vectorGreenOp_linearStateForcing_zero {η : ℝ} (hη : 0 < η) (M : ℝ) :
    vectorGreenOp 0 η hη 0 0 (linearStateForcing 0 η M)
      (continuous_linearStateForcing 0 η M) 0 = 0 := by
  ext τ
  simp [vectorGreenOp_apply, linearStateForcing]

private lemma iterate_vectorGreenOp_linearStateForcing_zero {η : ℝ} (hη : 0 < η) (M : ℝ)
    (k : ℕ) :
    (vectorGreenOp 0 η hη 0 0 (linearStateForcing 0 η M)
      (continuous_linearStateForcing 0 η M))^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, vectorGreenOp_linearStateForcing_zero]

private lemma integral_split_three {g : ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hg : IntervalIntegrable g volume a d) :
    ∫ s in a..d, g s =
      (∫ s in a..b, g s) + (∫ s in b..c, g s) + (∫ s in c..d, g s) := by
  have hac : a ≤ c := hab.trans hbc
  have hbd : b ≤ d := hbc.trans hcd
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hab hbd)))
    (hg.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hab hbd)))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hab hbd) (Set.mem_uIcc_of_le hac hcd)))
    (hg.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hac hcd)))
  linarith

private lemma iterate_linearStateForcing_one_bounds {η : ℝ} (hη : 0 < η) (k : ℕ) :
    let T := vectorGreenOp 0 η hη 0 0 (linearStateForcing 0 η (2 / η ^ 2))
      (continuous_linearStateForcing 0 η (2 / η ^ 2))
    let φ₁ := Calculus.C1IccMap.const (hab := hη) (1 : ℝ)
    (∀ τ : Set.Icc 0 η, 0 ≤ (T^[k] φ₁) τ ∧ (T^[k] φ₁) τ ≤ (1 / 4 : ℝ) ^ k) ∧
      (∀ τ : Set.Icc 0 η, η / 4 ≤ τ.1 → τ.1 ≤ 3 * η / 4 →
        (1 / 16 : ℝ) ^ k ≤ (T^[k] φ₁) τ) := by
  intro T φ₁
  induction k with
  | zero =>
    refine ⟨fun _ ↦ ⟨by norm_num [φ₁], by norm_num [φ₁]⟩, fun _ _ _ ↦ by norm_num [φ₁]⟩
  | succ n ih =>
    rcases ih with ⟨h_bnd, h_low⟩
    have hη_ne : η ≠ 0 := hη.ne'
    have hM_nonneg : 0 ≤ 2 / η ^ 2 := by positivity
    have h_step_val : ∀ τ : Set.Icc 0 η,
        (T^[n + 1] φ₁) τ =
          (2 / η ^ 2) * ∫ s in (0 : ℝ)..η,
            greenKernel 0 η τ.1 s * (T^[n] φ₁) (Set.projIcc 0 η hη.le s) := by
      intro τ
      rw [Function.iterate_succ_apply']
      dsimp only [T]
      rw [vectorGreenOp_apply]
      simp only [zero_mul, zero_add, linearStateForcing, mul_left_comm,
        intervalIntegral.integral_const_mul]
    have h_cont : Continuous (fun s : ℝ ↦ (T^[n] φ₁) (Set.projIcc 0 η hη.le s)) :=
      (T^[n] φ₁).continuous.comp (continuous_projIcc (h := hη.le))
    refine ⟨fun τ ↦ ?_, fun τ hτ₁ hτ₂ ↦ ?_⟩
    · rw [h_step_val τ]
      refine ⟨mul_nonneg hM_nonneg ?_, ?_⟩
      · refine intervalIntegral.integral_nonneg hη.le fun s hs ↦ ?_
        exact mul_nonneg (greenKernel_nonneg hη τ.property hs)
          (h_bnd (Set.projIcc 0 η hη.le s)).1
      · have hint_le :
            ∫ s in (0 : ℝ)..η,
              greenKernel 0 η τ.1 s * (T^[n] φ₁) (Set.projIcc 0 η hη.le s) ≤
            ∫ s in (0 : ℝ)..η, |greenKernel 0 η τ.1 s| * (1 / 4 : ℝ) ^ n := by
          refine intervalIntegral.integral_mono_on hη.le
            (intervalIntegrable_greenKernel_mul h_cont 0 η τ.1 0 η)
            ((intervalIntegrable_abs_greenKernel 0 η τ.1 0 η).mul_const _) fun s hs ↦ ?_
          rw [abs_of_nonneg (greenKernel_nonneg hη τ.property hs)]
          exact mul_le_mul_of_nonneg_left (h_bnd (Set.projIcc 0 η hη.le s)).2
            (greenKernel_nonneg hη τ.property hs)
        calc
          (2 / η ^ 2) * ∫ s in (0 : ℝ)..η,
              greenKernel 0 η τ.1 s * (T^[n] φ₁) (Set.projIcc 0 η hη.le s)
              ≤ (2 / η ^ 2) *
                  ((∫ s in (0 : ℝ)..η, |greenKernel 0 η τ.1 s|) * (1 / 4 : ℝ) ^ n) := by
                rw [← intervalIntegral.integral_mul_const]
                exact mul_le_mul_of_nonneg_left hint_le hM_nonneg
          _ ≤ (2 / η ^ 2) * (((η - 0) ^ 2 / 8) * (1 / 4 : ℝ) ^ n) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (integral_abs_greenKernel_le hη τ.property)
                    (by positivity)) hM_nonneg
          _ = (1 / 4 : ℝ) ^ (n + 1) := by
                rw [pow_succ']
                field_simp [hη_ne]
                ring
    · rw [h_step_val τ]
      have hsub1 : (0 : ℝ) ≤ η / 4 := by linarith
      have hsub2 : η / 4 ≤ 3 * η / 4 := by linarith
      have hsub3 : 3 * η / 4 ≤ η := by linarith
      let g : ℝ → ℝ := fun s ↦
        greenKernel 0 η τ.1 s * (T^[n] φ₁) (Set.projIcc 0 η hη.le s)
      have hg_int : IntervalIntegrable g volume 0 η :=
        intervalIntegrable_greenKernel_mul h_cont 0 η τ.1 0 η
      have hg_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) η, 0 ≤ g s := fun s hs ↦
        mul_nonneg (greenKernel_nonneg hη τ.property hs) (h_bnd (Set.projIcc 0 η hη.le s)).1
      have hsplit := integral_split_three hsub1 hsub2 hsub3 hg_int
      have hpiece1 : 0 ≤ ∫ s in (0 : ℝ)..(η / 4), g s :=
        intervalIntegral.integral_nonneg hsub1 fun s hs ↦
          hg_nonneg s ⟨hs.1, hs.2.trans (by linarith)⟩
      have hpiece3 : 0 ≤ ∫ s in (3 * η / 4)..η, g s :=
        intervalIntegral.integral_nonneg hsub3 fun s hs ↦
          hg_nonneg s ⟨by linarith [hs.1, hsub1, hsub2], hs.2⟩
      have hmid_lb :
          ∫ s in (η / 4)..(3 * η / 4), (η / 16) * (1 / 16 : ℝ) ^ n ≤
            ∫ s in (η / 4)..(3 * η / 4), g s := by
        refine intervalIntegral.integral_mono_on hsub2 intervalIntegrable_const
          (hg_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hsub1 (hsub2.trans hsub3))
            (Set.mem_uIcc_of_le (hsub1.trans hsub2) hsub3))) fun s hs ↦ ?_
        have hs_mem : s ∈ Set.Icc (0 : ℝ) η := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hG_lb : η / 16 ≤ greenKernel 0 η τ.1 s := by
          rw [greenKernel_def]
          split_ifs
          · have hmul : (η / 4) * (η / 4) ≤ (τ.1 - 0) * (η - s) :=
              mul_le_mul (by linarith) (by linarith [hs.2]) (by linarith) (by linarith)
            calc
              η / 16 = ((η / 4) * (η / 4)) / (η - 0) := by field_simp [hη_ne]; ring
              _ ≤ ((τ.1 - 0) * (η - s)) / (η - 0) :=
                  div_le_div_of_nonneg_right hmul (by linarith)
          · have hmul : (η / 4) * (η / 4) ≤ (η - τ.1) * (s - 0) :=
              mul_le_mul (by linarith) (by linarith [hs.1]) (by linarith) (by linarith)
            calc
              η / 16 = ((η / 4) * (η / 4)) / (η - 0) := by field_simp [hη_ne]; ring
              _ ≤ ((η - τ.1) * (s - 0)) / (η - 0) :=
                  div_le_div_of_nonneg_right hmul (by linarith)
        have hψ_lb : (1 / 16 : ℝ) ^ n ≤ (T^[n] φ₁) (Set.projIcc 0 η hη.le s) := by
          rw [Set.projIcc_of_mem hη.le hs_mem]
          exact h_low ⟨s, hs_mem⟩ hs.1 hs.2
        exact mul_le_mul hG_lb hψ_lb (by positivity)
          (greenKernel_nonneg hη τ.property hs_mem)
      have hmid_eval :
          ∫ s in (η / 4)..(3 * η / 4), (η / 16) * (1 / 16 : ℝ) ^ n =
            (η ^ 2 / 32) * (1 / 16 : ℝ) ^ n := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      have htotal_lb : (η ^ 2 / 32) * (1 / 16 : ℝ) ^ n ≤ ∫ s in (0 : ℝ)..η, g s := by
        linarith [hsplit, hpiece1, hpiece3, hmid_lb, hmid_eval]
      calc
        (1 / 16 : ℝ) ^ (n + 1) = (2 / η ^ 2) * ((η ^ 2 / 32) * (1 / 16 : ℝ) ^ n) := by
          rw [pow_succ']
          field_simp [hη_ne]
          ring
        _ ≤ (2 / η ^ 2) * ∫ s in (0 : ℝ)..η, g s :=
          mul_le_mul_of_nonneg_left htotal_lb hM_nonneg

private lemma derivMap_iterate_linearStateForcing_one_zero_ge {η : ℝ} (hη : 0 < η)
    {p : ℕ} (hp : 0 < p) :
    let T := vectorGreenOp 0 η hη 0 0 (linearStateForcing 0 η (2 / η ^ 2))
      (continuous_linearStateForcing 0 η (2 / η ^ 2))
    let φ₁ := Calculus.C1IccMap.const (hab := hη) (1 : ℝ)
    (1 / η) * (1 / 16 : ℝ) ^ p ≤ ((T^[p] φ₁).derivMap) ⟨0, Set.left_mem_Icc.mpr hη.le⟩ := by
  intro T φ₁
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hη_ne : η ≠ 0 := hη.ne'
  have hM_nonneg : 0 ≤ 2 / η ^ 2 := by positivity
  obtain ⟨h_bnd, h_low⟩ := iterate_linearStateForcing_one_bounds hη q
  rw [Function.iterate_succ_apply']
  dsimp only [T]
  rw [derivMap_vectorGreenOp_apply]
  simp only [sub_self, zero_div, zero_add, linearStateForcing, mul_left_comm,
    intervalIntegral.integral_const_mul]
  let g : ℝ → ℝ := fun s ↦
    greenKernelDeriv 0 η 0 s * (T^[q] φ₁) (Set.projIcc 0 η hη.le s)
  have h_cont : Continuous (fun s : ℝ ↦ (T^[q] φ₁) (Set.projIcc 0 η hη.le s)) :=
    (T^[q] φ₁).continuous.comp (continuous_projIcc (h := hη.le))
  have hg_int : IntervalIntegrable g volume 0 η :=
    intervalIntegrable_greenKernelDeriv_mul h_cont 0 η 0 0 η
  have hG0_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) η, 0 ≤ greenKernelDeriv 0 η 0 s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp
    · rw [greenKernelDeriv_of_lt hgt]
      exact div_nonneg (sub_nonneg.mpr hs.2) (by linarith)
  have hg_nonneg : ∀ s ∈ Set.Icc (0 : ℝ) η, 0 ≤ g s := fun s hs ↦
    mul_nonneg (hG0_nonneg s hs) (h_bnd (Set.projIcc 0 η hη.le s)).1
  have hsub1 : (0 : ℝ) ≤ η / 4 := by linarith
  have hsub2 : η / 4 ≤ 3 * η / 4 := by linarith
  have hsub3 : 3 * η / 4 ≤ η := by linarith
  have hsplit := integral_split_three hsub1 hsub2 hsub3 hg_int
  have hpiece1 : 0 ≤ ∫ s in (0 : ℝ)..(η / 4), g s :=
    intervalIntegral.integral_nonneg hsub1 fun s hs ↦ hg_nonneg s ⟨hs.1, hs.2.trans (by linarith)⟩
  have hpiece3 : 0 ≤ ∫ s in (3 * η / 4)..η, g s :=
    intervalIntegral.integral_nonneg hsub3 fun s hs ↦
      hg_nonneg s ⟨by linarith [hs.1, hsub1, hsub2], hs.2⟩
  have hmid_lb :
      ∫ s in (η / 4)..(3 * η / 4), (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ q ≤
        ∫ s in (η / 4)..(3 * η / 4), g s := by
    refine intervalIntegral.integral_mono_on hsub2 intervalIntegrable_const
      (hg_int.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hsub1 (hsub2.trans hsub3))
        (Set.mem_uIcc_of_le (hsub1.trans hsub2) hsub3))) fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc (0 : ℝ) η := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hG_lb : (1 / 4 : ℝ) ≤ greenKernelDeriv 0 η 0 s := by
      rw [greenKernelDeriv_of_lt (by linarith [hs.1])]
      calc
        (1 / 4 : ℝ) = (η / 4) / (η - 0) := by field_simp [hη_ne]; ring
        _ ≤ (η - s) / (η - 0) := div_le_div_of_nonneg_right (by linarith [hs.2]) (by linarith)
    have hψ_lb : (1 / 16 : ℝ) ^ q ≤ (T^[q] φ₁) (Set.projIcc 0 η hη.le s) := by
      rw [Set.projIcc_of_mem hη.le hs_mem]
      exact h_low ⟨s, hs_mem⟩ hs.1 hs.2
    exact mul_le_mul hG_lb hψ_lb (by positivity) (hG0_nonneg s hs_mem)
  have hmid_eval :
      ∫ s in (η / 4)..(3 * η / 4), (1 / 4 : ℝ) * (1 / 16 : ℝ) ^ q =
        (η / 8) * (1 / 16 : ℝ) ^ q := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have htotal_lb : (η / 8) * (1 / 16 : ℝ) ^ q ≤ ∫ s in (0 : ℝ)..η, g s := by
    linarith [hsplit, hpiece1, hpiece3, hmid_lb, hmid_eval]
  calc
    (1 / η) * (1 / 16 : ℝ) ^ (q + 1) ≤ (1 / η) * ((1 / 4 : ℝ) * (1 / 16 : ℝ) ^ q) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
    _ = (2 / η ^ 2) * ((η / 8) * (1 / 16 : ℝ) ^ q) := by
      field_simp [hη_ne]
      ring
    _ ≤ (2 / η ^ 2) * ∫ s in (0 : ℝ)..η, g s :=
      mul_le_mul_of_nonneg_left htotal_lb hM_nonneg

/-- Explicit counterexample to Corollary 11 in the unweighted $C^1[\zeta, \eta]$ norm: for every
$p \ge 1$, taking $\zeta = 0$, $\eta = 1 / (64 \cdot 16^p)$, $\xi_1 = \xi_2 = 0$,
$M = 2 / \eta^2$, $N = 1$, and $j(\tau, u, v) = M u$ satisfies $|\partial_u j| \le M$,
$|\partial_v j| \le N$, and $\bigl(\frac{M(\eta - \zeta)^2}{8} + \frac{N(\eta - \zeta)}{2}\bigr)^p
< \frac{1}{3}$, yet the unweighted Singh contraction inequality fails on $\psi = 0$ and
$\phi \equiv 1$ for every $a < 1/2$. -/
theorem exists_counterexample_cor_singh_sufficient_31 (p : ℕ) (hp : 0 < p) :
    let ζ : ℝ := 0
    let η : ℝ := 1 / (64 * (16 : ℝ) ^ p)
    let hζη : ζ < η := by positivity
    let ξ₁ : ℝ := 0
    let ξ₂ : ℝ := 0
    let M : ℝ := 2 / η ^ 2
    let N : ℝ := 1
    let j : Set.Icc ζ η × ℝ × ℝ → ℝ := fun q ↦ M * q.2.1
    let hj : Continuous j := continuous_const.mul (continuous_fst.comp continuous_snd)
    0 < M ∧ 0 < N ∧
      (∀ (τ : Set.Icc ζ η) (u v : ℝ),
        Differentiable ℝ (fun u' : ℝ ↦ j (τ, u', v)) ∧
        Differentiable ℝ (fun v' : ℝ ↦ j (τ, u, v')) ∧
        |deriv (fun u' : ℝ ↦ j (τ, u', v)) u| ≤ M ∧
        |deriv (fun v' : ℝ ↦ j (τ, u, v')) v| ≤ N) ∧
      (M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2) ^ p < 1 / 3 ∧
      ∀ a : ℝ, a < 1 / 2 →
        ¬ (dist ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] (0 : Calculus.C1IccMap ζ η hζη ℝ))
              ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p]
                (Calculus.C1IccMap.const (hab := hζη) 1)) ≤
            a * (dist (0 : Calculus.C1IccMap ζ η hζη ℝ)
                  ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p] 0) +
                dist (Calculus.C1IccMap.const (hab := hζη) 1)
                  ((vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj)^[p]
                    (Calculus.C1IccMap.const (hab := hζη) 1)))) := by
  intro ζ η hζη ξ₁ ξ₂ M N j hj
  have hη_ne : η ≠ 0 := hζη.ne'
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hN_pos : 0 < N := by dsimp [N]; norm_num
  refine ⟨hM_pos, hN_pos, fun τ u v ↦ ?_, ?_, fun a ha hsingh ↦ ?_⟩
  · refine ⟨(differentiable_id.const_mul M), differentiable_const (M * u), ?_, ?_⟩
    · have hd : deriv (fun u' : ℝ ↦ j (τ, u', v)) u = M := by
        simp [j]
      rw [hd, abs_of_pos hM_pos]
    · have hd : deriv (fun v' : ℝ ↦ j (τ, u, v')) v = 0 := by
        simp [j]
      rw [hd, abs_zero]
      exact hN_pos.le
  · have hpow16 : (16 : ℝ) ≤ (16 : ℝ) ^ p := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 16) (Nat.succ_le_of_lt hp)
    have hη_le : η ≤ 1 / 1024 := by
      dsimp [η]
      refine one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hbase_lt : M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2 < 1 / 3 := by
      have hterm1 : M * (η - ζ) ^ 2 / 8 = 1 / 4 := by
        dsimp [M, ζ]
        field_simp [hη_ne]
        ring
      have hterm2 : N * (η - ζ) / 2 = η / 2 := by
        dsimp [N, ζ]
        ring
      linarith
    have hbase_nonneg : 0 ≤ M * (η - ζ) ^ 2 / 8 + N * (η - ζ) / 2 := by
      have : 0 ≤ η - ζ := sub_nonneg.mpr hζη.le
      positivity
    exact (pow_le_of_le_one hbase_nonneg (by linarith) hp.ne').trans_lt hbase_lt
  · let T := vectorGreenOp ζ η hζη ξ₁ ξ₂ j hj
    let φ₁ := Calculus.C1IccMap.const (hab := hζη) (1 : ℝ)
    have hT0 : T^[p] 0 = 0 := iterate_vectorGreenOp_linearStateForcing_zero hζη M p
    have h_bnd := (iterate_linearStateForcing_one_bounds hζη p).1
    have h_d0 := derivMap_iterate_linearStateForcing_one_zero_ge hζη hp
    dsimp only at h_d0
    have hd_ge64 : (64 : ℝ) ≤ ‖(T^[p] φ₁).derivMap‖ := by
      have heval : (64 : ℝ) ≤ ((T^[p] φ₁).derivMap) ⟨0, Set.left_mem_Icc.mpr hζη.le⟩ := by
        have hcalc : (1 / η) * (1 / 16 : ℝ) ^ p = 64 := by
          dsimp [η]
          have hp16 : (16 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
          rw [one_div_one_div, mul_assoc, one_div, inv_pow, mul_inv_cancel₀ hp16, mul_one]
        exact hcalc ▸ h_d0
      exact (le_abs_self _).trans
        (ContinuousMap.norm_coe_le_norm (T^[p] φ₁).derivMap ⟨0, Set.left_mem_Icc.mpr hζη.le⟩)
        |>.trans' heval
    have hval_le : ‖(T^[p] φ₁).toContinuousMap‖ ≤ 1 := by
      have : Nonempty (Set.Icc ζ η) := ⟨⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩⟩
      rw [ContinuousMap.norm_le_of_nonempty]
      intro τ
      have hτ_bnd : 0 ≤ (T^[p] φ₁) τ ∧ (T^[p] φ₁) τ ≤ (1 / 4 : ℝ) ^ p := h_bnd τ
      rw [Calculus.C1IccMap.toContinuousMap_apply, Real.norm_eq_abs, abs_of_nonneg hτ_bnd.1]
      exact hτ_bnd.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
    have h_lhs : ‖(T^[p] φ₁).derivMap‖ ≤ dist (T^[p] 0) (T^[p] φ₁) := by
      calc
        ‖(T^[p] φ₁).derivMap‖ ≤ ‖(T^[p] 0) - (T^[p] φ₁)‖ := by
          rw [hT0, zero_sub, norm_neg, Calculus.C1IccMap.norm_eq_add]
          exact le_add_of_nonneg_left (norm_nonneg _)
        _ = dist (T^[p] 0) (T^[p] φ₁) := (dist_eq_norm _ _).symm
    have h_rhs_dist : dist φ₁ (T^[p] φ₁) ≤ 2 + ‖(T^[p] φ₁).derivMap‖ := by
      rw [Calculus.C1IccMap.dist_eq_add, Calculus.C1IccMap.derivMap_const, dist_zero_left]
      have hφ1_norm : ‖φ₁.toContinuousMap‖ ≤ 1 := by
        have : Nonempty (Set.Icc ζ η) := ⟨⟨ζ, Set.left_mem_Icc.mpr hζη.le⟩⟩
        rw [ContinuousMap.norm_le_of_nonempty]
        intro _
        simp [φ₁]
      have hdist_val : dist φ₁.toContinuousMap (T^[p] φ₁).toContinuousMap ≤ 2 := by
        calc
          dist φ₁.toContinuousMap (T^[p] φ₁).toContinuousMap
              ≤ ‖φ₁.toContinuousMap‖ + ‖(T^[p] φ₁).toContinuousMap‖ := dist_le_norm_add_norm _ _
          _ ≤ 1 + 1 := add_le_add hφ1_norm hval_le
          _ = 2 := by norm_num
      linarith
    have h_singh' : dist (T^[p] 0) (T^[p] φ₁) ≤ a * dist φ₁ (T^[p] φ₁) := by
      have h0 : dist (0 : Calculus.C1IccMap ζ η hζη ℝ) (T^[p] 0) = 0 := by rw [hT0, dist_self]
      simpa only [T, φ₁, h0, zero_add] using hsingh
    have ha_mul : a * dist φ₁ (T^[p] φ₁) ≤ (1 / 2) * (2 + ‖(T^[p] φ₁).derivMap‖) := by
      have hle1 : a * dist φ₁ (T^[p] φ₁) ≤ (1 / 2) * dist φ₁ (T^[p] φ₁) :=
        mul_le_mul_of_nonneg_right ha.le dist_nonneg
      exact hle1.trans (mul_le_mul_of_nonneg_left h_rhs_dist (by norm_num))
    linarith

end Papers.arxiv_2607_01261
