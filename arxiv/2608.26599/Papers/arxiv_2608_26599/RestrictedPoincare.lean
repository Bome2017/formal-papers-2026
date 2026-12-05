module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Chen, Eric Vigoda, Xiongxin Yang,
   "Faster FPRAS for the Permanent via Restricted Poincaré Inequalities and Coupled Flows",
   arXiv:2608.26599 (v1), https://arxiv.org/abs/2608.26599. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.RelaxationTime
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Standard and Partition-Restricted Poincaré Inequalities

Formalization of Section 3.1 and Section 3.2 (including Remark 7 on the projection chain) of
Xiaoyu Chen, Eric Vigoda, and Xiongxin Yang, *Faster FPRAS for the Permanent via Restricted
Poincaré Inequalities and Coupled Flows* (`arXiv:2608.26599v1`), together with spectral-gap
and total-variation mixing bridges for `variationalRelaxationTime`. All results are proved under
standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2608.26599v1`)

* Section 3.1 (lines 391–427): `stationaryExp`, `stationaryVar`, `stationaryVar_eq_half_sum_sq`,
  `stationaryVar_le_sum_sq_sub`, `dirichletForm`, `dirichletForm_eq_l2Inner_sub`,
  `IsPoincareConstant`, `variationalRelaxationTime`,
  `stationaryVar_le_variationalRelaxationTime_mul`,
  `variationalRelaxationTime_eq_inv_one_sub_secondEigenvalue`,
  `tvDistVec_pow_le_of_variationalRelaxationTime`.
* Section 3.2 (lines 432–475, `eq:restricted-variance-pairwise`, `def:restricted-relax`):
  `blockMass`, `condDist`, `blockAvg`, `stationaryExp_blockAvg`, `blockAvg_idem`,
  `l2Inner_blockAvg_right`, `IsBlockConstant`, `isBlockConstant_iff_blockAvg_eq`,
  `restrictedVar`, `restrictedVar_eq_half_sum_sq`, `stationaryVar_eq_sum_cond_add_restrictedVar`,
  `restrictedVar_le_stationaryVar`, `IsRestrictedPoincareConstant`, `restrictedRelaxationTime`,
  `restrictedVar_le_restrictedRelaxationTime_mul`,
  `restrictedRelaxationTime_le_variationalRelaxationTime`, `restrictedRelaxationTime_bot_eq`.
* Remark 7 (lines 564–601): `projStationary`, `projMatrix`, `isStochasticMatrix_projMatrix`,
  `isReversibleMeasure_projMatrix`, `liftBlockFun`, `dirichletForm_projMatrix_eq`,
  `variationalRelaxationTime_projMatrix_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Matrix ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2608_26599

/-! ### 1. Standard Poincaré Inequality and Variational Relaxation Time -/

section StandardPoincare
variable {S : Type*} [Fintype S]

/-- Stationary expectation $\mathbb{E}_\pi[f] = \sum_{x \in S} \pi(x) f(x)$. -/
def stationaryExp (π f : S → ℝ) : ℝ := ∑ x : S, π x * f x
lemma stationaryExp_def (π f : S → ℝ) : stationaryExp π f = ∑ x : S, π x * f x := by rfl
@[simp] lemma stationaryExp_zero (π : S → ℝ) : stationaryExp π 0 = 0 := by simp [stationaryExp_def]
lemma stationaryExp_add (π f g : S → ℝ) :
    stationaryExp π (f + g) = stationaryExp π f + stationaryExp π g := by
  simp only [stationaryExp_def, Pi.add_apply, mul_add, sum_add_distrib]
lemma stationaryExp_sub (π f g : S → ℝ) :
    stationaryExp π (f - g) = stationaryExp π f - stationaryExp π g := by
  simp only [stationaryExp_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
lemma stationaryExp_smul (π : S → ℝ) (c : ℝ) (f : S → ℝ) :
    stationaryExp π (c • f) = c * stationaryExp π f := by
  simp only [stationaryExp_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← mul_sum]
lemma stationaryExp_const {π : S → ℝ} (hπ : IsProbDist π) (c : ℝ) :
    stationaryExp π (fun _ ↦ c) = c := by
  simp only [stationaryExp_def, ← sum_mul, hπ.sum_eq_one, one_mul]
lemma stationaryExp_sub_self {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    stationaryExp π (fun x ↦ f x - stationaryExp π f) = 0 := by
  have hs := stationaryExp_sub π f (fun _ ↦ stationaryExp π f)
  rw [stationaryExp_const hπ, sub_self] at hs; exact hs
lemma stationaryExp_eq_l2Inner_one (π f : S → ℝ) :
    stationaryExp π f = l2Inner π f (fun _ ↦ 1) := by simp [stationaryExp_def, l2Inner_def]
lemma stationaryExp_nonneg {π f : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ stationaryExp π f := by
  rw [stationaryExp_def]; exact sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (hf x)
lemma stationaryExp_le_one {π f : S → ℝ} (hπ : IsProbDist π) (hf : ∀ x, f x ≤ 1) :
    stationaryExp π f ≤ 1 := by
  rw [stationaryExp_def]
  exact (sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf x) (hπ.nonneg x)).trans_eq
    (by simp [hπ.sum_eq_one])
lemma stationaryExp_mulVec {P : Matrix S S ℝ} {π : S → ℝ} (hstat : IsStationaryMeasure P π)
    (f : S → ℝ) : stationaryExp π (P *ᵥ f) = stationaryExp π f := by
  simp only [stationaryExp_def, mulVec, dotProduct, mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  have hy := congrFun hstat y; simp only [vecMul, dotProduct] at hy
  rw [← hy, sum_mul]; exact sum_congr rfl fun x _ ↦ by ring

/-- Variance $\mathrm{Var}_\pi(f) = \sum_{x \in S} \pi(x)(f(x) - \mathbb{E}_\pi[f])^2$. -/
def stationaryVar (π f : S → ℝ) : ℝ := ∑ x : S, π x * (f x - stationaryExp π f) ^ 2
lemma stationaryVar_def (π f : S → ℝ) :
    stationaryVar π f = ∑ x : S, π x * (f x - stationaryExp π f) ^ 2 := by rfl
@[simp] lemma stationaryVar_zero (π : S → ℝ) : stationaryVar π 0 = 0 := by simp [stationaryVar_def]
lemma stationaryVar_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) :
    0 ≤ stationaryVar π f := by
  rw [stationaryVar_def]; exact sum_nonneg fun x _ ↦ mul_nonneg (hπ x) (sq_nonneg _)
lemma stationaryVar_eq_l2Inner_sub (π f : S → ℝ) :
    stationaryVar π f =
      l2Inner π (fun x ↦ f x - stationaryExp π f) (fun x ↦ f x - stationaryExp π f) := by
  simp only [stationaryVar_def, l2Inner_def, sq]
lemma stationaryVar_eq_stationaryExp_sq_sub {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    stationaryVar π f = stationaryExp π (fun x ↦ f x ^ 2) - (stationaryExp π f) ^ 2 := by
  set μ := stationaryExp π f
  have hpt (x : S) : π x * (f x - μ) ^ 2 =
      π x * f x ^ 2 - 2 * μ * (π x * f x) + μ ^ 2 * π x := by ring
  calc stationaryVar π f = ∑ x : S, π x * (f x - μ) ^ 2 := stationaryVar_def π f
    _ = ∑ x : S, (π x * f x ^ 2 - 2 * μ * (π x * f x) + μ ^ 2 * π x) :=
        sum_congr rfl fun x _ ↦ hpt x
    _ = (∑ x : S, π x * f x ^ 2) - 2 * μ * (∑ x : S, π x * f x) + μ ^ 2 * ∑ x : S, π x := by
        rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    _ = stationaryExp π (fun x ↦ f x ^ 2) - μ ^ 2 := by
        rw [hπ.sum_eq_one, ← stationaryExp_def, ← stationaryExp_def]; ring
lemma stationaryVar_sub_const {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) (c : ℝ) :
    stationaryVar π (fun x ↦ f x - c) = stationaryVar π f := by
  have hmean : stationaryExp π (fun x ↦ f x - c) = stationaryExp π f - c := by
    simp [stationaryExp_def, mul_sub, sum_sub_distrib, ← sum_mul, hπ.sum_eq_one]
  simp only [stationaryVar_def, hmean, sub_sub_sub_cancel_right]
lemma stationaryVar_le_stationaryExp {π f : S → ℝ} (hπ : IsProbDist π)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) : stationaryVar π f ≤ stationaryExp π f := by
  rw [stationaryVar_eq_stationaryExp_sq_sub hπ]
  have hsq : stationaryExp π (fun x ↦ f x ^ 2) ≤ stationaryExp π f := by
    rw [stationaryExp_def, stationaryExp_def]
    exact sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
      (by nlinarith [(hf x).1, (hf x).2]) (hπ.nonneg x)
  nlinarith [sq_nonneg (stationaryExp π f)]
private lemma stationaryVar_eq_zero_of_subsingleton [Subsingleton S] {π : S → ℝ}
    (hπ_prob : IsProbDist π) (f : S → ℝ) : stationaryVar π f = 0 := by
  obtain ⟨x₀⟩ := hπ_prob.nonempty
  have hmean : stationaryExp π f = f x₀ := by
    rw [stationaryExp_def]
    calc ∑ y : S, π y * f y = ∑ y : S, π y * f x₀ :=
          sum_congr rfl fun y _ ↦ congrArg (fun z ↦ π y * f z) (Subsingleton.elim y x₀)
      _ = f x₀ := by rw [← sum_mul, hπ_prob.sum_eq_one, one_mul]
  rw [stationaryVar_def]; exact sum_eq_zero fun x _ ↦ by rw [Subsingleton.elim x x₀, hmean]; ring

/-- Pairwise squared-difference formula for stationary variance:
$\mathrm{Var}_\pi(f) = \frac{1}{2} \sum_{x, y \in S} \pi(x)\pi(y)(f(x) - f(y))^2$. -/
theorem stationaryVar_eq_half_sum_sq {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) :
    stationaryVar π f = (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * π y * (f x - f y) ^ 2 := by
  have hpt (x y : S) : π x * π y * (f x - f y) ^ 2 =
      (π x * f x ^ 2) * π y + π x * (π y * f y ^ 2) - 2 * (π x * f x) * (π y * f y) := by ring
  simp only [hpt, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, hπ.sum_eq_one,
    mul_one, one_mul]
  rw [stationaryVar_eq_stationaryExp_sq_sub hπ, stationaryExp_def, stationaryExp_def]; ring

/-- Variational characterization of stationary variance:
$\mathrm{Var}_\pi(f) \le \sum_{x \in S} \pi(x)(f(x) - a)^2$ for every $a \in \mathbb{R}$. -/
theorem stationaryVar_le_sum_sq_sub {π : S → ℝ} (hπ : IsProbDist π) (f : S → ℝ) (a : ℝ) :
    stationaryVar π f ≤ ∑ x : S, π x * (f x - a) ^ 2 := by
  set μ := stationaryExp π f
  have hpt (x : S) : π x * (f x - a) ^ 2 =
      π x * (f x - μ) ^ 2 + 2 * (μ - a) * (π x * f x - μ * π x) + (μ - a) ^ 2 * π x := by ring
  simp only [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum, hπ.sum_eq_one]
  have hzero : (∑ x : S, π x * f x) - μ * 1 = 0 := by simp [μ, stationaryExp_def]
  rw [hzero, mul_zero, add_zero, ← stationaryVar_def]; nlinarith [sq_nonneg (μ - a)]

/-- Dirichlet form
$\mathcal{E}_P(f, f) = \frac{1}{2} \sum_{x, y \in S} \pi(x) P(x, y) (f(x) - f(y))^2$. -/
def dirichletForm (P : Matrix S S ℝ) (π f : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2
lemma dirichletForm_def (P : Matrix S S ℝ) (π f : S → ℝ) :
    dirichletForm P π f =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2 := by rfl
@[simp] lemma dirichletForm_zero (P : Matrix S S ℝ) (π : S → ℝ) :
    dirichletForm P π 0 = 0 := by simp [dirichletForm_def]
lemma dirichletForm_nonneg {P : Matrix S S ℝ} {π : S → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (hπ : ∀ x, 0 ≤ π x) (f : S → ℝ) : 0 ≤ dirichletForm P π f := by
  rw [dirichletForm_def]
  exact mul_nonneg (by norm_num) (sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg (hπ x) (hP x y)) (sq_nonneg _))
lemma dirichletForm_sub_const (P : Matrix S S ℝ) (π f : S → ℝ) (c : ℝ) :
    dirichletForm P π (fun x ↦ f x - c) = dirichletForm P π f := by
  simp only [dirichletForm_def, sub_sub_sub_cancel_right]

/-- Inner-product representation of the Dirichlet form for reversible stochastic chains:
$\mathcal{E}_P(f, f) = \langle f, (I - P) f \rangle_\pi$. -/
theorem dirichletForm_eq_l2Inner_sub {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (f : S → ℝ) :
    dirichletForm P π f = l2Inner π f (f - P *ᵥ f) := by
  have hstat := hrev.isStationaryMeasure hP
  have hpt (x y : S) : π x * P x y * (f x - f y) ^ 2 =
      π x * f x ^ 2 * P x y + (π x * P x y) * f y ^ 2 - 2 * (π x * (f x * (P x y * f y))) := by
    ring
  have h1 : ∑ x : S, ∑ y : S, π x * f x ^ 2 * P x y = ∑ x : S, π x * f x ^ 2 :=
    sum_congr rfl fun x _ ↦ by rw [← mul_sum, hP.row_sum x, mul_one]
  have h2 : ∑ x : S, ∑ y : S, (π x * P x y) * f y ^ 2 = ∑ y : S, π y * f y ^ 2 := by
    rw [sum_comm]; refine sum_congr rfl fun y _ ↦ ?_
    have hy := congrFun hstat y; simp only [vecMul, dotProduct] at hy; rw [← sum_mul, hy]
  have h3 : (∑ x : S, ∑ y : S, 2 * (π x * (f x * (P x y * f y)))) =
      2 * ∑ x : S, ∑ y : S, π x * (f x * (P x y * f y)) := by simp_rw [← mul_sum]
  have hhalf : dirichletForm P π f =
      (∑ x : S, π x * f x ^ 2) - ∑ x : S, ∑ y : S, π x * (f x * (P x y * f y)) := by
    rw [dirichletForm_def]; simp_rw [hpt, sum_sub_distrib, sum_add_distrib]; rw [h1, h2, h3]; ring
  rw [hhalf]
  simp only [l2Inner_def, Pi.sub_apply, mulVec, dotProduct, mul_sub, sum_sub_distrib, mul_sum]
  congr 1; exact sum_congr rfl fun _ _ ↦ by ring

/-- For an irreducible reversible chain with positive stationary law, every observable with
positive variance has strictly positive Dirichlet form. -/
theorem dirichletForm_pos_of_isIrreducible {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) {f : S → ℝ} (hvar : 0 < stationaryVar π f) :
    0 < dirichletForm P π f := by
  have hπ : ∀ x, 0 < π x :=
    hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  refine lt_of_le_of_ne (dirichletForm_nonneg hP.nonneg hπ_prob.nonneg f) fun hzero ↦ ?_
  have hsum0 : ∑ x : S, ∑ y : S, π x * P x y * (f x - f y) ^ 2 = 0 := by
    have h0 := hzero.symm; rw [dirichletForm_def] at h0; linarith
  have hnn (z w : S) : 0 ≤ π z * P z w * (f z - f w) ^ 2 :=
    mul_nonneg (mul_nonneg (hπ_prob.nonneg z) (hP.nonneg z w)) (sq_nonneg _)
  have hrow0 := (sum_eq_zero_iff_of_nonneg fun z _ ↦ sum_nonneg fun w _ ↦ hnn z w).mp hsum0
  have hPf : P *ᵥ f = (1 : ℝ) • f := by
    ext x; rw [one_smul, mulVec, dotProduct]
    have hrow : ∑ y : S, P x y * f y = ∑ y : S, P x y * f x := by
      refine sum_congr rfl fun y _ ↦ ?_
      rcases (hP.nonneg x y).eq_or_lt with hP0 | hPpos
      · simp [← hP0]
      · have hterm :=
          (sum_eq_zero_iff_of_nonneg fun w _ ↦ hnn x w).mp (hrow0 x (mem_univ x)) y (mem_univ y)
        have hsq := (mul_eq_zero.mp hterm).resolve_left (mul_pos (hπ x) hPpos).ne'
        rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]
    rw [hrow, ← sum_mul, hP.row_sum x, one_mul]
  have h1 : P *ᵥ (fun _ : S ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
    ext x; simp [mulVec, dotProduct, hP.row_sum x]
  obtain ⟨c, rfl⟩ := hIrr.exists_eq_smul_of_mulVec_eq_smul (fun _ ↦ zero_lt_one) h1 hPf
  have hconst_var : stationaryVar π (c • fun _ : S ↦ (1 : ℝ)) = 0 := by
    have hc : (c • fun _ : S ↦ (1 : ℝ)) = fun _ ↦ c := by ext; simp
    rw [hc, stationaryVar_def]
    exact sum_eq_zero fun x _ ↦ by rw [stationaryExp_const hπ_prob]; ring
  linarith

/-- Predicate stating that $C$ is a Poincaré constant for $(P, \pi)$:
$\mathrm{Var}_\pi(f) \le C \, \mathcal{E}_P(f, f)$ for all $f : S \to \mathbb{R}$. -/
def IsPoincareConstant (P : Matrix S S ℝ) (π : S → ℝ) (C : ℝ) : Prop :=
  ∀ f : S → ℝ, stationaryVar π f ≤ C * dirichletForm P π f
lemma isPoincareConstant_def (P : Matrix S S ℝ) (π : S → ℝ) (C : ℝ) :
    IsPoincareConstant P π C = ∀ f : S → ℝ, stationaryVar π f ≤ C * dirichletForm P π f := by rfl
@[simp] lemma isPoincareConstant_iff (P : Matrix S S ℝ) (π : S → ℝ) (C : ℝ) :
    IsPoincareConstant P π C ↔ ∀ f : S → ℝ, stationaryVar π f ≤ C * dirichletForm P π f := by rfl

/-- Variational relaxation time $\tau_{\mathrm{rel}} = \sup_{\mathrm{Var}_\pi(f) > 0}
\frac{\mathrm{Var}_\pi(f)}{\mathcal{E}_P(f, f)}$. -/
def variationalRelaxationTime (P : Matrix S S ℝ) (π : S → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ f : S → ℝ, 0 < stationaryVar π f ∧
    r = stationaryVar π f / dirichletForm P π f}
lemma variationalRelaxationTime_def (P : Matrix S S ℝ) (π : S → ℝ) :
    variationalRelaxationTime P π = sSup {r : ℝ | ∃ f : S → ℝ, 0 < stationaryVar π f ∧
      r = stationaryVar π f / dirichletForm P π f} := by rfl
lemma variationalRelaxationTime_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) : 0 ≤ variationalRelaxationTime P π := by
  rw [variationalRelaxationTime_def]
  exact Real.sSup_nonneg fun _ ⟨f, hvar, hr⟩ ↦
    hr ▸ div_nonneg hvar.le (dirichletForm_nonneg hP hπ f)
lemma variationalRelaxationTime_le_of_isPoincareConstant {P : Matrix S S ℝ} {π : S → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hPoin : IsPoincareConstant P π C) : variationalRelaxationTime P π ≤ C := by
  rw [variationalRelaxationTime_def]; refine Real.sSup_le ?_ hC; rintro _ ⟨f, _, rfl⟩
  rcases eq_or_ne (dirichletForm P π f) 0 with h0 | hne
  · simp [h0, hC]
  · have hpos : 0 < dirichletForm P π f := by
      by_contra! hle; have := isPoincareConstant_iff P π C |>.mp hPoin f; nlinarith
    exact (div_le_iff₀ hpos).mpr (isPoincareConstant_iff P π C |>.mp hPoin f)
lemma variationalRelaxationTime_eq_zero_of_subsingleton [Subsingleton S]
    (P : Matrix S S ℝ) {π : S → ℝ} (hπ_prob : IsProbDist π) :
    variationalRelaxationTime P π = 0 := by
  rw [variationalRelaxationTime_def]
  have hempty : {r : ℝ | ∃ f : S → ℝ, 0 < stationaryVar π f ∧
      r = stationaryVar π f / dirichletForm P π f} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro f hvar; linarith [stationaryVar_eq_zero_of_subsingleton hπ_prob f]
  rw [hempty, Real.sSup_empty]

section SpectralPoincare

/-- Canonical embedding $g \mapsto \sqrt{\pi} g$ of a $\pi$-mean-zero observable into
`meanZeroSubmodule π`. -/
def meanZeroVec {π : S → ℝ} (hπ_prob : IsProbDist π) {g : S → ℝ} (hg : stationaryExp π g = 0) :
    meanZeroSubmodule π :=
  ⟨WithLp.toLp 2 (fun x ↦ √(π x) * g x),
    (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg g).mpr
      (by simpa [stationaryExp_eq_l2Inner_one] using hg)⟩
lemma meanZeroVec_def {π : S → ℝ} (hπ_prob : IsProbDist π) {g : S → ℝ}
    (hg : stationaryExp π g = 0) :
    (meanZeroVec hπ_prob hg : EuclideanSpace ℝ S) = WithLp.toLp 2 (fun x ↦ √(π x) * g x) := by rfl

/-- Every eigenvalue of `symmetrizedMarkovRestrict` for an irreducible reversible chain is
strictly less than $1$. -/
lemma meanZeroEigenvalues_lt_one [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) :
    meanZeroEigenvalues hP hrev hπ j < 1 := by
  have : Nonempty S := hπ_prob.nonempty
  refine lt_of_le_of_ne (abs_le.mp (abs_meanZeroEigenvalues_le_one hP hrev hπ_prob hπ j)).2
    fun heq ↦ ?_
  have hcp := charpoly_eq_X_sub_one_mul_prod_meanZeroEigenvalues hP hrev hπ_prob hπ
  have h1 : P *ᵥ (fun _ : S ↦ (1 : ℝ)) = (1 : ℝ) • (fun _ : S ↦ (1 : ℝ)) := by
    ext x; simp [mulVec, dotProduct, hP.row_sum x]
  have hrm1 := hIrr.rootMultiplicity_charpoly_eq_one (fun _ ↦ zero_lt_one) h1
  have hdvd : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 ∣ P.charpoly := by
    rw [hcp, sq]; refine mul_dvd_mul_left _ ?_
    rw [← heq]; exact Finset.dvd_prod_of_mem _ (mem_univ j)
  have hmult : 2 ≤ P.charpoly.rootMultiplicity 1 :=
    (Polynomial.le_rootMultiplicity_iff (charpoly_monic P).ne_zero).mpr hdvd
  omega

private lemma symmetrizedMarkovRestrict_pow_coe [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (s : ℕ) (w : meanZeroSubmodule π) :
    (((symmetrizedMarkovRestrict hP hrev hπ ^ s) w : meanZeroSubmodule π) : EuclideanSpace ℝ S) =
      (symmetrizedMarkov P π ^ s).toEuclideanLin (w : EuclideanSpace ℝ S) := by
  induction s with
  | zero => simp [Matrix.toLpLin_one]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, coe_symmetrizedMarkovRestrict_apply, ih, pow_succ',
      Matrix.toLpLin_mul]; rfl

private lemma inner_meanZeroEigenvectorBasis_pow [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x)
    (j : Fin (Module.finrank ℝ (meanZeroSubmodule π))) (s : ℕ) (w : meanZeroSubmodule π) :
    ⟪meanZeroEigenvectorBasis hP hrev hπ j, (symmetrizedMarkovRestrict hP hrev hπ ^ s) w⟫ =
      meanZeroEigenvalues hP hrev hπ j ^ s * ⟪meanZeroEigenvectorBasis hP hrev hπ j, w⟫ := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← (isSymmetric_symmetrizedMarkovRestrict hP hrev hπ) _
      ((symmetrizedMarkovRestrict hP hrev hπ ^ k) w),
      apply_meanZeroEigenvectorBasis hP hrev hπ j, real_inner_smul_left, ih]; ring

private lemma toEuclideanLin_symmetrizedMarkov_pow_sqrt [DecidableEq S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hπ : ∀ x, 0 < π x) (s : ℕ) (g : S → ℝ) :
    (symmetrizedMarkov P π ^ s).toEuclideanLin (WithLp.toLp 2 (fun x ↦ √(π x) * g x)) =
      WithLp.toLp 2 (fun x ↦ √(π x) * (P ^ s *ᵥ g) x) := by
  rw [symmetrizedMarkov_pow hπ s]; ext x
  simp only [toLpLin_apply, mulVec, dotProduct, symmetrizedMarkov_apply, PiLp.toLp_apply, mul_sum]
  exact sum_congr rfl fun y _ ↦ by
    have hsy : √(π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ y)).ne'; field_simp [hsy]

/-- Spectral expansion of $\langle g, P^s g \rangle_\pi$ along `meanZeroEigenvectorBasis` for a
$\pi$-mean-zero observable $g$. -/
theorem l2Inner_pow_mulVec_eq_sum_eigenvalues [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {g : S → ℝ} (hg : stationaryExp π g = 0) (s : ℕ) :
    l2Inner π g (P ^ s *ᵥ g) =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        meanZeroEigenvalues hP hrev hπ j ^ s *
          ⟪meanZeroEigenvectorBasis hP hrev hπ j, meanZeroVec hπ_prob hg⟫ ^ 2 := by
  set w := meanZeroVec hπ_prob hg
  set b := meanZeroEigenvectorBasis hP hrev hπ
  rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg g (P ^ s *ᵥ g),
    ← toEuclideanLin_symmetrizedMarkov_pow_sqrt hπ s g, ← meanZeroVec_def hπ_prob hg,
    ← symmetrizedMarkovRestrict_pow_coe hP hrev hπ s w]
  change ⟪w, (symmetrizedMarkovRestrict hP hrev hπ ^ s) w⟫ = _
  rw [← b.repr.inner_map_map w ((symmetrizedMarkovRestrict hP hrev hπ ^ s) w),
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [star_trivial, b.repr_apply_apply]
  rw [inner_meanZeroEigenvectorBasis_pow hP hrev hπ j s w]; ring

/-- Pointwise spectral expansion of $(P^s g)(x)$ along `meanZeroEigenvectorBasis` for a
$\pi$-mean-zero observable $g$. -/
theorem mulVec_pow_eq_sum_meanZeroEigenvectorBasis [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ_prob : IsProbDist π)
    (hπ : ∀ x, 0 < π x) {g : S → ℝ} (hg : stationaryExp π g = 0) (s : ℕ) (x : S) :
    (P ^ s *ᵥ g) x =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        (meanZeroEigenvalues hP hrev hπ j ^ s *
          ⟪meanZeroEigenvectorBasis hP hrev hπ j, meanZeroVec hπ_prob hg⟫) *
          ((meanZeroEigenvectorBasis hP hrev hπ j : EuclideanSpace ℝ S) x / √(π x)) := by
  set w := meanZeroVec hπ_prob hg
  set b := meanZeroEigenvectorBasis hP hrev hπ
  set T := symmetrizedMarkovRestrict hP hrev hπ
  have hdecomp : (T ^ s) w = ∑ j, (meanZeroEigenvalues hP hrev hπ j ^ s * ⟪b j, w⟫) • b j := by
    rw [← b.sum_repr ((T ^ s) w)]
    exact sum_congr rfl fun j _ ↦ by
      rw [b.repr_apply_apply, inner_meanZeroEigenvectorBasis_pow hP hrev hπ j s w]
  have hx_val : √(π x) * (P ^ s *ᵥ g) x =
      ∑ j, (meanZeroEigenvalues hP hrev hπ j ^ s * ⟪b j, w⟫) * (b j : EuclideanSpace ℝ S) x := by
    have h1 := congrArg (fun u : EuclideanSpace ℝ S ↦ u x)
      ((toEuclideanLin_symmetrizedMarkov_pow_sqrt hπ s g).symm.trans
        (by rw [← meanZeroVec_def hπ_prob hg, ← symmetrizedMarkovRestrict_pow_coe hP hrev hπ s w]))
    rw [hdecomp] at h1; simpa [Submodule.coe_sum, Submodule.coe_smul] using h1
  have hsx : √(π x) ≠ 0 := (Real.sqrt_pos.mpr (hπ x)).ne'
  have hdiv (a z : ℝ) : a * (z / √(π x)) = (√(π x))⁻¹ * (a * z) := by ring
  simp_rw [hdiv, ← mul_sum]; rw [← hx_val, inv_mul_cancel_left₀ hsx]

private lemma dirichletForm_eq_sum_one_sub_eigenvalues [DecidableEq S] {P : Matrix S S ℝ}
    {π : S → ℝ} (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hπ : ∀ x, 0 < π x) (f : S → ℝ) :
    dirichletForm P π f =
      ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        (1 - meanZeroEigenvalues hP hrev hπ j) *
          ⟪meanZeroEigenvectorBasis hP hrev hπ j,
            meanZeroVec hπ_prob (stationaryExp_sub_self hπ_prob f)⟫ ^ 2 := by
  set g : S → ℝ := fun x ↦ f x - stationaryExp π f
  rw [← dirichletForm_sub_const P π f (stationaryExp π f), dirichletForm_eq_l2Inner_sub hP hrev g]
  have hsub : l2Inner π g (g - P *ᵥ g) =
      l2Inner π g (P ^ 0 *ᵥ g) - l2Inner π g (P ^ 1 *ᵥ g) := by
    simp only [pow_zero, one_mulVec, pow_one, l2Inner_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [hsub,
    l2Inner_pow_mulVec_eq_sum_eigenvalues hP hrev hπ_prob hπ (stationaryExp_sub_self hπ_prob f) 0,
    l2Inner_pow_mulVec_eq_sum_eigenvalues hP hrev hπ_prob hπ (stationaryExp_sub_self hπ_prob f) 1,
    ← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by simp only [pow_zero, pow_one]; ring

/-- For an irreducible reversible chain on a nontrivial finite state space, the second real
eigenvalue satisfies $\lambda_2(P) < 1$. -/
theorem secondEigenvalue_lt_one_of_isIrreducible [DecidableEq S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) : P.secondEigenvalue < 1 := by
  have hπ : ∀ x, 0 < π x :=
    hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ,
    sup'_lt_iff (meanZeroFin_nonempty hπ_prob)]
  exact fun j _ ↦ meanZeroEigenvalues_lt_one hP hIrr hrev hπ_prob hπ j

/-- Positivity of the spectral gap $1 - \lambda_2(P)$ for an irreducible reversible chain on a
nontrivial finite state space. -/
theorem one_sub_secondEigenvalue_pos [DecidableEq S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) : 0 < 1 - P.secondEigenvalue :=
  sub_pos.mpr (secondEigenvalue_lt_one_of_isIrreducible hP hIrr hrev hπ_prob)

private lemma isPoincareConstant_inv_one_sub_secondEigenvalue [DecidableEq S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) : IsPoincareConstant P π (1 - P.secondEigenvalue)⁻¹ := by
  have hπ : ∀ x, 0 < π x :=
    hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  have hgap := one_sub_secondEigenvalue_pos hP hIrr hrev hπ_prob
  refine isPoincareConstant_iff _ _ _ |>.mpr fun f ↦ ?_
  rw [inv_mul_eq_div, le_div_iff₀ hgap, mul_comm]
  set g : S → ℝ := fun x ↦ f x - stationaryExp π f
  have hvar_eq : stationaryVar π f = l2Inner π g (P ^ 0 *ᵥ g) := by
    rw [pow_zero, one_mulVec, ← stationaryVar_eq_l2Inner_sub]
  rw [hvar_eq,
    l2Inner_pow_mulVec_eq_sum_eigenvalues hP hrev hπ_prob hπ (stationaryExp_sub_self hπ_prob f) 0,
    dirichletForm_eq_sum_one_sub_eigenvalues hP hrev hπ_prob hπ f, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  simp only [pow_zero, one_mul]
  have hj_le : meanZeroEigenvalues hP hrev hπ j ≤ P.secondEigenvalue := by
    rw [secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ]
    exact le_sup' _ (mem_univ j)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Every irreducible reversible finite Markov chain admits a finite nonnegative Poincaré
constant. -/
theorem exists_isPoincareConstant {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) : ∃ C : ℝ, 0 ≤ C ∧ IsPoincareConstant P π C := by
  classical
  by_cases hsub : Subsingleton S
  · exact ⟨0, le_rfl, isPoincareConstant_iff P π 0 |>.mpr fun f ↦ by
      rw [stationaryVar_eq_zero_of_subsingleton hπ_prob f]; simp⟩
  · rw [not_subsingleton_iff_nontrivial] at hsub
    exact ⟨(1 - P.secondEigenvalue)⁻¹,
      inv_nonneg.mpr (one_sub_secondEigenvalue_pos hP hIrr hrev hπ_prob).le,
      isPoincareConstant_inv_one_sub_secondEigenvalue hP hIrr hrev hπ_prob⟩

lemma bddAbove_variationalRelaxationTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) :
    BddAbove {r : ℝ | ∃ f : S → ℝ, 0 < stationaryVar π f ∧
      r = stationaryVar π f / dirichletForm P π f} := by
  obtain ⟨C, _, hPoin⟩ := exists_isPoincareConstant hP hIrr hrev hπ_prob
  refine ⟨C, ?_⟩; rintro _ ⟨f, hvar, rfl⟩
  exact (div_le_iff₀ (dirichletForm_pos_of_isIrreducible hP hIrr hrev hπ_prob hvar)).mpr
    (isPoincareConstant_iff P π C |>.mp hPoin f)

/-- Variational Poincaré inequality:
$\mathrm{Var}_\pi(f) \le \tau_{\mathrm{rel}} \, \mathcal{E}_P(f, f)$. -/
theorem stationaryVar_le_variationalRelaxationTime_mul {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (f : S → ℝ) :
    stationaryVar π f ≤ variationalRelaxationTime P π * dirichletForm P π f := by
  rcases (stationaryVar_nonneg hπ_prob.nonneg f).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (variationalRelaxationTime_nonneg hP.nonneg hπ_prob.nonneg)
      (dirichletForm_nonneg hP.nonneg hπ_prob.nonneg f)
  · have hdir := dirichletForm_pos_of_isIrreducible hP hIrr hrev hπ_prob hpos
    rw [variationalRelaxationTime_def]
    exact (div_le_iff₀ hdir).mp
      (le_csSup (bddAbove_variationalRelaxationTime hP hIrr hrev hπ_prob) ⟨f, hpos, rfl⟩)

/-- Exact spectral identity $\tau_{\mathrm{rel}} = (1 - \lambda_2(P))^{-1}$ on a nontrivial
finite state space. -/
theorem variationalRelaxationTime_eq_inv_one_sub_secondEigenvalue [DecidableEq S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) : variationalRelaxationTime P π = (1 - P.secondEigenvalue)⁻¹ := by
  have hπ : ∀ x, 0 < π x :=
    hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  have hgap := one_sub_secondEigenvalue_pos hP hIrr hrev hπ_prob
  refine le_antisymm
    (variationalRelaxationTime_le_of_isPoincareConstant (inv_nonneg.mpr hgap.le)
      (isPoincareConstant_inv_one_sub_secondEigenvalue hP hIrr hrev hπ_prob)) ?_
  obtain ⟨j₀, _, hj₀⟩ := exists_mem_eq_sup' (meanZeroFin_nonempty hπ_prob)
    (meanZeroEigenvalues hP hrev hπ)
  rw [← secondEigenvalue_eq_sup'_meanZeroEigenvalues hP hrev hπ_prob hπ] at hj₀
  set u : EuclideanSpace ℝ S := (meanZeroEigenvectorBasis hP hrev hπ j₀ : EuclideanSpace ℝ S)
  let f : S → ℝ := fun x ↦ u x / √(π x)
  have hmul (x : S) : √(π x) * f x = u x :=
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hπ x)).ne'
  have hf_mean : stationaryExp π f = 0 := by
    rw [stationaryExp_eq_l2Inner_one]
    refine (mem_meanZeroSubmodule_mul_sqrt_iff hπ_prob.nonneg f).mp ?_
    rw [show (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S) = u by ext x; exact hmul x]
    exact (meanZeroEigenvectorBasis hP hrev hπ j₀).2
  have hf_l2 : l2Inner π f f = 1 := by
    rw [l2Inner_eq_inner_mul_sqrt hπ_prob.nonneg f f,
      show (WithLp.toLp 2 (fun x ↦ √(π x) * f x) : EuclideanSpace ℝ S) = u by ext x; exact hmul x,
      real_inner_self_eq_norm_sq, Submodule.norm_coe,
      (meanZeroEigenvectorBasis hP hrev hπ).orthonormal.norm_eq_one j₀, one_pow]
  have hf_var : stationaryVar π f = 1 := by
    rw [stationaryVar_eq_l2Inner_sub]; simpa [hf_mean] using hf_l2
  have hPf : P *ᵥ f = P.secondEigenvalue • f := by
    rw [hj₀, mulVec_eq_smul_iff_symmetrizedMarkov hπ, funext hmul]
    exact mulVec_meanZeroEigenvectorBasis hP hrev hπ j₀
  have hf_dir : dirichletForm P π f = 1 - P.secondEigenvalue := by
    rw [dirichletForm_eq_l2Inner_sub hP hrev f, hPf,
      show f - P.secondEigenvalue • f = (1 - P.secondEigenvalue) • f by
        ext x; simp [Pi.sub_apply, Pi.smul_apply]; ring,
      l2Inner_comm, l2Inner_smul_left, hf_l2, mul_one]
  rw [variationalRelaxationTime_def]
  exact le_csSup (bddAbove_variationalRelaxationTime hP hIrr hrev hπ_prob)
    ⟨f, by rw [hf_var]; exact zero_lt_one, by rw [hf_var, hf_dir, one_div]⟩

lemma inv_one_sub_secondEigenvalue_le_variationalRelaxationTime [DecidableEq S] [Nontrivial S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) :
    (1 - P.secondEigenvalue)⁻¹ ≤ variationalRelaxationTime P π :=
  (variationalRelaxationTime_eq_inv_one_sub_secondEigenvalue hP hIrr hrev hπ_prob).ge

/-- Total-variation mixing bound from any positive upper bound $T$ on the variational relaxation
time for an irreducible reversible chain with nonnegative real spectrum:
$d_{\mathrm{TV}}(P^t(x, \cdot), \pi) \le \frac{1}{2}\sqrt{1 / \pi(x)} \, e^{-t / T}$. -/
theorem tvDistVec_pow_le_of_variationalRelaxationTime [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 ≤ r)
    {T : ℝ} (hT : 0 < T) (hrel : variationalRelaxationTime P π ≤ T) (x : S) (t : ℕ) :
    tvDistVec ((P ^ t) x) π ≤ (1 / 2 : ℝ) * √(1 / π x) * Real.exp (-((t : ℝ) / T)) := by
  have hπ : ∀ y, 0 < π y :=
    hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  by_cases hsub : Subsingleton S
  · have hPt_eq : (P ^ t) x = π := by
      ext y; have hyx : y = x := Subsingleton.elim y x; subst hyx
      have hrow := (hP.pow t).row_sum y; have hsumπ := hπ_prob.sum_eq_one
      have huniv : (univ : Finset S) = {y} := by ext z; simp [Subsingleton.elim z y]
      rw [huniv, sum_singleton] at hrow hsumπ; linarith
    rw [hPt_eq, tvDistVec_self]; positivity
  · rw [not_subsingleton_iff_nontrivial] at hsub
    have hgap := one_sub_secondEigenvalue_pos hP hIrr hrev hπ_prob
    have hinv_le : (1 - P.secondEigenvalue)⁻¹ ≤ T := by
      rwa [← variationalRelaxationTime_eq_inv_one_sub_secondEigenvalue hP hIrr hrev hπ_prob]
    have hlam_eq : P.secondEigenvalueAbs = P.secondEigenvalue :=
      secondEigenvalueAbs_eq_secondEigenvalue_of_spectrum_nonneg hP hrev hπ_prob hπ hspec
    have hlam_nonneg : 0 ≤ P.secondEigenvalue := hlam_eq ▸ secondEigenvalueAbs_nonneg P
    have hgap_ge : 1 / T ≤ 1 - P.secondEigenvalue := by
      rw [div_le_iff₀ hT]
      have hmul := mul_le_mul_of_nonneg_right hinv_le hgap.le
      rwa [inv_mul_cancel₀ hgap.ne', mul_comm] at hmul
    have hlam_le_exp : P.secondEigenvalue ≤ Real.exp (-(1 / T)) :=
      (by linarith : P.secondEigenvalue ≤ -(1 / T) + 1).trans (Real.add_one_le_exp _)
    have hpow_le : P.secondEigenvalueAbs ^ t ≤ Real.exp (-((t : ℝ) / T)) := by
      rw [hlam_eq]
      calc P.secondEigenvalue ^ t
          ≤ (Real.exp (-(1 / T))) ^ t := pow_le_pow_left₀ hlam_nonneg hlam_le_exp t
        _ = Real.exp (-((t : ℝ) / T)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    exact (tvDistVec_pow_row_le_sqrt_inv hP hrev hπ_prob hπ t x).trans
      (mul_le_mul_of_nonneg_left hpow_le (by positivity))

end SpectralPoincare
end StandardPoincare

/-! ### 2. Partition-Restricted Poincaré Inequality and Law of Total Variance -/

section RestrictedPoincare

/-- Stationary probability mass $\pi(B) = \sum_{x \in B} \pi(x)$ of a block $B \subseteq S$. -/
def blockMass {S : Type*} (π : S → ℝ) (B : Finset S) : ℝ := ∑ x ∈ B, π x
lemma blockMass_def {S : Type*} (π : S → ℝ) (B : Finset S) :
    blockMass π B = ∑ x ∈ B, π x := by rfl
@[simp] lemma blockMass_empty {S : Type*} (π : S → ℝ) : blockMass π ∅ = 0 := by simp [blockMass_def]
@[simp] lemma blockMass_singleton {S : Type*} (π : S → ℝ) (x : S) :
    blockMass π {x} = π x := by simp [blockMass_def]
lemma blockMass_nonneg {S : Type*} {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) (B : Finset S) :
    0 ≤ blockMass π B := by rw [blockMass_def]; exact sum_nonneg fun x _ ↦ hπ x
lemma blockMass_pos {S : Type*} {π : S → ℝ} (hπ : ∀ x, 0 < π x) {B : Finset S}
    (hB : B.Nonempty) : 0 < blockMass π B := by
  rw [blockMass_def]; exact sum_pos (fun x _ ↦ hπ x) hB

/-- Conditional stationary distribution $\pi(\cdot \mid B)$ supported on a block $B \subseteq S$. -/
def condDist {S : Type*} [DecidableEq S] (π : S → ℝ) (B : Finset S) (x : S) : ℝ :=
  if x ∈ B then π x / blockMass π B else 0
lemma condDist_def {S : Type*} [DecidableEq S] (π : S → ℝ) (B : Finset S) :
    condDist π B = fun x ↦ if x ∈ B then π x / blockMass π B else 0 := by rfl
@[simp] lemma condDist_apply {S : Type*} [DecidableEq S] (π : S → ℝ) (B : Finset S) (x : S) :
    condDist π B x = if x ∈ B then π x / blockMass π B else 0 := by rfl
lemma condDist_of_mem {S : Type*} [DecidableEq S] {π : S → ℝ} {B : Finset S} {x : S}
    (hx : x ∈ B) : condDist π B x = π x / blockMass π B := by simp [hx]
lemma condDist_of_notMem {S : Type*} [DecidableEq S] {π : S → ℝ} {B : Finset S} {x : S}
    (hx : x ∉ B) : condDist π B x = 0 := by simp [hx]
lemma blockMass_mul_condDist {S : Type*} [DecidableEq S] {π : S → ℝ} {B : Finset S}
    (hB : blockMass π B ≠ 0) (x : S) :
    blockMass π B * condDist π B x = if x ∈ B then π x else 0 := by
  simp only [condDist_apply]; split_ifs
  · exact mul_div_cancel₀ _ hB
  · exact mul_zero _
lemma blockMass_mul_condDist_of_mem {S : Type*} [DecidableEq S] {π : S → ℝ} {B : Finset S}
    (hB : blockMass π B ≠ 0) {x : S} (hx : x ∈ B) :
    blockMass π B * condDist π B x = π x := by
  rw [condDist_of_mem hx, mul_div_cancel₀ _ hB]

variable {S : Type*} [Fintype S] [DecidableEq S]

lemma sum_finpartition_parts (𝒮 : Finpartition (univ : Finset S)) (h : S → ℝ) :
    ∑ x : S, h x = ∑ B ∈ 𝒮.parts, ∑ x ∈ B, h x := by
  calc ∑ x : S, h x = ∑ x ∈ 𝒮.parts.biUnion id, h x := by rw [𝒮.biUnion_parts]
    _ = ∑ B ∈ 𝒮.parts, ∑ x ∈ B, h x := sum_biUnion 𝒮.supIndep.pairwiseDisjoint
lemma sum_blockMass_parts {π : S → ℝ} (hπ : IsProbDist π) (𝒮 : Finpartition (univ : Finset S)) :
    ∑ B ∈ 𝒮.parts, blockMass π B = 1 := by
  simp only [blockMass_def, ← sum_finpartition_parts 𝒮 π]; exact hπ.sum_eq_one
lemma condDist_isProbDist {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x) {B : Finset S}
    (hB : 0 < blockMass π B) : IsProbDist (condDist π B) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · simp only [condDist_apply]; split_ifs
    · exact div_nonneg (hπ x) hB.le
    · exact le_rfl
  · simp only [condDist_apply, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
    rw [← blockMass_def]; exact div_self hB.ne'

/-- Block-averaging operator $(\mathsf{A}_{\mathcal{S}} f)(x) = \mathbb{E}_{\pi_B}[f]$ for
$x \in B$. -/
def blockAvg (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) (x : S) : ℝ :=
  stationaryExp (condDist π (𝒮.part x)) f
lemma blockAvg_def (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    blockAvg π 𝒮 f = fun x ↦ stationaryExp (condDist π (𝒮.part x)) f := by rfl
@[simp] lemma blockAvg_apply (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) (x : S) :
    blockAvg π 𝒮 f x = stationaryExp (condDist π (𝒮.part x)) f := by rfl
lemma blockAvg_eq_of_mem {π : S → ℝ} {𝒮 : Finpartition (univ : Finset S)} {B : Finset S}
    (hB : B ∈ 𝒮.parts) (f : S → ℝ) {x : S} (hx : x ∈ B) :
    blockAvg π 𝒮 f x = stationaryExp (condDist π B) f := by
  rw [blockAvg_apply, 𝒮.part_eq_of_mem hB hx]
lemma blockAvg_eq_of_mem_same {π : S → ℝ} {𝒮 : Finpartition (univ : Finset S)} {B : Finset S}
    (hB : B ∈ 𝒮.parts) (f : S → ℝ) {x y : S} (hx : x ∈ B) (hy : y ∈ B) :
    blockAvg π 𝒮 f x = blockAvg π 𝒮 f y := by
  rw [blockAvg_eq_of_mem hB f hx, blockAvg_eq_of_mem hB f hy]
lemma blockAvg_add (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (f g : S → ℝ) :
    blockAvg π 𝒮 (f + g) = blockAvg π 𝒮 f + blockAvg π 𝒮 g := funext fun _ ↦ stationaryExp_add _ f g
lemma blockAvg_sub (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (f g : S → ℝ) :
    blockAvg π 𝒮 (f - g) = blockAvg π 𝒮 f - blockAvg π 𝒮 g := funext fun _ ↦ stationaryExp_sub _ f g
lemma blockAvg_smul (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (c : ℝ) (f : S → ℝ) :
    blockAvg π 𝒮 (c • f) = c • blockAvg π 𝒮 f := funext fun _ ↦ stationaryExp_smul _ c f
lemma blockAvg_const {π : S → ℝ} (hπ : ∀ x, 0 < π x) (𝒮 : Finpartition (univ : Finset S))
    (c : ℝ) : blockAvg π 𝒮 (fun _ ↦ c) = fun _ ↦ c := by
  ext x; rw [blockAvg_apply]
  have hB : 𝒮.part x ∈ 𝒮.parts := 𝒮.part_mem.2 (mem_univ x)
  exact stationaryExp_const
    (condDist_isProbDist (fun y ↦ (hπ y).le) (blockMass_pos hπ (𝒮.nonempty_of_mem_parts hB))) c

private lemma sum_block_mul_stationaryExp_condDist {π : S → ℝ} {B : Finset S}
    (hB : 0 < blockMass π B) (f : S → ℝ) :
    ∑ x ∈ B, π x * stationaryExp (condDist π B) f = ∑ x ∈ B, π x * f x := by
  rw [← sum_mul, ← blockMass_def, stationaryExp_def, mul_sum]
  have hrew : ∑ x : S, blockMass π B * (condDist π B x * f x) =
      ∑ x : S, if x ∈ B then π x * f x else 0 :=
    sum_congr rfl fun x _ ↦ by rw [← mul_assoc, blockMass_mul_condDist hB.ne' x]; split_ifs <;> ring
  rw [hrew, ← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Block averaging preserves stationary expectation:
$\mathbb{E}_\pi[\mathsf{A}_{\mathcal{S}} f] = \mathbb{E}_\pi[f]$. -/
theorem stationaryExp_blockAvg {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    stationaryExp π (blockAvg π 𝒮 f) = stationaryExp π f := by
  rw [stationaryExp_def, stationaryExp_def, sum_finpartition_parts 𝒮, sum_finpartition_parts 𝒮]
  refine sum_congr rfl fun B hB ↦ ?_
  calc ∑ x ∈ B, π x * blockAvg π 𝒮 f x
      = ∑ x ∈ B, π x * stationaryExp (condDist π B) f :=
        sum_congr rfl fun x hx ↦ by rw [blockAvg_eq_of_mem hB f hx]
    _ = ∑ x ∈ B, π x * f x :=
        sum_block_mul_stationaryExp_condDist (blockMass_pos hπ (𝒮.nonempty_of_mem_parts hB)) f

/-- Block averaging is idempotent: $\mathsf{A}_{\mathcal{S}}^2 = \mathsf{A}_{\mathcal{S}}$. -/
theorem blockAvg_idem {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    blockAvg π 𝒮 (blockAvg π 𝒮 f) = blockAvg π 𝒮 f := by
  ext x; have hB : 𝒮.part x ∈ 𝒮.parts := 𝒮.part_mem.2 (mem_univ x)
  have hprob := condDist_isProbDist (fun y ↦ (hπ y).le)
    (blockMass_pos hπ (𝒮.nonempty_of_mem_parts hB))
  have hcongr : stationaryExp (condDist π (𝒮.part x)) (blockAvg π 𝒮 f) =
      stationaryExp (condDist π (𝒮.part x)) (fun _ ↦ stationaryExp (condDist π (𝒮.part x)) f) := by
    rw [stationaryExp_def, stationaryExp_def]; refine sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ 𝒮.part x
    · rw [blockAvg_eq_of_mem hB f hy]
    · simp [hy]
  simp only [blockAvg_apply, hcongr, stationaryExp_const hprob]

/-- Block averaging is self-adjoint in $\ell^2(\pi)$:
$\langle g, \mathsf{A}_{\mathcal{S}} u \rangle_\pi =
\langle \mathsf{A}_{\mathcal{S}} g, u \rangle_\pi$. -/
theorem l2Inner_blockAvg_right (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (g u : S → ℝ) :
    l2Inner π g (blockAvg π 𝒮 u) = l2Inner π (blockAvg π 𝒮 g) u := by
  simp only [l2Inner_def, sum_finpartition_parts 𝒮]; refine sum_congr rfl fun B hB ↦ ?_
  have hexp (h : S → ℝ) : stationaryExp (condDist π B) h =
      (∑ x ∈ B, π x * h x) / blockMass π B := by
    simp only [stationaryExp_def, condDist_apply]
    have hrew : ∑ x : S, (if x ∈ B then π x / blockMass π B else 0) * h x =
        ∑ x : S, if x ∈ B then π x * h x / blockMass π B else 0 :=
      sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    rw [hrew, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
  have hL : ∑ x ∈ B, π x * (g x * blockAvg π 𝒮 u x) =
      (∑ x ∈ B, π x * g x) * stationaryExp (condDist π B) u := by
    rw [sum_mul]; exact sum_congr rfl fun x hx ↦ by rw [blockAvg_eq_of_mem hB u hx, mul_assoc]
  have hR : ∑ x ∈ B, π x * (blockAvg π 𝒮 g x * u x) =
      (∑ x ∈ B, π x * u x) * stationaryExp (condDist π B) g := by
    rw [sum_mul]; exact sum_congr rfl fun x hx ↦ by rw [blockAvg_eq_of_mem hB g hx]; ring
  rw [hL, hR, hexp u, hexp g]; ring

/-- Predicate $\mathcal{F}_{\mathcal{S}}$ of block-constant observables: $g(x) = g(y)$ whenever
$x, y$ lie in the same block of $\mathcal{S}$. -/
def IsBlockConstant (𝒮 : Finpartition (univ : Finset S)) (g : S → ℝ) : Prop :=
  ∀ B ∈ 𝒮.parts, ∀ x ∈ B, ∀ y ∈ B, g x = g y
lemma isBlockConstant_def (𝒮 : Finpartition (univ : Finset S)) (g : S → ℝ) :
    IsBlockConstant 𝒮 g = ∀ B ∈ 𝒮.parts, ∀ x ∈ B, ∀ y ∈ B, g x = g y := by rfl
@[simp] lemma isBlockConstant_iff (𝒮 : Finpartition (univ : Finset S)) (g : S → ℝ) :
    IsBlockConstant 𝒮 g ↔ ∀ B ∈ 𝒮.parts, ∀ x ∈ B, ∀ y ∈ B, g x = g y := by rfl
lemma isBlockConstant_blockAvg (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    IsBlockConstant 𝒮 (blockAvg π 𝒮 f) :=
  isBlockConstant_iff 𝒮 _ |>.mpr fun _ hB _ hx _ hy ↦ blockAvg_eq_of_mem_same hB f hx hy
lemma isBlockConstant_sub_const {𝒮 : Finpartition (univ : Finset S)} {g : S → ℝ}
    (hg : IsBlockConstant 𝒮 g) (c : ℝ) : IsBlockConstant 𝒮 (fun x ↦ g x - c) :=
  isBlockConstant_iff 𝒮 _ |>.mpr fun B hB x hx y hy ↦ by
    rw [isBlockConstant_iff 𝒮 g |>.mp hg B hB x hx y hy]

/-- An observable is block-constant with respect to $\mathcal{S}$ if and only if it is fixed by
the block-averaging operator $\mathsf{A}_{\mathcal{S}}$. -/
theorem isBlockConstant_iff_blockAvg_eq {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (𝒮 : Finpartition (univ : Finset S)) (g : S → ℝ) :
    IsBlockConstant 𝒮 g ↔ blockAvg π 𝒮 g = g := by
  refine ⟨fun hg ↦ funext fun x ↦ ?_, fun heq ↦ isBlockConstant_iff 𝒮 g |>.mpr
    fun B hB x hx y hy ↦ ?_⟩
  · have hB : 𝒮.part x ∈ 𝒮.parts := 𝒮.part_mem.2 (mem_univ x)
    have hprob := condDist_isProbDist (fun y ↦ (hπ y).le)
      (blockMass_pos hπ (𝒮.nonempty_of_mem_parts hB))
    rw [blockAvg_apply]
    have hcongr : stationaryExp (condDist π (𝒮.part x)) g =
        stationaryExp (condDist π (𝒮.part x)) (fun _ ↦ g x) := by
      rw [stationaryExp_def, stationaryExp_def]; refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ 𝒮.part x
      · rw [isBlockConstant_iff 𝒮 g |>.mp hg _ hB y hy x (𝒮.mem_part (mem_univ x))]
      · simp [hy]
    rw [hcongr, stationaryExp_const hprob]
  · rw [← heq]; exact blockAvg_eq_of_mem_same hB g hx hy

/-- Variance $\mathrm{Var}_{\mathcal{S}}(f) := \mathrm{Var}_\pi(\mathsf{A}_{\mathcal{S}} f)$. -/
def restrictedVar (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) : ℝ :=
  stationaryVar π (blockAvg π 𝒮 f)
lemma restrictedVar_def (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    restrictedVar π 𝒮 f = stationaryVar π (blockAvg π 𝒮 f) := by rfl
lemma restrictedVar_nonneg {π : S → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    0 ≤ restrictedVar π 𝒮 f := by rw [restrictedVar_def]; exact stationaryVar_nonneg hπ _
lemma restrictedVar_eq_stationaryVar_of_isBlockConstant {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    {𝒮 : Finpartition (univ : Finset S)} {g : S → ℝ} (hg : IsBlockConstant 𝒮 g) :
    restrictedVar π 𝒮 g = stationaryVar π g := by
  rw [restrictedVar_def, (isBlockConstant_iff_blockAvg_eq hπ 𝒮 g).mp hg]

/-- Pairwise block-mean formula for the restricted variance:
$\mathrm{Var}_{\mathcal{S}}(f) = \frac{1}{2} \sum_{B_1, B_2 \in \mathcal{S}}
\pi(B_1)\pi(B_2)(\mathbb{E}_{\pi_{B_1}}[f] - \mathbb{E}_{\pi_{B_2}}[f])^2$. -/
theorem restrictedVar_eq_half_sum_sq {π : S → ℝ} (hπ_prob : IsProbDist π)
    (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    restrictedVar π 𝒮 f = (1 / 2 : ℝ) * ∑ B₁ ∈ 𝒮.parts, ∑ B₂ ∈ 𝒮.parts,
      blockMass π B₁ * blockMass π B₂ *
        (stationaryExp (condDist π B₁) f - stationaryExp (condDist π B₂) f) ^ 2 := by
  rw [restrictedVar_def, stationaryVar_eq_half_sum_sq hπ_prob]; congr 1
  have hinner (B₁ : Finset S) : ∑ x ∈ B₁, ∑ y : S,
      π x * π y * (blockAvg π 𝒮 f x - blockAvg π 𝒮 f y) ^ 2 =
      ∑ B₂ ∈ 𝒮.parts, ∑ x ∈ B₁, ∑ y ∈ B₂,
        π x * π y * (blockAvg π 𝒮 f x - blockAvg π 𝒮 f y) ^ 2 := by
    rw [sum_comm, sum_finpartition_parts 𝒮]; exact sum_congr rfl fun B₂ _ ↦ sum_comm
  rw [sum_finpartition_parts 𝒮]; refine sum_congr rfl fun B₁ hB₁ ↦ ?_
  rw [hinner B₁]; refine sum_congr rfl fun B₂ hB₂ ↦ ?_
  set c := (stationaryExp (condDist π B₁) f - stationaryExp (condDist π B₂) f) ^ 2
  calc ∑ x ∈ B₁, ∑ y ∈ B₂, π x * π y * (blockAvg π 𝒮 f x - blockAvg π 𝒮 f y) ^ 2
      = ∑ x ∈ B₁, ∑ y ∈ B₂, (π x * π y) * c := sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ by
          rw [blockAvg_eq_of_mem hB₁ f hx, blockAvg_eq_of_mem hB₂ f hy]
    _ = (∑ x ∈ B₁, ∑ y ∈ B₂, π x * π y) * c := by simp_rw [← sum_mul]
    _ = blockMass π B₁ * blockMass π B₂ * c := by
        congr 1; rw [blockMass_def, blockMass_def, sum_mul]
        exact sum_congr rfl fun x _ ↦ (mul_sum B₂ π (π x)).symm

/-- Law of total variance along a partition $\mathcal{S}$:
$\mathrm{Var}_\pi(f) = \sum_{B \in \mathcal{S}} \pi(B)\,\mathrm{Var}_{\pi_B}(f) +
\mathrm{Var}_{\mathcal{S}}(f)$. -/
theorem stationaryVar_eq_sum_cond_add_restrictedVar {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    stationaryVar π f =
      (∑ B ∈ 𝒮.parts, blockMass π B * stationaryVar (condDist π B) f) + restrictedVar π 𝒮 f := by
  set μ := stationaryExp π f
  rw [stationaryVar_def, restrictedVar_def, stationaryVar_def, stationaryExp_blockAvg hπ 𝒮 f,
    sum_finpartition_parts 𝒮, sum_finpartition_parts 𝒮, ← sum_add_distrib]
  refine sum_congr rfl fun B hB ↦ ?_
  have hmass := blockMass_pos hπ (𝒮.nonempty_of_mem_parts hB)
  set mB := stationaryExp (condDist π B) f
  have hcond_eq : blockMass π B * stationaryVar (condDist π B) f =
      ∑ x ∈ B, π x * (f x - mB) ^ 2 := by
    simp only [stationaryVar_def, mB, mul_sum]
    have hrew : ∑ x : S, blockMass π B * (condDist π B x * (f x - mB) ^ 2) =
        ∑ x : S, if x ∈ B then π x * (f x - mB) ^ 2 else 0 := sum_congr rfl fun x _ ↦ by
      rw [← mul_assoc, blockMass_mul_condDist hmass.ne' x]; split_ifs <;> ring
    rw [hrew, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hcross : ∑ x ∈ B, 2 * (mB - μ) * (π x * f x - π x * mB) = 0 := by
    rw [← mul_sum, sum_sub_distrib, sum_block_mul_stationaryExp_condDist hmass f,
      sub_self, mul_zero]
  have havg_block : ∑ x ∈ B, π x * (blockAvg π 𝒮 f x - μ) ^ 2 = ∑ x ∈ B, π x * (mB - μ) ^ 2 :=
    sum_congr rfl fun x hx ↦ by rw [blockAvg_eq_of_mem hB f hx]
  have hsplit : ∑ x ∈ B, π x * (f x - μ) ^ 2 = (∑ x ∈ B, π x * (f x - mB) ^ 2) +
      (∑ x ∈ B, π x * (mB - μ) ^ 2) + ∑ x ∈ B, 2 * (mB - μ) * (π x * f x - π x * mB) := by
    rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun x _ ↦ by ring
  rw [hsplit, hcond_eq, havg_block, hcross, add_zero]

/-- Total-variance monotonicity: $\mathrm{Var}_{\mathcal{S}}(f) \le \mathrm{Var}_\pi(f)$. -/
theorem restrictedVar_le_stationaryVar {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    restrictedVar π 𝒮 f ≤ stationaryVar π f := by
  have hπ_nn : ∀ x, 0 ≤ π x := fun x ↦ (hπ x).le
  rw [stationaryVar_eq_sum_cond_add_restrictedVar hπ 𝒮 f]
  have hnonneg : 0 ≤ ∑ B ∈ 𝒮.parts, blockMass π B * stationaryVar (condDist π B) f :=
    sum_nonneg fun B hB ↦ mul_nonneg (blockMass_nonneg hπ_nn B)
      (stationaryVar_nonneg (condDist_isProbDist hπ_nn
        (blockMass_pos hπ (𝒮.nonempty_of_mem_parts hB))).nonneg f)
  linarith

/-- Partition-restricted Poincaré inequality with constant $C$:
$\mathrm{Var}_{\mathcal{S}}(f) \le C \, \mathcal{E}_P(f, f)$ for all $f : S \to \mathbb{R}$. -/
def IsRestrictedPoincareConstant (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) (C : ℝ) : Prop :=
  ∀ f : S → ℝ, restrictedVar π 𝒮 f ≤ C * dirichletForm P π f
lemma isRestrictedPoincareConstant_def (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) (C : ℝ) : IsRestrictedPoincareConstant P π 𝒮 C =
      ∀ f : S → ℝ, restrictedVar π 𝒮 f ≤ C * dirichletForm P π f := by rfl
@[simp] lemma isRestrictedPoincareConstant_iff (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) (C : ℝ) : IsRestrictedPoincareConstant P π 𝒮 C ↔
      ∀ f : S → ℝ, restrictedVar π 𝒮 f ≤ C * dirichletForm P π f := by rfl

/-- Restricted relaxation time under a partition $\mathcal{S}$:
$\tau_{\mathcal{S}} = \sup_{\mathrm{Var}_{\mathcal{S}}(f) > 0}
\frac{\mathrm{Var}_{\mathcal{S}}(f)}{\mathcal{E}_P(f, f)}$. -/
def restrictedRelaxationTime (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) : ℝ :=
  sSup {r : ℝ | ∃ f : S → ℝ, 0 < restrictedVar π 𝒮 f ∧
    r = restrictedVar π 𝒮 f / dirichletForm P π f}
lemma restrictedRelaxationTime_def (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) :
    restrictedRelaxationTime P π 𝒮 = sSup {r : ℝ | ∃ f : S → ℝ, 0 < restrictedVar π 𝒮 f ∧
      r = restrictedVar π 𝒮 f / dirichletForm P π f} := by rfl
lemma restrictedRelaxationTime_nonneg {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ∀ x y, 0 ≤ P x y) (hπ : ∀ x, 0 ≤ π x) (𝒮 : Finpartition (univ : Finset S)) :
    0 ≤ restrictedRelaxationTime P π 𝒮 := by
  rw [restrictedRelaxationTime_def]
  exact Real.sSup_nonneg fun _ ⟨f, hvar, hr⟩ ↦
    hr ▸ div_nonneg hvar.le (dirichletForm_nonneg hP hπ f)
lemma restrictedRelaxationTime_le_of_isRestrictedPoincareConstant {P : Matrix S S ℝ} {π : S → ℝ}
    {𝒮 : Finpartition (univ : Finset S)} {C : ℝ} (hC : 0 ≤ C)
    (hPoin : IsRestrictedPoincareConstant P π 𝒮 C) : restrictedRelaxationTime P π 𝒮 ≤ C := by
  rw [restrictedRelaxationTime_def]; refine Real.sSup_le ?_ hC; rintro _ ⟨f, _, rfl⟩
  rcases eq_or_ne (dirichletForm P π f) 0 with h0 | hne
  · simp [h0, hC]
  · have hpos : 0 < dirichletForm P π f := by
      by_contra! hle; have := isRestrictedPoincareConstant_iff P π 𝒮 C |>.mp hPoin f; nlinarith
    exact (div_le_iff₀ hpos).mpr (isRestrictedPoincareConstant_iff P π 𝒮 C |>.mp hPoin f)
private lemma restricted_ratio_le_variationalRelaxationTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (𝒮 : Finpartition (univ : Finset S))
    {f : S → ℝ} (hres : 0 < restrictedVar π 𝒮 f) :
    restrictedVar π 𝒮 f / dirichletForm P π f ≤ variationalRelaxationTime P π := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  have hvar := lt_of_lt_of_le hres (restrictedVar_le_stationaryVar hπ 𝒮 f)
  have hdir := dirichletForm_pos_of_isIrreducible hP hIrr hrev hπ_prob hvar
  rw [variationalRelaxationTime_def]
  exact (div_le_div_of_nonneg_right (restrictedVar_le_stationaryVar hπ 𝒮 f) hdir.le).trans
    (le_csSup (bddAbove_variationalRelaxationTime hP hIrr hrev hπ_prob) ⟨f, hvar, rfl⟩)
lemma bddAbove_restrictedRelaxationTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (𝒮 : Finpartition (univ : Finset S)) :
    BddAbove {r : ℝ | ∃ f : S → ℝ, 0 < restrictedVar π 𝒮 f ∧
      r = restrictedVar π 𝒮 f / dirichletForm P π f} :=
  ⟨variationalRelaxationTime P π, fun _ ⟨_, hres, hr⟩ ↦
    hr ▸ restricted_ratio_le_variationalRelaxationTime hP hIrr hrev hπ_prob 𝒮 hres⟩

/-- Comparison $\tau_{\mathcal{S}} \le \tau_{\mathrm{rel}}$ between restricted and standard
relaxation times. -/
theorem restrictedRelaxationTime_le_variationalRelaxationTime {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (𝒮 : Finpartition (univ : Finset S)) :
    restrictedRelaxationTime P π 𝒮 ≤ variationalRelaxationTime P π := by
  rw [restrictedRelaxationTime_def]
  exact Real.sSup_le (fun _ ⟨_, hres, hr⟩ ↦
    hr ▸ restricted_ratio_le_variationalRelaxationTime hP hIrr hrev hπ_prob 𝒮 hres)
    (variationalRelaxationTime_nonneg hP.nonneg hπ_prob.nonneg)

/-- Restricted Poincaré inequality with constant $\tau_{\mathcal{S}}$:
$\mathrm{Var}_{\mathcal{S}}(f) \le \tau_{\mathcal{S}} \, \mathcal{E}_P(f, f)$. -/
theorem restrictedVar_le_restrictedRelaxationTime_mul {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (𝒮 : Finpartition (univ : Finset S)) (f : S → ℝ) :
    restrictedVar π 𝒮 f ≤ restrictedRelaxationTime P π 𝒮 * dirichletForm P π f := by
  have hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  rcases (restrictedVar_nonneg hπ_prob.nonneg 𝒮 f).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (restrictedRelaxationTime_nonneg hP.nonneg hπ_prob.nonneg 𝒮)
      (dirichletForm_nonneg hP.nonneg hπ_prob.nonneg f)
  · have hvar := lt_of_lt_of_le hpos (restrictedVar_le_stationaryVar hπ 𝒮 f)
    have hdir := dirichletForm_pos_of_isIrreducible hP hIrr hrev hπ_prob hvar
    rw [restrictedRelaxationTime_def]
    exact (div_le_iff₀ hdir).mp
      (le_csSup (bddAbove_restrictedRelaxationTime hP hIrr hrev hπ_prob 𝒮) ⟨f, hpos, rfl⟩)
lemma isBlockConstant_bot (f : S → ℝ) : IsBlockConstant (⊥ : Finpartition (univ : Finset S)) f := by
  rw [isBlockConstant_iff]; intro B hB x hx y hy
  rw [Finpartition.mem_bot_iff] at hB; obtain ⟨z, _, rfl⟩ := hB
  rw [mem_singleton.mp hx, mem_singleton.mp hy]

/-- For the singleton partition $\bot$, $\tau_{\bot} = \tau_{\mathrm{rel}}$. -/
theorem restrictedRelaxationTime_bot_eq {P : Matrix S S ℝ} {π : S → ℝ} (hπ : ∀ x, 0 < π x) :
    restrictedRelaxationTime P π ⊥ = variationalRelaxationTime P π := by
  simp only [restrictedRelaxationTime_def, variationalRelaxationTime_def,
    restrictedVar_eq_stationaryVar_of_isBlockConstant hπ (isBlockConstant_bot _)]
end RestrictedPoincare

/-! ### 3. Comparison with the Projection Chain -/

section ProjectionChain
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Stationary block distribution $\overline{\pi}(B) = \pi(B)$ on `𝒮.parts`. -/
def projStationary (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (B : 𝒮.parts) : ℝ :=
  blockMass π B.1
lemma projStationary_def (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) :
    projStationary π 𝒮 = fun B ↦ blockMass π B.1 := by rfl
@[simp] lemma projStationary_apply (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) (B : 𝒮.parts) :
    projStationary π 𝒮 B = blockMass π B.1 := by rfl
lemma projStationary_isProbDist {π : S → ℝ} (hπ : IsProbDist π)
    (𝒮 : Finpartition (univ : Finset S)) : IsProbDist (projStationary π 𝒮) :=
  ⟨fun B ↦ by rw [projStationary_apply]; exact blockMass_nonneg hπ.nonneg B.1,
   by simp only [projStationary_apply]; rw [Finset.sum_coe_sort]; exact sum_blockMass_parts hπ 𝒮⟩

/-- Projection transition matrix $\overline{P}(B_1, B_2) = \sum_{x \in B_1} \pi_{B_1}(x) P(x, B_2)$
on partition blocks `𝒮.parts`. -/
def projMatrix (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) : Matrix 𝒮.parts 𝒮.parts ℝ :=
  Matrix.of fun B₁ B₂ ↦ ∑ x ∈ B₁.1, condDist π B₁.1 x * ∑ y ∈ B₂.1, P x y
lemma projMatrix_def (P : Matrix S S ℝ) (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S)) :
    projMatrix P π 𝒮 =
      Matrix.of fun B₁ B₂ ↦ ∑ x ∈ B₁.1, condDist π B₁.1 x * ∑ y ∈ B₂.1, P x y := by rfl
@[simp] lemma projMatrix_apply (P : Matrix S S ℝ) (π : S → ℝ)
    (𝒮 : Finpartition (univ : Finset S)) (B₁ B₂ : 𝒮.parts) :
    projMatrix P π 𝒮 B₁ B₂ = ∑ x ∈ B₁.1, condDist π B₁.1 x * ∑ y ∈ B₂.1, P x y := by rfl

/-- The projection matrix $\overline{P}$ on `𝒮.parts` is row-stochastic. -/
theorem isStochasticMatrix_projMatrix {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hπ : ∀ x, 0 < π x) (𝒮 : Finpartition (univ : Finset S)) :
    IsStochasticMatrix (projMatrix P π 𝒮) := by
  refine ⟨fun B₁ B₂ ↦ ?_, fun B₁ ↦ ?_⟩
  · rw [projMatrix_apply]
    have hprob := condDist_isProbDist (fun x ↦ (hπ x).le)
      (blockMass_pos hπ (𝒮.nonempty_of_mem_parts B₁.2))
    exact sum_nonneg fun x _ ↦ mul_nonneg (hprob.nonneg x) (sum_nonneg fun y _ ↦ hP.nonneg x y)
  · simp only [projMatrix_apply]; rw [sum_comm]
    have hinner (x : S) : ∑ B₂ : 𝒮.parts, condDist π B₁.1 x * ∑ y ∈ B₂.1, P x y =
        condDist π B₁.1 x := by
      rw [← mul_sum, Finset.sum_coe_sort 𝒮.parts (fun B ↦ ∑ y ∈ B, P x y),
        ← sum_finpartition_parts 𝒮 (fun y ↦ P x y), hP.row_sum x, mul_one]
    simp_rw [hinner]
    have hprob := condDist_isProbDist (fun x ↦ (hπ x).le)
      (blockMass_pos hπ (𝒮.nonempty_of_mem_parts B₁.2))
    rw [sum_subset (subset_univ B₁.1) fun _ _ hx ↦ condDist_of_notMem hx, hprob.sum_eq_one]

/-- Reversibility of the projection chain $(\overline{P}, \overline{\pi})$ induced by a
reversible chain $(P, \pi)$. -/
theorem isReversibleMeasure_projMatrix {P : Matrix S S ℝ} {π : S → ℝ}
    (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) (𝒮 : Finpartition (univ : Finset S)) :
    IsReversibleMeasure (projMatrix P π 𝒮) (projStationary π 𝒮) := by
  intro B₁ B₂
  have hprod (C₁ C₂ : 𝒮.parts) :
      projStationary π 𝒮 C₁ * projMatrix P π 𝒮 C₁ C₂ = ∑ x ∈ C₁.1, ∑ y ∈ C₂.1, π x * P x y := by
    have hm := blockMass_pos hπ (𝒮.nonempty_of_mem_parts C₁.2)
    rw [projStationary_apply, projMatrix_apply, mul_sum]; refine sum_congr rfl fun x hx ↦ ?_
    rw [← mul_assoc, blockMass_mul_condDist_of_mem hm.ne' hx, mul_sum]
  rw [hprod B₁ B₂, hprod B₂ B₁, sum_comm]
  exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ hrev x y

/-- Lift a block-level function $\varphi : \mathcal{S}.\mathrm{parts} \to \mathbb{R}$ to a
block-constant observable on $S$. -/
def liftBlockFun (𝒮 : Finpartition (univ : Finset S)) (φ : 𝒮.parts → ℝ) (x : S) : ℝ :=
  φ ⟨𝒮.part x, 𝒮.part_mem.2 (mem_univ x)⟩
lemma liftBlockFun_def (𝒮 : Finpartition (univ : Finset S)) (φ : 𝒮.parts → ℝ) :
    liftBlockFun 𝒮 φ = fun x ↦ φ ⟨𝒮.part x, 𝒮.part_mem.2 (mem_univ x)⟩ := by rfl
@[simp] lemma liftBlockFun_apply (𝒮 : Finpartition (univ : Finset S)) (φ : 𝒮.parts → ℝ) (x : S) :
    liftBlockFun 𝒮 φ x = φ ⟨𝒮.part x, 𝒮.part_mem.2 (mem_univ x)⟩ := by rfl
lemma liftBlockFun_apply_of_mem {𝒮 : Finpartition (univ : Finset S)} {B : Finset S}
    (hB : B ∈ 𝒮.parts) (φ : 𝒮.parts → ℝ) {x : S} (hx : x ∈ B) :
    liftBlockFun 𝒮 φ x = φ ⟨B, hB⟩ := by
  rw [liftBlockFun_apply]; congr 1; exact Subtype.ext (𝒮.part_eq_of_mem hB hx)
lemma isBlockConstant_liftBlockFun (𝒮 : Finpartition (univ : Finset S)) (φ : 𝒮.parts → ℝ) :
    IsBlockConstant 𝒮 (liftBlockFun 𝒮 φ) :=
  isBlockConstant_iff 𝒮 _ |>.mpr fun _ hB _ hx _ hy ↦ by
    rw [liftBlockFun_apply_of_mem hB φ hx, liftBlockFun_apply_of_mem hB φ hy]
lemma stationaryExp_liftBlockFun (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S))
    (φ : 𝒮.parts → ℝ) :
    stationaryExp π (liftBlockFun 𝒮 φ) = stationaryExp (projStationary π 𝒮) φ := by
  simp only [stationaryExp_def, projStationary_apply, blockMass_def, sum_finpartition_parts 𝒮]
  rw [← Finset.sum_coe_sort 𝒮.parts (fun B ↦ ∑ x ∈ B, π x * liftBlockFun 𝒮 φ x)]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [sum_mul]; exact sum_congr rfl fun x hx ↦ by rw [liftBlockFun_apply_of_mem B.2 φ hx]
lemma stationaryVar_liftBlockFun (π : S → ℝ) (𝒮 : Finpartition (univ : Finset S))
    (φ : 𝒮.parts → ℝ) :
    stationaryVar π (liftBlockFun 𝒮 φ) = stationaryVar (projStationary π 𝒮) φ := by
  simp only [stationaryVar_def, stationaryExp_liftBlockFun, projStationary_apply, blockMass_def,
    sum_finpartition_parts 𝒮]
  rw [← Finset.sum_coe_sort 𝒮.parts (fun B ↦ ∑ x ∈ B, π x * (liftBlockFun 𝒮 φ x - _) ^ 2)]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [sum_mul]; exact sum_congr rfl fun x hx ↦ by rw [liftBlockFun_apply_of_mem B.2 φ hx]

/-- Dirichlet form identity for lifted block functions:
$\mathcal{E}_{\overline{P}}(\varphi, \varphi) = \mathcal{E}_P(\tilde{\varphi}, \tilde{\varphi})$. -/
theorem dirichletForm_projMatrix_eq (P : Matrix S S ℝ) {π : S → ℝ} (hπ : ∀ x, 0 < π x)
    (𝒮 : Finpartition (univ : Finset S)) (φ : 𝒮.parts → ℝ) :
    dirichletForm (projMatrix P π 𝒮) (projStationary π 𝒮) φ =
      dirichletForm P π (liftBlockFun 𝒮 φ) := by
  have hL : ∑ B₁ : 𝒮.parts, ∑ B₂ : 𝒮.parts,
      projStationary π 𝒮 B₁ * projMatrix P π 𝒮 B₁ B₂ * (φ B₁ - φ B₂) ^ 2 =
      ∑ B₁ : 𝒮.parts, ∑ B₂ : 𝒮.parts, ∑ x ∈ B₁.1, ∑ y ∈ B₂.1,
        π x * P x y * (liftBlockFun 𝒮 φ x - liftBlockFun 𝒮 φ y) ^ 2 := by
    refine sum_congr rfl fun B₁ _ ↦ sum_congr rfl fun B₂ _ ↦ ?_
    have hm₁ := blockMass_pos hπ (𝒮.nonempty_of_mem_parts B₁.2)
    rw [projStationary_apply, projMatrix_apply, mul_sum, sum_mul]
    refine sum_congr rfl fun x hx ↦ ?_
    calc (blockMass π B₁.1 * (condDist π B₁.1 x * ∑ y ∈ B₂.1, P x y)) * (φ B₁ - φ B₂) ^ 2
        = (blockMass π B₁.1 * condDist π B₁.1 x) *
            (∑ y ∈ B₂.1, P x y) * (φ B₁ - φ B₂) ^ 2 := by ring
      _ = ∑ y ∈ B₂.1, π x * P x y * (φ B₁ - φ B₂) ^ 2 := by
          rw [blockMass_mul_condDist_of_mem hm₁.ne' hx, mul_sum, sum_mul]
      _ = ∑ y ∈ B₂.1, π x * P x y * (liftBlockFun 𝒮 φ x - liftBlockFun 𝒮 φ y) ^ 2 :=
          sum_congr rfl fun y hy ↦ by
            rw [liftBlockFun_apply_of_mem B₁.2 φ hx, liftBlockFun_apply_of_mem B₂.2 φ hy]
  have hR : ∑ x : S, ∑ y : S, π x * P x y * (liftBlockFun 𝒮 φ x - liftBlockFun 𝒮 φ y) ^ 2 =
      ∑ B₁ : 𝒮.parts, ∑ B₂ : 𝒮.parts, ∑ x ∈ B₁.1, ∑ y ∈ B₂.1,
        π x * P x y * (liftBlockFun 𝒮 φ x - liftBlockFun 𝒮 φ y) ^ 2 := by
    rw [sum_finpartition_parts 𝒮,
      ← Finset.sum_coe_sort 𝒮.parts (fun B₁ ↦ ∑ x ∈ B₁, ∑ y : S,
        π x * P x y * (liftBlockFun 𝒮 φ x - liftBlockFun 𝒮 φ y) ^ 2)]
    refine sum_congr rfl fun B₁ _ ↦ ?_
    rw [sum_comm, sum_finpartition_parts 𝒮,
      ← Finset.sum_coe_sort 𝒮.parts (fun B₂ ↦ ∑ y ∈ B₂, ∑ x ∈ B₁.1,
        π x * P x y * (liftBlockFun 𝒮 φ x - liftBlockFun 𝒮 φ y) ^ 2)]
    exact sum_congr rfl fun B₂ _ ↦ sum_comm
  rw [dirichletForm_def, dirichletForm_def, hL, hR]

/-- Variational relaxation time of the projection chain is bounded above by the restricted
relaxation time: $\tau_{\mathrm{proj}(\mathcal{S})} \le \tau_{\mathcal{S}}$. -/
theorem variationalRelaxationTime_projMatrix_le {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (𝒮 : Finpartition (univ : Finset S)) :
    variationalRelaxationTime (projMatrix P π 𝒮) (projStationary π 𝒮) ≤
      restrictedRelaxationTime P π 𝒮 := by
  have hπ : ∀ x, 0 < π x :=
    hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
  rw [variationalRelaxationTime_def]
  refine Real.sSup_le ?_ (restrictedRelaxationTime_nonneg hP.nonneg hπ_prob.nonneg 𝒮)
  rintro _ ⟨φ, hφ_var, rfl⟩
  let g := liftBlockFun 𝒮 φ
  have hg_var : 0 < restrictedVar π 𝒮 g := by
    rw [restrictedVar_eq_stationaryVar_of_isBlockConstant hπ (isBlockConstant_liftBlockFun 𝒮 φ),
      stationaryVar_liftBlockFun]; exact hφ_var
  rw [← stationaryVar_liftBlockFun π 𝒮 φ,
    ← restrictedVar_eq_stationaryVar_of_isBlockConstant hπ (isBlockConstant_liftBlockFun 𝒮 φ),
    dirichletForm_projMatrix_eq P hπ 𝒮 φ, restrictedRelaxationTime_def]
  exact le_csSup (bddAbove_restrictedRelaxationTime hP hIrr hrev hπ_prob 𝒮) ⟨g, hg_var, rfl⟩

end ProjectionChain
end Papers.arxiv_2608_26599
