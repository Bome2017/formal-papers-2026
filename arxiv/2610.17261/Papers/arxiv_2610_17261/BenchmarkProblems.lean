module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Kocvara, "Failure Modes of
   Interior-Point SDP Solvers on Moment--SOS Hierarchies", arXiv:2610.17261,
   https://arxiv.org/abs/2610.17261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SumOfSquares.BaldiKocvaraConjecture
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2610_17261.MomentSosHierarchy

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Benchmark Polynomial Optimization Problems, CQ Failures, and Asymptotic Rates

This module formalizes the three benchmark polynomial optimization problems analyzed in
`coap.tex` (Sections 2.3–2.5, , ,
), all of which have global optimal value `f* = 0` and violate standard sufficient
conditions for finite convergence of the Lasserre moment--SOS hierarchy:

1. **Problem 1**: Stengle's univariate
   POP `min (1 - x^2)` subject to `(1 - x^2)^3 ≥ 0` on `[-1, 1]`, failure of LICQ at the optimal
   points `x = ±1`, Henrion's closed-form value `f_ω = -1 / (ω (ω - 2))`, explicit SOS
   certificates at orders `ω = 3, 4`, exact order-`3` tightness via a 3-atom moment functional,
   and asymptotic `O(ω⁻²)` decay.
2. **Problem 2**: Bivariate POP
   `min (1 - x₁^2)(1 - x₂^2)` on `[-1, 1]^2`, LICQ and vanishing KKT multipliers (failure of
   strict complementarity) at the corners `|x₁| = |x₂| = 1`, the Baldi--Kočvara conjectured
   relaxation formula, strict negativity for `ω ≥ 3`, and asymptotic `O(ω⁻⁴)` decay.
3. **Problem 3**: Cuspidal POP
   `min x₁` subject to `x₁^3 - x₂^2 ≥ 0` and `1 - x₁^2 - x₂^2 ≥ 0`, unique global minimizer at
   `x = (0, 0)`, failure of LICQ at `(0, 0)`, the Baldi--Kočvara conjectured relaxation formula
   `f_ω = -1 / ((2ω - 3)(2ω - 1))`, strict negativity for `ω ≥ 2`, and asymptotic `O(ω⁻²)` decay.

## Source correspondence

Corresponds to `coap.tex` (Sections 2.3–2.5, lines 244–473):
- , , : `problem1Pop` through
  `tendsto_problem1HenrionValue_asymptotic`.
- , , : `problem2Pop` through
  `tendsto_problem2ConjecturedValue_asymptotic`.
- , , : `problem3Pop` through
  `tendsto_problem3ConjecturedValue_asymptotic`.

## Formalization Notes

None.
-/

public section

open Filter MvPolynomial Set
open scoped Topology

namespace Papers.arxiv_2610_17261

/-! ### Private Calculus, Polynomial, and Asymptotic Helpers -/

private lemma hasFDerivAt_coord_pow {n : ℕ} (i : Fin n) (x : Fin n → ℝ) (k : ℕ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ y i ^ k)
      (((k : ℝ) * x i ^ (k - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) x := by
  have hp : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).hasFDerivAt
  simpa [nsmul_eq_mul] using hp.pow k

private lemma hasFDerivAt_one_sub_sq {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ 1 - y i ^ 2)
      ((-2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i) x := by
  convert (hasFDerivAt_const (1 : ℝ) x).sub (hasFDerivAt_coord_pow i x 2) using 1
  ext v; simp [smul_apply, ContinuousLinearMap.proj_apply]

private lemma isBoundedDegreeSOS_const_sq_mul {σ : Type*} {d : ℕ} (c : ℝ)
    {h : MvPolynomial σ ℝ} (hh : h.totalDegree ≤ d) :
    Optimization.SumOfSquares.IsBoundedDegreeSOS d ((C c * h) ^ 2) :=
  Optimization.SumOfSquares.isBoundedDegreeSOS_sq
    ((MvPolynomial.totalDegree_mul _ _).trans (by simpa using hh))

private lemma isSumSq_sq {σ : Type*} (p : MvPolynomial σ ℝ) : IsSumSq (p ^ 2) :=
  (Optimization.SumOfSquares.isBoundedDegreeSOS_sq (d := p.totalDegree) le_rfl).isSumSq

private lemma totalDegree_C_mul_X_pow_le {σ : Type*} (c : ℝ) (i : σ) (n : ℕ) :
    (C c * (X i : MvPolynomial σ ℝ) ^ n).totalDegree ≤ n :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private lemma abs_le_one_iff_sq_le_one {a : ℝ} : |a| ≤ 1 ↔ 0 ≤ 1 - a ^ 2 := by
  rw [abs_le]
  exact ⟨fun ⟨hl, hu⟩ ↦ by nlinarith, fun h ↦ ⟨by nlinarith, by nlinarith⟩⟩

private lemma zero_le_of_zero_le_cube {a : ℝ} (ha : 0 ≤ a ^ 3) : 0 ≤ a := by
  by_contra hlt; push Not at hlt
  have hcube : a ^ 3 < 0 := by
    rw [show a ^ 3 = a ^ 2 * a by ring]; exact mul_neg_of_pos_of_neg (sq_pos_of_neg hlt) hlt
  linarith

private lemma optValue_eq_zero_of_isArchimedean {σ ι : Type*}
    (P : PopProblem σ ι) (hArch : P.quadraticModule.IsArchimedeanQuadraticModule)
    (hne : P.feasibleSet.Nonempty)
    (hnonneg : ∀ x ∈ P.feasibleSet, 0 ≤ MvPolynomial.eval x P.obj)
    {x0 : σ → ℝ} (hx0 : x0 ∈ P.feasibleSet) (heval0 : MvPolynomial.eval x0 P.obj = 0) :
    P.optValue = 0 := by
  have hcomp : IsCompact P.feasibleSet := by
    have hc := hArch.isCompact_basicClosedSet
    rwa [PopProblem.quadraticModule_def, MvPolynomial.basicClosedSet_quadraticModuleClosure] at hc
  obtain ⟨hbdd, -, -, -, -⟩ := P.exists_isMinOn_of_isCompact hne hcomp
  exact le_antisymm (by linarith [P.optValue_le_eval hbdd hx0])
    (P.le_optValue_of_forall_le hne hnonneg)

private lemma tendsto_const_div_nat_of_bound {f : ℕ → ℝ} {L C : ℝ} (hC : 0 < C) (N₀ : ℕ)
    (hbound : ∀ ω : ℕ, N₀ ≤ ω → |f ω - L| ≤ C / (ω : ℝ)) :
    Tendsto f atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max (max N₀ 1) (Nat.ceil (C / ε) + 1), fun ω hω ↦ ?_⟩
  have hN0 : N₀ ≤ ω := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hω
  have hω1 : (1 : ℝ) ≤ (ω : ℝ) := by
    exact_mod_cast (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hω)
  have hωN : (Nat.ceil (C / ε) + 1 : ℝ) ≤ (ω : ℝ) := by
    exact_mod_cast (le_trans (le_max_right _ _) hω)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hbound ω hN0) ?_
  rw [div_lt_iff₀ (by linarith)]
  have hceil : C / ε ≤ (Nat.ceil (C / ε) : ℝ) := Nat.le_ceil _
  calc
    C = ε * (C / ε) := by field_simp [ne_of_gt hε]
    _ < ε * (ω : ℝ) := mul_lt_mul_of_pos_left (by linarith) hε

/-! ### 1. Problem 1: Stengle's Univariate POP -/

section Problem1

/-- Problem 1: univariate POP `min (1 - x^2)` subject to `(1 - x^2)^3 ≥ 0`. -/
@[expose] noncomputable def problem1Pop : PopProblem (Fin 1) (Fin 1) where
  obj := (1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2
  ineqCon _ := ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) ^ 3

@[simp] theorem problem1Pop_obj : problem1Pop.obj = (1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2 := rfl

@[simp] theorem problem1Pop_ineqCon (i : Fin 1) :
    problem1Pop.ineqCon i = ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) ^ 3 := rfl

/-- The feasible set of Problem 1 is the closed interval `[-1, 1]`. -/
theorem mem_problem1Pop_feasibleSet_iff (x : Fin 1 → ℝ) :
    x ∈ problem1Pop.feasibleSet ↔ |x 0| ≤ 1 := by
  rw [PopProblem.mem_feasibleSet_iff]
  simp only [problem1Pop_ineqCon, map_pow, map_sub, map_one, eval_X, Fin.forall_fin_one]
  exact ⟨fun h ↦ abs_le_one_iff_sq_le_one.mpr (zero_le_of_zero_le_cube h),
    fun hx ↦ pow_nonneg (abs_le_one_iff_sq_le_one.mp hx) 3⟩

theorem problem1Pop_feasibleSet_nonempty : problem1Pop.feasibleSet.Nonempty :=
  ⟨0, (mem_problem1Pop_feasibleSet_iff 0).mpr (by simp)⟩

/-- The quadratic module generated by `(1 - x^2)^3` is Archimedean via the identity
`2 - x^2 = 2 (x^3 - (3/2) x)^2 + (1/2) x^2 + 2 (1 - x^2)^3`. -/
theorem problem1Pop_isArchimedean :
    problem1Pop.quadraticModule.IsArchimedeanQuadraticModule := by
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq]
  refine ⟨problem1Pop.isQuadraticModule_quadraticModule, fun i ↦ ⟨2, ?_⟩⟩
  fin_cases i
  change ((2 : ℕ) : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2 ∈ problem1Pop.quadraticModule
  have hM := problem1Pop.isQuadraticModule_quadraticModule
  have hg : ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) ^ 3 ∈ problem1Pop.quadraticModule :=
    AddSubmonoid.subset_quadraticModuleClosure _ ⟨0, rfl⟩
  have hid : ((2 : ℕ) : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2 =
      (C (Real.sqrt 2) * (X 0 ^ 3 - C (3 / 2 : ℝ) * X 0)) ^ 2 +
        (C (1 / Real.sqrt 2) * X 0) ^ 2 +
        (C (Real.sqrt 2)) ^ 2 * ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) ^ 3 := by
    apply MvPolynomial.funext; intro x
    simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_C, eval_X, Nat.cast_ofNat,
      eval_ofNat]
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  rw [hid]
  exact problem1Pop.quadraticModule.add_mem
    (problem1Pop.quadraticModule.add_mem (hM.mem_of_isSumSq (isSumSq_sq _))
      (hM.mem_of_isSumSq (isSumSq_sq _)))
    (hM.isSumSq_mul_mem (isSumSq_sq _) hg)

/-- The objective of Problem 1 vanishes at `x = ±1`. -/
theorem problem1Pop_eval_eq_zero_of_abs_eq_one {x : Fin 1 → ℝ} (hx : |x 0| = 1) :
    MvPolynomial.eval x problem1Pop.obj = 0 := by
  simp [problem1Pop_obj, show x 0 ^ 2 = 1 by nlinarith [sq_abs (x 0)]]

/-- The global minimum of Problem 1 is `f* = 0`. -/
theorem problem1Pop_optValue : problem1Pop.optValue = 0 := by
  refine optValue_eq_zero_of_isArchimedean problem1Pop problem1Pop_isArchimedean
    problem1Pop_feasibleSet_nonempty (fun x hx ↦ ?_) (x0 := fun _ ↦ 1)
    ((mem_problem1Pop_feasibleSet_iff _).mpr (by simp))
    (problem1Pop_eval_eq_zero_of_abs_eq_one (by simp))
  simpa [problem1Pop_obj] using
    abs_le_one_iff_sq_le_one.mp ((mem_problem1Pop_feasibleSet_iff x).mp hx)

/-- LICQ fails at the global minimizers `x = ±1` of Problem 1 because `∇((1 - x^2)^3) = 0`. -/
theorem not_problem1Pop_hasLICQ {x : Fin 1 → ℝ} (hx : |x 0| = 1) :
    ¬ problem1Pop.toNonlinearProgram.HasLICQ x := by
  have hxsq : x 0 ^ 2 = 1 := by nlinarith [sq_abs (x 0)]
  have hact : problem1Pop.toNonlinearProgram.ineqCon 0 x = 0 := by simp [problem1Pop_ineqCon, hxsq]
  have hderiv : fderiv ℝ (problem1Pop.toNonlinearProgram.ineqCon 0) x = 0 := by
    have hg : problem1Pop.toNonlinearProgram.ineqCon 0 =
        fun y : Fin 1 → ℝ ↦ (1 - y 0 ^ 2) ^ 3 := by ext y; simp [problem1Pop_ineqCon]
    rw [hg, ((hasFDerivAt_one_sub_sq (0 : Fin 1) x).pow 3).fderiv]; simp [hxsq]
  intro hlicq; rw [Optimization.NonlinearProgram.hasLICQ_iff] at hlicq
  exact hlicq.ne_zero (Sum.inr ⟨(0 : Fin 1), hact⟩) (by simpa using hderiv)

/-- Henrion's closed-form formula `f_ω = -1 / (ω (ω - 2))` for the order-`ω`
moment--SOS relaxation of Problem 1. -/
@[expose] noncomputable def problem1HenrionValue (ω : ℕ) : ℝ := -(1 : ℝ) / ((ω : ℝ) * ((ω : ℝ) - 2))

theorem problem1HenrionValue_def (ω : ℕ) :
    problem1HenrionValue ω = -(1 : ℝ) / ((ω : ℝ) * ((ω : ℝ) - 2)) := rfl

private lemma problem1Pop_ineqCon_polyHalfDegree (i : Fin 1) :
    Optimization.SumOfSquares.polyHalfDegree (problem1Pop.ineqCon i) ≤ 3 := by
  refine Optimization.SumOfSquares.polyHalfDegree_le_iff.mpr ?_
  rw [problem1Pop_ineqCon]
  refine (MvPolynomial.totalDegree_pow _ 3).trans ?_
  have hdeg : ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_sub _ _).trans (by simp)
  omega

/-- Exact order-3 SOS certificate for Problem 1 (`f_3 = -1/3`) via
`(1 - x^2) + 1/3 = (1/3) x^2 (3 - 2x^2)^2 + (4/3) (1 - x^2)^3`. -/
theorem problem1Pop_isSosBound_three :
    problem1Pop.IsSosBound 3 (problem1HenrionValue 3) := by
  let h0 : MvPolynomial (Fin 1) ℝ := X 0 * (C 3 - C 2 * X 0 ^ 2)
  refine ⟨(C (1 / Real.sqrt 3) * h0) ^ 2, fun _ ↦ (C (2 / Real.sqrt 3)) ^ 2, ?_, fun i ↦ ?_, ?_⟩
  · refine isBoundedDegreeSOS_const_sq_mul _ ?_; dsimp [h0]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hdeg1 : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 1 := by simp
    have hdeg2 : (C (3 : ℝ) - C (2 : ℝ) * X (0 : Fin 1) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_C_mul_X_pow_le 2 0 2))
    omega
  · simp only [problem1Pop_ineqCon_polyHalfDegree i, ↓reduceIte]
    exact Optimization.SumOfSquares.isBoundedDegreeSOS_sq (by simp)
  · have hval : problem1HenrionValue 3 = -(1 / 3 : ℝ) := by rw [problem1HenrionValue_def]; norm_num
    rw [hval, problem1Pop_obj, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      problem1Pop_ineqCon]
    apply MvPolynomial.funext; intro x
    simp only [h0, map_sub, map_add, map_mul, map_pow, map_one, eval_C, eval_X]
    rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

/-- Exact order-4 SOS certificate for Problem 1 (`f_4 = -1/8`) via
`(1 - x^2) + 1/8 = (1/8) (3 - 12x^2 + 8x^4)^2 + 8 x^2 (1 - x^2)^3`. -/
theorem problem1Pop_isSosBound_four :
    problem1Pop.IsSosBound 4 (problem1HenrionValue 4) := by
  let h0 : MvPolynomial (Fin 1) ℝ := C 3 - C 12 * X 0 ^ 2 + C 8 * X 0 ^ 4
  refine ⟨(C (1 / Real.sqrt 8) * h0) ^ 2, fun _ ↦ (C (Real.sqrt 8) * X 0) ^ 2, ?_, fun i ↦ ?_, ?_⟩
  · refine isBoundedDegreeSOS_const_sq_mul _ ?_; dsimp [h0]
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    have hdeg1 : (C (3 : ℝ) - C (12 : ℝ) * X (0 : Fin 1) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp) (totalDegree_C_mul_X_pow_le 12 0 2))
    have hdeg2 : (C (8 : ℝ) * X (0 : Fin 1) ^ 4).totalDegree ≤ 4 :=
      totalDegree_C_mul_X_pow_le 8 0 4
    omega
  · have h3 := problem1Pop_ineqCon_polyHalfDegree i
    have hle : Optimization.SumOfSquares.polyHalfDegree (problem1Pop.ineqCon i) ≤ 4 := by omega
    simp only [hle, ↓reduceIte]; rw [problem1Pop_ineqCon] at h3 ⊢
    refine Optimization.SumOfSquares.isBoundedDegreeSOS_sq ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]; omega
  · have hval : problem1HenrionValue 4 = -(1 / 8 : ℝ) := by rw [problem1HenrionValue_def]; norm_num
    rw [hval, problem1Pop_obj, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      problem1Pop_ineqCon]
    apply MvPolynomial.funext; intro x
    simp only [h0, map_sub, map_add, map_mul, map_pow, map_one, eval_C, eval_X]
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring

private lemma eq_zero_of_boundedDegreeIndex_zero
    (α : Optimization.SumOfSquares.BoundedDegreeIndex (Fin 1) 0) : α.1 = 0 :=
  Finsupp.ext fun k ↦ by
    fin_cases k
    have hle := Finsupp.single_le_sum (f := α.1) (g := fun _ e ↦ e)
      (fun _ _ ↦ Nat.zero_le _) (0 : Fin 1)
    rw [Finsupp.sum_single_index rfl] at hle
    have h0 : α.1.sum (fun _ e ↦ e) ≤ 0 := α.2
    change α.1 0 = 0; omega

/-- Exact order-3 relaxation tightness `f_3^{sos} = f_3^{mom} = -1/3` for Problem 1, witnessed by
the 3-atom moment functional `L₃ p = (1/9) p(0) + (4/9) p(√(3/2)) + (4/9) p(-√(3/2))`. -/
theorem problem1Pop_relaxation_three_eq :
    problem1Pop.sosOptValue 3 = problem1HenrionValue 3 ∧
      problem1Pop.momentOptValue 3 = problem1HenrionValue 3 := by
  let x0 : Fin 1 → ℝ := 0
  let xp : Fin 1 → ℝ := fun _ ↦ Real.sqrt (3 / 2)
  let xm : Fin 1 → ℝ := fun _ ↦ -Real.sqrt (3 / 2)
  let L3 : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ :=
    (1 / 9 : ℝ) • (MvPolynomial.aeval x0).toLinearMap +
      (4 / 9 : ℝ) • (MvPolynomial.aeval xp).toLinearMap +
      (4 / 9 : ℝ) • (MvPolynomial.aeval xm).toLinearMap
  have hsq : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hL3_one : L3 1 = 1 := by
    simp only [L3, LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, map_one,
      smul_eq_mul]; norm_num
  have hM3 : (Optimization.SumOfSquares.momentMatrix 3 L3).PosSemidef := by
    dsimp [L3]
    rw [Optimization.SumOfSquares.momentMatrix_add, Optimization.SumOfSquares.momentMatrix_add,
      Optimization.SumOfSquares.momentMatrix_smul, Optimization.SumOfSquares.momentMatrix_smul,
      Optimization.SumOfSquares.momentMatrix_smul]
    exact (((Optimization.SumOfSquares.posSemidef_momentMatrix_eval 3 x0).smul
          (show (0 : ℝ) ≤ 1 / 9 by norm_num)).add
        ((Optimization.SumOfSquares.posSemidef_momentMatrix_eval 3 xp).smul
          (show (0 : ℝ) ≤ 4 / 9 by norm_num))).add
      ((Optimization.SumOfSquares.posSemidef_momentMatrix_eval 3 xm).smul
        (show (0 : ℝ) ≤ 4 / 9 by norm_num))
  have hLoc3 : ∀ i : Fin 1,
      Optimization.SumOfSquares.polyHalfDegree (problem1Pop.ineqCon i) ≤ 3 →
        (Optimization.SumOfSquares.localizingMatrix
          (3 - Optimization.SumOfSquares.polyHalfDegree (problem1Pop.ineqCon i))
          (problem1Pop.ineqCon i) L3).PosSemidef := by
    intro i _
    have hdeg : Optimization.SumOfSquares.polyHalfDegree (problem1Pop.ineqCon i) = 3 := by
      refine le_antisymm (problem1Pop_ineqCon_polyHalfDegree i) ?_
      rw [Optimization.SumOfSquares.polyHalfDegree_def, problem1Pop_ineqCon]
      have htd : 6 ≤ (((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) ^ 3).totalDegree := by
        have hexp : ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) ^ 3 =
            C 1 - C 3 * monomial (Finsupp.single (0 : Fin 1) 2) 1 +
              C 3 * monomial (Finsupp.single (0 : Fin 1) 4) 1 -
              monomial (Finsupp.single (0 : Fin 1) 6) 1 := by
          apply MvPolynomial.funext; intro x
          simp only [map_sub, map_add, map_mul, map_pow, map_one, eval_C, eval_X, eval_monomial,
            Finsupp.prod_single_index, pow_zero, one_mul]; ring
        have hcoeff : (((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) ^ 3).coeff
            (Finsupp.single (0 : Fin 1) 6) ≠ 0 := by
          rw [hexp, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            MvPolynomial.coeff_sub, MvPolynomial.coeff_C, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
            MvPolynomial.coeff_monomial]
          simp [Finsupp.ext_iff]
        simpa using MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
      omega
    rw [hdeg, Nat.sub_self]
    have hzero : Optimization.SumOfSquares.localizingMatrix 0 (problem1Pop.ineqCon i) L3 = 0 := by
      ext α β
      rw [Optimization.SumOfSquares.localizingMatrix_apply,
        eq_zero_of_boundedDegreeIndex_zero α, eq_zero_of_boundedDegreeIndex_zero β, add_zero,
        MvPolynomial.monomial_zero', map_one, mul_one, Matrix.zero_apply]
      simp only [L3, problem1Pop_ineqCon, LinearMap.add_apply, LinearMap.smul_apply,
        AlgHom.toLinearMap_apply, map_pow, map_sub, map_one, aeval_X, smul_eq_mul, x0, xp, xm,
        Pi.zero_apply, neg_sq, hsq]; norm_num
    rw [hzero]; exact Matrix.PosSemidef.zero
  have hL3_obj : L3 problem1Pop.obj = problem1HenrionValue 3 := by
    rw [problem1HenrionValue_def]
    simp only [L3, problem1Pop_obj, LinearMap.add_apply, LinearMap.smul_apply,
      AlgHom.toLinearMap_apply, map_sub, map_one, map_pow, aeval_X, smul_eq_mul, x0, xp, xm,
      Pi.zero_apply, neg_sq, hsq]; norm_num
  have hfeas := problem1Pop_feasibleSet_nonempty
  have hsos3 := problem1Pop_isSosBound_three
  have h1 := problem1Pop.le_sosOptValue (problem1Pop.bddAbove_sosBoundSet 3 hfeas) hsos3
  have h2 := problem1Pop.sosOptValue_le_momentOptValue 3 ⟨_, hsos3⟩
    (problem1Pop.momentValueSet_nonempty 3 hfeas)
  have h3 := problem1Pop.momentOptValue_le_apply
    (problem1Pop.bddBelow_momentValueSet_of_sosBound hsos3) ⟨hL3_one, hM3, hLoc3⟩
  refine ⟨?_, ?_⟩ <;> linarith

/-- Asymptotic `O(ω⁻²)` decay of Henrion's relaxation value for Problem 1:
`ω^2 |f_ω| → 1` as `ω → ∞`. -/
theorem tendsto_problem1HenrionValue_asymptotic :
    Tendsto (fun ω : ℕ ↦ (ω : ℝ) ^ 2 * |problem1HenrionValue ω|) atTop (nhds 1) := by
  refine tendsto_const_div_nat_of_bound (C := 6) (by norm_num) 3 fun ω hω ↦ ?_
  have hω3 : (3 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω
  have hωpos : (0 : ℝ) < (ω : ℝ) := by linarith
  have hω2pos : (0 : ℝ) < (ω : ℝ) - 2 := by linarith
  have hneg : problem1HenrionValue ω < 0 := by
    rw [problem1HenrionValue_def]; exact div_neg_of_neg_of_pos (by norm_num) (mul_pos hωpos hω2pos)
  rw [abs_of_neg hneg, problem1HenrionValue_def]
  have hdiff : (ω : ℝ) ^ 2 * -(-(1 : ℝ) / ((ω : ℝ) * ((ω : ℝ) - 2))) - 1 =
      2 / ((ω : ℝ) - 2) := by
    have hD : (ω : ℝ) * ((ω : ℝ) - 2) ≠ 0 := ne_of_gt (mul_pos hωpos hω2pos)
    rw [neg_div, neg_neg, mul_one_div, div_sub_one hD, div_eq_div_iff hD (ne_of_gt hω2pos)]; ring
  rw [hdiff, abs_of_pos (div_pos (by norm_num) hω2pos), div_le_div_iff₀ hω2pos hωpos]; linarith

end Problem1

/-! ### 2. Problem 2: Bivariate Box POP and Strict Complementarity Failure -/

section Problem2

/-- Problem 2: bivariate POP `min (1 - x₁^2)(1 - x₂^2)` subject to
`1 - x₁^2 ≥ 0` and `1 - x₂^2 ≥ 0`. -/
@[expose] noncomputable def problem2Pop : PopProblem (Fin 2) (Fin 2) where
  obj := ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2) * ((1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2)
  ineqCon := ![(1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2, (1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2]

@[simp] theorem problem2Pop_obj :
    problem2Pop.obj =
      ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2) * ((1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2) := rfl

@[simp] theorem problem2Pop_ineqCon_zero :
    problem2Pop.ineqCon 0 = (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 := rfl

@[simp] theorem problem2Pop_ineqCon_one :
    problem2Pop.ineqCon 1 = (1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2 := rfl

/-- The feasible set of Problem 2 is the square `[-1, 1]^2`. -/
theorem mem_problem2Pop_feasibleSet_iff (x : Fin 2 → ℝ) :
    x ∈ problem2Pop.feasibleSet ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 := by
  rw [PopProblem.mem_feasibleSet_iff, Fin.forall_fin_two]
  simp only [problem2Pop_ineqCon_zero, problem2Pop_ineqCon_one, map_sub, map_one, map_pow, eval_X,
    ← abs_le_one_iff_sq_le_one]

theorem problem2Pop_feasibleSet_nonempty : problem2Pop.feasibleSet.Nonempty :=
  ⟨0, (mem_problem2Pop_feasibleSet_iff 0).mpr (by simp)⟩

/-- The quadratic module of Problem 2 is Archimedean because `1 - xᵢ^2` are generators. -/
theorem problem2Pop_isArchimedean :
    problem2Pop.quadraticModule.IsArchimedeanQuadraticModule := by
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq]
  refine ⟨problem2Pop.isQuadraticModule_quadraticModule, fun i ↦ ⟨1, ?_⟩⟩
  fin_cases i <;> simp only [Nat.cast_one]
  · change (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 ∈ problem2Pop.quadraticModule
    rw [PopProblem.quadraticModule_def]
    exact AddSubmonoid.subset_quadraticModuleClosure _ ⟨(0 : Fin 2), rfl⟩
  · change (1 : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2 ∈ problem2Pop.quadraticModule
    rw [PopProblem.quadraticModule_def]
    exact AddSubmonoid.subset_quadraticModuleClosure _ ⟨(1 : Fin 2), rfl⟩

/-- The objective of Problem 2 vanishes on the boundary `|x₁| = 1 ∨ |x₂| = 1` of `[-1, 1]^2`. -/
theorem problem2Pop_eval_eq_zero_of_abs_eq_one {x : Fin 2 → ℝ} (hx : |x 0| = 1 ∨ |x 1| = 1) :
    MvPolynomial.eval x problem2Pop.obj = 0 := by
  simp only [problem2Pop_obj, map_mul, map_sub, map_one, map_pow, eval_X]
  rcases hx with h0 | h1
  · simp [show x 0 ^ 2 = 1 by nlinarith [sq_abs (x 0)]]
  · simp [show x 1 ^ 2 = 1 by nlinarith [sq_abs (x 1)]]

/-- The global minimum of Problem 2 is `f* = 0`. -/
theorem problem2Pop_optValue : problem2Pop.optValue = 0 := by
  refine optValue_eq_zero_of_isArchimedean problem2Pop problem2Pop_isArchimedean
    problem2Pop_feasibleSet_nonempty (fun x hx ↦ ?_) (x0 := fun _ ↦ 1)
    ((mem_problem2Pop_feasibleSet_iff _).mpr (by simp))
    (problem2Pop_eval_eq_zero_of_abs_eq_one (Or.inl (by simp)))
  obtain ⟨h0, h1⟩ := (mem_problem2Pop_feasibleSet_iff x).mp hx
  simp only [problem2Pop_obj, map_mul, map_sub, map_one, map_pow, eval_X]
  exact mul_nonneg (abs_le_one_iff_sq_le_one.mp h0) (abs_le_one_iff_sq_le_one.mp h1)

/-- At the four corners `|x₁| = |x₂| = 1` of `[-1, 1]^2`, both constraints are active, LICQ holds,
and every KKT multiplier pair vanishes (`lam 0 = 0 ∧ lam 1 = 0`), violating strict
complementarity. -/
theorem problem2Pop_hasLICQ_and_kkt_multipliers_eq_zero_at_corners {x : Fin 2 → ℝ}
    (hx0 : |x 0| = 1) (hx1 : |x 1| = 1) :
    (0 : Fin 2) ∈ problem2Pop.toNonlinearProgram.activeSet x ∧
      (1 : Fin 2) ∈ problem2Pop.toNonlinearProgram.activeSet x ∧
      problem2Pop.toNonlinearProgram.HasLICQ x ∧
      ∀ (μ : Empty → ℝ) (lam : Fin 2 → ℝ),
        problem2Pop.toNonlinearProgram.IsKKTPoint x μ lam → lam 0 = 0 ∧ lam 1 = 0 := by
  have hx0sq : x 0 ^ 2 = 1 := by nlinarith [sq_abs (x 0)]
  have hx1sq : x 1 ^ 2 = 1 := by nlinarith [sq_abs (x 1)]
  have hact0 : (0 : Fin 2) ∈ problem2Pop.toNonlinearProgram.activeSet x := by
    simp [Optimization.NonlinearProgram.mem_activeSet_iff, problem2Pop_ineqCon_zero, hx0sq]
  have hact1 : (1 : Fin 2) ∈ problem2Pop.toNonlinearProgram.activeSet x := by
    simp [Optimization.NonlinearProgram.mem_activeSet_iff, problem2Pop_ineqCon_one, hx1sq]
  have hd : ∀ i : Fin 2, fderiv ℝ (problem2Pop.toNonlinearProgram.ineqCon i) x =
      (-2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i := by
    intro i
    have hg : problem2Pop.toNonlinearProgram.ineqCon i = fun y : Fin 2 → ℝ ↦ 1 - y i ^ 2 := by
      ext y; fin_cases i <;> simp [problem2Pop_ineqCon_zero, problem2Pop_ineqCon_one]
    rw [hg, (hasFDerivAt_one_sub_sq i x).fderiv]
  have hlicq : problem2Pop.toNonlinearProgram.HasLICQ x := by
    rw [Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
    intro μ lam _ hsum
    rw [Fin.sum_univ_two, hd 0, hd 1] at hsum
    have hx0_ne : -2 * x 0 ≠ 0 := fun h0 ↦ by
      have : x 0 = 0 := by linarith
      simp [this] at hx0
    have hx1_ne : -2 * x 1 ≠ 0 := fun h0 ↦ by
      have : x 1 = 0 := by linarith
      simp [this] at hx1
    have hlam0 : lam 0 = 0 := by
      have happ := congrArg (fun L : StrongDual ℝ (Fin 2 → ℝ) ↦ L (Pi.single (0 : Fin 2) 1)) hsum
      simp only [Fintype.sum_empty, zero_add, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, add_zero,
        zero_apply] at happ
      exact (mul_eq_zero.mp happ).resolve_right hx0_ne
    have hlam1 : lam 1 = 0 := by
      have happ := congrArg (fun L : StrongDual ℝ (Fin 2 → ℝ) ↦ L (Pi.single (1 : Fin 2) 1)) hsum
      simp only [Fintype.sum_empty, zero_add, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.single_eq_same, ne_eq, zero_ne_one,
        not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, mul_one, mul_zero, zero_add,
        zero_apply] at happ
      exact (mul_eq_zero.mp happ).resolve_right hx1_ne
    exact ⟨Subsingleton.elim _ _, funext fun j ↦ by fin_cases j <;> assumption⟩
  refine ⟨hact0, hact1, hlicq, fun μ lam hKKT ↦ ?_⟩
  have hobj_deriv : fderiv ℝ problem2Pop.toNonlinearProgram.obj x = 0 := by
    have hobj_fn : problem2Pop.toNonlinearProgram.obj =
        (fun y : Fin 2 → ℝ ↦ 1 - y 0 ^ 2) * (fun y : Fin 2 → ℝ ↦ 1 - y 1 ^ 2) := by
      ext y; simp [problem2Pop_obj]
    have hmul := (hasFDerivAt_one_sub_sq (0 : Fin 2) x).mul (hasFDerivAt_one_sub_sq (1 : Fin 2) x)
    rw [hobj_fn, hmul.fderiv]; simp [hx0sq, hx1sq]
  have hstat := hKKT.stationarity
  simp only [hobj_deriv, Fintype.sum_empty, sub_zero, zero_sub, neg_eq_zero,
    Fin.sum_univ_two] at hstat
  have huniq := (Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero _ x).mp hlicq
    0 lam (fun j _ ↦ by fin_cases j <;> contradiction) (by simpa [Fin.sum_univ_two] using hstat)
  exact ⟨congrFun huniq.2 0, congrFun huniq.2 1⟩

/-- Constant `α = 2 / (1 + √2)` appearing in the Baldi--Kočvara formula
for Problem 2. -/
@[expose] noncomputable def problem2Alpha : ℝ :=
  Optimization.SumOfSquares.baldiKocvaraBoxAlpha

theorem problem2Alpha_def : problem2Alpha = 2 / (1 + Real.sqrt 2) := rfl

private lemma problem2Alpha_pos : 0 < problem2Alpha := by
  rw [problem2Alpha_def]; have := Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num); positivity

private lemma problem2Alpha_lt_one : problem2Alpha < 1 := by
  rw [problem2Alpha_def, div_lt_one (by positivity)]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma problem2Shift_bounds (ω : ℕ) :
    0 ≤ (if Even ω then problem2Alpha else 1) ∧ (if Even ω then problem2Alpha else 1) ≤ 1 := by
  split_ifs <;> simp [le_of_lt problem2Alpha_pos, le_of_lt problem2Alpha_lt_one]

/-- Baldi--Kočvara conjectured formula for the order-`ω` relaxation value
of Problem 2. -/
@[expose] noncomputable def problem2ConjecturedValue (ω : ℕ) : ℝ :=
  Optimization.SumOfSquares.baldiKocvaraBoxConjecturedValue ω

theorem problem2ConjecturedValue_def (ω : ℕ) :
    problem2ConjecturedValue ω =
      (let c : ℝ := if Even ω then problem2Alpha else 1;
       -(problem2Alpha ^ 4 / 4) / (((ω : ℝ) - c) ^ 2 * (((ω : ℝ) - c) ^ 2 - problem2Alpha ^ 2))) :=
  rfl

/-- Baldi--Kočvara conjecture: `f_ω^{mom}` matches
`problem2ConjecturedValue ω` for all `ω ≥ 3`, coinciding with
`Optimization.SumOfSquares.BaldiKocvaraBoxMomentConjecture`. -/
@[expose] def Problem2BaldiKocvaraConjecture : Prop :=
  Optimization.SumOfSquares.BaldiKocvaraBoxMomentConjecture

theorem problem2BaldiKocvaraConjecture_def :
    Problem2BaldiKocvaraConjecture =
      (∀ ω : ℕ, 3 ≤ ω → problem2Pop.momentOptValue ω = problem2ConjecturedValue ω) := by
  dsimp only [problem2Pop]
  simp only [Problem2BaldiKocvaraConjecture,
    Optimization.SumOfSquares.baldiKocvaraBoxMomentConjecture_def,
    Optimization.SumOfSquares.momentRelaxationValue_def, PopProblem.momentOptValue_def,
    PopProblem.momentValueSet_def, PopProblem.isMomentFeasible_def,
    Optimization.SumOfSquares.baldiKocvaraBoxObj_def,
    Optimization.SumOfSquares.baldiKocvaraBoxIneq_def,
    Optimization.SumOfSquares.baldiKocvaraBoxConjecturedValue_def,
    problem2ConjecturedValue_def, problem2Alpha_def,
    Optimization.SumOfSquares.baldiKocvaraBoxAlpha_def, and_assoc]

@[simp, grind =] theorem problem2BaldiKocvaraConjecture_iff :
    Problem2BaldiKocvaraConjecture ↔
      ∀ ω : ℕ, 3 ≤ ω → problem2Pop.momentOptValue ω = problem2ConjecturedValue ω := by
  rw [problem2BaldiKocvaraConjecture_def]

/-- The conjectured relaxation value for Problem 2 is strictly negative for all `ω ≥ 3`. -/
theorem problem2ConjecturedValue_neg {ω : ℕ} (hω : 3 ≤ ω) : problem2ConjecturedValue ω < 0 :=
  Optimization.SumOfSquares.baldiKocvaraBoxConjecturedValue_neg hω

/-- Asymptotic `O(ω⁻⁴)` decay of the conjectured relaxation value for Problem 2:
`ω^4 |f_ω| → α^4 / 4` as `ω → ∞`. -/
theorem tendsto_problem2ConjecturedValue_asymptotic :
    Tendsto (fun ω : ℕ ↦ (ω : ℝ) ^ 4 * |problem2ConjecturedValue ω|) atTop
      (nhds (problem2Alpha ^ 4 / 4)) := by
  set L : ℝ := problem2Alpha ^ 4 / 4
  have hLpos : 0 < L := by have := problem2Alpha_pos; positivity
  refine tendsto_const_div_nat_of_bound (C := 171 * L) (by positivity) 3 fun ω hω3 ↦ ?_
  have hωR : (3 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω3
  have hω0 : (0 : ℝ) ≤ (ω : ℝ) := by linarith
  have hωpos : (0 : ℝ) < (ω : ℝ) := by linarith
  rw [abs_of_neg (problem2ConjecturedValue_neg hω3), problem2ConjecturedValue_def]; dsimp only
  set c : ℝ := if Even ω then problem2Alpha else 1
  set u : ℝ := (ω : ℝ) - c
  obtain ⟨hc0, hc1⟩ := problem2Shift_bounds ω
  have hα0 := problem2Alpha_pos; have hα1 := problem2Alpha_lt_one
  have hu : 2 ≤ u := by dsimp [u]; linarith
  have hD : 0 < u ^ 2 * (u ^ 2 - problem2Alpha ^ 2) := mul_pos (by positivity) (by nlinarith)
  have hD_ne : u ^ 2 * (u ^ 2 - problem2Alpha ^ 2) ≠ 0 := ne_of_gt hD
  set N : ℝ := (ω : ℝ) ^ 4 - u ^ 2 * (u ^ 2 - problem2Alpha ^ 2)
  have hsimp : (ω : ℝ) ^ 4 * -(-L / (u ^ 2 * (u ^ 2 - problem2Alpha ^ 2))) - L =
      L * (N / (u ^ 2 * (u ^ 2 - problem2Alpha ^ 2))) := by
    set D := u ^ 2 * (u ^ 2 - problem2Alpha ^ 2)
    have h1 : (ω : ℝ) ^ 4 * (L / D) - L = ((ω : ℝ) ^ 4 * L - L * D) / D := by
      rw [eq_div_iff hD_ne, sub_mul, mul_assoc, div_mul_cancel₀ _ hD_ne]
    have h2 : L * (N / D) = ((ω : ℝ) ^ 4 * L - L * D) / D := by
      dsimp [N]; rw [eq_div_iff hD_ne, mul_div_assoc', div_mul_cancel₀ _ hD_ne]; ring
    rw [neg_div, neg_neg, h1, h2]
  have hN_nonneg : 0 ≤ N := by
    have h1 : u ^ 2 ≤ (ω : ℝ) ^ 2 := by dsimp [u]; nlinarith
    have h2 : u ^ 2 - problem2Alpha ^ 2 ≤ (ω : ℝ) ^ 2 := by nlinarith
    dsimp [N]; nlinarith
  have hN_le : N ≤ 8 * (ω : ℝ) ^ 3 := by
    have hu1 : (ω : ℝ) - 1 ≤ u := by dsimp [u]; linarith
    have hu_sq : ((ω : ℝ) - 1) ^ 2 ≤ u ^ 2 := by nlinarith
    have hu_sub : ((ω : ℝ) - 1) ^ 2 - 1 ≤ u ^ 2 - problem2Alpha ^ 2 := by nlinarith
    have hprod : ((ω : ℝ) - 1) ^ 2 * (((ω : ℝ) - 1) ^ 2 - 1) ≤
        u ^ 2 * (u ^ 2 - problem2Alpha ^ 2) :=
      mul_le_mul hu_sq hu_sub (by nlinarith) (by positivity)
    have hid : (ω : ℝ) ^ 4 - ((ω : ℝ) - 1) ^ 2 * (((ω : ℝ) - 1) ^ 2 - 1) =
        4 * (ω : ℝ) ^ 3 - 5 * (ω : ℝ) ^ 2 + 2 * (ω : ℝ) := by ring
    dsimp [N]; nlinarith [pow_nonneg hω0 3]
  have hD_low : 3 * (ω : ℝ) ^ 4 / 64 ≤ u ^ 2 * (u ^ 2 - problem2Alpha ^ 2) := by
    have hu_half : (ω : ℝ) / 2 ≤ u := by dsimp [u]; linarith
    have hu_sq : (ω : ℝ) ^ 2 / 4 ≤ u ^ 2 := by nlinarith
    have hu_sub : 3 * (ω : ℝ) ^ 2 / 16 ≤ u ^ 2 - problem2Alpha ^ 2 := by nlinarith
    have hmul : ((ω : ℝ) ^ 2 / 4) * (3 * (ω : ℝ) ^ 2 / 16) ≤
        u ^ 2 * (u ^ 2 - problem2Alpha ^ 2) :=
      mul_le_mul hu_sq hu_sub (by positivity) (by positivity)
    linarith [show 3 * (ω : ℝ) ^ 4 / 64 = ((ω : ℝ) ^ 2 / 4) * (3 * (ω : ℝ) ^ 2 / 16) by ring]
  rw [hsimp, abs_of_nonneg (mul_nonneg (le_of_lt hLpos) (div_nonneg hN_nonneg (le_of_lt hD)))]
  have hdiv := div_le_div₀ (by positivity) hN_le (by positivity) hD_low
  have hrew : 8 * (ω : ℝ) ^ 3 / (3 * (ω : ℝ) ^ 4 / 64) ≤ 171 / (ω : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hωpos]; nlinarith [pow_nonneg hω0 4]
  calc
    L * (N / (u ^ 2 * (u ^ 2 - problem2Alpha ^ 2))) ≤ L * (171 / (ω : ℝ)) :=
      mul_le_mul_of_nonneg_left (hdiv.trans hrew) (le_of_lt hLpos)
    _ = 171 * L / (ω : ℝ) := by ring

end Problem2

/-! ### 3. Problem 3: Cuspidal POP and Stagnation -/

section Problem3

/-- Problem 3: bivariate cuspidal POP `min x₁` subject to `x₁^3 - x₂^2 ≥ 0` and
`1 - x₁^2 - x₂^2 ≥ 0`. -/
@[expose] noncomputable def problem3Pop : PopProblem (Fin 2) (Fin 2) where
  obj := X 0
  ineqCon := ![X 0 ^ 3 - X 1 ^ 2, (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2]

@[simp] theorem problem3Pop_obj : problem3Pop.obj = (X 0 : MvPolynomial (Fin 2) ℝ) := rfl

@[simp] theorem problem3Pop_ineqCon_zero :
    problem3Pop.ineqCon 0 = (X 0 : MvPolynomial (Fin 2) ℝ) ^ 3 - X 1 ^ 2 := rfl

@[simp] theorem problem3Pop_ineqCon_one :
    problem3Pop.ineqCon 1 = (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2 := rfl

/-- The feasible set of Problem 3 is
`{x : Fin 2 → ℝ | x 1 ^ 2 ≤ x 0 ^ 3 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1}`. -/
theorem mem_problem3Pop_feasibleSet_iff (x : Fin 2 → ℝ) :
    x ∈ problem3Pop.feasibleSet ↔ x 1 ^ 2 ≤ x 0 ^ 3 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [PopProblem.mem_feasibleSet_iff, Fin.forall_fin_two]
  simp only [problem3Pop_ineqCon_zero, problem3Pop_ineqCon_one, map_sub, map_one, map_pow, eval_X,
    sub_nonneg]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

theorem problem3Pop_feasibleSet_nonempty : problem3Pop.feasibleSet.Nonempty :=
  ⟨0, (mem_problem3Pop_feasibleSet_iff 0).mpr (by norm_num)⟩

/-- The quadratic module of Problem 3 is Archimedean via `1 - x₁^2 = x₂^2 + (1 - x₁^2 - x₂^2)`
and `1 - x₂^2 = x₁^2 + (1 - x₁^2 - x₂^2)`. -/
theorem problem3Pop_isArchimedean :
    problem3Pop.quadraticModule.IsArchimedeanQuadraticModule := by
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq]
  refine ⟨problem3Pop.isQuadraticModule_quadraticModule, fun i ↦ ⟨1, ?_⟩⟩
  have hM := problem3Pop.isQuadraticModule_quadraticModule
  have hg1 : (1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2 ∈ problem3Pop.quadraticModule := by
    rw [PopProblem.quadraticModule_def]
    exact AddSubmonoid.subset_quadraticModuleClosure _ ⟨(1 : Fin 2), rfl⟩
  fin_cases i
  · change ((1 : ℕ) : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 ∈ problem3Pop.quadraticModule
    rw [show ((1 : ℕ) : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 =
        X 1 ^ 2 + ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2) by simp]
    exact problem3Pop.quadraticModule.add_mem (hM.mem_of_isSumSq (isSumSq_sq _)) hg1
  · change ((1 : ℕ) : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2 ∈ problem3Pop.quadraticModule
    rw [show ((1 : ℕ) : MvPolynomial (Fin 2) ℝ) - X 1 ^ 2 =
        X 0 ^ 2 + ((1 : MvPolynomial (Fin 2) ℝ) - X 0 ^ 2 - X 1 ^ 2) by simp; ring]
    exact problem3Pop.quadraticModule.add_mem (hM.mem_of_isSumSq (isSumSq_sq _)) hg1

/-- Every feasible point of Problem 3 satisfies `0 ≤ x 0`. -/
theorem problem3Pop_zero_le_coord_zero {x : Fin 2 → ℝ} (hx : x ∈ problem3Pop.feasibleSet) :
    0 ≤ x 0 :=
  zero_le_of_zero_le_cube ((sq_nonneg (x 1)).trans ((mem_problem3Pop_feasibleSet_iff x).mp hx).1)

/-- The global minimum of Problem 3 is `f* = 0`. -/
theorem problem3Pop_optValue : problem3Pop.optValue = 0 := by
  refine optValue_eq_zero_of_isArchimedean problem3Pop problem3Pop_isArchimedean
    problem3Pop_feasibleSet_nonempty (fun x hx ↦ ?_) (x0 := 0)
    ((mem_problem3Pop_feasibleSet_iff 0).mpr (by norm_num)) (by simp [problem3Pop_obj])
  simpa [problem3Pop_obj] using problem3Pop_zero_le_coord_zero hx

/-- `x = (0, 0)` is the unique global minimizer of Problem 3. -/
theorem problem3Pop_unique_minimizer {x : Fin 2 → ℝ} (hx : x ∈ problem3Pop.feasibleSet)
    (hmin : MvPolynomial.eval x problem3Pop.obj = problem3Pop.optValue) : x = 0 := by
  rw [problem3Pop_optValue] at hmin; simp only [problem3Pop_obj, eval_X] at hmin
  obtain ⟨hcusp, _⟩ := (mem_problem3Pop_feasibleSet_iff x).mp hx
  rw [hmin] at hcusp
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 1)]
  ext i; fin_cases i <;> assumption

/-- LICQ fails at the unique optimal point `x = (0, 0)` of Problem 3 because
`∇(x₁^3 - x₂^2)(0, 0) = 0`. -/
theorem not_problem3Pop_hasLICQ_zero : ¬ problem3Pop.toNonlinearProgram.HasLICQ 0 := by
  have hact : problem3Pop.toNonlinearProgram.ineqCon 0 0 = 0 := by simp [problem3Pop_ineqCon_zero]
  have hderiv : fderiv ℝ (problem3Pop.toNonlinearProgram.ineqCon 0) 0 = 0 := by
    have hg : problem3Pop.toNonlinearProgram.ineqCon 0 =
        (fun y : Fin 2 → ℝ ↦ y 0 ^ 3) - (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) := by
      ext y; simp [problem3Pop_ineqCon_zero]
    rw [hg, ((hasFDerivAt_coord_pow (0 : Fin 2) 0 3).sub
      (hasFDerivAt_coord_pow (1 : Fin 2) 0 2)).fderiv]; simp
  intro hlicq; rw [Optimization.NonlinearProgram.hasLICQ_iff] at hlicq
  exact hlicq.ne_zero (Sum.inr ⟨(0 : Fin 2), hact⟩) (by simpa using hderiv)

/-- Baldi--Kočvara conjectured formula `f_ω = -1 / ((2ω - 3)(2ω - 1))`
for the order-`ω` relaxation value of Problem 3. -/
@[expose] noncomputable def problem3ConjecturedValue (ω : ℕ) : ℝ :=
  Optimization.SumOfSquares.baldiKocvaraCuspConjecturedValue ω

theorem problem3ConjecturedValue_def (ω : ℕ) :
    problem3ConjecturedValue ω = -(1 : ℝ) / ((2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1)) := rfl

/-- Baldi--Kočvara conjecture: `f_ω^{mom}` matches
`problem3ConjecturedValue ω` for all `ω ≥ 2`, coinciding with
`Optimization.SumOfSquares.BaldiKocvaraCuspMomentConjecture`. -/
@[expose] def Problem3BaldiKocvaraConjecture : Prop :=
  Optimization.SumOfSquares.BaldiKocvaraCuspMomentConjecture

theorem problem3BaldiKocvaraConjecture_def :
    Problem3BaldiKocvaraConjecture =
      (∀ ω : ℕ, 2 ≤ ω → problem3Pop.momentOptValue ω = problem3ConjecturedValue ω) := by
  dsimp only [problem3Pop]
  simp only [Problem3BaldiKocvaraConjecture,
    Optimization.SumOfSquares.baldiKocvaraCuspMomentConjecture_def,
    Optimization.SumOfSquares.momentRelaxationValue_def, PopProblem.momentOptValue_def,
    PopProblem.momentValueSet_def, PopProblem.isMomentFeasible_def,
    Optimization.SumOfSquares.baldiKocvaraCuspObj_def,
    Optimization.SumOfSquares.baldiKocvaraCuspIneq_def,
    Optimization.SumOfSquares.baldiKocvaraCuspConjecturedValue_def,
    problem3ConjecturedValue_def, and_assoc]

@[simp, grind =] theorem problem3BaldiKocvaraConjecture_iff :
    Problem3BaldiKocvaraConjecture ↔
      ∀ ω : ℕ, 2 ≤ ω → problem3Pop.momentOptValue ω = problem3ConjecturedValue ω := by
  rw [problem3BaldiKocvaraConjecture_def]

/-- The conjectured relaxation value for Problem 3 is strictly negative for all `ω ≥ 2`. -/
theorem problem3ConjecturedValue_neg {ω : ℕ} (hω : 2 ≤ ω) : problem3ConjecturedValue ω < 0 :=
  Optimization.SumOfSquares.baldiKocvaraCuspConjecturedValue_neg hω

/-- Asymptotic `O(ω⁻²)` decay of the conjectured relaxation value for Problem 3:
`ω^2 |f_ω| → 1/4` as `ω → ∞`. -/
theorem tendsto_problem3ConjecturedValue_asymptotic :
    Tendsto (fun ω : ℕ ↦ (ω : ℝ) ^ 2 * |problem3ConjecturedValue ω|) atTop
      (nhds (1 / 4 : ℝ)) := by
  refine tendsto_const_div_nat_of_bound (C := 2) (by norm_num) 3 fun ω hω3 ↦ ?_
  have hωR : (3 : ℝ) ≤ (ω : ℝ) := by exact_mod_cast hω3
  have hωpos : (0 : ℝ) < (ω : ℝ) := by linarith
  have hD : 0 < (2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have hD_ne : (2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1) ≠ 0 := ne_of_gt hD
  have h4D : 0 < 4 * (2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1) :=
    mul_pos (mul_pos (show (0 : ℝ) < 4 by norm_num) (by linarith)) (by linarith)
  rw [abs_of_neg (problem3ConjecturedValue_neg (by omega)), problem3ConjecturedValue_def]
  have hsimp : (ω : ℝ) ^ 2 * -(-(1 : ℝ) / ((2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1))) - 1 / 4 =
      (8 * (ω : ℝ) - 3) / (4 * (2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1)) := by
    rw [neg_div, neg_neg, mul_one_div, div_sub_div _ _ hD_ne (by norm_num : (4 : ℝ) ≠ 0),
      div_eq_div_iff (mul_ne_zero hD_ne (by norm_num)) (ne_of_gt h4D)]; ring
  rw [hsimp, abs_of_pos (div_pos (by linarith) h4D)]
  have hdiv := div_le_div₀ (by linarith) (show 8 * (ω : ℝ) - 3 ≤ 8 * (ω : ℝ) by linarith)
    (mul_pos (show (0 : ℝ) < 4 by norm_num) (sq_pos_of_pos hωpos))
    (show 4 * (ω : ℝ) ^ 2 ≤ 4 * (2 * (ω : ℝ) - 3) * (2 * (ω : ℝ) - 1) by nlinarith)
  rwa [show 8 * (ω : ℝ) / (4 * (ω : ℝ) ^ 2) = 2 / (ω : ℝ) by field_simp [ne_of_gt hωpos]; ring]
    at hdiv

end Problem3

end Papers.arxiv_2610_17261
