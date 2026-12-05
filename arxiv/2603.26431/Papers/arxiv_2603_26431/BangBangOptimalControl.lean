module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2603_26431.DiracQuadratureControl

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Multilinear Hypercube and Budget-Constrained Bang–Bang Optimality

This module formalizes multilinear sampling-policy objectives on the hypercube $[0, 1]^d$,
pointwise coordinatewise affinity and binary vertex optimality, unconstrained measurable
time-integrated bang–bang optimality, and budget-constrained measurable bang–bang purification
for the continuous-time instantaneous Dirac-quadrature optimal experimental design problem
(`arXiv:2603.26431v3`), under standard Lean axioms.

## Main declarations

* `multilinearSamplingCost`, `multilinearSamplingCost_boolIndicator`,
  `multilinearSamplingCost_eq_sum_vertices`, `multilinearSamplingCost_update_eq`,
  `multilinearSamplingCost_update_affine`: multilinear sampling-policy objective on $[0, 1]^d$,
  convex-combination expansion over binary vertices $\{0, 1\}^d$, and coordinatewise affinity.
* `exists_binary_min_max_multilinearSamplingCost`: global minimum and maximum over $[0, 1]^d$ are
  attained at binary vertices in $\{0, 1\}^d$.
* `surrogateMinCostIntegrand_add_budget_eq_multilinearSamplingCost`,
  `surrogateMinCostIntegrand_eq_multilinearSamplingCost`,
  `exists_binary_min_surrogateMinCostIntegrand`, `exists_binary_max_surrogateInfoGainRate`:
  Lagrangian-augmented and unaugmented pointwise binary vertex optimality for the Dirac-quadrature
  integrand.
* `exists_measurable_bangBang_le_intervalIntegral`: unconstrained time-integrated measurable
  bang–bang optimality on $[0, T]$.
* `exists_measurable_bangBang_budget_le_intervalIntegral`: budget-constrained measurable bang–bang
  purification on $[0, T]$ preserving `cumulativeBudget w T ≤ K` without increasing integrated cost.
* `exists_bangBang_optimal_instDiracQuadObjective`: budget-constrained measurable bang–bang
  optimality for the continuous-time instantaneous Dirac-quadrature objective.

## Source correspondence

* `sections/in_practice.tex`: Section 5.3 (`rem:bangbang_sol`: multilinear hypercube coordinate
  affinity and bang–bang optimality of $w_d(t) \in \{0, 1\}$ under the sampling budget
  $z(T) \le K$).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_26431

section BangBangOptimality

/-- Multilinear sampling-policy objective
$\Phi(w) = \sum_{\eta \in \{0, 1\}^d} c_\eta\,\pi_\eta(w) + \sum_{j \in d} a_j\,w_j$ on
$[0, 1]^d$, encompassing both `surrogateMinCostIntegrand` and its Lagrangian budget augmentation.
-/
def multilinearSamplingCost {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → Bool) → ℝ) (a : d → ℝ) (w : d → ℝ) : ℝ :=
  (∑ η : d → Bool, c η * configWeight w η) + ∑ j : d, a j * w j

/-- Definitional unfolding of `multilinearSamplingCost`. -/
theorem multilinearSamplingCost_def {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → Bool) → ℝ) (a : d → ℝ) (w : d → ℝ) :
    multilinearSamplingCost c a w =
      (∑ η : d → Bool, c η * configWeight w η) + ∑ j : d, a j * w j := rfl

/-- Evaluation of `multilinearSamplingCost` at a binary vertex `fun j ↦ if η j then 1 else 0`. -/
theorem multilinearSamplingCost_boolIndicator {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → Bool) → ℝ) (a : d → ℝ) (η : d → Bool) :
    multilinearSamplingCost c a (fun j ↦ if η j then (1 : ℝ) else 0) =
      c η + ∑ j : d, if η j then a j else 0 := by
  rw [multilinearSamplingCost_def]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ ↦ by cases η j <;> simp)
  rw [Finset.sum_eq_single η]
  · simp [configWeight_boolIndicator]
  · intro η' _ hη'; simp [configWeight_boolIndicator, hη']
  · intro hnot; exact absurd (Finset.mem_univ η) hnot

/-- **Convex-combination vertex representation**: `multilinearSamplingCost c a w` is the exact
$\pi_\eta(w)$-weighted expectation of its values at the binary hypercube vertices $\{0, 1\}^d$. -/
theorem multilinearSamplingCost_eq_sum_vertices {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → Bool) → ℝ) (a : d → ℝ) (w : d → ℝ) :
    multilinearSamplingCost c a w =
      ∑ η : d → Bool,
        configWeight w η * multilinearSamplingCost c a (fun j ↦ if η j then (1 : ℝ) else 0) := by
  simp_rw [multilinearSamplingCost_boolIndicator, mul_add, Finset.sum_add_distrib]
  rw [multilinearSamplingCost_def]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt :
      (∑ η : d → Bool, configWeight w η * (if η j = true then a j else 0)) =
        (∑ η ∈ Finset.univ.filter (fun η : d → Bool ↦ η j = true), configWeight w η) * a j := by
    rw [Finset.sum_filter, Finset.sum_mul]
    exact Finset.sum_congr rfl fun η _ ↦ by cases η j <;> simp
  rw [hfilt, sum_configWeight_filter_true, mul_comm]

/-- Explicit coordinatewise affine decomposition of `multilinearSamplingCost` in $w_j$. -/
theorem multilinearSamplingCost_update_eq {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → Bool) → ℝ) (a : d → ℝ) (w : d → ℝ) (j : d) (s : ℝ) :
    multilinearSamplingCost c a (Function.update w j s) =
      (multilinearSamplingCost c a (Function.update w j 1) -
          multilinearSamplingCost c a (Function.update w j 0)) * s +
        multilinearSamplingCost c a (Function.update w j 0) := by
  let w0 : d → ℝ := Function.update w j 0
  let w1 : d → ℝ := Function.update w j 1
  have hcw (η : d → Bool) :
      configWeight (Function.update w j s) η =
        s * configWeight w1 η + (1 - s) * configWeight w0 η := by
    rw [configWeight_def, configWeight_def, configWeight_def,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hupd (r : ℝ) :
        (∏ k ∈ Finset.univ.erase j,
            if η k = true then Function.update w j r k else 1 - Function.update w j r k) =
          ∏ k ∈ Finset.univ.erase j, if η k = true then w k else 1 - w k :=
      Finset.prod_congr rfl fun k hk ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hupd s, hupd 1, hupd 0]; cases η j <;> simp [w0, w1]
  have hlin : (∑ k : d, a k * Function.update w j s k) =
      s * (∑ k : d, a k * w1 k) + (1 - s) * (∑ k : d, a k * w0 k) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hsum (r : ℝ) : (∑ k ∈ Finset.univ.erase j, a k * Function.update w j r k) =
        ∑ k ∈ Finset.univ.erase j, a k * w k :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hsum s, hsum 1, hsum 0]
    simp only [w0, w1, Function.update_self, mul_one, mul_zero, zero_add]; ring
  change multilinearSamplingCost c a (Function.update w j s) =
    (multilinearSamplingCost c a w1 - multilinearSamplingCost c a w0) * s +
      multilinearSamplingCost c a w0
  rw [multilinearSamplingCost_def, multilinearSamplingCost_def, multilinearSamplingCost_def, hlin]
  simp_rw [hcw, mul_add, Finset.sum_add_distrib]
  rw [show (∑ η : d → Bool, c η * (s * configWeight w1 η)) =
        s * ∑ η : d → Bool, c η * configWeight w1 η
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (∑ η : d → Bool, c η * ((1 - s) * configWeight w0 η)) =
        (1 - s) * ∑ η : d → Bool, c η * configWeight w0 η
      by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- **Coordinatewise affinity**: fixing all coordinates $k \neq j$, `multilinearSamplingCost` is an
affine function of $w_j$. -/
theorem multilinearSamplingCost_update_affine {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → Bool) → ℝ) (a : d → ℝ) (w : d → ℝ) (j : d) :
    ∃ α β : ℝ, ∀ s : ℝ, multilinearSamplingCost c a (Function.update w j s) = α * s + β :=
  ⟨_, _, multilinearSamplingCost_update_eq c a w j⟩

/-- **Hypercube binary vertex optimality**: every multilinear sampling-policy objective attains both
its global minimum and global maximum over $[0, 1]^d$ at binary vertices in $\{0, 1\}^d$. -/
theorem exists_binary_min_max_multilinearSamplingCost {d : Type*} [Fintype d] [DecidableEq d]
    (c : (d → Bool) → ℝ) (a : d → ℝ) :
    ∃ w_min w_max : d → ℝ,
      (∀ j, w_min j = 0 ∨ w_min j = 1) ∧
      (∀ j, w_max j = 0 ∨ w_max j = 1) ∧
      ∀ w : d → ℝ, (∀ j, w j ∈ Icc (0 : ℝ) 1) →
        multilinearSamplingCost c a w_min ≤ multilinearSamplingCost c a w ∧
          multilinearSamplingCost c a w ≤ multilinearSamplingCost c a w_max := by
  let V : (d → Bool) → ℝ := fun η ↦ multilinearSamplingCost c a (fun j ↦ if η j then (1 : ℝ) else 0)
  obtain ⟨η_min, _, hη_min⟩ := Finset.exists_min_image Finset.univ V Finset.univ_nonempty
  obtain ⟨η_max, _, hη_max⟩ := Finset.exists_max_image Finset.univ V Finset.univ_nonempty
  refine ⟨fun j ↦ if η_min j then 1 else 0, fun j ↦ if η_max j then 1 else 0,
    fun j ↦ by cases η_min j <;> simp, fun j ↦ by cases η_max j <;> simp, fun w hw ↦ ?_⟩
  rw [multilinearSamplingCost_eq_sum_vertices c a w]
  constructor
  · calc V η_min = (∑ η : d → Bool, configWeight w η) * V η_min := by
          rw [sum_configWeight_eq_one, one_mul]
      _ = ∑ η : d → Bool, configWeight w η * V η_min := Finset.sum_mul ..
      _ ≤ ∑ η : d → Bool, configWeight w η * V η := Finset.sum_le_sum fun η _ ↦
          mul_le_mul_of_nonneg_left (hη_min η (Finset.mem_univ η)) (configWeight_nonneg hw η)
  · calc (∑ η : d → Bool, configWeight w η * V η)
        ≤ ∑ η : d → Bool, configWeight w η * V η_max := Finset.sum_le_sum fun η _ ↦
          mul_le_mul_of_nonneg_left (hη_max η (Finset.mem_univ η)) (configWeight_nonneg hw η)
      _ = (∑ η : d → Bool, configWeight w η) * V η_max := (Finset.sum_mul ..).symm
      _ = V η_max := by rw [sum_configWeight_eq_one, one_mul]

/-- Exact representation of `surrogateMinCostIntegrand` augmented by a linear budget term
$\lambda \sum_j w_j$ as `multilinearSamplingCost`. -/
theorem surrogateMinCostIntegrand_add_budget_eq_multilinearSamplingCost
    {N Q d X Y : Type*} [Fintype N] [Fintype Q] [Fintype d] [DecidableEq d] [Add Y] [Sub Y]
    (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → X) (lam : ℝ) (w : d → ℝ) :
    surrogateMinCostIntegrand μ s_q ξ_q p_ε H_ε h_obs x_p w + lam * ∑ j : d, w j =
      multilinearSamplingCost
        (fun η ↦ ∑ k : N, ∑ q : Q,
          μ k * s_q q * Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k))
        (fun j ↦ H_ε j + lam) w := by
  rw [surrogateMinCostIntegrand_def, multilinearSamplingCost_def, Finset.mul_sum]
  have h1 :
      (∑ k : N, ∑ q : Q, ∑ η : d → Bool,
          μ k * s_q q * configWeight w η *
            Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k)) =
        ∑ η : d → Bool,
          (∑ k : N, ∑ q : Q,
            μ k * s_q q * Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k)) *
            configWeight w η := by
    calc (∑ k : N, ∑ q : Q, ∑ η : d → Bool,
            μ k * s_q q * configWeight w η *
              Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k))
        = ∑ k : N, ∑ η : d → Bool, ∑ q : Q,
            μ k * s_q q * configWeight w η *
              Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ η : d → Bool, ∑ k : N, ∑ q : Q,
            μ k * s_q q * configWeight w η *
              Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ j : d, (H_ε j + lam) * w j) = (∑ j : d, w j * H_ε j) + ∑ j : d, lam * w j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2]; ring

/-- Specialization to the unaugmented `surrogateMinCostIntegrand` ($\lambda = 0$). -/
theorem surrogateMinCostIntegrand_eq_multilinearSamplingCost
    {N Q d X Y : Type*} [Fintype N] [Fintype Q] [Fintype d] [DecidableEq d] [Add Y] [Sub Y]
    (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → X) (w : d → ℝ) :
    surrogateMinCostIntegrand μ s_q ξ_q p_ε H_ε h_obs x_p w =
      multilinearSamplingCost
        (fun η ↦ ∑ k : N, ∑ q : Q,
          μ k * s_q q * Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k))
        H_ε w := by
  simpa using
    surrogateMinCostIntegrand_add_budget_eq_multilinearSamplingCost μ s_q ξ_q p_ε H_ε h_obs x_p 0 w

/-- Pointwise binary vertex optimality for minimizing `surrogateMinCostIntegrand` with budget
multiplier $\lambda$. -/
theorem exists_binary_min_surrogateMinCostIntegrand
    {N Q d X Y : Type*} [Fintype N] [Fintype Q] [Fintype d] [DecidableEq d] [Add Y] [Sub Y]
    (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → X) (lam : ℝ) :
    ∃ w_min : d → ℝ, (∀ j, w_min j = 0 ∨ w_min j = 1) ∧
      ∀ w : d → ℝ, (∀ j, w j ∈ Icc (0 : ℝ) 1) →
        surrogateMinCostIntegrand μ s_q ξ_q p_ε H_ε h_obs x_p w_min + lam * ∑ j : d, w_min j ≤
          surrogateMinCostIntegrand μ s_q ξ_q p_ε H_ε h_obs x_p w + lam * ∑ j : d, w j := by
  obtain ⟨w_min, _, hw_min_bin, _, hopt⟩ := exists_binary_min_max_multilinearSamplingCost
    (fun η ↦ ∑ k : N, ∑ q : Q,
      μ k * s_q q * Real.log (diracQuadConfigLikelihood μ p_ε h_obs x_p (ξ_q q) η k))
    (fun j ↦ H_ε j + lam)
  refine ⟨w_min, hw_min_bin, fun w hw ↦ ?_⟩
  rw [surrogateMinCostIntegrand_add_budget_eq_multilinearSamplingCost,
    surrogateMinCostIntegrand_add_budget_eq_multilinearSamplingCost]
  exact (hopt w hw).1

/-- Pointwise binary vertex optimality for maximizing `surrogateInfoGainRate` minus a linear
sampling-cost penalty $\lambda \sum_j w_j$. -/
theorem exists_binary_max_surrogateInfoGainRate
    {N Q d X Y : Type*} [Fintype N] [Fintype Q] [Fintype d] [DecidableEq d] [Add Y] [Sub Y]
    (μ : N → ℝ) (s_q : Q → ℝ) (ξ_q : Q → d → Y) (p_ε : d → Y → ℝ) (H_ε : d → ℝ)
    (h_obs : d → X → Y) (x_p : N → X) (lam : ℝ) :
    ∃ w_max : d → ℝ, (∀ j, w_max j = 0 ∨ w_max j = 1) ∧
      ∀ w : d → ℝ, (∀ j, w j ∈ Icc (0 : ℝ) 1) →
        surrogateInfoGainRate μ s_q ξ_q p_ε H_ε h_obs x_p w - lam * ∑ j : d, w j ≤
          surrogateInfoGainRate μ s_q ξ_q p_ε H_ε h_obs x_p w_max - lam * ∑ j : d, w_max j := by
  obtain ⟨w_max, hw_bin, hmin⟩ :=
    exists_binary_min_surrogateMinCostIntegrand μ s_q ξ_q p_ε H_ε h_obs x_p lam
  refine ⟨w_max, hw_bin, fun w hw ↦ ?_⟩
  have h := hmin w hw
  rw [surrogateMinCostIntegrand_eq_neg_surrogateInfoGainRate,
    surrogateMinCostIntegrand_eq_neg_surrogateInfoGainRate] at h
  linarith

private lemma exists_measurable_argmin_fin {n : ℕ} (hn : 0 < n) (V : Fin n → ℝ → ℝ)
    (hV : ∀ i, Measurable (V i)) :
    ∃ ι : ℝ → Fin n, Measurable ι ∧ ∀ t i, V (ι t) t ≤ V i t := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => exact ⟨fun _ ↦ 0, measurable_const, fun _ i ↦ by fin_cases i; exact le_rfl⟩
    | succ k =>
      obtain ⟨ι_tail, hι_meas, hι_min⟩ :=
        ih (Nat.succ_pos k) (fun i ↦ V i.succ) (fun i ↦ hV i.succ)
      let f_tail : ℝ → ℝ := fun t ↦ V (ι_tail t).succ t
      have hf_tail_meas : Measurable f_tail :=
        (measurable_from_prod_countable_right (f := fun p : Fin (k + 1) × ℝ ↦ V p.1.succ p.2)
          fun i ↦ hV i.succ).comp (hι_meas.prodMk measurable_id)
      let S : Set ℝ := {t : ℝ | V 0 t ≤ f_tail t}
      have hS : MeasurableSet S := measurableSet_le (hV 0) hf_tail_meas
      have hsucc_meas : Measurable (fun t : ℝ ↦ (ι_tail t).succ) :=
        (measurable_from_top : Measurable (Fin.succ : Fin (k + 1) → Fin (k + 2))).comp hι_meas
      refine ⟨S.piecewise (fun _ ↦ 0) (fun t ↦ (ι_tail t).succ),
        Measurable.piecewise hS measurable_const hsucc_meas, fun t i ↦ ?_⟩
      by_cases ht : t ∈ S
      · rw [Set.piecewise_eq_of_mem _ _ _ ht]
        exact Fin.cases le_rfl (fun j ↦ ht.trans (hι_min t j)) i
      · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
        exact Fin.cases (not_le.mp ht).le (fun j ↦ hι_min t j) i

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  have h := IntervalIntegrable.sum s hf
  have heq : (∑ i ∈ s, f i) = fun t ↦ ∑ i ∈ s, f i t := by ext t; simp
  rwa [heq] at h

private lemma measurable_and_intervalIntegrable_multilinearSamplingCost
    {d : Type*} [Fintype d] [DecidableEq d] {T : ℝ} (hT : 0 ≤ T)
    {c : ℝ → (d → Bool) → ℝ} {a : ℝ → d → ℝ}
    (hc_meas : ∀ η, Measurable fun t ↦ c t η) (ha_meas : ∀ j, Measurable fun t ↦ a t j)
    (hc_int : ∀ η, IntervalIntegrable (fun t ↦ c t η) volume 0 T)
    (ha_int : ∀ j, IntervalIntegrable (fun t ↦ a t j) volume 0 T)
    {w : ℝ → d → ℝ} (hw_meas : Measurable w)
    (hw_mem : ∀ t ∈ Icc 0 T, ∀ j, w t j ∈ Icc (0 : ℝ) 1) :
    Measurable (fun t ↦ multilinearSamplingCost (c t) (a t) (w t)) ∧
      IntervalIntegrable (fun t ↦ multilinearSamplingCost (c t) (a t) (w t)) volume 0 T := by
  have hcw (η : d → Bool) : Measurable (fun t ↦ configWeight (w t) η) := by
    simp only [configWeight_def]
    exact Finset.measurable_prod Finset.univ fun j _ ↦ by
      cases η j
      · exact measurable_const.sub ((measurable_pi_apply j).comp hw_meas)
      · exact (measurable_pi_apply j).comp hw_meas
  have hmeas : Measurable (fun t ↦ multilinearSamplingCost (c t) (a t) (w t)) := by
    simp only [multilinearSamplingCost_def]
    exact (Finset.measurable_sum Finset.univ fun η _ ↦ (hc_meas η).mul (hcw η)).add
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (ha_meas j).mul ((measurable_pi_apply j).comp hw_meas))
  let V (η : d → Bool) (t : ℝ) : ℝ :=
    multilinearSamplingCost (c t) (a t) (fun j ↦ if η j then (1 : ℝ) else 0)
  have hV_int (η : d → Bool) : IntervalIntegrable (V η) volume 0 T := by
    have heq : V η = fun t ↦ c t η + ∑ j : d, if η j then a t j else 0 :=
      funext fun t ↦ multilinearSamplingCost_boolIndicator (c t) (a t) η
    rw [heq]
    exact (hc_int η).add (intervalIntegrable_finset_sum_fun Finset.univ fun j _ ↦ by
      cases η j; exacts [intervalIntegrable_const, ha_int j])
  have hdom : IntervalIntegrable (fun t ↦ ∑ η : d → Bool, |V η t|) volume 0 T :=
    intervalIntegrable_finset_sum_fun Finset.univ fun η _ ↦ (hV_int η).abs
  refine ⟨hmeas, hdom.mono_fun' hmeas.aestronglyMeasurable ?_⟩
  refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_
  rw [uIoc_of_le hT] at ht
  have hwt := hw_mem t (Ioc_subset_Icc_self ht)
  dsimp only
  rw [multilinearSamplingCost_eq_sum_vertices (c t) (a t) (w t), Real.norm_eq_abs]
  calc |∑ η : d → Bool, configWeight (w t) η * V η t|
      ≤ ∑ η : d → Bool, |configWeight (w t) η * V η t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ η : d → Bool, configWeight (w t) η * |V η t| := Finset.sum_congr rfl fun η _ ↦ by
          rw [abs_mul, abs_of_nonneg (configWeight_nonneg hwt η)]
    _ ≤ ∑ η : d → Bool, |V η t| := Finset.sum_le_sum fun η _ ↦
          mul_le_of_le_one_left (abs_nonneg _) (configWeight_le_one hwt η)

/-- **Unconstrained time-integrated measurable bang–bang optimality on $[0, T]$**: there exists a
measurable binary policy $w_{\mathrm{bb}} : \mathbb{R} \to \{0, 1\}^d$ achieving a time-integrated
cost at most that of every measurable relaxed policy $w : \mathbb{R} \to [0, 1]^d$. -/
theorem exists_measurable_bangBang_le_intervalIntegral {d : Type*} [Fintype d] [DecidableEq d]
    {T : ℝ} (hT : 0 ≤ T) (c : ℝ → (d → Bool) → ℝ) (a : ℝ → d → ℝ)
    (hc_meas : ∀ η, Measurable fun t ↦ c t η) (ha_meas : ∀ j, Measurable fun t ↦ a t j)
    (hc_int : ∀ η, IntervalIntegrable (fun t ↦ c t η) volume 0 T)
    (ha_int : ∀ j, IntervalIntegrable (fun t ↦ a t j) volume 0 T) :
    ∃ w_bb : ℝ → d → ℝ,
      Measurable w_bb ∧
      (∀ t j, w_bb t j = 0 ∨ w_bb t j = 1) ∧
      IntervalIntegrable (fun t ↦ multilinearSamplingCost (c t) (a t) (w_bb t)) volume 0 T ∧
      ∀ (w : ℝ → d → ℝ), Measurable w → (∀ t j, w t j ∈ Icc (0 : ℝ) 1) →
        (∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w_bb t)) ≤
          ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w t) := by
  let e : Fin (Fintype.card (d → Bool)) ≃ (d → Bool) := (Fintype.equivFin (d → Bool)).symm
  let V : Fin (Fintype.card (d → Bool)) → ℝ → ℝ := fun i t ↦
    multilinearSamplingCost (c t) (a t) (fun j ↦ if e i j then (1 : ℝ) else 0)
  have hV_meas (i : Fin (Fintype.card (d → Bool))) : Measurable (V i) :=
    (measurable_and_intervalIntegrable_multilinearSamplingCost hT hc_meas ha_meas hc_int ha_int
      measurable_const (fun _ _ j ↦ by cases e i j <;> simp)).1
  obtain ⟨ι, hι_meas, hι_min⟩ := exists_measurable_argmin_fin Fintype.card_pos V hV_meas
  let w_bb : ℝ → d → ℝ := fun t j ↦ if e (ι t) j then 1 else 0
  have hw_bb_meas : Measurable w_bb := measurable_pi_iff.mpr fun j ↦
    (measurable_from_top : Measurable fun i : Fin (Fintype.card (d → Bool)) ↦
      if e i j then (1 : ℝ) else 0).comp hι_meas
  have hw_bb_mem : ∀ t ∈ Icc 0 T, ∀ j, w_bb t j ∈ Icc (0 : ℝ) 1 := fun t _ j ↦ by
    dsimp only [w_bb]; cases e (ι t) j <;> simp
  have hbb_int := (measurable_and_intervalIntegrable_multilinearSamplingCost hT hc_meas ha_meas
    hc_int ha_int hw_bb_meas hw_bb_mem).2
  refine ⟨w_bb, hw_bb_meas, fun t j ↦ by dsimp only [w_bb]; cases e (ι t) j <;> simp, hbb_int,
    fun w hw_meas hw_mem ↦ ?_⟩
  have hw_int := (measurable_and_intervalIntegrable_multilinearSamplingCost hT hc_meas ha_meas
    hc_int ha_int hw_meas (fun t _ j ↦ hw_mem t j)).2
  refine intervalIntegral.integral_mono_on hT hbb_int hw_int fun t _ ↦ ?_
  have hreidx : multilinearSamplingCost (c t) (a t) (w t) =
      ∑ i : Fin (Fintype.card (d → Bool)), configWeight (w t) (e i) * V i t := by
    rw [multilinearSamplingCost_eq_sum_vertices (c t) (a t) (w t)]
    exact (Equiv.sum_comp e (fun η ↦ configWeight (w t) η *
      multilinearSamplingCost (c t) (a t) (fun j ↦ if η j then (1 : ℝ) else 0))).symm
  have hsum_w : ∑ i : Fin (Fintype.card (d → Bool)), configWeight (w t) (e i) = 1 := by
    simpa only [sum_configWeight_eq_one] using Equiv.sum_comp e (fun η ↦ configWeight (w t) η)
  rw [hreidx]
  calc V (ι t) t
      = (∑ i : Fin (Fintype.card (d → Bool)), configWeight (w t) (e i)) * V (ι t) t := by
          rw [hsum_w, one_mul]
    _ = ∑ i : Fin (Fintype.card (d → Bool)), configWeight (w t) (e i) * V (ι t) t :=
          Finset.sum_mul ..
    _ ≤ ∑ i : Fin (Fintype.card (d → Bool)), configWeight (w t) (e i) * V i t :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hι_min t i) (configWeight_nonneg (hw_mem t) (e i))

private lemma tendsto_intervalIntegral_indicator_one {a b : ℝ} {S_seq : ℕ → Set ℝ} {S_lim : Set ℝ}
    (h_meas : ∀ n, MeasurableSet (S_seq n))
    (h_lim : ∀ x, Tendsto (fun n ↦ (S_seq n).indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (S_lim.indicator (fun _ ↦ (1 : ℝ)) x))) :
    Tendsto (fun n ↦ ∫ x in a..b, (S_seq n).indicator (fun _ ↦ (1 : ℝ)) x) atTop
      (𝓝 (∫ x in a..b, S_lim.indicator (fun _ ↦ (1 : ℝ)) x)) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun n ↦ (measurable_const.indicator (h_meas n)).aestronglyMeasurable)
    (Eventually.of_forall fun n ↦ Eventually.of_forall fun x _ ↦ by
      by_cases hx : x ∈ S_seq n <;> simp [hx])
    intervalIntegrable_const
    (Eventually.of_forall fun x _ ↦ h_lim x)

/-- Scalar Neyman–Pearson and intermediate-value purification lemma on $[0, T]$: any measurable
relaxed scalar control $p(t) \in [0, 1]$ can be replaced by a measurable binary control
$q(t) \in \{0, 1\}$ without increasing either $\int_0^T q$ or $\int_0^T \alpha\,q$. -/
private lemma exists_measurable_binary_purify_scalar {T : ℝ} (hT : 0 ≤ T) {α p : ℝ → ℝ}
    (hα_meas : Measurable α) (hα_int : IntervalIntegrable α volume 0 T)
    (hp_meas : Measurable p) (hp_mem : ∀ t ∈ Icc 0 T, p t ∈ Icc (0 : ℝ) 1) :
    ∃ q : ℝ → ℝ, Measurable q ∧ (∀ t, q t = 0 ∨ q t = 1) ∧
      (∫ t in (0 : ℝ)..T, q t) ≤ (∫ t in (0 : ℝ)..T, p t) ∧
      (∫ t in (0 : ℝ)..T, α t * q t) ≤ ∫ t in (0 : ℝ)..T, α t * p t := by
  have hint_bdd {g : ℝ → ℝ} (hg_meas : Measurable g)
      (hg_bd : ∀ t ∈ Icc 0 T, |g t| ≤ 1) :
      IntervalIntegrable g volume 0 T ∧ IntervalIntegrable (fun t ↦ α t * g t) volume 0 T := by
    refine ⟨(intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hg_meas.aestronglyMeasurable ?_,
      hα_int.norm.mono_fun' (hα_meas.mul hg_meas).aestronglyMeasurable ?_⟩
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_
      rw [uIoc_of_le hT] at ht; simpa using hg_bd t (Ioc_subset_Icc_self ht)
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_
      rw [uIoc_of_le hT] at ht; dsimp only; rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg (α t)) (hg_bd t (Ioc_subset_Icc_self ht))
  have hp_bd : ∀ t ∈ Icc 0 T, |p t| ≤ 1 := fun t ht ↦
    abs_le.mpr ⟨by linarith [(hp_mem t ht).1], (hp_mem t ht).2⟩
  obtain ⟨hp_int, hαp_int⟩ := hint_bdd hp_meas hp_bd
  let A : Set ℝ := Icc 0 T ∩ {t : ℝ | α t < 0}
  have hA_meas : MeasurableSet A :=
    measurableSet_Icc.inter (measurableSet_lt hα_meas measurable_const)
  let p₁ : ℝ → ℝ := A.indicator p
  have hp₁_meas : Measurable p₁ := hp_meas.indicator hA_meas
  have hp₁_mem : ∀ t ∈ Icc 0 T, p₁ t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    by_cases hA : t ∈ A
    · simpa [p₁, hA] using hp_mem t ht
    · simp [p₁, hA]
  obtain ⟨hp₁_int, hαp₁_int⟩ := hint_bdd hp₁_meas fun t ht ↦
    abs_le.mpr ⟨by linarith [(hp₁_mem t ht).1], (hp₁_mem t ht).2⟩
  have hp₁_le_p : (∫ t in (0 : ℝ)..T, p₁ t) ≤ ∫ t in (0 : ℝ)..T, p t :=
    intervalIntegral.integral_mono_on hT hp₁_int hp_int fun t ht ↦ by
      by_cases hA : t ∈ A
      · simp [p₁, hA]
      · simpa [p₁, hA] using (hp_mem t ht).1
  have hαp₁_le_αp : (∫ t in (0 : ℝ)..T, α t * p₁ t) ≤ ∫ t in (0 : ℝ)..T, α t * p t :=
    intervalIntegral.integral_mono_on hT hαp₁_int hαp_int fun t ht ↦ by
      by_cases hA : t ∈ A
      · simp [p₁, hA]
      · have hα_nn : 0 ≤ α t := not_lt.mp fun hlt ↦ hA ⟨ht, hlt⟩
        simpa [p₁, hA] using mul_nonneg hα_nn (hp_mem t ht).1
  let B : ℝ := ∫ t in (0 : ℝ)..T, p₁ t
  by_cases hB : B ≤ 0
  · refine ⟨fun _ ↦ 0, measurable_const, fun _ ↦ Or.inl rfl, ?_, ?_⟩
    · simp only [intervalIntegral.integral_zero]
      exact intervalIntegral.integral_nonneg hT fun t ht ↦ (hp_mem t ht).1
    · have hB_nn : 0 ≤ B :=
        intervalIntegral.integral_nonneg hT fun t ht ↦ (hp₁_mem t ht).1
      have hB0 : ∫ t in (0 : ℝ)..T, p₁ t = 0 := le_antisymm hB hB_nn
      have hae0 : p₁ =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
        (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT
          ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
            (hp₁_mem t (Ioc_subset_Icc_self ht)).1) hp₁_int).mp hB0
      have hαp₁_zero : ∫ t in (0 : ℝ)..T, α t * p₁ t = 0 := by
        rw [intervalIntegral.integral_of_le hT]
        refine integral_eq_zero_of_ae (hae0.mono fun t ht ↦ ?_)
        change α t * p₁ t = 0; rw [ht]; exact mul_zero _
      simp only [mul_zero, intervalIntegral.integral_zero]
      exact hαp₁_zero.symm.le.trans hαp₁_le_αp
  · push Not at hB
    let A_le (τ : ℝ) : Set ℝ := A ∩ {t : ℝ | α t ≤ τ}
    have hAle_meas (τ : ℝ) : MeasurableSet (A_le τ) :=
      hA_meas.inter (measurableSet_le hα_meas measurable_const)
    let f_le (τ : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, (A_le τ).indicator (fun _ ↦ (1 : ℝ)) t
    have hf_mono {τ₁ τ₂ : ℝ} (h12 : τ₁ ≤ τ₂) : f_le τ₁ ≤ f_le τ₂ :=
      intervalIntegral.integral_mono_on hT
        (hint_bdd (measurable_const.indicator (hAle_meas τ₁))
          fun t _ ↦ by by_cases h : t ∈ A_le τ₁ <;> simp [h]).1
        (hint_bdd (measurable_const.indicator (hAle_meas τ₂))
          fun t _ ↦ by by_cases h : t ∈ A_le τ₂ <;> simp [h]).1
        fun t _ ↦ by
          by_cases h1 : t ∈ A_le τ₁
          · have h2 : t ∈ A_le τ₂ := ⟨h1.1, h1.2.trans h12⟩
            simp [h1, h2]
          · by_cases h2 : t ∈ A_le τ₂ <;> simp [h1, h2]
    have hf0_ge : B ≤ f_le 0 := by
      refine intervalIntegral.integral_mono_on hT hp₁_int
        (hint_bdd (measurable_const.indicator (hAle_meas 0))
          fun t _ ↦ by by_cases h : t ∈ A_le 0 <;> simp [h]).1 fun t ht ↦ ?_
      by_cases hA : t ∈ A
      · have hlt0 : α t < 0 := hA.2
        have h0 : t ∈ A_le 0 := ⟨hA, hlt0.le⟩
        simpa [p₁, hA, h0] using (hp_mem t ht).2
      · have h0 : t ∉ A_le 0 := fun hx ↦ hA hx.1
        simp [p₁, hA, h0]
    let U : Set ℝ := {τ : ℝ | τ ≤ 0 ∧ B ≤ f_le τ}
    have h0U : (0 : ℝ) ∈ U := ⟨le_rfl, hf0_ge⟩
    have hlim_neg : Tendsto (fun n : ℕ ↦ f_le (-(n : ℝ))) atTop (𝓝 0) := by
      have h := tendsto_intervalIntegral_indicator_one (a := 0) (b := T) (S_lim := ∅)
        (fun n ↦ hAle_meas (-(n : ℝ))) fun x ↦ by
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (-α x)
          refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
          have hnot : x ∉ A_le (-(n : ℝ)) := fun hx ↦ by
            have hn_ge : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            have hle : α x ≤ -(n : ℝ) := hx.2
            linarith
          simp [hnot]
      simpa using h
    obtain ⟨N_low, hN_low⟩ :=
      (tendsto_order.mp hlim_neg).2 B hB |> eventually_atTop.mp
    have hU_bdd : BddBelow U := ⟨-(N_low : ℝ), fun τ hτ ↦ by
      by_contra! hlt
      linarith [hτ.2, hf_mono hlt.le, hN_low N_low le_rfl]⟩
    let τ_star : ℝ := sInf U
    have hτ_nonpos : τ_star ≤ 0 := csInf_le hU_bdd h0U
    let S_lt : Set ℝ := A ∩ {t : ℝ | α t < τ_star}
    have hSlt_meas : MeasurableSet S_lt :=
      hA_meas.inter (measurableSet_lt hα_meas measurable_const)
    have hSlt_le : (∫ t in (0 : ℝ)..T, S_lt.indicator (fun _ ↦ (1 : ℝ)) t) ≤ B := by
      have hconv := tendsto_intervalIntegral_indicator_one (a := 0) (b := T) (S_lim := S_lt)
        (fun n ↦ hAle_meas (τ_star - 1 / ((n : ℝ) + 1))) fun x ↦ by
          by_cases hx : x ∈ S_lt
          · obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (τ_star - α x))
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
            have hpos_diff : 0 < τ_star - α x := sub_pos.mpr hx.2
            have hn_gt : 1 / (τ_star - α x) < (n : ℝ) + 1 :=
              hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
            have hle_n : α x ≤ τ_star - 1 / ((n : ℝ) + 1) := by
              have hdiv : 1 / ((n : ℝ) + 1) < τ_star - α x :=
                (div_lt_iff₀ (by positivity)).mpr
                  ((div_lt_iff₀ hpos_diff).mp hn_gt |>.trans_eq (mul_comm _ _))
              linarith
            have hmem : x ∈ A_le (τ_star - 1 / ((n : ℝ) + 1)) := ⟨hx.1, hle_n⟩
            simp only [hx, hmem, indicator_of_mem]
          · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
            have hnot : x ∉ A_le (τ_star - 1 / ((n : ℝ) + 1)) := fun hmem ↦ by
              have hle : α x ≤ τ_star - 1 / ((n : ℝ) + 1) := hmem.2
              have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              have hlt : α x < τ_star := by linarith
              exact hx ⟨hmem.1, hlt⟩
            simp only [hx, hnot, not_false_eq_true, indicator_of_notMem]
      refine le_of_tendsto hconv (Eventually.of_forall fun n ↦ ?_)
      have hlt_inf : τ_star - 1 / ((n : ℝ) + 1) < τ_star := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      have hnotU : τ_star - 1 / ((n : ℝ) + 1) ∉ U := notMem_of_lt_csInf hlt_inf hU_bdd
      by_contra! hgt
      exact hnotU ⟨by linarith, hgt.le⟩
    let S_le : Set ℝ := A_le τ_star
    have hSle_ge : B ≤ ∫ t in (0 : ℝ)..T, S_le.indicator (fun _ ↦ (1 : ℝ)) t := by
      rcases hτ_nonpos.eq_or_lt with hτ0 | hτ_neg
      · simpa [S_le, f_le, hτ0] using hf0_ge
      · let δ (n : ℕ) : ℝ := min (-τ_star) (1 / ((n : ℝ) + 1))
        have hconv := tendsto_intervalIntegral_indicator_one (a := 0) (b := T) (S_lim := S_le)
          (fun n ↦ hAle_meas (τ_star + δ n)) fun x ↦ by
            by_cases hx : x ∈ S_le
            · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
              have hδ_nn : 0 ≤ δ n := le_min (by linarith) (by positivity)
              have hmem : x ∈ A_le (τ_star + δ n) := ⟨hx.1, le_add_of_le_of_nonneg hx.2 hδ_nn⟩
              simp only [hx, hmem, indicator_of_mem]
            · by_cases hxA : x ∈ A
              · have hgt : τ_star < α x := not_le.mp fun hle ↦ hx ⟨hxA, hle⟩
                obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / (α x - τ_star))
                refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
                have hpos_diff : 0 < α x - τ_star := sub_pos.mpr hgt
                have hn_gt : 1 / (α x - τ_star) < (n : ℝ) + 1 :=
                  hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
                have hδ_lt : δ n < α x - τ_star :=
                  (min_le_right _ _).trans_lt <|
                    (div_lt_iff₀ (by positivity)).mpr
                      ((div_lt_iff₀ hpos_diff).mp hn_gt |>.trans_eq (mul_comm _ _))
                have hnot : x ∉ A_le (τ_star + δ n) := fun hmem ↦ by
                  have hle_x : α x ≤ τ_star + δ n := hmem.2
                  linarith
                simp only [hx, hnot, not_false_eq_true, indicator_of_notMem]
              · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)
                have hnot : x ∉ A_le (τ_star + δ n) := fun hmem ↦ hxA hmem.1
                simp only [hx, hnot, not_false_eq_true, indicator_of_notMem]
        refine ge_of_tendsto hconv (Eventually.of_forall fun n ↦ ?_)
        have hδ_pos : 0 < δ n := lt_min (by linarith) (by positivity)
        obtain ⟨τ', hτ'U, hτ'lt⟩ :=
          exists_lt_of_csInf_lt ⟨0, h0U⟩ (lt_add_of_pos_right τ_star hδ_pos)
        exact hτ'U.2.trans (hf_mono hτ'lt.le)
    let S_eq : Set ℝ := A ∩ {t : ℝ | α t = τ_star}
    have hSeq_meas : MeasurableSet S_eq :=
      hA_meas.inter (measurableSet_eq_fun hα_meas measurable_const)
    let S_r (r : ℝ) : Set ℝ := S_lt ∪ (S_eq ∩ Icc 0 r)
    have hSr_meas (r : ℝ) : MeasurableSet (S_r r) :=
      hSlt_meas.union (hSeq_meas.inter measurableSet_Icc)
    let g (r : ℝ) : ℝ := ∫ t in (0 : ℝ)..T, (S_r r).indicator (fun _ ↦ (1 : ℝ)) t
    have hg0 : g 0 ≤ B := by
      have heq0 : g 0 = ∫ t in (0 : ℝ)..T, S_lt.indicator (fun _ ↦ (1 : ℝ)) t := by
        dsimp only [g]
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        have hmem_iff : t ∈ S_r 0 ↔ t ∈ S_lt := by
          simp only [S_r, mem_union, mem_inter_iff, mem_Icc]
          exact ⟨fun h ↦ h.elim id fun ⟨_, _, ht0⟩ ↦ absurd ht0 (not_le.mpr ht.1), Or.inl⟩
        by_cases h : t ∈ S_lt <;> simp [hmem_iff, h]
      rw [heq0]; exact hSlt_le
    have hgT : B ≤ g T := by
      have hSrT : S_r T = S_le := by
        ext t; simp only [S_r, S_lt, S_eq, S_le, A_le, mem_union, mem_inter_iff, Set.mem_ofPred_eq]
        refine ⟨?_, fun ⟨htA, htle⟩ ↦ ?_⟩
        · rintro (⟨htA, htlt⟩ | ⟨⟨htA, hteq⟩, _⟩)
          · exact ⟨htA, htlt.le⟩
          · exact ⟨htA, hteq.le⟩
        · rcases htle.lt_or_eq with htlt | hteq
          · exact Or.inl ⟨htA, htlt⟩
          · exact Or.inr ⟨⟨htA, hteq⟩, htA.1⟩
      simpa [g, hSrT] using hSle_ge
    have hg_cont : ContinuousOn g (Icc 0 T) := by
      rw [Metric.continuousOn_iff]
      intro r₁ hr₁ ε hε
      refine ⟨ε, hε, fun r₂ hr₂ hdist ↦ ?_⟩
      rw [Real.dist_eq] at hdist ⊢
      have hg1_int := (hint_bdd (g := (S_r r₁).indicator (fun _ ↦ (1 : ℝ)))
        (measurable_const.indicator (hSr_meas r₁)) fun t _ ↦ by
          by_cases h : t ∈ S_r r₁ <;> simp [h]).1
      have hg2_int := (hint_bdd (g := (S_r r₂).indicator (fun _ ↦ (1 : ℝ)))
        (measurable_const.indicator (hSr_meas r₂)) fun t _ ↦ by
          by_cases h : t ∈ S_r r₂ <;> simp [h]).1
      have hdiff : g r₁ - g r₂ =
          ∫ t in Ioc 0 T,
            ((S_r r₁).indicator (fun _ ↦ (1 : ℝ)) t -
              (S_r r₂).indicator (fun _ ↦ (1 : ℝ)) t) := by
        dsimp only [g]
        rw [← intervalIntegral.integral_sub hg1_int hg2_int, intervalIntegral.integral_of_le hT]
      have hpt_diff : ∀ t ∈ Ioc 0 T,
          |(S_r r₁).indicator (fun _ ↦ (1 : ℝ)) t -
              (S_r r₂).indicator (fun _ ↦ (1 : ℝ)) t| ≤
            (Ioc (min r₁ r₂) (max r₁ r₂)).indicator (fun _ ↦ (1 : ℝ)) t := fun t ht ↦ by
        by_cases hsame : (t ∈ S_r r₁) ↔ (t ∈ S_r r₂)
        · have heq_ind : (S_r r₁).indicator (fun _ ↦ (1 : ℝ)) t =
              (S_r r₂).indicator (fun _ ↦ (1 : ℝ)) t := by
            by_cases h1 : t ∈ S_r r₁
            · have h2 : t ∈ S_r r₂ := hsame.mp h1
              simp only [h1, h2, indicator_of_mem]
            · have h2 : t ∉ S_r r₂ := fun h2 ↦ h1 (hsame.mpr h2)
              simp only [h1, h2, not_false_eq_true, indicator_of_notMem]
          rw [heq_ind, sub_self, abs_zero]
          by_cases hm : t ∈ Ioc (min r₁ r₂) (max r₁ r₂) <;> simp [hm]
        · have hIoc : t ∈ Ioc (min r₁ r₂) (max r₁ r₂) := by
            have ht0 : 0 ≤ t := ht.1.le
            by_cases h1 : t ∈ S_r r₁
            · have h2 : t ∉ S_r r₂ := fun h2 ↦ hsame ⟨fun _ ↦ h2, fun _ ↦ h1⟩
              rcases h1 with hlt | ⟨heq, _, htr1⟩
              · exact absurd (Or.inl hlt) h2
              · have hgt2 : r₂ < t := not_le.mp fun hle2 ↦ h2 (Or.inr ⟨heq, ht0, hle2⟩)
                exact ⟨(min_le_right _ _).trans_lt hgt2, htr1.trans (le_max_left _ _)⟩
            · have h2 : t ∈ S_r r₂ := by
                by_contra h2; exact hsame ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
              rcases h2 with hlt | ⟨heq, _, htr2⟩
              · exact absurd (Or.inl hlt) h1
              · have hgt1 : r₁ < t := not_le.mp fun hle1 ↦ h1 (Or.inr ⟨heq, ht0, hle1⟩)
                exact ⟨(min_le_left _ _).trans_lt hgt1, htr2.trans (le_max_right _ _)⟩
          simp only [hIoc, indicator_of_mem]
          by_cases h1 : t ∈ S_r r₁ <;> by_cases h2 : t ∈ S_r r₂ <;> simp [h1, h2]
      have hint_Ioc : Integrable ((Ioc (min r₁ r₂) (max r₁ r₂)).indicator (fun _ ↦ (1 : ℝ)))
          volume := by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const (by simp [Real.volume_Ioc])
      calc |g r₂ - g r₁|
          = |g r₁ - g r₂| := abs_sub_comm _ _
        _ = ‖∫ t in Ioc 0 T,
              ((S_r r₁).indicator (fun _ ↦ (1 : ℝ)) t -
                (S_r r₂).indicator (fun _ ↦ (1 : ℝ)) t)‖ := by rw [hdiff, Real.norm_eq_abs]
        _ ≤ ∫ t in Ioc 0 T,
              ‖(S_r r₁).indicator (fun _ ↦ (1 : ℝ)) t -
                (S_r r₂).indicator (fun _ ↦ (1 : ℝ)) t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioc 0 T,
              (Ioc (min r₁ r₂) (max r₁ r₂)).indicator (fun _ ↦ (1 : ℝ)) t :=
              setIntegral_mono_on (hg1_int.sub hg2_int).1.norm
                hint_Ioc.integrableOn measurableSet_Ioc fun t ht ↦ by
                  simpa only [Real.norm_eq_abs] using hpt_diff t ht
        _ ≤ ∫ t, (Ioc (min r₁ r₂) (max r₁ r₂)).indicator (fun _ ↦ (1 : ℝ)) t :=
              setIntegral_le_integral hint_Ioc (Eventually.of_forall fun t ↦ by
                by_cases hm : t ∈ Ioc (min r₁ r₂) (max r₁ r₂) <;> simp [hm])
        _ = |r₂ - r₁| := by
              rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
                Real.volume_real_Ioc_of_le (min_le_max), max_sub_min_eq_abs, abs_sub_comm]
        _ < ε := hdist
    obtain ⟨r_star, _, hr_eq⟩ := intermediate_value_Icc hT hg_cont ⟨hg0, hgT⟩
    let S : Set ℝ := S_r r_star
    let q : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    have hq_meas : Measurable q := measurable_const.indicator (hSr_meas r_star)
    obtain ⟨hq_int, hαq_int⟩ := hint_bdd hq_meas fun t _ ↦ by
      by_cases ht : t ∈ S <;> simp [q, ht]
    have hq_eq_B : ∫ t in (0 : ℝ)..T, q t = B := hr_eq
    have hnp_pt : ∀ t ∈ Icc 0 T, (α t - τ_star) * (q t - p₁ t) ≤ 0 := fun t ht ↦ by
      by_cases htA : t ∈ A
      · rcases lt_trichotomy (α t) τ_star with hlt | heq | hgt
        · have htS : t ∈ S := Or.inl ⟨htA, hlt⟩
          have hqp : 0 ≤ q t - p₁ t := by
            have := (hp₁_mem t ht).2; simp only [q, htS, indicator_of_mem]; linarith
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hqp
        · rw [heq, sub_self, zero_mul]
        · have ht_notS : t ∉ S := by
            rintro (⟨_, hlt⟩ | ⟨⟨_, heq⟩, _⟩)
            · have : α t < τ_star := hlt; linarith
            · have : α t = τ_star := heq; linarith
          have hqp : q t - p₁ t ≤ 0 := by
            have := (hp₁_mem t ht).1
            simp only [q, ht_notS, not_false_eq_true, indicator_of_notMem]; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hqp
      · have ht_notS : t ∉ S := by
          rintro (⟨hA, _⟩ | ⟨⟨hA, _⟩, _⟩) <;> exact htA hA
        simp [q, p₁, htA, ht_notS]
    have hnp_int :
        (∫ t in (0 : ℝ)..T, (α t - τ_star) * (q t - p₁ t)) ≤ 0 := by
      have hneg_nn := intervalIntegral.integral_nonneg (μ := volume) hT
        (f := fun t ↦ -((α t - τ_star) * (q t - p₁ t)))
        (fun t ht ↦ neg_nonneg.mpr (hnp_pt t ht))
      rw [intervalIntegral.integral_neg] at hneg_nn
      linarith
    have hαq_le : (∫ t in (0 : ℝ)..T, α t * q t) ≤ ∫ t in (0 : ℝ)..T, α t * p₁ t := by
      have hexp : ∫ t in (0 : ℝ)..T, (α t - τ_star) * (q t - p₁ t) =
          ((∫ t in (0 : ℝ)..T, α t * q t) - ∫ t in (0 : ℝ)..T, α t * p₁ t) -
            τ_star * ((∫ t in (0 : ℝ)..T, q t) - ∫ t in (0 : ℝ)..T, p₁ t) := by
        have heq_fn : (fun t ↦ (α t - τ_star) * (q t - p₁ t)) =
            fun t ↦ (α t * q t - α t * p₁ t) - τ_star * (q t - p₁ t) := funext fun _ ↦ by ring
        rw [heq_fn, intervalIntegral.integral_sub (hαq_int.sub hαp₁_int)
            ((hq_int.sub hp₁_int).const_mul τ_star),
          intervalIntegral.integral_sub hαq_int hαp₁_int,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub hq_int hp₁_int]
      rw [hexp, hq_eq_B, show B - ∫ t in (0 : ℝ)..T, p₁ t = 0 from sub_self B, mul_zero,
        sub_zero] at hnp_int
      linarith
    refine ⟨q, hq_meas, fun t ↦ by by_cases ht : t ∈ S <;> simp [q, ht],
      hq_eq_B.le.trans hp₁_le_p, hαq_le.trans hαp₁_le_αp⟩

/-- **Budget-constrained measurable bang–bang purification theorem**: for any measurable relaxed
sampling policy $w : \mathbb{R} \to \mathbb{R}^d$ taking values in $[0, 1]^d$ on $[0, T]$, there
exists a measurable binary bang–bang policy $w_{\mathrm{bb}} : \mathbb{R} \to \{0, 1\}^d$ with
neither larger cumulative sampling budget (`cumulativeBudget w_bb T ≤ cumulativeBudget w T`) nor
larger time-integrated multilinear cost on $[0, T]$. -/
theorem exists_measurable_bangBang_budget_le_intervalIntegral
    {d : Type*} [Fintype d] [DecidableEq d]
    {T : ℝ} (hT : 0 ≤ T) (c : ℝ → (d → Bool) → ℝ) (a : ℝ → d → ℝ)
    (hc_meas : ∀ η, Measurable fun t ↦ c t η) (ha_meas : ∀ j, Measurable fun t ↦ a t j)
    (hc_int : ∀ η, IntervalIntegrable (fun t ↦ c t η) volume 0 T)
    (ha_int : ∀ j, IntervalIntegrable (fun t ↦ a t j) volume 0 T)
    {w : ℝ → d → ℝ} (hw_meas : Measurable w)
    (hw_mem : ∀ t ∈ Icc 0 T, ∀ j, w t j ∈ Icc (0 : ℝ) 1) :
    ∃ w_bb : ℝ → d → ℝ,
      Measurable w_bb ∧
      (∀ t j, w_bb t j = 0 ∨ w_bb t j = 1) ∧
      cumulativeBudget w_bb T ≤ cumulativeBudget w T ∧
      IntervalIntegrable (fun t ↦ multilinearSamplingCost (c t) (a t) (w_bb t)) volume 0 T ∧
      (∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w_bb t)) ≤
        ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w t) := by
  have hcoord_int {u : ℝ → d → ℝ} (hu_meas : Measurable u)
      (hu_mem : ∀ t ∈ Icc 0 T, ∀ j, u t j ∈ Icc (0 : ℝ) 1) (j : d) :
      IntervalIntegrable (fun t ↦ u t j) volume 0 T := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
      ((measurable_pi_apply j).comp hu_meas).aestronglyMeasurable ?_
    refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_
    rw [uIoc_of_le hT] at ht
    have hut := hu_mem t (Ioc_subset_Icc_self ht) j
    dsimp only; rw [Real.norm_of_nonneg hut.1]; exact hut.2
  have hind : ∀ S : Finset d, ∃ w_S : ℝ → d → ℝ,
      Measurable w_S ∧
      (∀ t ∈ Icc 0 T, ∀ j, w_S t j ∈ Icc (0 : ℝ) 1) ∧
      (∀ j ∈ S, ∀ t, w_S t j = 0 ∨ w_S t j = 1) ∧
      cumulativeBudget w_S T ≤ cumulativeBudget w T ∧
      (∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w_S t)) ≤
        ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w t) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨w, hw_meas, hw_mem, by simp, le_rfl, le_rfl⟩
    | insert j₀ S hj₀_not ih =>
      obtain ⟨w_S, hwS_meas, hwS_mem, hwS_bin, hwS_bud, hwS_cost⟩ := ih
      let w₁ (t : ℝ) : d → ℝ := Function.update (w_S t) j₀ 1
      let w₀ (t : ℝ) : d → ℝ := Function.update (w_S t) j₀ 0
      have hw₁_meas : Measurable w₁ := measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp [w₁]
        · simp only [w₁, Function.update_of_ne hj]; exact (measurable_pi_apply j).comp hwS_meas
      have hw₀_meas : Measurable w₀ := measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp [w₀]
        · simp only [w₀, Function.update_of_ne hj]; exact (measurable_pi_apply j).comp hwS_meas
      have hw₁_mem : ∀ t ∈ Icc 0 T, ∀ j, w₁ t j ∈ Icc (0 : ℝ) 1 := fun t ht j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp [w₁]
        · simpa [w₁, hj] using hwS_mem t ht j
      have hw₀_mem : ∀ t ∈ Icc 0 T, ∀ j, w₀ t j ∈ Icc (0 : ℝ) 1 := fun t ht j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp [w₀]
        · simpa [w₀, hj] using hwS_mem t ht j
      obtain ⟨hcost₁_meas, hcost₁_int⟩ :=
        measurable_and_intervalIntegrable_multilinearSamplingCost hT hc_meas ha_meas hc_int ha_int
          hw₁_meas hw₁_mem
      obtain ⟨hcost₀_meas, hcost₀_int⟩ :=
        measurable_and_intervalIntegrable_multilinearSamplingCost hT hc_meas ha_meas hc_int ha_int
          hw₀_meas hw₀_mem
      let α (t : ℝ) : ℝ :=
        multilinearSamplingCost (c t) (a t) (w₁ t) - multilinearSamplingCost (c t) (a t) (w₀ t)
      obtain ⟨q, hq_meas, hq_bin, hq_bud, hq_cost⟩ :=
        exists_measurable_binary_purify_scalar hT (hcost₁_meas.sub hcost₀_meas)
          (hcost₁_int.sub hcost₀_int) ((measurable_pi_apply j₀).comp hwS_meas)
          (fun t ht ↦ hwS_mem t ht j₀)
      dsimp only [Function.comp_def] at hq_bud hq_cost
      let w' (t : ℝ) : d → ℝ := Function.update (w_S t) j₀ (q t)
      have hw'_meas : Measurable w' := measurable_pi_iff.mpr fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simpa [w'] using hq_meas
        · simp only [w', Function.update_of_ne hj]; exact (measurable_pi_apply j).comp hwS_meas
      have hw'_mem : ∀ t ∈ Icc 0 T, ∀ j, w' t j ∈ Icc (0 : ℝ) 1 := fun t ht j ↦ by
        by_cases hj : j = j₀
        · subst hj
          rcases hq_bin t with h0 | h1
          · simp [w', h0]
          · simp [w', h1]
        · simpa [w', hj] using hwS_mem t ht j
      have hw'_bin : ∀ j ∈ insert j₀ S, ∀ t, w' t j = 0 ∨ w' t j = 1 := fun j hj t ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hjS
        · simpa [w'] using hq_bin t
        · have hne : j ≠ j₀ := fun heq ↦ hj₀_not (heq ▸ hjS)
          simpa [w', hne] using hwS_bin j hjS t
      have hrest_int : IntervalIntegrable (fun t ↦ ∑ j ∈ Finset.univ.erase j₀, w_S t j)
          volume 0 T :=
        intervalIntegrable_finset_sum_fun (Finset.univ.erase j₀)
          fun j _ ↦ hcoord_int hwS_meas hwS_mem j
      have hq_int : IntervalIntegrable q volume 0 T := by
        simpa [w'] using hcoord_int hw'_meas hw'_mem j₀
      have hp_int : IntervalIntegrable (fun t ↦ w_S t j₀) volume 0 T :=
        hcoord_int hwS_meas hwS_mem j₀
      have hw'_bud : cumulativeBudget w' T ≤ cumulativeBudget w T := by
        have hbud_w' : cumulativeBudget w' T =
            (∫ t in (0 : ℝ)..T, q t) + ∫ t in (0 : ℝ)..T, ∑ j ∈ Finset.univ.erase j₀, w_S t j := by
          rw [cumulativeBudget_def, ← intervalIntegral.integral_add hq_int hrest_int]
          refine congrArg (fun f : ℝ → ℝ ↦ ∫ t in (0 : ℝ)..T, f t) (funext fun t ↦ ?_)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
          simp only [w', Function.update_self]
          congr 1; exact Finset.sum_congr rfl fun j hj ↦
            Function.update_of_ne (Finset.mem_erase.mp hj).1 (q t) (w_S t)
        have hbud_wS : cumulativeBudget w_S T =
            (∫ t in (0 : ℝ)..T, w_S t j₀) +
              ∫ t in (0 : ℝ)..T, ∑ j ∈ Finset.univ.erase j₀, w_S t j := by
          rw [cumulativeBudget_def, ← intervalIntegral.integral_add hp_int hrest_int]
          refine congrArg (fun f : ℝ → ℝ ↦ ∫ t in (0 : ℝ)..T, f t) (funext fun t ↦ ?_)
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
        linarith
      have hαq_int : IntervalIntegrable (fun t ↦ α t * q t) volume 0 T := by
        have heq : (fun t ↦ α t * q t) = fun t ↦
            multilinearSamplingCost (c t) (a t) (w' t) -
              multilinearSamplingCost (c t) (a t) (w₀ t) := funext fun t ↦ by
          have := multilinearSamplingCost_update_eq (c t) (a t) (w_S t) j₀ (q t)
          dsimp only [α, w', w₁, w₀] at this ⊢; linarith
        rw [heq]
        exact (measurable_and_intervalIntegrable_multilinearSamplingCost hT hc_meas ha_meas
          hc_int ha_int hw'_meas hw'_mem).2.sub hcost₀_int
      have hαp_int : IntervalIntegrable (fun t ↦ α t * w_S t j₀) volume 0 T := by
        have heq : (fun t ↦ α t * w_S t j₀) = fun t ↦
            multilinearSamplingCost (c t) (a t) (w_S t) -
              multilinearSamplingCost (c t) (a t) (w₀ t) := funext fun t ↦ by
          have := multilinearSamplingCost_update_eq (c t) (a t) (w_S t) j₀ (w_S t j₀)
          rw [Function.update_eq_self] at this
          dsimp only [α, w₁, w₀] at this ⊢; linarith
        rw [heq]
        exact (measurable_and_intervalIntegrable_multilinearSamplingCost hT hc_meas ha_meas
          hc_int ha_int hwS_meas hwS_mem).2.sub hcost₀_int
      have hw'_cost :
          (∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w' t)) ≤
            ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w t) := by
        have hcost_w' : ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w' t) =
            (∫ t in (0 : ℝ)..T, α t * q t) +
              ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w₀ t) := by
          rw [← intervalIntegral.integral_add hαq_int hcost₀_int]
          exact congrArg (fun f : ℝ → ℝ ↦ ∫ t in (0 : ℝ)..T, f t) (funext fun t ↦
            multilinearSamplingCost_update_eq (c t) (a t) (w_S t) j₀ (q t))
        have hcost_wS : ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w_S t) =
            (∫ t in (0 : ℝ)..T, α t * w_S t j₀) +
              ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) (a t) (w₀ t) := by
          rw [← intervalIntegral.integral_add hαp_int hcost₀_int]
          refine congrArg (fun f : ℝ → ℝ ↦ ∫ t in (0 : ℝ)..T, f t) (funext fun t ↦ ?_)
          simpa only [Function.update_eq_self] using
            multilinearSamplingCost_update_eq (c t) (a t) (w_S t) j₀ (w_S t j₀)
        change (∫ t in (0 : ℝ)..T, α t * q t) ≤ ∫ t in (0 : ℝ)..T, α t * w_S t j₀ at hq_cost
        linarith
      exact ⟨w', hw'_meas, hw'_mem, hw'_bin, hw'_bud, hw'_cost⟩
  obtain ⟨w_bb, hw_bb_meas, hw_bb_mem, hw_bb_bin, hw_bb_bud, hw_bb_cost⟩ := hind Finset.univ
  exact ⟨w_bb, hw_bb_meas, fun t j ↦ hw_bb_bin j (Finset.mem_univ j) t, hw_bb_bud,
    (measurable_and_intervalIntegrable_multilinearSamplingCost hT hc_meas ha_meas hc_int ha_int
      hw_bb_meas hw_bb_mem).2, hw_bb_cost⟩

private lemma continuous_finset_sum_fun {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma continuous_finset_prod_fun {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact Continuous.mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- **Budget-constrained measurable bang–bang optimality for the instantaneous Dirac-quadrature
optimal control problem**: for any horizon $0 \le T$, budget $K$, continuous particle trajectories
$x_p$, continuous sensor maps $h_{\mathrm{obs}}$, continuous strictly positive sensor noise
densities $p_\varepsilon$, nonnegative particle weights $m$ with positive total mass, and any
measurable relaxed policy $w$ taking values in $[0, 1]^d$ on $[0, T]$ with
`cumulativeBudget w T ≤ K`, there exists a measurable binary bang–bang policy $w_{\mathrm{bb}}$
satisfying `cumulativeBudget w_bb T ≤ K`,
`instDiracQuadMinObjective ... w_bb ≤ instDiracQuadMinObjective ... w`, and equivalently
`instDiracQuadObjective ... w ≤ instDiracQuadObjective ... w_bb`. -/
theorem exists_bangBang_optimal_instDiracQuadObjective
    {N Q d X Y : Type*} [Fintype N] [Fintype Q] [Fintype d] [DecidableEq d]
    [TopologicalSpace X] [TopologicalSpace Y] [Add Y] [Sub Y] [ContinuousAdd Y] [ContinuousSub Y]
    {T : ℝ} (hT : 0 ≤ T) (K : ℝ)
    {m : N → ℝ} (hm_nn : ∀ k, 0 ≤ m k) (hm_pos : 0 < ∑ k : N, m k)
    (s_q : Q → ℝ) (ξ_q : Q → d → Y)
    {p_ε : d → Y → ℝ} (hp_cont : ∀ j, Continuous (p_ε j)) (hp_pos : ∀ j y, 0 < p_ε j y)
    (H_ε : d → ℝ)
    {h_obs : d → X → Y} (hh_cont : ∀ j, Continuous (h_obs j))
    {x_p : N → ℝ → X} (hx_cont : ∀ k, Continuous (x_p k))
    {w : ℝ → d → ℝ} (hw_meas : Measurable w)
    (hw_mem : ∀ t ∈ Icc 0 T, ∀ j, w t j ∈ Icc (0 : ℝ) 1)
    (hw_bud : cumulativeBudget w T ≤ K) :
    ∃ w_bb : ℝ → d → ℝ,
      Measurable w_bb ∧
      (∀ t j, w_bb t j = 0 ∨ w_bb t j = 1) ∧
      cumulativeBudget w_bb T ≤ K ∧
      instDiracQuadMinObjective T m s_q ξ_q p_ε H_ε h_obs x_p w_bb ≤
        instDiracQuadMinObjective T m s_q ξ_q p_ε H_ε h_obs x_p w ∧
      instDiracQuadObjective T m s_q ξ_q p_ε H_ε h_obs x_p w ≤
        instDiracQuadObjective T m s_q ξ_q p_ε H_ε h_obs x_p w_bb := by
  let c (t : ℝ) (η : d → Bool) : ℝ :=
    ∑ k : N, ∑ q : Q,
      m k * s_q q *
        Real.log (diracQuadConfigLikelihood m p_ε h_obs (fun r ↦ x_p r t) (ξ_q q) η k)
  have hc_cont (η : d → Bool) : Continuous fun t ↦ c t η := by
    refine continuous_finset_sum_fun Finset.univ fun k _ ↦
      continuous_finset_sum_fun Finset.univ fun q _ ↦ continuous_const.mul ?_
    have hlik_cont : Continuous fun t ↦
        diracQuadConfigLikelihood m p_ε h_obs (fun r ↦ x_p r t) (ξ_q q) η k := by
      simp only [diracQuadConfigLikelihood_def]
      refine continuous_finset_sum_fun Finset.univ fun l _ ↦
        continuous_const.mul (continuous_finset_prod_fun Finset.univ fun j _ ↦ ?_)
      cases η j
      · exact continuous_const
      · exact (hp_cont j).comp
          ((((hh_cont j).comp (hx_cont k)).sub ((hh_cont j).comp (hx_cont l))).add continuous_const)
    exact hlik_cont.log fun t ↦
      (diracQuadConfigLikelihood_pos h_obs (fun r ↦ x_p r t) (ξ_q q) η k hm_nn hm_pos hp_pos).ne'
  obtain ⟨w_bb, hw_bb_meas, hw_bb_bin, hw_bb_bud, _, hw_bb_cost⟩ :=
    exists_measurable_bangBang_budget_le_intervalIntegral hT c (fun _ ↦ H_ε)
      (fun η ↦ (hc_cont η).measurable) (fun _ ↦ measurable_const)
      (fun η ↦ (hc_cont η).intervalIntegrable 0 T) (fun _ ↦ intervalIntegrable_const)
      hw_meas hw_mem
  have heq_min (u : ℝ → d → ℝ) :
      instDiracQuadMinObjective T m s_q ξ_q p_ε H_ε h_obs x_p u =
        ∫ t in (0 : ℝ)..T, multilinearSamplingCost (c t) H_ε (u t) := by
    rw [instDiracQuadMinObjective_def]
    refine congrArg (fun f : ℝ → ℝ ↦ ∫ t in (0 : ℝ)..T, f t) (funext fun t ↦ ?_)
    rw [instDiracQuadMinIntegrand_def, surrogateMinCostIntegrand_eq_multilinearSamplingCost]
  have hmin_le :
      instDiracQuadMinObjective T m s_q ξ_q p_ε H_ε h_obs x_p w_bb ≤
        instDiracQuadMinObjective T m s_q ξ_q p_ε H_ε h_obs x_p w := by
    rw [heq_min, heq_min]; exact hw_bb_cost
  refine ⟨w_bb, hw_bb_meas, hw_bb_bin, hw_bb_bud.trans hw_bud, hmin_le, ?_⟩
  rw [instDiracQuadMinObjective_eq_neg, instDiracQuadMinObjective_eq_neg] at hmin_le
  linarith

end BangBangOptimality

end Papers.arxiv_2603_26431
