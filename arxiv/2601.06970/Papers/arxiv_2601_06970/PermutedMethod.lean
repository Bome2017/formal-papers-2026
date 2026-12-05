/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose de Brito, Felipe Lara, Tran Van Thang,
   "Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions", arXiv:2601.06970,
   https://arxiv.org/abs/2601.06970. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_06970/README.md.
-/

public import Papers.arxiv_2601_06970.Preliminaries

import PaperLib.Optimization.MonotoneEquation.ChambolleDossal
import PaperLib.Optimization.VariationalAnalysis.ProxConvex.Criteria
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Deterministic Permuted-Order Splitting Proximal Point Algorithm (`arXiv:2601.06970`)

This module formalizes Section 3.1 of José de Brito, Felipe Lara, and Tran Van Thang,
*Splitting Proximal Point Algorithms for the Sum of Prox-Convex Functions* (`arXiv:2601.06970`):

- Finite-sum objective (`\eqref{main}`, `\eqref{equa1}`): `Papers.arxiv_2601_06970.sumObj` and
  `Papers.arxiv_2601_06970.realSumObj`, bridged by `sumObj_eq_coe_realSumObj` and
  `isMinOn_sumObj_iff_isMinOn_realSumObj`.
- Method 1: the deterministic permuted-order proximal splitting
  recurrence `IsPermutedOrbit` and its canonical `proxOn` realization `permutedOrbit`, with
  the required initial feasibility condition `x₀ ∈ K`.
- Lipschitz step bound (`\eqref{equa9}`): `IsPermutedOrbit.step_norm_le`.
- One-cycle quadratic descent inequality (Proposition 3.1,
  `\eqref{eq:permuted-rate}`): `IsPermutedOrbit.cycle_descent_ineq`.
- Strict Fejér decrease on cycles with positive suboptimality and small step size (Remark 3.1):
  `IsPermutedOrbit.strict_cycle_dist_lt`.
- Global convergence to a minimizer under Robbins–Monro step sizes in proper real inner product
  spaces and `EuclideanSpace ℝ (Fin d)` (Theorem 3.1): `IsPermutedOrbit.tendsto_isMinOn`.
- Cyclic-order specialization (Remark 3.2): `cyclicOrbit`, `cyclicOrbit_tendsto_isMinOn`.
- Non-additivity of prox-convexity (Remark 3.3): explicit Lipschitz prox-convex components
  `-x^2 - x` and `(1 / 2) * x^2 + x` on `[0, 2]` at `β = 1` whose sum `-x^2 / 2` is not
  prox-convex (`exists_proxConvex_sum_not_proxConvexOn`).

## Main declarations

- `Papers.arxiv_2601_06970.sumObj`, `Papers.arxiv_2601_06970.realSumObj`
- `Papers.arxiv_2601_06970.sumObj_eq_coe_realSumObj`,
  `Papers.arxiv_2601_06970.isMinOn_sumObj_iff_isMinOn_realSumObj`
- `Papers.arxiv_2601_06970.IsPermutedOrbit`, `Papers.arxiv_2601_06970.permutedOrbit`,
  `Papers.arxiv_2601_06970.permutedOrbit_isPermutedOrbit`
- `Papers.arxiv_2601_06970.IsPermutedOrbit.step_norm_le` (`\eqref{equa9}`)
- `Papers.arxiv_2601_06970.IsPermutedOrbit.cycle_descent_ineq`
- `Papers.arxiv_2601_06970.IsPermutedOrbit.strict_cycle_dist_lt`
- `Papers.arxiv_2601_06970.IsPermutedOrbit.tendsto_isMinOn`
- `Papers.arxiv_2601_06970.cyclicOrbit`,
  `Papers.arxiv_2601_06970.cyclicOrbit_tendsto_isMinOn`
- `Papers.arxiv_2601_06970.exists_proxConvex_sum_not_proxConvexOn`
-/

public section

namespace Papers.arxiv_2601_06970

open Filter Finset Metric Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal InnerProductSpace

section SumObjective

/-- Extended-real finite sum objective `f(x) := ∑ i, f_i(x)` (`\eqref{main}`, `\eqref{equa1}`). -/
noncomputable def sumObj {N : ℕ} {H : Type*} (f : Fin N → H → EReal) (x : H) : EReal :=
  ∑ i : Fin N, f i x

/-- Definitional unfolding of `Papers.arxiv_2601_06970.sumObj`. -/
theorem sumObj_def {N : ℕ} {H : Type*} (f : Fin N → H → EReal) (x : H) :
    sumObj f x = ∑ i : Fin N, f i x := by
  rfl

/-- Evaluation of `Papers.arxiv_2601_06970.sumObj`. -/
@[simp, grind =]
theorem sumObj_apply {N : ℕ} {H : Type*} (f : Fin N → H → EReal) (x : H) :
    sumObj f x = ∑ i : Fin N, f i x := by
  rfl

/-- Real-valued finite sum objective `∑ i, (f_i x).toReal`. -/
noncomputable def realSumObj {N : ℕ} {H : Type*} (f : Fin N → H → EReal) (x : H) : ℝ :=
  ∑ i : Fin N, (f i x).toReal

/-- Definitional unfolding of `Papers.arxiv_2601_06970.realSumObj`. -/
theorem realSumObj_def {N : ℕ} {H : Type*} (f : Fin N → H → EReal) (x : H) :
    realSumObj f x = ∑ i : Fin N, (f i x).toReal := by
  rfl

/-- Evaluation of `Papers.arxiv_2601_06970.realSumObj`. -/
@[simp, grind =]
theorem realSumObj_apply {N : ℕ} {H : Type*} (f : Fin N → H → EReal) (x : H) :
    realSumObj f x = ∑ i : Fin N, (f i x).toReal := by
  rfl

/-- When every component `f i x` is finite (`≠ ⊥` and `≠ ⊤`), `sumObj f x` equals the coercion
of `realSumObj f x` to `EReal`. -/
theorem sumObj_eq_coe_realSumObj {N : ℕ} {H : Type*} {f : Fin N → H → EReal} {x : H}
    (hbot : ∀ i : Fin N, f i x ≠ ⊥) (htop : ∀ i : Fin N, f i x ≠ ⊤) :
    sumObj f x = (realSumObj f x : EReal) := by
  let coeHom : ℝ →+ EReal :=
    { toFun := Real.toEReal, map_zero' := EReal.coe_zero, map_add' := EReal.coe_add }
  have hsum :
      ((∑ i : Fin N, (f i x).toReal : ℝ) : EReal) = ∑ i : Fin N, ((f i x).toReal : EReal) :=
    map_sum coeHom (fun i : Fin N ↦ (f i x).toReal) Finset.univ
  rw [sumObj_apply, realSumObj_apply, hsum]
  exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (htop i) (hbot i)).symm

/-- On a set `K` where every component `f i` is finite (`≠ ⊥` and `≠ ⊤`), `x ∈ K` minimizes
`sumObj f` on `K` if and only if `x` minimizes `realSumObj f` on `K`. -/
theorem isMinOn_sumObj_iff_isMinOn_realSumObj {N : ℕ} {H : Type*}
    {f : Fin N → H → EReal} {K : Set H} {x : H}
    (hbot : ∀ i : Fin N, ∀ y ∈ K, f i y ≠ ⊥) (htop : ∀ i : Fin N, ∀ y ∈ K, f i y ≠ ⊤)
    (hx : x ∈ K) :
    IsMinOn (sumObj f) K x ↔ IsMinOn (realSumObj f) K x := by
  rw [isMinOn_iff, isMinOn_iff]
  refine forall₂_congr fun y hy ↦ ?_
  rw [sumObj_eq_coe_realSumObj (fun i ↦ hbot i x hx) (fun i ↦ htop i x hx),
    sumObj_eq_coe_realSumObj (fun i ↦ hbot i y hy) (fun i ↦ htop i y hy), EReal.coe_le_coe_iff]

/-- On `K`, if every `f i` is finite and `L`-Lipschitz, then `realSumObj f` is `N * L`-Lipschitz
and continuous on `K`. -/
theorem continuousOn_realSumObj_of_lipschitz {N : ℕ} {H : Type*} [NormedAddCommGroup H]
    {f : Fin N → H → EReal} {K : Set H} {L : ℝ}
    (hlip : ∀ i : Fin N, ∀ x ∈ K, ∀ y ∈ K, |(f i x).toReal - (f i y).toReal| ≤ L * ‖x - y‖) :
    ContinuousOn (realSumObj f) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  set M : ℝ := max ((N : ℝ) * L) 1
  have hM : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, domRestrict_apply, domRestrict_apply, realSumObj_apply, realSumObj_apply,
    ← Finset.sum_sub_distrib]
  have hsum :
      |∑ i : Fin N, ((f i y.1).toReal - (f i x.1).toReal)| ≤
        ∑ i : Fin N, |(f i y.1).toReal - (f i x.1).toReal| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ i : Fin N, |(f i y.1).toReal - (f i x.1).toReal| ≤ L * dist y x := fun i ↦ by
    simpa only [Subtype.dist_eq, dist_eq_norm] using hlip i y.1 y.2 x.1 x.2
  have hsum_le :
      ∑ i : Fin N, |(f i y.1).toReal - (f i x.1).toReal| ≤ (N : ℝ) * L * dist y x := by
    calc ∑ i : Fin N, |(f i y.1).toReal - (f i x.1).toReal|
        ≤ ∑ _ : Fin N, L * dist y x := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ) * L * dist y x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hM_le : (N : ℝ) * L * dist y x ≤ M * dist y x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  have hlt : M * dist y x < ε := by
    have := mul_lt_mul_of_pos_left hy hM
    rwa [mul_div_cancel₀ _ hM.ne'] at this
  linarith

end SumObjective

section PermutedSequence

/-- Predicate expressing that `x : ℕ → H` satisfies the Method 1
permuted-order proximal recurrence on `K` with initial feasibility `x 0 ∈ K`. -/
def IsPermutedOrbit {N : ℕ} {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0)
    (π : ℕ → Equiv.Perm (Fin N)) (x : ℕ → H) : Prop :=
  x 0 ∈ K ∧
    ∀ k : ℕ, ∀ j : Fin N,
      x (k * N + j.val + 1) ∈ proxSetOn (f (π k j)) K (β k) (x (k * N + j.val))

/-- Definitional unfolding of `Papers.arxiv_2601_06970.IsPermutedOrbit`. -/
theorem isPermutedOrbit_def {N : ℕ} {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0)
    (π : ℕ → Equiv.Perm (Fin N)) (x : ℕ → H) :
    IsPermutedOrbit f K β π x =
      (x 0 ∈ K ∧
        ∀ k : ℕ, ∀ j : Fin N,
          x (k * N + j.val + 1) ∈ proxSetOn (f (π k j)) K (β k) (x (k * N + j.val))) := by
  rfl

/-- Characterization of `Papers.arxiv_2601_06970.IsPermutedOrbit`. -/
@[simp, grind =]
theorem isPermutedOrbit_iff {N : ℕ} {H : Type*} [PseudoEMetricSpace H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0}
    {π : ℕ → Equiv.Perm (Fin N)} {x : ℕ → H} :
    IsPermutedOrbit f K β π x ↔
      x 0 ∈ K ∧
        ∀ k : ℕ, ∀ j : Fin N,
          x (k * N + j.val + 1) ∈ proxSetOn (f (π k j)) K (β k) (x (k * N + j.val)) := by
  exact Iff.rfl

/-- Canonical `proxOn` realization of Method 1 starting at `x₀`. -/
noncomputable def permutedOrbit {N : ℕ} [NeZero N] {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0)
    (π : ℕ → Equiv.Perm (Fin N)) (x₀ : H) : ℕ → H :=
  Nat.rec x₀ fun m cur ↦
    proxOn (f (π (m / N) ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩)) K (β (m / N)) cur

/-- Initial value of `Papers.arxiv_2601_06970.permutedOrbit`. -/
@[simp, grind =]
theorem permutedOrbit_zero {N : ℕ} [NeZero N] {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0)
    (π : ℕ → Equiv.Perm (Fin N)) (x₀ : H) :
    permutedOrbit f K β π x₀ 0 = x₀ := by
  rfl

/-- Recursive step of `Papers.arxiv_2601_06970.permutedOrbit`. -/
theorem permutedOrbit_succ {N : ℕ} [NeZero N] {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0)
    (π : ℕ → Equiv.Perm (Fin N)) (x₀ : H) (m : ℕ) :
    permutedOrbit f K β π x₀ (m + 1) =
      proxOn (f (π (m / N) ⟨m % N, Nat.mod_lt m (NeZero.pos N)⟩)) K (β (m / N))
        (permutedOrbit f K β π x₀ m) := by
  rfl

/-- Cycle-indexed step identity for `Papers.arxiv_2601_06970.permutedOrbit`. -/
theorem permutedOrbit_cycle_step {N : ℕ} [NeZero N] {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0)
    (π : ℕ → Equiv.Perm (Fin N)) (x₀ : H) (k : ℕ) (j : Fin N) :
    permutedOrbit f K β π x₀ (k * N + j.val + 1) =
      proxOn (f (π k j)) K (β k) (permutedOrbit f K β π x₀ (k * N + j.val)) := by
  rw [permutedOrbit_succ]
  have hN : 0 < N := NeZero.pos N
  have hdiv : (k * N + j.val) / N = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt j.isLt,
      zero_add]
  have hmod : (⟨(k * N + j.val) % N, Nat.mod_lt _ hN⟩ : Fin N) = j := by
    ext
    dsimp only
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  rw [hdiv, hmod]

/-- Every iterate of a `Papers.arxiv_2601_06970.IsPermutedOrbit` remains in `K`. -/
theorem IsPermutedOrbit.mem_K {N : ℕ} [NeZero N] {H : Type*} [PseudoMetricSpace H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0}
    {π : ℕ → Equiv.Perm (Fin N)} {x : ℕ → H}
    (hx : IsPermutedOrbit f K β π x) (hβ : ∀ k, 0 < β k)
    (hbot : ∀ i y, f i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤) (l : ℕ) :
    x l ∈ K := by
  induction l with
  | zero => exact hx.1
  | succ m _ =>
    have hN : 0 < N := NeZero.pos N
    set k : ℕ := m / N
    set j : Fin N := ⟨m % N, Nat.mod_lt m hN⟩
    have hm : k * N + j.val = m := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod m N
    have hmem := hx.2 k j
    rw [hm] at hmem
    exact mem_of_mem_proxSetOn (hβ k) (hbot (π k j)) (hdom (π k j)) hmem

/-- When `x₀ ∈ K` and each component `f i` is prox-convex on `K` at every step `β k`, the
canonical `permutedOrbit` satisfies `IsPermutedOrbit` (and maintains `permutedOrbit ... l ∈ K`). -/
theorem permutedOrbit_isPermutedOrbit {N : ℕ} [NeZero N] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0}
    (π : ℕ → Equiv.Perm (Fin N)) {x₀ : H} {α : ℝ}
    (hx₀ : x₀ ∈ K) (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤) :
    IsPermutedOrbit f K β π (permutedOrbit f K β π x₀) := by
  have hmem : ∀ l : ℕ, permutedOrbit f K β π x₀ l ∈ K := by
    intro l
    induction l with
    | zero => simpa using hx₀
    | succ m ih =>
      rw [permutedOrbit_succ]
      exact (hpc (m / N) _).proxOn_mem_K (hbot _) (hdom _) ih
  refine isPermutedOrbit_iff.mpr ⟨by simpa using hx₀, fun k j ↦ ?_⟩
  rw [permutedOrbit_cycle_step]
  exact (hpc k (π k j)).proxOn_mem_proxSetOn (hmem (k * N + j.val))

end PermutedSequence

section StepBound

/-- **Lipschitz step-length bound (`\eqref{equa9}`)**: at cycle `k` and inner step `j`,
`‖x (k * N + j.val + 1) - x (k * N + j.val)‖ ≤ 2 * (β k : ℝ) * L`. -/
theorem IsPermutedOrbit.step_norm_le {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0}
    {π : ℕ → Equiv.Perm (Fin N)} {x : ℕ → H}
    (hx : IsPermutedOrbit f K β π x) (hβ : ∀ k, 0 < β k)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    (k : ℕ) (j : Fin N) :
    ‖x (k * N + j.val + 1) - x (k * N + j.val)‖ ≤ 2 * (β k : ℝ) * L := by
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨x 0, hx.1, htop i (x 0) hx.1⟩
  have hzK : x (k * N + j.val) ∈ K := hx.mem_K hβ hbot hdom (k * N + j.val)
  have hxbarK : x (k * N + j.val + 1) ∈ K := hx.mem_K hβ hbot hdom (k * N + j.val + 1)
  refine norm_sub_le_of_mem_proxSetOn_lipschitzOn (hβ k) (hbot (π k j)) hzK
    (htop (π k j) _ hzK) (hx.2 k j) hL ?_
  have h1 := hlip (π k j) _ hzK _ hxbarK
  rw [norm_sub_rev] at h1
  exact (le_abs_self _).trans h1

private lemma tendsto_zero_of_tendsto_sq_norm {H : Type*} [NormedAddCommGroup H]
    {x_seq : ℕ → H} {x_star : H}
    (hlim : Tendsto (fun k ↦ ‖x_seq k - x_star‖ ^ 2) atTop (𝓝 0)) :
    Tendsto x_seq atTop (𝓝 x_star) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := hlim.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun k ↦ ?_
  exact Real.sqrt_sq (norm_nonneg (x_seq k - x_star))

end StepBound

section ConvergenceAnalysis

variable {N : ℕ} [NeZero N] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Proposition 3.1 (`\label{prop:permuted}`, `\eqref{eq:permuted-rate}`)**: for any `y ∈ K`
and every cycle `k : ℕ`,
`‖x ((k + 1) * N) - y‖ ^ 2 ≤ ‖x (k * N) - y‖ ^ 2 - (2 * (β k) / α) * (f(x_{kN}) - f(y)) +
  2 * L ^ 2 * N * (N + 1) * β_k ^ 2 / α`. -/
theorem IsPermutedOrbit.cycle_descent_ineq
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0}
    {π : ℕ → Equiv.Perm (Fin N)} {x : ℕ → H}
    (hx : IsPermutedOrbit f K β π x) {α : ℝ}
    (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    (k : ℕ) {y : H} (hyK : y ∈ K) :
    ‖x ((k + 1) * N) - y‖ ^ 2 ≤
      ‖x (k * N) - y‖ ^ 2 -
        (2 * (β k : ℝ) / α) * (realSumObj f (x (k * N)) - realSumObj f y) +
        (2 * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) * (β k : ℝ) ^ 2) / α := by
  have hβ : ∀ m, 0 < β m := fun m ↦ (hpc m ⟨0, NeZero.pos N⟩).beta_pos
  have hα : 0 < α := (hpc k ⟨0, NeZero.pos N⟩).alpha_pos
  have hβk : (0 : ℝ) < β k := NNReal.coe_pos.mpr (hβ k)
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨y, hyK, htop i y hyK⟩
  have hstep_sq : ∀ j : Fin N,
      ‖x (k * N + j.val + 1) - y‖ ^ 2 - ‖x (k * N + j.val) - y‖ ^ 2 ≤
        -(2 * (β k : ℝ) / α) *
          ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) y).toReal) := by
    intro j
    have hzK : x (k * N + j.val) ∈ K := hx.mem_K hβ hbot hdom (k * N + j.val)
    have hdesc := three_point_prox_descent (hpc k (π k j)) (hbot (π k j)) (hdom (π k j))
      hzK (hx.2 k j) hyK (htop (π k j) y hyK)
    have hmul : 2 * (β k : ℝ) / α *
        ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) y).toReal) ≤
        ‖x (k * N + j.val) - y‖ ^ 2 - ‖x (k * N + j.val + 1) - y‖ ^ 2 := by
      have hpos : 0 < 2 * (β k : ℝ) / α := by positivity
      have hm := mul_le_mul_of_nonneg_left hdesc hpos.le
      have hcancel :
          2 * (β k : ℝ) / α * (α / (2 * (β k : ℝ)) *
            (‖x (k * N + j.val) - y‖ ^ 2 - ‖x (k * N + j.val + 1) - y‖ ^ 2)) =
            ‖x (k * N + j.val) - y‖ ^ 2 - ‖x (k * N + j.val + 1) - y‖ ^ 2 := by
        field_simp [hα.ne', hβk.ne']
      linarith
    linarith
  have hsum_step :
      ‖x ((k + 1) * N) - y‖ ^ 2 - ‖x (k * N) - y‖ ^ 2 ≤
        -(2 * (β k : ℝ) / α) *
          ∑ j : Fin N, ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) y).toReal) := by
    have htel :
        ∑ j : Fin N, (‖x (k * N + j.val + 1) - y‖ ^ 2 - ‖x (k * N + j.val) - y‖ ^ 2) =
          ‖x ((k + 1) * N) - y‖ ^ 2 - ‖x (k * N) - y‖ ^ 2 := by
      rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ ‖x (k * N + m + 1) - y‖ ^ 2 - ‖x (k * N + m) - y‖ ^ 2)]
      have h := Finset.sum_range_sub (fun m ↦ ‖x (k * N + m) - y‖ ^ 2) N
      simpa only [Nat.add_assoc, Nat.add_mul, one_mul, Nat.add_zero] using h
    calc ‖x ((k + 1) * N) - y‖ ^ 2 - ‖x (k * N) - y‖ ^ 2
        = ∑ j : Fin N, (‖x (k * N + j.val + 1) - y‖ ^ 2 - ‖x (k * N + j.val) - y‖ ^ 2) :=
          htel.symm
      _ ≤ ∑ j : Fin N, -(2 * (β k : ℝ) / α) *
            ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) y).toReal) :=
          Finset.sum_le_sum fun j _ ↦ hstep_sq j
      _ = -(2 * (β k : ℝ) / α) *
            ∑ j : Fin N, ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) y).toReal) := by
          rw [Finset.mul_sum]
  have hwalk : ∀ m ≤ N,
      ‖x (k * N + m) - x (k * N)‖ ≤ (m : ℝ) * (2 * (β k : ℝ) * L) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < N := hm
      have htri :
          ‖x (k * N + (m + 1)) - x (k * N)‖ ≤
            ‖x (k * N + m + 1) - x (k * N + m)‖ + ‖x (k * N + m) - x (k * N)‖ := by
        simpa only [Nat.add_assoc] using norm_sub_le_norm_sub_add_norm_sub
          (x (k * N + m + 1)) (x (k * N + m)) (x (k * N))
      have hstep := hx.step_norm_le hβ hbot htop hL hlip k ⟨m, hm_lt⟩
      have hih := ih (Nat.le_of_lt hm_lt)
      push_cast
      linarith
  have hcomp_diff : ∀ j : Fin N,
      -2 * (β k : ℝ) * L ^ 2 * ((j.val : ℝ) + 1) ≤
        (f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) (x (k * N))).toReal := by
    intro j
    have hx1K : x (k * N + j.val + 1) ∈ K := hx.mem_K hβ hbot hdom _
    have hx0K : x (k * N) ∈ K := hx.mem_K hβ hbot hdom _
    have hlip_j := hlip (π k j) _ hx0K _ hx1K
    have hwalk_j : ‖x (k * N) - x (k * N + j.val + 1)‖ ≤
        ((j.val : ℝ) + 1) * (2 * (β k : ℝ) * L) := by
      rw [norm_sub_rev, show k * N + j.val + 1 = k * N + (j.val + 1) by omega]
      simpa only [Nat.cast_add, Nat.cast_one] using hwalk (j.val + 1) j.isLt
    have hmul_L : L * ‖x (k * N) - x (k * N + j.val + 1)‖ ≤
        L * (((j.val : ℝ) + 1) * (2 * (β k : ℝ) * L)) :=
      mul_le_mul_of_nonneg_left hwalk_j hL
    have hle_abs := le_abs_self ((f (π k j) (x (k * N))).toReal -
      (f (π k j) (x (k * N + j.val + 1))).toReal)
    linarith
  have hsum_perm :
      ∑ j : Fin N, ((f (π k j) (x (k * N))).toReal - (f (π k j) y).toReal) =
        realSumObj f (x (k * N)) - realSumObj f y := by
    simp only [Finset.sum_sub_distrib, realSumObj_apply]
    rw [Equiv.sum_comp (π k) (fun i ↦ (f i (x (k * N))).toReal),
      Equiv.sum_comp (π k) (fun i ↦ (f i y).toReal)]
  have hsum_tri : (∑ j : Fin N, ((j.val : ℝ) + 1)) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (j : ℝ) + 1)]
    have hnat : ∀ m : ℕ, 2 * ∑ j ∈ Finset.range m, (j + 1) = m * (m + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hreal : 2 * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) = (N : ℝ) * ((N : ℝ) + 1) := by
      exact_mod_cast hnat N
    linarith
  have hsum_lb :
      realSumObj f (x (k * N)) - realSumObj f y -
        (β k : ℝ) * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) ≤
        ∑ j : Fin N, ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) y).toReal) := by
    have hsplit :
        ∑ j : Fin N, ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) y).toReal) =
          ∑ j : Fin N, ((f (π k j) (x (k * N))).toReal - (f (π k j) y).toReal) +
          ∑ j : Fin N,
            ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) (x (k * N))).toReal) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have htail :
        -((β k : ℝ) * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1)) ≤
          ∑ j : Fin N,
            ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) (x (k * N))).toReal) := by
      have h1 :
          ∑ j : Fin N, (-2 * (β k : ℝ) * L ^ 2 * ((j.val : ℝ) + 1)) ≤
            ∑ j : Fin N,
              ((f (π k j) (x (k * N + j.val + 1))).toReal - (f (π k j) (x (k * N))).toReal) :=
        Finset.sum_le_sum fun j _ ↦ hcomp_diff j
      have h2 :
          ∑ j : Fin N, (-2 * (β k : ℝ) * L ^ 2 * ((j.val : ℝ) + 1)) =
            -((β k : ℝ) * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1)) := by
        rw [← Finset.mul_sum, hsum_tri]
        ring
      linarith
    rw [hsplit, hsum_perm]
    linarith
  have hmul_pos : 0 ≤ 2 * (β k : ℝ) / α := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hsum_lb hmul_pos
  have hfinal_id :
      2 * (β k : ℝ) / α *
          (realSumObj f (x (k * N)) - realSumObj f y -
            (β k : ℝ) * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1)) =
        (2 * (β k : ℝ) / α) * (realSumObj f (x (k * N)) - realSumObj f y) -
          (2 * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) * (β k : ℝ) ^ 2) / α := by
    field_simp [hα.ne']
  linarith

/-- **Remark 3.1**: if `y ∈ K` minimizes `realSumObj f` on `K`,
`realSumObj f y < realSumObj f (x (k * N))`, and
`(β k : ℝ) * L ^ 2 * N * (N + 1) < realSumObj f (x (k * N)) - realSumObj f y`, then the
squared distance to `y` decreases strictly across cycle `k`. -/
theorem IsPermutedOrbit.strict_cycle_dist_lt
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0}
    {π : ℕ → Equiv.Perm (Fin N)} {x : ℕ → H}
    (hx : IsPermutedOrbit f K β π x) {α : ℝ}
    (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    {k : ℕ} {y : H} (hyK : y ∈ K)
    (hstep : (β k : ℝ) * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) <
      realSumObj f (x (k * N)) - realSumObj f y) :
    ‖x ((k + 1) * N) - y‖ ^ 2 < ‖x (k * N) - y‖ ^ 2 := by
  have hdesc := hx.cycle_descent_ineq hpc hbot htop hL hlip k hyK
  have hα : 0 < α := (hpc k ⟨0, NeZero.pos N⟩).alpha_pos
  have hβk : (0 : ℝ) < β k := NNReal.coe_pos.mpr (hpc k ⟨0, NeZero.pos N⟩).beta_pos
  have hcoef_pos : 0 < 2 * (β k : ℝ) / α := by positivity
  have hneg :
      -(2 * (β k : ℝ) / α) * (realSumObj f (x (k * N)) - realSumObj f y) +
        (2 * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) * (β k : ℝ) ^ 2) / α < 0 := by
    have hfactor :
        -(2 * (β k : ℝ) / α) * (realSumObj f (x (k * N)) - realSumObj f y) +
          (2 * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) * (β k : ℝ) ^ 2) / α =
          (2 * (β k : ℝ) / α) *
            ((β k : ℝ) * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) -
              (realSumObj f (x (k * N)) - realSumObj f y)) := by
      field_simp [hα.ne']
      ring
    rw [hfactor]
    exact mul_neg_of_pos_of_neg hcoef_pos (sub_neg.mpr hstep)
  linarith

/-- Given nonnegative step sizes `β` with `¬ Summable β` and nonnegative gaps `gap` satisfying
`Summable (fun k ↦ β k * gap k)`, there exists a strictly increasing subsequence along which
`gap (φ m) → 0`. -/
theorem exists_subseq_gap_tendsto_zero {β gap : ℕ → ℝ}
    (hβ0 : ∀ k, 0 ≤ β k) (hgap0 : ∀ k, 0 ≤ gap k)
    (hβ_nsum : ¬ Summable β) (hsum : Summable (fun k ↦ β k * gap k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun m ↦ gap (φ m)) atTop (𝓝 0) := by
  have hclose : ∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ k ≥ M, gap k < ε := by
    intro M ε hε
    by_contra! hge
    have hshift_sum : Summable (fun k ↦ β (k + M)) := by
      refine Summable.of_nonneg_of_le (fun k ↦ hβ0 (k + M)) (fun k ↦ ?_)
        ((hsum.comp_injective (add_left_injective M)).mul_left ε⁻¹)
      have h1 : ε ≤ gap (k + M) := hge (k + M) (Nat.le_add_left M k)
      have h2 : β (k + M) * ε ≤ β (k + M) * gap (k + M) :=
        mul_le_mul_of_nonneg_left h1 (hβ0 (k + M))
      have h3 : ε⁻¹ * (β (k + M) * ε) = β (k + M) := by field_simp [hε.ne']
      have h4 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε.le)
      dsimp only [Function.comp_apply]
      linarith
    exact hβ_nsum ((summable_nat_add_iff M).mp hshift_sum)
  choose idx hidx_ge hidx_lt using hclose
  let φ : ℕ → ℕ := Nat.rec (idx 0 1 one_pos) fun m prev ↦
    idx (prev + 1) (1 / ((m : ℝ) + 2)) (by positivity)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun m ↦ by
    dsimp [φ]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ m))
      (hidx_ge (φ m + 1) (1 / ((m : ℝ) + 2)) (by positivity))
  have hφ_bd : ∀ m : ℕ, gap (φ m) < 1 / ((m : ℝ) + 1) := by
    intro m
    cases m with
    | zero => simpa [φ] using hidx_lt 0 1 one_pos
    | succ m =>
      have htwo : ((m : ℝ) + 1 + 1) = (m : ℝ) + 2 := by ring
      simpa [φ, Nat.cast_add, Nat.cast_one, htwo] using
        hidx_lt (φ m + 1) (1 / ((m : ℝ) + 2)) (by positivity)
  refine ⟨φ, hφ_strict, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ hgap0 (φ m))
    fun m ↦ (hφ_bd m).le

/-- **Theorem 3.1**: on a proper real inner product space (such as `ℝⁿ = EuclideanSpace ℝ (Fin d)`),
under closed `K`, `IsProxConvexAtOn α (β k) (f i) K K` (`0 < α`, `0 < β k`), common Lipschitz
constant `L ≥ 0` on `K`, Robbins–Monro step sizes `∑ β_k = ∞` and `∑ β_k ^ 2 < ∞`, and
nonemptiness of `argmin_K f`, any sequence generated by Method 1 (`IsPermutedOrbit`) converges to
a global minimizer of `realSumObj f` on `K`. -/
theorem IsPermutedOrbit.tendsto_isMinOn [ProperSpace H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0}
    {π : ℕ → Equiv.Perm (Fin N)} {x : ℕ → H}
    (hx : IsPermutedOrbit f K β π x) (hK : IsClosed K) {α : ℝ}
    (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    (hβ_nsum : ¬ Summable (fun k ↦ (β k : ℝ)))
    (hβ_sq : Summable (fun k ↦ (β k : ℝ) ^ 2))
    (hmin : ∃ x_star ∈ K, IsMinOn (realSumObj f) K x_star) :
    ∃ x_star ∈ K, IsMinOn (realSumObj f) K x_star ∧ Tendsto x atTop (𝓝 x_star) := by
  have hβ : ∀ k, 0 < β k := fun k ↦ (hpc k ⟨0, NeZero.pos N⟩).beta_pos
  have hα : 0 < α := (hpc 0 ⟨0, NeZero.pos N⟩).alpha_pos
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨x 0, hx.1, htop i (x 0) hx.1⟩
  have hmemK : ∀ l, x l ∈ K := hx.mem_K hβ hbot hdom
  have hqf_anchor : ∀ y ∈ K, IsMinOn (realSumObj f) K y →
      Summable (fun k ↦ (β k : ℝ) * (realSumObj f (x (k * N)) - realSumObj f y)) ∧
      ∃ l ≥ 0, Tendsto (fun k ↦ ‖x (k * N) - y‖ ^ 2) atTop (𝓝 l) := by
    intro y hyK hymin
    set u : ℕ → ℝ := fun k ↦ ‖x (k * N) - y‖ ^ 2
    set b : ℕ → ℝ := fun k ↦ (2 * (β k : ℝ) / α) * (realSumObj f (x (k * N)) - realSumObj f y)
    set ε : ℕ → ℝ := fun k ↦ (2 * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) / α) * (β k : ℝ) ^ 2
    have hu : ∀ k, 0 ≤ u k := fun k ↦ sq_nonneg _
    have hb : ∀ k, 0 ≤ b k := fun k ↦ by
      have hgap : 0 ≤ realSumObj f (x (k * N)) - realSumObj f y :=
        sub_nonneg.mpr (isMinOn_iff.mp hymin _ (hmemK (k * N)))
      have hcoef : 0 ≤ 2 * (β k : ℝ) / α := by positivity
      exact mul_nonneg hcoef hgap
    have hε : ∀ k, 0 ≤ ε k := fun k ↦ by positivity
    have hrec : ∀ k, u (k + 1) ≤ u k - b k + ε k := fun k ↦ by
      have hd := hx.cycle_descent_ineq hpc hbot htop hL hlip k hyK
      have heps :
          (2 * L ^ 2 * (N : ℝ) * ((N : ℝ) + 1) * (β k : ℝ) ^ 2) / α = ε k := by
        dsimp only [ε]; ring
      dsimp only [u, b]
      linarith
    have hε_sum : Summable ε := hβ_sq.mul_left _
    obtain ⟨hl, hb_sum, _⟩ := MonotoneEquation.quasi_fejer_additive_bounds hu hb hε hrec hε_sum
    have hgap_sum : Summable (fun k ↦ (β k : ℝ) * (realSumObj f (x (k * N)) - realSumObj f y)) := by
      have heq : (fun k ↦ (β k : ℝ) * (realSumObj f (x (k * N)) - realSumObj f y)) =
          fun k ↦ (α / 2) * b k := by
        ext k
        dsimp only [b]
        field_simp [hα.ne']
      rw [heq]
      exact hb_sum.mul_left (α / 2)
    exact ⟨hgap_sum, hl⟩
  obtain ⟨x_star₀, hx_star₀K, hx_star₀_min⟩ := hmin
  obtain ⟨hgap_sum, l₀, _, hl₀⟩ := hqf_anchor x_star₀ hx_star₀K hx_star₀_min
  obtain ⟨φ, hφ_strict, hφ_gap⟩ := exists_subseq_gap_tendsto_zero (fun k ↦ (β k).coe_nonneg)
    (fun k ↦ sub_nonneg.mpr (isMinOn_iff.mp hx_star₀_min _ (hmemK (k * N)))) hβ_nsum hgap_sum
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ k : ℕ, dist (x (k * N)) x_star₀ ≤ R := by
    obtain ⟨C, hC⟩ := hl₀.bddAbove_range
    refine ⟨Real.sqrt (max C 0), fun k ↦ ?_⟩
    rw [dist_eq_norm]
    have hle : ‖x (k * N) - x_star₀‖ ^ 2 ≤ max C 0 :=
      (hC (Set.mem_range_self k)).trans (le_max_left C 0)
    exact Real.le_sqrt_of_sq_le hle
  have hbdd : Bornology.IsBounded (Metric.closedBall x_star₀ R) := isBounded_closedBall
  obtain ⟨x_star, _, ψ, hψ_strict, hψ_lim⟩ :=
    tendsto_subseq_of_bounded hbdd fun m ↦ mem_closedBall.mpr (hR (φ m))
  have hx_starK : x_star ∈ K :=
    hK.mem_of_tendsto hψ_lim (Eventually.of_forall fun j ↦ hmemK (φ (ψ j) * N))
  have hf_cont : ContinuousOn (realSumObj f) K := continuousOn_realSumObj_of_lipschitz hlip
  have hval_lim1 : Tendsto (fun j ↦ realSumObj f (x (φ (ψ j) * N))) atTop
      (𝓝 (realSumObj f x_star)) :=
    (hf_cont x_star hx_starK).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hψ_lim, Eventually.of_forall fun j ↦ hmemK (φ (ψ j) * N)⟩)
  have hval_lim2 : Tendsto (fun j ↦ realSumObj f (x (φ (ψ j) * N))) atTop
      (𝓝 (realSumObj f x_star₀)) := by
    have h1 : Tendsto (fun m ↦ realSumObj f (x (φ m * N))) atTop (𝓝 (realSumObj f x_star₀)) := by
      simpa only [sub_add_cancel, zero_add] using hφ_gap.add_const (realSumObj f x_star₀)
    exact h1.comp hψ_strict.tendsto_atTop
  have hval_eq : realSumObj f x_star = realSumObj f x_star₀ :=
    tendsto_nhds_unique hval_lim1 hval_lim2
  have hx_star_min : IsMinOn (realSumObj f) K x_star := by
    rw [isMinOn_iff]
    intro y hyK
    rw [hval_eq]
    exact isMinOn_iff.mp hx_star₀_min y hyK
  obtain ⟨_, l_star, _, hl_star⟩ := hqf_anchor x_star hx_starK hx_star_min
  have hl_subseq : Tendsto (fun j ↦ ‖x (φ (ψ j) * N) - x_star‖ ^ 2) atTop (𝓝 l_star) :=
    hl_star.comp (hφ_strict.comp hψ_strict).tendsto_atTop
  have hl_zero : Tendsto (fun j ↦ ‖x (φ (ψ j) * N) - x_star‖ ^ 2) atTop (𝓝 0) := by
    have hnorm0 : Tendsto (fun j ↦ ‖x (φ (ψ j) * N) - x_star‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hnorm0.pow 2
  have hl_eq0 : l_star = 0 := tendsto_nhds_unique hl_subseq hl_zero
  rw [hl_eq0] at hl_star
  have hcycle_conv : Tendsto (fun k ↦ x (k * N)) atTop (𝓝 x_star) :=
    tendsto_zero_of_tendsto_sq_norm hl_star
  have hβ_zero : Tendsto (fun k ↦ (β k : ℝ)) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k ↦ (β k : ℝ) ^ 2) atTop (𝓝 0) := hβ_sq.tendsto_atTop_zero
    have hsqrt := hsq0.sqrt
    simp only [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (β k).coe_nonneg
  have hfull : Tendsto x atTop (𝓝 x_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hN : 0 < N := NeZero.pos N
    have hwalk :
        ∀ k m : ℕ, m ≤ N → ‖x (k * N + m) - x (k * N)‖ ≤ (m : ℝ) * (2 * (β k : ℝ) * L) := by
      intro k m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have htri :
            ‖x (k * N + (m + 1)) - x (k * N)‖ ≤
              ‖x (k * N + m + 1) - x (k * N + m)‖ + ‖x (k * N + m) - x (k * N)‖ := by
          simpa only [Nat.add_assoc] using norm_sub_le_norm_sub_add_norm_sub
            (x (k * N + m + 1)) (x (k * N + m)) (x (k * N))
        have hstep := hx.step_norm_le hβ hbot htop hL hlip k ⟨m, hm⟩
        have hih := ih (Nat.le_of_lt hm)
        push_cast
        linarith
    have hbound : ∀ l : ℕ,
        ‖x l - x_star‖ ≤
          2 * (N : ℝ) * L * (β (l / N) : ℝ) + ‖x ((l / N) * N) - x_star‖ := by
      intro l
      have hdiv_mod : (l / N) * N + l % N = l := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod l N
      have htri : ‖x l - x_star‖ ≤ ‖x l - x ((l / N) * N)‖ + ‖x ((l / N) * N) - x_star‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hw : ‖x l - x ((l / N) * N)‖ ≤ ((l % N : ℕ) : ℝ) * (2 * (β (l / N) : ℝ) * L) := by
        have hxl : x l = x (l / N * N + l % N) := congrArg x hdiv_mod.symm
        rw [hxl]
        exact hwalk (l / N) (l % N) (Nat.mod_lt l hN).le
      have hrem_le : ((l % N : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.mod_lt l hN).le
      have hnonneg : 0 ≤ 2 * (β (l / N) : ℝ) * L := by positivity
      have hw2 : ((l % N : ℕ) : ℝ) * (2 * (β (l / N) : ℝ) * L) ≤
          2 * (N : ℝ) * L * (β (l / N) : ℝ) := by
        nlinarith
      linarith
    have hdiv_atTop : Tendsto (fun l : ℕ ↦ l / N) atTop atTop :=
      Nat.tendsto_div_const_atTop (NeZero.ne N)
    have hupper : Tendsto
        (fun l : ℕ ↦ 2 * (N : ℝ) * L * (β (l / N) : ℝ) + ‖x ((l / N) * N) - x_star‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun l : ℕ ↦ 2 * (N : ℝ) * L * (β (l / N) : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero] using
          (hβ_zero.comp hdiv_atTop).const_mul (2 * (N : ℝ) * L)
      have h2 : Tendsto (fun l : ℕ ↦ ‖x ((l / N) * N) - x_star‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hcycle_conv).comp hdiv_atTop
      simpa only [add_zero] using h1.add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun l ↦ norm_nonneg _) hbound
  exact ⟨x_star, hx_starK, hx_star_min, hfull⟩

/-- **Remark 3.2 (Cyclic-order splitting proximal point method)**: canonical cyclic iterate
applying `proxOn (f j) K (β k)` in fixed order `0, 1, ..., N - 1`. -/
noncomputable def cyclicOrbit {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0) (x₀ : H) : ℕ → H :=
  permutedOrbit f K β (fun _ ↦ Equiv.refl (Fin N)) x₀

/-- Definitional unfolding of `Papers.arxiv_2601_06970.cyclicOrbit`. -/
theorem cyclicOrbit_def {H : Type*} [PseudoEMetricSpace H]
    (f : Fin N → H → EReal) (K : Set H) (β : ℕ → ℝ≥0) (x₀ : H) :
    cyclicOrbit f K β x₀ = permutedOrbit f K β (fun _ ↦ Equiv.refl (Fin N)) x₀ := by
  rfl

/-- Convergence of the cyclic-order splitting proximal point method (Remark 3.2). -/
theorem cyclicOrbit_tendsto_isMinOn [ProperSpace H]
    {f : Fin N → H → EReal} {K : Set H} {β : ℕ → ℝ≥0} {x₀ : H}
    (hx₀ : x₀ ∈ K) (hK : IsClosed K) {α : ℝ}
    (hpc : ∀ k : ℕ, ∀ i : Fin N, IsProxConvexAtOn α (β k) (f i) K K)
    (hbot : ∀ i y, f i y ≠ ⊥) (htop : ∀ i, ∀ y ∈ K, f i y ≠ ⊤)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ i : Fin N, ∀ u ∈ K, ∀ v ∈ K, |(f i u).toReal - (f i v).toReal| ≤ L * ‖u - v‖)
    (hβ_nsum : ¬ Summable (fun k ↦ (β k : ℝ)))
    (hβ_sq : Summable (fun k ↦ (β k : ℝ) ^ 2))
    (hmin : ∃ x_star ∈ K, IsMinOn (realSumObj f) K x_star) :
    ∃ x_star ∈ K, IsMinOn (realSumObj f) K x_star ∧
      Tendsto (cyclicOrbit f K β x₀) atTop (𝓝 x_star) := by
  have hdom : ∀ i, ∃ y₀ ∈ K, f i y₀ ≠ ⊤ := fun i ↦ ⟨x₀, hx₀, htop i x₀ hx₀⟩
  have horb := permutedOrbit_isPermutedOrbit (fun _ ↦ Equiv.refl (Fin N)) hx₀ hpc hbot hdom
  exact horb.tendsto_isMinOn hK hpc hbot htop hL hlip hβ_nsum hβ_sq hmin

end ConvergenceAnalysis

section Remark33Counterexample

/-- **Remark 3.3**: prox-convexity is not closed under finite sums — on `K = Set.Icc 0 2` at
`β = 1`, both `f₁(x) = -x ^ 2 - x` and `f₂(x) = (1 / 2) * x ^ 2 + x` are Lipschitz and
`IsProxConvexOn 1 _ K`, whereas `f₁ + f₂ = -x ^ 2 / 2` fails `IsProxConvexOn 1 _ K` (its
proximal set at `z = 0` contains both `0` and `2`). -/
theorem exists_proxConvex_sum_not_proxConvexOn :
    let K : Set ℝ := Set.Icc 0 2
    let f₁ : ℝ → EReal := fun x ↦ ((-x ^ 2 - x : ℝ) : EReal)
    let f₂ : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 + x : ℝ) : EReal)
    IsProxConvexOn 1 f₁ K ∧
      IsProxConvexOn 1 f₂ K ∧
      ¬ IsProxConvexOn 1 (fun x ↦ f₁ x + f₂ x) K := by
  let K : Set ℝ := Set.Icc 0 2
  let f₁ : ℝ → EReal := fun x ↦ ((-x ^ 2 - x : ℝ) : EReal)
  let f₂ : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 + x : ℝ) : EReal)
  have hf₁_at : IsProxConvexAtOn 1 1 f₁ K K := by
    have h := (isProxConvexAtOn_neg_sq_sub_iff_le_beta (a := 1) (b := 1)
      one_pos zero_le_one (by norm_num : (0 : ℝ) ≤ 2) (by norm_num) one_pos).mpr (by norm_num)
    simpa [f₁, K] using h
  have hf₁ : IsProxConvexOn 1 f₁ K :=
    isProxConvexOn_iff.mpr ⟨isClosed_Icc, fun _ ↦ EReal.coe_ne_bot _,
      ⟨0, ⟨le_rfl, by norm_num⟩, EReal.coe_ne_top _⟩, 1, one_pos, hf₁_at⟩
  have hf₂_conv : ConvexOn ℝ K (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + x) := by
    refine ⟨convex_Icc 0 2, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2 = (a * x + b * y) ^ 2 := by
      calc a * x ^ 2 + b * y ^ 2 - a * b * (x - y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - a * b * (x - y) ^ 2 := by rw [hab, one_mul]
        _ = (a * x + b * y) ^ 2 := by ring
    have hsub_nonneg : 0 ≤ (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by positivity
    linarith [hsq]
  have hf₂_cont : Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + x) := by fun_prop
  have hf₂ : IsProxConvexOn 1 f₂ K :=
    isProxConvexOn_coe_of_convexOn ⟨0, ⟨le_rfl, by norm_num⟩⟩ isClosed_Icc (convex_Icc 0 2)
      hf₂_conv (hf₂_cont.lowerSemicontinuous.lowerSemicontinuousOn K) one_pos
  have hsum_not : ¬ IsProxConvexOn 1 (fun x ↦ f₁ x + f₂ x) K := by
    intro hpc
    obtain ⟨_, hbot, hdom, α, _, hat⟩ := isProxConvexOn_iff.mp hpc
    have h0_mem : (0 : ℝ) ∈ proxSetOn (fun x ↦ f₁ x + f₂ x) K 1 0 := by
      rw [mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
      intro y
      by_cases hyK : y ∈ K
      · rw [charIndicator_of_mem (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ K),
          charIndicator_of_mem hyK, add_zero, add_zero]
        simp only [f₁, f₂, dist_zero_left, Real.norm_eq_abs, sq_abs, NNReal.coe_one, mul_one,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      · rw [charIndicator_of_notMem hyK]
        simp only [f₁, f₂, ← EReal.coe_add, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
    have h2_mem : (2 : ℝ) ∈ proxSetOn (fun x ↦ f₁ x + f₂ x) K 1 0 := by
      rw [mem_proxSetOn_iff_isMinOn one_pos, isMinOn_univ_iff]
      intro y
      by_cases hyK : y ∈ K
      · rw [charIndicator_of_mem (⟨by norm_num, le_rfl⟩ : (2 : ℝ) ∈ K),
          charIndicator_of_mem hyK, add_zero, add_zero]
        simp only [f₁, f₂, dist_zero_left, Real.norm_eq_abs, sq_abs, NNReal.coe_one, mul_one,
          ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith
      · rw [charIndicator_of_notMem hyK]
        simp only [f₁, f₂, ← EReal.coe_add, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]
    have hsub := hat.subsingleton_proxSetOn hbot hdom (⟨le_rfl, by norm_num⟩ : (0 : ℝ) ∈ K)
    have h02 : (0 : ℝ) = 2 := hsub h0_mem h2_mem
    norm_num at h02
  exact ⟨hf₁, hf₂, hsum_not⟩

end Remark33Counterexample

end Papers.arxiv_2601_06970
