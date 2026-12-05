module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marc Aurèle Gilles and Heather Wilber, "Low-Rank Approximation by Randomly Pivoted LU",
arXiv:2601.22344, https://arxiv.org/abs/2601.22344. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive-Vector and Simplex Dynamics of the Expected One-Step Residual Map

This module develops the finite-dimensional diagonal and simplex dynamical system underlying the
asymptotic trace-ratio limit for iterated expected one-step Schur complements.

For a finite index type `ι` and `d : ι → ℝ`, `diagPhiStep d` models
$\Phi(D) = D - D^2 / \mathrm{tr}(D)$ on diagonal matrices (taking `0` when $\sum_i d_i = 0$), and
`simplexStep` models the induced map on the simplex. When `2 ≤ Fintype.card ι` and `∀ i, 0 < d i`,
we show positivity preservation, derive the simplex recurrence for `normalizedIter d k`, prove order
preservation, monotonicity of the minimum coordinate, geometric contraction of the oscillation
`M_k - m_k` at rate `1 - m_0`, convergence of `normalizedIter d k` to `1 / card ι`, and
convergence of the trace ratio to `1 - 1 / card ι`. We then reduce nonnegative vectors `d ≥ 0` to
`{i : ι // 0 < d i}`, obtaining the rank `r ≥ 2` limit `1 - 1 / r`, divergence of
`2^k ∑_i (diagPhiStep^[k] d)_i` for `r ≥ 3`, and extinction `diagPhiStep d = 0` at `r = 1`.

## Main declarations

- `diagPhiStep`, `simplexStep`, `normalizedIter`: diagonal step, simplex step, and normalized
  iterates.
- `diagPhiStep_pos`, `diagPhiStep_iter_pos`, `diagPhiStep_iter_sum_pos`, `sum_normalizedIter`,
  `normalizedIter_pos`, `normalizedIter_lt_one`, `sum_sq_normalizedIter_lt_one`: positivity and
  simplex invariants.
- `diagPhiStep_sum_ratio_eq`, `normalizedIter_succ_eq_simplexStep`, `normalizedIter_succ_sub`,
  `normalizedIter_succ_le_of_le`: ratio identity, simplex update, pairwise differences, and order
  preservation.
- `min_le_sum_sq_and_sum_sq_le_max`, `min_normalizedIter_mono`, `monotone_min_normalizedIter`,
  `min_normalizedIter_zero_le`, `osc_normalizedIter_succ_eq`, `osc_normalizedIter_succ_le`,
  `osc_normalizedIter_le_pow`: minimum monotonicity and oscillation decay.
- `tendsto_normalizedIter_uniform`, `tendsto_diagPhiStep_sum_ratio`: convergence on positive
  vectors.
- `printed_one_sub_min_ineq_counterexample`: `Fin 2` counterexample at `d = ![2, 1]` (`k = 1`)
  disproving the printed inequality `1 - m_0 ≤ 1 - m_k`.
- `diagPhiStep_restrict_pos`, `diagPhiStep_iter_restrict_pos`, `sum_diagPhiStep_iter_restrict_pos`,
  `tendsto_diagPhiStep_sum_ratio_of_nonneg`, `tendsto_two_pow_mul_sum_diagPhiStep_of_three_le`,
  `diagPhiStep_eq_zero_of_card_pos_eq_one`: support reduction, `r ≥ 2` ratio limit, `r ≥ 3`
  divergence, and `r = 1` extinction.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2601.22344v1`).
- `\label{prop:trace_ratio}` / `\label{eq:trace_ratio_2}` / `\label{sec:dynamics_proofs}`:
  `tendsto_diagPhiStep_sum_ratio`, `tendsto_diagPhiStep_sum_ratio_of_nonneg`.
- `\label{eq:update}`: `normalizedIter_succ_eq_simplexStep`.
- `\label{eq:pair}`: `normalizedIter_succ_sub`.
- `\label{eq:osc-step}`: `osc_normalizedIter_succ_eq`.
- `\label{eq:osc-step-1}`: `osc_normalizedIter_succ_le`, `osc_normalizedIter_le_pow`.
- Section `\label{sec:one_step_bound}` (line 498):
  `tendsto_two_pow_mul_sum_diagPhiStep_of_three_le`.

## Formalization Notes

In `paper.tex` (line 1317, inside `\label{sec:dynamics_proofs}`,
`arXiv:2601.22344v1`), the proof writes $1 - m_0 \le 1 - m_k$ immediately after showing $m_k$ is
nondecreasing; the bound implied by $m_0 \le m_k$ is $1 - m_k \le 1 - m_0$, which is the bound
used in line 1322. Here `min_normalizedIter_zero_le` and `osc_normalizedIter_le_pow` use the
corrected inequality `1 - m k ≤ 1 - m 0`, and `printed_one_sub_min_ineq_counterexample` disproves
the printed inequality at `d = ![2, 1]` and `k = 1` (`1 - m_0 = 2 / 3`, `1 - m_1 = 1 / 2`).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2601_22344

section Definitions

variable {ι : Type*} [Fintype ι]

/-- One step of the expected one-step residual map $\Phi(D) = D - D^2 / \mathrm{tr}(D)$ on
diagonal matrices represented by vectors `d : ι → ℝ`, taking the value `0` when the sum of
entries is `0`. -/
noncomputable def diagPhiStep (d : ι → ℝ) : ι → ℝ :=
  if ∑ i, d i = 0 then 0 else fun i ↦ d i - d i ^ 2 / ∑ j, d j

/-- Definitional unfolding of `diagPhiStep`. -/
theorem diagPhiStep_def (d : ι → ℝ) :
    diagPhiStep d = if ∑ i, d i = 0 then 0 else fun i ↦ d i - d i ^ 2 / ∑ j, d j := by rfl

/-- Pointwise evaluation of `diagPhiStep`. -/
@[simp]
theorem diagPhiStep_apply (d : ι → ℝ) (i : ι) :
    diagPhiStep d i = if ∑ j, d j = 0 then 0 else d i - d i ^ 2 / ∑ j, d j := by
  rw [diagPhiStep_def]; split_ifs <;> simp

/-- `diagPhiStep` maps the zero vector to `0`. -/
@[simp]
theorem diagPhiStep_zero : diagPhiStep (0 : ι → ℝ) = 0 := by ext i; simp

/-- `diagPhiStep d = 0` whenever the coordinate sum vanishes. -/
theorem diagPhiStep_of_sum_eq_zero {d : ι → ℝ} (hd : ∑ i, d i = 0) : diagPhiStep d = 0 := by
  ext i; simp [hd]

/-- Pointwise evaluation of `diagPhiStep` when the coordinate sum is nonzero. -/
theorem diagPhiStep_apply_of_sum_ne_zero {d : ι → ℝ} (hd : ∑ i, d i ≠ 0) (i : ι) :
    diagPhiStep d i = d i - d i ^ 2 / ∑ j, d j := by simp [hd]

/-- Induced one-step map $p_i \mapsto p_i (1 - p_i) / (1 - \sum_j p_j^2)$ on the simplex. -/
noncomputable def simplexStep (p : ι → ℝ) : ι → ℝ :=
  fun i ↦ p i * (1 - p i) / (1 - ∑ j, p j ^ 2)

/-- Definitional unfolding of `simplexStep`. -/
theorem simplexStep_def (p : ι → ℝ) :
    simplexStep p = fun i ↦ p i * (1 - p i) / (1 - ∑ j, p j ^ 2) := by rfl

/-- Pointwise evaluation of `simplexStep`. -/
@[simp]
theorem simplexStep_apply (p : ι → ℝ) (i : ι) :
    simplexStep p i = p i * (1 - p i) / (1 - ∑ j, p j ^ 2) := by rfl

/-- `simplexStep` maps the zero vector to `0`. -/
@[simp]
theorem simplexStep_zero : simplexStep (0 : ι → ℝ) = 0 := by ext i; simp

/-- The uniform distribution `fun _ ↦ 1 / card ι` is a fixed point of `simplexStep` whenever
`2 ≤ Fintype.card ι`. -/
theorem simplexStep_uniform (hcard : 2 ≤ Fintype.card ι) :
    simplexStep (fun _ : ι ↦ (1 : ℝ) / Fintype.card ι) =
      fun _ ↦ (1 : ℝ) / Fintype.card ι := by
  have hr : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
    have hlt : (1 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 1 < Fintype.card ι)
    exact sub_ne_zero.mpr hlt.ne'
  ext i
  simp only [simplexStep_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The $k$-th normalized iterate $p^{(k)}_i = d^{(k)}_i / \sum_j d^{(k)}_j$ of `diagPhiStep`. -/
noncomputable def normalizedIter (d : ι → ℝ) (k : ℕ) (i : ι) : ℝ :=
  diagPhiStep^[k] d i / ∑ j, diagPhiStep^[k] d j

/-- Definitional unfolding of `normalizedIter`. -/
theorem normalizedIter_def (d : ι → ℝ) (k : ℕ) (i : ι) :
    normalizedIter d k i = diagPhiStep^[k] d i / ∑ j, diagPhiStep^[k] d j := by rfl

/-- At `k = 0`, `normalizedIter d 0 i` is `d i / ∑ j, d j`. -/
@[simp]
theorem normalizedIter_zero (d : ι → ℝ) (i : ι) :
    normalizedIter d 0 i = d i / ∑ j, d j := by rfl

end Definitions

section PositiveDynamics

variable {ι : Type*} [Fintype ι]

private lemma univ_nonempty_of_two_le (hcard : 2 ≤ Fintype.card ι) :
    (Finset.univ : Finset ι).Nonempty :=
  Finset.card_pos.mp (by simpa using lt_of_lt_of_le Nat.zero_lt_two hcard)

private lemma exists_ne_of_two_le (hcard : 2 ≤ Fintype.card ι) (i : ι) : ∃ j : ι, j ≠ i := by
  classical
  have hne : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  exact ⟨hne.choose, (Finset.mem_erase.mp hne.choose_spec).1⟩

/-- Every coordinate of `diagPhiStep d` stays strictly positive when `2 ≤ Fintype.card ι` and
all entries of `d` are strictly positive. -/
theorem diagPhiStep_pos (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (i : ι) : 0 < diagPhiStep d i := by
  obtain ⟨j, hji⟩ := exists_ne_of_two_le hcard i
  have hlt : d i < ∑ l, d l :=
    Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j) (hd j) fun l _ _ ↦ (hd l).le
  have hsum_pos : 0 < ∑ l, d l := (hd i).trans hlt
  rw [diagPhiStep_apply_of_sum_ne_zero hsum_pos.ne', sub_pos, div_lt_iff₀ hsum_pos]
  nlinarith [hd i, hlt]

/-- Every coordinate of `diagPhiStep^[k] d` stays strictly positive for all `k : ℕ` when
`2 ≤ Fintype.card ι` and `∀ i, 0 < d i`. -/
theorem diagPhiStep_iter_pos (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) (i : ι) : 0 < diagPhiStep^[k] d i := by
  induction k generalizing i with
  | zero => exact hd i
  | succ k ih => rw [Function.iterate_succ_apply']; exact diagPhiStep_pos hcard ih i

/-- The coordinate sum of `diagPhiStep^[k] d` stays strictly positive for all `k : ℕ` when
`2 ≤ Fintype.card ι` and `∀ i, 0 < d i`. -/
theorem diagPhiStep_iter_sum_pos (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) : 0 < ∑ i, diagPhiStep^[k] d i :=
  Finset.sum_pos (fun i _ ↦ diagPhiStep_iter_pos hcard hd k i) (univ_nonempty_of_two_le hcard)

/-- The normalized iterates `normalizedIter d k` sum to `1` for every `k : ℕ`. -/
theorem sum_normalizedIter (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) : ∑ i, normalizedIter d k i = 1 := by
  simp_rw [normalizedIter_def, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (diagPhiStep_iter_sum_pos hcard hd k).ne'

/-- Every coordinate of `normalizedIter d k` is strictly positive. -/
theorem normalizedIter_pos (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) (i : ι) : 0 < normalizedIter d k i :=
  div_pos (diagPhiStep_iter_pos hcard hd k i) (diagPhiStep_iter_sum_pos hcard hd k)

/-- Every coordinate of `normalizedIter d k` is strictly less than `1`. -/
theorem normalizedIter_lt_one (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) (i : ι) : normalizedIter d k i < 1 := by
  obtain ⟨j, hji⟩ := exists_ne_of_two_le hcard i
  calc
    normalizedIter d k i < ∑ l, normalizedIter d k l :=
      Finset.single_lt_sum hji (Finset.mem_univ i) (Finset.mem_univ j)
        (normalizedIter_pos hcard hd k j) fun l _ _ ↦ (normalizedIter_pos hcard hd k l).le
    _ = 1 := sum_normalizedIter hcard hd k

/-- The sum of squares $q_k = \sum_i (p^{(k)}_i)^2$ satisfies $q_k < 1$. -/
theorem sum_sq_normalizedIter_lt_one (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (k : ℕ) : ∑ i, normalizedIter d k i ^ 2 < 1 := by
  calc
    ∑ i, normalizedIter d k i ^ 2 < ∑ i, normalizedIter d k i :=
      Finset.sum_lt_sum_of_nonempty (univ_nonempty_of_two_le hcard) fun i _ ↦ by
        have := normalizedIter_pos hcard hd k i; have := normalizedIter_lt_one hcard hd k i
        nlinarith
    _ = 1 := sum_normalizedIter hcard hd k

private lemma diagPhiStep_iter_succ_apply (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (k : ℕ) (i : ι) :
    diagPhiStep^[k + 1] d i =
      (∑ j, diagPhiStep^[k] d j) * normalizedIter d k i * (1 - normalizedIter d k i) := by
  have hsum_pos := diagPhiStep_iter_sum_pos hcard hd k
  rw [Function.iterate_succ_apply', diagPhiStep_apply_of_sum_ne_zero hsum_pos.ne',
    normalizedIter_def]
  field_simp [hsum_pos.ne']

private lemma diagPhiStep_iter_sum_succ (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (k : ℕ) :
    ∑ i, diagPhiStep^[k + 1] d i =
      (∑ j, diagPhiStep^[k] d j) * (1 - ∑ i, normalizedIter d k i ^ 2) := by
  simp_rw [diagPhiStep_iter_succ_apply hcard hd k]
  calc
    ∑ i, (∑ j, diagPhiStep^[k] d j) * normalizedIter d k i * (1 - normalizedIter d k i)
      = (∑ j, diagPhiStep^[k] d j) * ∑ i, (normalizedIter d k i - normalizedIter d k i ^ 2) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ j, diagPhiStep^[k] d j) * (1 - ∑ i, normalizedIter d k i ^ 2) := by
        rw [Finset.sum_sub_distrib, sum_normalizedIter hcard hd k]

/-- Ratio of consecutive coordinate sums:
$(\sum_i d^{(k+1)}_i) / (\sum_i d^{(k)}_i) = 1 - \sum_i (p^{(k)}_i)^2$. -/
theorem diagPhiStep_sum_ratio_eq (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) :
    (∑ i, diagPhiStep^[k + 1] d i) / (∑ i, diagPhiStep^[k] d i) =
      1 - ∑ i, normalizedIter d k i ^ 2 := by
  have hsum_pos := diagPhiStep_iter_sum_pos hcard hd k
  rw [diagPhiStep_iter_sum_succ hcard hd k, mul_div_cancel_left₀ _ hsum_pos.ne']

/-- The normalized iterates satisfy the simplex recurrence
$p^{(k+1)}_i = \mathrm{simplexStep}(p^{(k)})_i$. -/
theorem normalizedIter_succ_eq_simplexStep (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (k : ℕ) (i : ι) :
    normalizedIter d (k + 1) i = simplexStep (normalizedIter d k) i := by
  have hsum_pos := diagPhiStep_iter_sum_pos hcard hd k
  have hq_pos : 1 - ∑ l, normalizedIter d k l ^ 2 ≠ 0 :=
    (sub_pos.mpr (sum_sq_normalizedIter_lt_one hcard hd k)).ne'
  rw [normalizedIter_def, diagPhiStep_iter_succ_apply hcard hd k i,
    diagPhiStep_iter_sum_succ hcard hd k, simplexStep_apply]
  field_simp [hsum_pos.ne', hq_pos]

/-- Pairwise difference formula for consecutive normalized iterates:
$p^{(k+1)}_i - p^{(k+1)}_j = (p^{(k)}_i - p^{(k)}_j)(1 - (p^{(k)}_i + p^{(k)}_j)) / (1 - q_k)$. -/
theorem normalizedIter_succ_sub (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (k : ℕ) (i j : ι) :
    normalizedIter d (k + 1) i - normalizedIter d (k + 1) j =
      (normalizedIter d k i - normalizedIter d k j) *
        (1 - (normalizedIter d k i + normalizedIter d k j)) /
        (1 - ∑ l, normalizedIter d k l ^ 2) := by
  rw [normalizedIter_succ_eq_simplexStep hcard hd k i,
    normalizedIter_succ_eq_simplexStep hcard hd k j, simplexStep_apply, simplexStep_apply]
  ring

/-- `simplexStep` preserves coordinatewise order along `normalizedIter d k`. -/
theorem normalizedIter_succ_le_of_le (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) {k : ℕ} {i j : ι}
    (hle : normalizedIter d k i ≤ normalizedIter d k j) :
    normalizedIter d (k + 1) i ≤ normalizedIter d (k + 1) j := by
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · have hsum_le : normalizedIter d k i + normalizedIter d k j ≤ ∑ l, normalizedIter d k l := by
      classical
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
        fun l _ _ ↦ (normalizedIter_pos hcard hd k l).le
      rwa [Finset.sum_pair hij] at hle_sum
    have h1_nonneg : 0 ≤ 1 - (normalizedIter d k i + normalizedIter d k j) := by
      linarith [sum_normalizedIter hcard hd k]
    have hq_pos : 0 < 1 - ∑ l, normalizedIter d k l ^ 2 :=
      sub_pos.mpr (sum_sq_normalizedIter_lt_one hcard hd k)
    rw [← sub_nonpos, normalizedIter_succ_sub hcard hd k i j]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) h1_nonneg) hq_pos.le

/-- Bounds on $q_k = \sum_i (p^{(k)}_i)^2$ by the minimum and maximum coordinates:
$m_k \le \sum_i (p^{(k)}_i)^2 \le M_k$. -/
theorem min_le_sum_sq_and_sum_sq_le_max (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hne : (Finset.univ : Finset ι).Nonempty) (k : ℕ) :
    Finset.univ.inf' hne (normalizedIter d k) ≤ ∑ i, normalizedIter d k i ^ 2 ∧
      ∑ i, normalizedIter d k i ^ 2 ≤ Finset.univ.sup' hne (normalizedIter d k) := by
  have hsum1 := sum_normalizedIter hcard hd k
  refine ⟨?_, ?_⟩
  · calc
      Finset.univ.inf' hne (normalizedIter d k)
        = ∑ i, Finset.univ.inf' hne (normalizedIter d k) * normalizedIter d k i := by
          rw [← Finset.mul_sum, hsum1, mul_one]
      _ ≤ ∑ i, normalizedIter d k i ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i))
            (normalizedIter_pos hcard hd k i).le
  · calc
      ∑ i, normalizedIter d k i ^ 2
        ≤ ∑ i, Finset.univ.sup' hne (normalizedIter d k) * normalizedIter d k i :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [sq]; exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i))
              (normalizedIter_pos hcard hd k i).le
      _ = Finset.univ.sup' hne (normalizedIter d k) := by rw [← Finset.mul_sum, hsum1, mul_one]

private lemma exists_sup'_inf'_preserved (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (hne : (Finset.univ : Finset ι).Nonempty) (k : ℕ) :
    ∃ iMax iMin : ι,
      normalizedIter d k iMax = Finset.univ.sup' hne (normalizedIter d k) ∧
      normalizedIter d (k + 1) iMax = Finset.univ.sup' hne (normalizedIter d (k + 1)) ∧
      normalizedIter d k iMin = Finset.univ.inf' hne (normalizedIter d k) ∧
      normalizedIter d (k + 1) iMin = Finset.univ.inf' hne (normalizedIter d (k + 1)) := by
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' hne (normalizedIter d k)
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' hne (normalizedIter d k)
  refine ⟨iMax, iMin, hiMax.symm, le_antisymm (Finset.le_sup' _ (Finset.mem_univ iMax)) ?_,
    hiMin.symm, le_antisymm ?_ (Finset.inf'_le _ (Finset.mem_univ iMin))⟩
  · exact Finset.sup'_le hne _ fun j _ ↦ normalizedIter_succ_le_of_le hcard hd
      (by rw [← hiMax]; exact Finset.le_sup' _ (Finset.mem_univ j))
  · exact Finset.le_inf' hne _ fun j _ ↦ normalizedIter_succ_le_of_le hcard hd
      (by rw [← hiMin]; exact Finset.inf'_le _ (Finset.mem_univ j))

/-- The minimum coordinate $m_k = \min_i p^{(k)}_i$ is nondecreasing in $k$: $m_k \le m_{k+1}$. -/
theorem min_normalizedIter_mono (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hne : (Finset.univ : Finset ι).Nonempty) (k : ℕ) :
    Finset.univ.inf' hne (normalizedIter d k) ≤
      Finset.univ.inf' hne (normalizedIter d (k + 1)) := by
  obtain ⟨_, iMin, _, _, hiMin, hiMin_succ⟩ := exists_sup'_inf'_preserved hcard hd hne k
  have hm_nonneg : 0 ≤ Finset.univ.inf' hne (normalizedIter d k) := by
    rw [← hiMin]; exact (normalizedIter_pos hcard hd k iMin).le
  have hm_le_q := (min_le_sum_sq_and_sum_sq_le_max hcard hd hne k).1
  have hq_pos : 0 < 1 - ∑ l, normalizedIter d k l ^ 2 :=
    sub_pos.mpr (sum_sq_normalizedIter_lt_one hcard hd k)
  rw [← hiMin_succ, normalizedIter_succ_eq_simplexStep hcard hd k iMin, simplexStep_apply, hiMin,
    le_div_iff₀ hq_pos]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hm_le_q 1) hm_nonneg

/-- The minimum coordinate $m_k$ is monotone across all `k : ℕ`. -/
theorem monotone_min_normalizedIter (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hne : (Finset.univ : Finset ι).Nonempty) :
    Monotone (fun k ↦ Finset.univ.inf' hne (normalizedIter d k)) :=
  monotone_nat_of_le_succ (min_normalizedIter_mono hcard hd hne)

/-- The minimum coordinate at step `k` bounds the initial minimum from above: $m_0 \le m_k$. -/
theorem min_normalizedIter_zero_le (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hne : (Finset.univ : Finset ι).Nonempty) (k : ℕ) :
    Finset.univ.inf' hne (normalizedIter d 0) ≤ Finset.univ.inf' hne (normalizedIter d k) :=
  monotone_min_normalizedIter hcard hd hne (Nat.zero_le k)

/-- Exact one-step formula for the oscillation $M_{k+1} - m_{k+1}$:
$M_{k+1} - m_{k+1} = \frac{1 - (M_k + m_k)}{1 - q_k} (M_k - m_k)$. -/
theorem osc_normalizedIter_succ_eq (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hne : (Finset.univ : Finset ι).Nonempty) (k : ℕ) :
    Finset.univ.sup' hne (normalizedIter d (k + 1)) -
        Finset.univ.inf' hne (normalizedIter d (k + 1)) =
      (1 - (Finset.univ.sup' hne (normalizedIter d k) +
          Finset.univ.inf' hne (normalizedIter d k))) /
        (1 - ∑ l, normalizedIter d k l ^ 2) *
        (Finset.univ.sup' hne (normalizedIter d k) -
          Finset.univ.inf' hne (normalizedIter d k)) := by
  obtain ⟨iMax, iMin, hiMax, hiMax_succ, hiMin, hiMin_succ⟩ :=
    exists_sup'_inf'_preserved hcard hd hne k
  rw [← hiMax_succ, ← hiMin_succ, normalizedIter_succ_sub hcard hd k iMax iMin, hiMax, hiMin]
  ring

/-- One-step contraction of the coordinate oscillation:
$M_{k+1} - m_{k+1} \le (1 - m_k)(M_k - m_k)$. -/
theorem osc_normalizedIter_succ_le (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hne : (Finset.univ : Finset ι).Nonempty) (k : ℕ) :
    Finset.univ.sup' hne (normalizedIter d (k + 1)) -
        Finset.univ.inf' hne (normalizedIter d (k + 1)) ≤
      (1 - Finset.univ.inf' hne (normalizedIter d k)) *
        (Finset.univ.sup' hne (normalizedIter d k) -
          Finset.univ.inf' hne (normalizedIter d k)) := by
  let M := fun t ↦ Finset.univ.sup' hne (normalizedIter d t)
  let m := fun t ↦ Finset.univ.inf' hne (normalizedIter d t)
  change M (k + 1) - m (k + 1) ≤ (1 - m k) * (M k - m k)
  rw [osc_normalizedIter_succ_eq hcard hd hne k]
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' hne (normalizedIter d k)
  have hm_nonneg : 0 ≤ m k := by
    dsimp [m]; rw [hiMin]; exact (normalizedIter_pos hcard hd k iMin).le
  have hosc_nonneg : 0 ≤ M k - m k :=
    sub_nonneg.mpr (le_trans (Finset.inf'_le _ (Finset.mem_univ iMin))
      (Finset.le_sup' _ (Finset.mem_univ iMin)))
  have hq_lt : ∑ l, normalizedIter d k l ^ 2 < 1 := sum_sq_normalizedIter_lt_one hcard hd k
  have hq_le_M : ∑ l, normalizedIter d k l ^ 2 ≤ M k :=
    (min_le_sum_sq_and_sum_sq_le_max hcard hd hne k).2
  have hfactor : (1 - (M k + m k)) / (1 - ∑ l, normalizedIter d k l ^ 2) ≤ 1 - m k := by
    rw [div_le_iff₀ (sub_pos.mpr hq_lt)]
    have hq_nonneg : 0 ≤ ∑ l, normalizedIter d k l ^ 2 := Finset.sum_nonneg fun l _ ↦ sq_nonneg _
    nlinarith
  exact mul_le_mul_of_nonneg_right hfactor hosc_nonneg

/-- Geometric decay of the coordinate oscillation:
$M_k - m_k \le (1 - m_0)^k (M_0 - m_0)$. -/
theorem osc_normalizedIter_le_pow (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (hne : (Finset.univ : Finset ι).Nonempty) (k : ℕ) :
    Finset.univ.sup' hne (normalizedIter d k) - Finset.univ.inf' hne (normalizedIter d k) ≤
      (1 - Finset.univ.inf' hne (normalizedIter d 0)) ^ k *
        (Finset.univ.sup' hne (normalizedIter d 0) -
          Finset.univ.inf' hne (normalizedIter d 0)) := by
  let M := fun t ↦ Finset.univ.sup' hne (normalizedIter d t)
  let m := fun t ↦ Finset.univ.inf' hne (normalizedIter d t)
  change M k - m k ≤ (1 - m 0) ^ k * (M 0 - m 0)
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' hne (normalizedIter d 0)
  have hm0_lt : m 0 < 1 := by dsimp [m]; rw [hi0]; exact normalizedIter_lt_one hcard hd 0 i0
  induction k with
  | zero => simp
  | succ k ih =>
    have hm0_le : m 0 ≤ m k := min_normalizedIter_zero_le hcard hd hne k
    have hosc_nonneg : 0 ≤ M k - m k :=
      sub_nonneg.mpr (le_trans (Finset.inf'_le _ (Finset.mem_univ i0))
        (Finset.le_sup' _ (Finset.mem_univ i0)))
    calc
      M (k + 1) - m (k + 1) ≤ (1 - m k) * (M k - m k) := osc_normalizedIter_succ_le hcard hd hne k
      _ ≤ (1 - m 0) * (M k - m k) :=
          mul_le_mul_of_nonneg_right (sub_le_sub_left hm0_le 1) hosc_nonneg
      _ ≤ (1 - m 0) * ((1 - m 0) ^ k * (M 0 - m 0)) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hm0_lt.le)
      _ = (1 - m 0) ^ (k + 1) * (M 0 - m 0) := by ring

/-- Every coordinate `normalizedIter d k i` converges to `1 / Fintype.card ι` as `k → ∞`. -/
theorem tendsto_normalizedIter_uniform (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) (i : ι) :
    Tendsto (fun k ↦ normalizedIter d k i) atTop (𝓝 (1 / (Fintype.card ι : ℝ))) := by
  let hne := univ_nonempty_of_two_le hcard
  let M := fun t ↦ Finset.univ.sup' hne (normalizedIter d t)
  let m := fun t ↦ Finset.univ.inf' hne (normalizedIter d t)
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' hne (normalizedIter d 0)
  have hm0_pos : 0 < m 0 := by dsimp [m]; rw [hiMin]; exact normalizedIter_pos hcard hd 0 iMin
  have hm0_lt : m 0 < 1 := by dsimp [m]; rw [hiMin]; exact normalizedIter_lt_one hcard hd 0 iMin
  have h_pow : Tendsto (fun k ↦ (1 - m 0) ^ k * (M 0 - m 0)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hm0_lt.le)
      (sub_lt_self 1 hm0_pos)).mul_const (M 0 - m 0)
  have h_osc : Tendsto (fun k ↦ M k - m k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_pow
      (fun k ↦ sub_nonneg.mpr (le_trans (Finset.inf'_le _ (Finset.mem_univ i))
        (Finset.le_sup' _ (Finset.mem_univ i))))
      (osc_normalizedIter_le_pow hcard hd hne)
  have hr_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  have h_bounds : ∀ k,
      1 / (Fintype.card ι : ℝ) - (M k - m k) ≤ normalizedIter d k i ∧
        normalizedIter d k i ≤ 1 / (Fintype.card ι : ℝ) + (M k - m k) := by
    intro k
    have hsum1 := sum_normalizedIter hcard hd k
    have hm_le : m k ≤ 1 / (Fintype.card ι : ℝ) := by
      rw [le_div_iff₀ hr_pos, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        ← hsum1]
      exact Finset.sum_le_sum fun j _ ↦ Finset.inf'_le _ (Finset.mem_univ j)
    have hM_ge : 1 / (Fintype.card ι : ℝ) ≤ M k := by
      rw [div_le_iff₀ hr_pos, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        ← hsum1]
      exact Finset.sum_le_sum fun j _ ↦ Finset.le_sup' _ (Finset.mem_univ j)
    exact ⟨by linarith [Finset.inf'_le (normalizedIter d k) (Finset.mem_univ i)],
      by linarith [Finset.le_sup' (normalizedIter d k) (Finset.mem_univ i)]⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using (tendsto_const_nhds (x := 1 / (Fintype.card ι : ℝ))).sub h_osc)
    (by simpa using (tendsto_const_nhds (x := 1 / (Fintype.card ι : ℝ))).add h_osc)
    (fun k ↦ (h_bounds k).1) (fun k ↦ (h_bounds k).2)

/-- Asymptotic trace ratio for positive vectors on `2 ≤ Fintype.card ι`:
$(\sum_i d^{(k+1)}_i) / (\sum_i d^{(k)}_i) \to 1 - 1 / \mathrm{card}(\iota)$ as `k → ∞`. -/
theorem tendsto_diagPhiStep_sum_ratio (hcard : 2 ≤ Fintype.card ι) {d : ι → ℝ}
    (hd : ∀ i, 0 < d i) :
    Tendsto (fun k ↦ (∑ i, diagPhiStep^[k + 1] d i) / (∑ i, diagPhiStep^[k] d i))
      atTop (𝓝 (1 - 1 / (Fintype.card ι : ℝ))) := by
  have hr : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : (fun k ↦ (∑ i, diagPhiStep^[k + 1] d i) / (∑ i, diagPhiStep^[k] d i)) =
      fun k ↦ 1 - ∑ i, normalizedIter d k i ^ 2 := funext (diagPhiStep_sum_ratio_eq hcard hd)
  rw [hfun]
  have h1 : ∑ _ : ι, (1 / (Fintype.card ι : ℝ)) ^ 2 = 1 / (Fintype.card ι : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  exact tendsto_const_nhds.sub <| by
    rw [← h1]
    exact tendsto_finsetSum _ fun i _ ↦ (tendsto_normalizedIter_uniform hcard hd i).pow 2

end PositiveDynamics

section SourceErratum

/-- Counterexample on `Fin 2` at `d = ![2, 1]` (`m_k = Finset.univ.inf' hne (normalizedIter d k)`)
to the inequality `1 - m_0 ≤ 1 - m_k` at `k = 1`: we have `∀ i, 0 < d i` and
`2 ≤ Fintype.card (Fin 2)`, while `m_0 = 1 / 3` and `m_1 = 1 / 2`, giving `1 - m_0 = 2 / 3`,
`1 - m_1 = 1 / 2`, and `¬ (1 - m_0 ≤ 1 - m_1)`. -/
theorem printed_one_sub_min_ineq_counterexample :
    let d : Fin 2 → ℝ := ![2, 1]
    let hne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    (∀ i, 0 < d i) ∧
      2 ≤ Fintype.card (Fin 2) ∧
      Finset.univ.inf' hne (normalizedIter d 0) = 1 / 3 ∧
      Finset.univ.inf' hne (normalizedIter d 1) = 1 / 2 ∧
      1 - Finset.univ.inf' hne (normalizedIter d 0) = 2 / 3 ∧
      1 - Finset.univ.inf' hne (normalizedIter d 1) = 1 / 2 ∧
      ¬ (1 - Finset.univ.inf' hne (normalizedIter d 0) ≤
        1 - Finset.univ.inf' hne (normalizedIter d 1)) := by
  intro d hne
  have hd_pos : ∀ i, 0 < d i := by
    intro i
    fin_cases i <;> norm_num [d]
  have hcard : 2 ≤ Fintype.card (Fin 2) := by norm_num
  have hsum0 : ∑ j, d j = 3 := by
    rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [d]
  have hp0_0 : normalizedIter d 0 0 = 2 / 3 := by
    rw [normalizedIter_zero, hsum0]
    norm_num [d]
  have hp0_1 : normalizedIter d 0 1 = 1 / 3 := by
    rw [normalizedIter_zero, hsum0]
    norm_num [d]
  have hm0 : Finset.univ.inf' hne (normalizedIter d 0) = 1 / 3 := by
    refine le_antisymm ?_ (Finset.le_inf' hne _ fun i _ ↦ ?_)
    · exact (Finset.inf'_le (normalizedIter d 0) (Finset.mem_univ (1 : Fin 2))).trans_eq hp0_1
    · fin_cases i <;> norm_num [hp0_0, hp0_1]
  have hd1_0 : diagPhiStep^[1] d 0 = 2 / 3 := by
    rw [Function.iterate_one, diagPhiStep_apply_of_sum_ne_zero (by rw [hsum0]; norm_num), hsum0]
    norm_num [d]
  have hd1_1 : diagPhiStep^[1] d 1 = 2 / 3 := by
    rw [Function.iterate_one, diagPhiStep_apply_of_sum_ne_zero (by rw [hsum0]; norm_num), hsum0]
    norm_num [d]
  have hsum1 : ∑ j, diagPhiStep^[1] d j = 4 / 3 := by
    rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.ofNat_pos, ↓reduceDIte, Nat.one_lt_ofNat, Fin.zero_eta, Fin.mk_one,
      hd1_0, hd1_1]
    norm_num
  have hp1_0 : normalizedIter d 1 0 = 1 / 2 := by
    rw [normalizedIter_def, hd1_0, hsum1]
    norm_num
  have hp1_1 : normalizedIter d 1 1 = 1 / 2 := by
    rw [normalizedIter_def, hd1_1, hsum1]
    norm_num
  have hm1 : Finset.univ.inf' hne (normalizedIter d 1) = 1 / 2 := by
    refine le_antisymm ?_ (Finset.le_inf' hne _ fun i _ ↦ ?_)
    · exact (Finset.inf'_le (normalizedIter d 1) (Finset.mem_univ (0 : Fin 2))).trans_eq hp1_0
    · fin_cases i <;> norm_num [hp1_0, hp1_1]
  have h1m0 : 1 - Finset.univ.inf' hne (normalizedIter d 0) = 2 / 3 := by
    rw [hm0]; norm_num
  have h1m1 : 1 - Finset.univ.inf' hne (normalizedIter d 1) = 1 / 2 := by
    rw [hm1]; norm_num
  have hnot :
      ¬ (1 - Finset.univ.inf' hne (normalizedIter d 0) ≤
        1 - Finset.univ.inf' hne (normalizedIter d 1)) := by
    rw [h1m0, h1m1]
    norm_num
  exact ⟨hd_pos, hcard, hm0, hm1, h1m0, h1m1, hnot⟩

end SourceErratum

section NonnegSupportReduction

variable {ι : Type*} [Fintype ι]

/-- `diagPhiStep` preserves zeros at each coordinate. -/
theorem diagPhiStep_apply_eq_zero {d : ι → ℝ} {i : ι} (hi : d i = 0) : diagPhiStep d i = 0 := by
  rw [diagPhiStep_apply]; split_ifs <;> simp [hi]

/-- Zero coordinates remain `0` under all iterates `diagPhiStep^[k]`. -/
theorem diagPhiStep_iter_apply_eq_zero {d : ι → ℝ} {i : ι} (hi : d i = 0) (k : ℕ) :
    diagPhiStep^[k] d i = 0 := by
  induction k with
  | zero => exact hi
  | succ k ih => rw [Function.iterate_succ_apply']; exact diagPhiStep_apply_eq_zero ih

/-- `diagPhiStep` preserves coordinatewise nonnegativity. -/
theorem diagPhiStep_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (i : ι) : 0 ≤ diagPhiStep d i := by
  rw [diagPhiStep_apply]; split_ifs with hsum
  · exact le_rfl
  · have hle : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ ↦ hd j) (Finset.mem_univ i)
    have hsum_pos : 0 < ∑ j, d j := lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ hd j) (Ne.symm hsum)
    rw [sub_nonneg, div_le_iff₀ hsum_pos]
    nlinarith [hd i]

/-- All iterates `diagPhiStep^[k] d` remain coordinatewise nonnegative when `∀ i, 0 ≤ d i`. -/
theorem diagPhiStep_iter_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ) (i : ι) :
    0 ≤ diagPhiStep^[k] d i := by
  induction k generalizing i with
  | zero => exact hd i
  | succ k ih => rw [Function.iterate_succ_apply']; exact diagPhiStep_nonneg ih i

private lemma diagPhiStep_iter_support_aux {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ) :
    (∀ j, ¬ 0 < d j → diagPhiStep^[k] d j = 0) ∧
      (∀ j : {j : ι // 0 < d j},
        diagPhiStep^[k] d j.1 = diagPhiStep^[k] (fun l : {l : ι // 0 < d l} ↦ d l.1) j) := by
  let dPos : {l : ι // 0 < d l} → ℝ := fun l ↦ d l.1
  induction k with
  | zero => refine ⟨fun j hj ↦ le_antisymm (not_lt.mp hj) (hd j), fun _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨ih0, ihpos⟩
    have hsum_eq :
        ∑ j : ι, diagPhiStep^[k] d j = ∑ j : {l : ι // 0 < d l}, diagPhiStep^[k] dPos j := by
      classical
      rw [← Fintype.sum_subtype_add_sum_subtype (fun j : ι ↦ 0 < d j) (diagPhiStep^[k] d)]
      have hzero : ∑ j : {j : ι // ¬ 0 < d j}, diagPhiStep^[k] d j.1 = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ih0 j.1 j.2
      rw [hzero, add_zero]; exact Finset.sum_congr rfl fun j _ ↦ ihpos j
    refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
    · rw [Function.iterate_succ_apply']; exact diagPhiStep_apply_eq_zero (ih0 j hj)
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        diagPhiStep_apply, diagPhiStep_apply, hsum_eq, ihpos j]

/-- For nonnegative `d : ι → ℝ`, `diagPhiStep` commutes with restriction to `{i : ι // 0 < d i}`. -/
theorem diagPhiStep_restrict_pos {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (i : {j : ι // 0 < d j}) :
    diagPhiStep d i.1 = diagPhiStep (fun j : {j : ι // 0 < d j} ↦ d j.1) i :=
  (diagPhiStep_iter_support_aux hd 1).2 i

/-- For nonnegative `d : ι → ℝ`, all iterates `diagPhiStep^[k]` commute with restriction to
`{i : ι // 0 < d i}`. -/
theorem diagPhiStep_iter_restrict_pos {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ)
    (i : {j : ι // 0 < d j}) :
    diagPhiStep^[k] d i.1 = diagPhiStep^[k] (fun j : {j : ι // 0 < d j} ↦ d j.1) i :=
  (diagPhiStep_iter_support_aux hd k).2 i

/-- For nonnegative `d : ι → ℝ`, the coordinate sum of `diagPhiStep^[k] d` equals the sum over
`{i : ι // 0 < d i}`. -/
theorem sum_diagPhiStep_iter_restrict_pos {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (k : ℕ) :
    ∑ i, diagPhiStep^[k] d i =
      ∑ i : {j : ι // 0 < d j}, diagPhiStep^[k] (fun j : {j : ι // 0 < d j} ↦ d j.1) i := by
  classical
  have haux := diagPhiStep_iter_support_aux hd k
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j : ι ↦ 0 < d j) (diagPhiStep^[k] d)]
  have hzero : ∑ j : {j : ι // ¬ 0 < d j}, diagPhiStep^[k] d j.1 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ haux.1 j.1 j.2
  rw [hzero, add_zero]; exact Finset.sum_congr rfl fun j _ ↦ haux.2 j

/-- Support-reduced trace-ratio limit for any nonnegative vector `d : ι → ℝ` with at least two
strictly positive entries (`r ≥ 2`). -/
theorem tendsto_diagPhiStep_sum_ratio_of_nonneg {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hr : 2 ≤ (Finset.univ.filter (fun i ↦ 0 < d i)).card) :
    Tendsto (fun k ↦ (∑ i, diagPhiStep^[k + 1] d i) / (∑ i, diagPhiStep^[k] d i))
      atTop (𝓝 (1 - 1 / ((Finset.univ.filter (fun i ↦ 0 < d i)).card : ℝ))) := by
  have hcard : 2 ≤ Fintype.card {j : ι // 0 < d j} := by rwa [Fintype.card_subtype]
  have hlim := tendsto_diagPhiStep_sum_ratio hcard (fun j : {j : ι // 0 < d j} ↦ j.2)
  simp_rw [← sum_diagPhiStep_iter_restrict_pos hd] at hlim
  rwa [Fintype.card_subtype] at hlim

/-- When `d : ι → ℝ` is nonnegative with at least three strictly positive entries (`r ≥ 3`), the
`2^k`-weighted trace diverges to `+∞`. -/
theorem tendsto_two_pow_mul_sum_diagPhiStep_of_three_le {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hr : 3 ≤ (Finset.univ.filter (fun i ↦ 0 < d i)).card) :
    Tendsto (fun k ↦ (2 : ℝ) ^ k * ∑ i, diagPhiStep^[k] d i) atTop atTop := by
  have hr2 : 2 ≤ (Finset.univ.filter (fun i ↦ 0 < d i)).card := le_trans (by decide) hr
  have hcard : 2 ≤ Fintype.card {j : ι // 0 < d j} := by rwa [Fintype.card_subtype]
  have hsum_pos : ∀ k, 0 < ∑ i, diagPhiStep^[k] d i := fun k ↦ by
    rw [sum_diagPhiStep_iter_restrict_pos hd k]
    exact diagPhiStep_iter_sum_pos hcard (fun j ↦ j.2) k
  have hlim_gt : (3 / 5 : ℝ) < 1 - 1 / ((Finset.univ.filter (fun i ↦ 0 < d i)).card : ℝ) := by
    have hr3 : (3 : ℝ) ≤ (Finset.univ.filter (fun i ↦ 0 < d i)).card := by exact_mod_cast hr
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hr3]
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_diagPhiStep_sum_ratio_of_nonneg hd hr2).eventually (lt_mem_nhds hlim_gt))
  let a : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * ∑ i, diagPhiStep^[k] d i
  have ha_step : ∀ m, (6 / 5 : ℝ) ^ m * a K ≤ a (K + m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hmul : (3 / 5 : ℝ) * ∑ i, diagPhiStep^[K + m] d i ≤ ∑ i, diagPhiStep^[K + m + 1] d i :=
        (le_div_iff₀ (hsum_pos (K + m))).mp (hK (K + m) (Nat.le_add_right K m)).le
      have hstep : (6 / 5 : ℝ) * a (K + m) ≤ a (K + (m + 1)) := by
        dsimp [a]; rw [← add_assoc, pow_succ]
        linarith [mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 2 ^ (K + m) * 2)]
      calc
        (6 / 5 : ℝ) ^ (m + 1) * a K = (6 / 5 : ℝ) * ((6 / 5 : ℝ) ^ m * a K) := by ring
        _ ≤ (6 / 5 : ℝ) * a (K + m) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ ≤ a (K + (m + 1)) := hstep
  have hgeom : Tendsto (fun m ↦ (6 / 5 : ℝ) ^ m * a K) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 6 / 5)).atTop_mul_const
      (mul_pos (by positivity) (hsum_pos K))
  refine (tendsto_add_atTop_iff_nat K).mp ?_
  simpa only [add_comm] using tendsto_atTop_mono ha_step hgeom

/-- Rank-`1` boundary case: if a nonnegative vector `d : ι → ℝ` has exactly one strictly positive
entry, then `diagPhiStep d = 0`. -/
theorem diagPhiStep_eq_zero_of_card_pos_eq_one {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hr : (Finset.univ.filter (fun i ↦ 0 < d i)).card = 1) : diagPhiStep d = 0 := by
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hr
  have hzero_ne : ∀ j ≠ i0, d j = 0 := fun j hj ↦ by
    have hnot : j ∉ Finset.univ.filter (fun l ↦ 0 < d l) := by
      rw [hi0, Finset.mem_singleton]; exact hj
    exact le_antisymm (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩))
      (hd j)
  have hpos0 : 0 < d i0 := by
    have hmem : i0 ∈ Finset.univ.filter (fun l ↦ 0 < d l) := by
      rw [hi0]; exact Finset.mem_singleton_self i0
    exact (Finset.mem_filter.mp hmem).2
  have hsum : ∑ j, d j = d i0 :=
    Finset.sum_eq_single i0 (fun j _ hj ↦ hzero_ne j hj) fun h ↦ False.elim (h (Finset.mem_univ i0))
  ext i
  by_cases hi : i = i0
  · subst hi; rw [Pi.zero_apply, diagPhiStep_apply_of_sum_ne_zero (hsum ▸ hpos0.ne'), hsum]
    field_simp [hpos0.ne']; ring
  · exact diagPhiStep_apply_eq_zero (hzero_ne i hi)

end NonnegSupportReduction

end Papers.arxiv_2601_22344
