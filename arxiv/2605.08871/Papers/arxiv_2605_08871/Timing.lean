module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhirayr Tovmasyan, Artavazd Maranjyan, and Peter
Richtárik, "Rennala MVR: Improved Time Complexity for Parallel Stochastic Optimization via
Momentum-Based Variance Reduction", arXiv:2605.08871 (v1), https://arxiv.org/abs/2605.08871.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_08871/README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone

/-!
# Parallel Stochastic Timing Models and Equilibrium Batch Time

Equilibrium parallel batch time $T(S)$, worst-case asynchronous batch collection under fixed
heterogeneous worker speeds, completed-sample budgets and Tyurin–Richtárik threshold bounds, and
the universal computation model with time-varying worker rates for parallel stochastic optimization.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871`:

- **Equilibrium parallel batch time**: `prefixRateSum`, `parallelBatchTimeTerm`,
  `parallelBatchTime`, `parallelBatchTime_le_term`, `exists_eq_parallelBatchTime_term`,
  `parallelBatchTime_pos`, `parallelBatchTime_nonneg`, `parallelBatchTime_mono_right`,
  `mul_parallelBatchTime_le`, `parallelBatchTime_mul_le_of_one_le`, `parallelBatchTime_const_smul`,
  `parallelBatchTime_two_mul`, `parallelBatchTime_ceil_le`, `parallelBatchTime_const`.
- **Asynchronous batch collection**: `freshWorkerGrads`, `freshWorkerGrads_coe_int_eq`,
  `le_sum_freshWorkerGrads_of_two_mul_parallelBatchTime`,
  `le_sum_freshWorkerGrads_two_mul_parallelBatchTime`,
  `le_sum_freshWorkerGrads_two_mul_of_four_mul_parallelBatchTime`,
  `le_sum_freshWorkerGrads_two_mul_four_mul_parallelBatchTime`.
- **Completed-sample budget & threshold bounds**: `completedSampleBudget`,
  `completedSampleBudget_mono`, `completedSampleBudget_eq_zero_of_lt_first`,
  `tau_zero_le_of_completedSampleBudget_pos`,
  `completedSampleBudget_le_of_le_parallelBatchTime_div_six`,
  `parallelBatchTime_div_384_le_of_completedSampleBudget`,
  `parallelBatchTime_inv_le_of_completedSampleBudget_epoch`.
- **Universal computation model**: `IsUniversalComputationModel`, `universalWorkerGrads`,
  `universalWorkerPairs`, `isUniversalComputationModel_const_inv`,
  `universalWorkerGrads_const_inv`, `universalWorkerPairs_const_inv`, `universalMvrTime`,
  `universalSgdTime`, `universalMvrTime_zero_mem`, `universalMvrTime_succ_mem`,
  `isLeast_universalMvrTime_zero`, `isLeast_universalMvrTime_succ`, `universalSgdTime_succ_mem`,
  `isLeast_universalSgdTime_succ`, `universalMvrTime_lt_top_of_tendsto_atTop`,
  `universalSgdTime_lt_top_of_tendsto_atTop`, `universalMvrTime_const_inv_le`,
  `universalSgdTime_const_inv_le`.

## Source correspondence

- `\label{sec:time_complexity}`, `\label{sec:why}` (`paper.tex` lines 553–569, 1280–1310):
  equilibrium parallel batch time $T(S)$ (`parallelBatchTime`) and homogeneous closed form
  (`parallelBatchTime_const`).
- `\label{lem:time_to_collect_B}`, `\label{proof:time_complexity}` (`paper.tex` lines 1592–1697):
  worst-case fresh gradient count $n_i(t)$ (`freshWorkerGrads`), single-gradient collection bound
  (`le_sum_freshWorkerGrads_of_two_mul_parallelBatchTime`), and gradient-pair collection bound
  (`le_sum_freshWorkerGrads_two_mul_of_four_mul_parallelBatchTime`).
- `\label{eq:Nt_def}`, `\label{lem:stat_lower_bound_time}` (`paper.tex` lines 2723–2727,
  2875–2919): completed-sample budget $N(t)$ (`completedSampleBudget`) and Tyurin–Richtárik
  threshold lower bounds (`completedSampleBudget_le_of_le_parallelBatchTime_div_six`,
  `parallelBatchTime_div_384_le_of_completedSampleBudget`,
  `parallelBatchTime_inv_le_of_completedSampleBudget_epoch`).
- `\label{sec:arbitrary_time}`, `\label{assump:universal_time}` (`paper.tex` lines 1065–1180):
  universal computation model (`IsUniversalComputationModel`), interval gradient/pair counts
  (`universalWorkerGrads`, `universalWorkerPairs`), implicit completion times (`universalMvrTime`,
  `universalSgdTime`), minimum attainment, and fixed-rate reduction
  (`universalMvrTime_const_inv_le`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2605_08871

/-! ### Equilibrium Parallel Batch Time $T(S)$ -/

section ParallelBatchTime
variable {n : ℕ}

/-- Cumulative processing rate $\sum_{i \le m} \tau_i^{-1}$ of the first $m + 1$ workers
indexed by `Fin n`. -/
noncomputable def prefixRateSum (τ : Fin n → ℝ) (m : Fin n) : ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ m), (τ i)⁻¹

theorem prefixRateSum_def (τ : Fin n → ℝ) (m : Fin n) :
    prefixRateSum τ m = ∑ i ∈ Finset.univ.filter (· ≤ m), (τ i)⁻¹ := rfl

@[grind =] theorem prefixRateSum_apply (τ : Fin n → ℝ) (m : Fin n) :
    prefixRateSum τ m = ∑ i ∈ Finset.univ.filter (· ≤ m), (τ i)⁻¹ := rfl

/-- Candidate equilibrium time $(\sum_{i \le m} \tau_i^{-1})^{-1} (S + (m + 1))$ using the prefix
of workers $\{0, \dots, m\}$. -/
noncomputable def parallelBatchTimeTerm (τ : Fin n → ℝ) (S : ℝ) (m : Fin n) : ℝ :=
  (prefixRateSum τ m)⁻¹ * (S + ((m.val : ℝ) + 1))

theorem parallelBatchTimeTerm_def (τ : Fin n → ℝ) (S : ℝ) (m : Fin n) :
    parallelBatchTimeTerm τ S m = (prefixRateSum τ m)⁻¹ * (S + ((m.val : ℝ) + 1)) := rfl

@[simp, grind =] theorem parallelBatchTimeTerm_apply (τ : Fin n → ℝ) (S : ℝ) (m : Fin n) :
    parallelBatchTimeTerm τ S m = (prefixRateSum τ m)⁻¹ * (S + ((m.val : ℝ) + 1)) := rfl

/-- Equilibrium parallel batch time
$T(S) = \min_{m \in [n]} (\sum_{i=1}^m \tau_i^{-1})^{-1} (S + m)$ for $n \ge 1$ workers with
per-sample computation times $\tau$. -/
noncomputable def parallelBatchTime [NeZero n] (τ : Fin n → ℝ) (S : ℝ) : ℝ :=
  (Finset.univ.image (parallelBatchTimeTerm τ S)).min' (Finset.univ_nonempty.image _)

theorem parallelBatchTime_def [NeZero n] (τ : Fin n → ℝ) (S : ℝ) :
    parallelBatchTime τ S =
      (Finset.univ.image (parallelBatchTimeTerm τ S)).min' (Finset.univ_nonempty.image _) := rfl

private lemma card_filter_le_fin (m : Fin n) :
    (Finset.univ.filter (· ≤ m)).card = m.val + 1 := by
  have hbij : Finset.univ.filter (· ≤ m) = (Finset.range (m.val + 1)).attach.image
      (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) m.isLt⟩) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
      Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun hi ↦ ⟨i.val, hi, rfl⟩, fun ⟨k, hk, hki⟩ ↦ hki ▸ hk⟩
  rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)]; simp

/-- The prefix rate sum over $\{0\}$ equals $(\tau_0)^{-1}$. -/
@[simp] theorem prefixRateSum_zero [NeZero n] (τ : Fin n → ℝ) :
    prefixRateSum τ 0 = (τ 0)⁻¹ := by
  have hflt : (Finset.univ.filter (· ≤ (0 : Fin n))) = {0} := by ext i; simp
  rw [prefixRateSum_def, hflt, Finset.sum_singleton]

/-- When all worker computation times are positive, every prefix rate sum is strictly positive. -/
theorem prefixRateSum_pos {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) (m : Fin n) :
    0 < prefixRateSum τ m :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hτ i)) ⟨m, by simp⟩

/-- The equilibrium parallel batch time is bounded above by every prefix candidate term. -/
theorem parallelBatchTime_le_term [NeZero n] (τ : Fin n → ℝ) (S : ℝ) (m : Fin n) :
    parallelBatchTime τ S ≤ parallelBatchTimeTerm τ S m :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))

/-- There exists a worker cutoff $m \in \mathrm{Fin}\, n$ attaining $T(S)$. -/
theorem exists_eq_parallelBatchTime_term [NeZero n] (τ : Fin n → ℝ) (S : ℝ) :
    ∃ m : Fin n, parallelBatchTime τ S = parallelBatchTimeTerm τ S m := by
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image (parallelBatchTimeTerm τ S))
      (Finset.univ_nonempty.image _))
  exact ⟨m, hm.symm⟩

private lemma le_parallelBatchTime_iff [NeZero n] {τ : Fin n → ℝ} {S c : ℝ} :
    c ≤ parallelBatchTime τ S ↔ ∀ m : Fin n, c ≤ parallelBatchTimeTerm τ S m := by
  rw [parallelBatchTime_def, Finset.le_min'_iff]; simp

/-- Positivity of $T(S)$ when worker computation times are positive and $0 \le S$. -/
theorem parallelBatchTime_pos [NeZero n] {τ : Fin n → ℝ} {S : ℝ}
    (hτ : ∀ i, 0 < τ i) (hS : 0 ≤ S) : 0 < parallelBatchTime τ S := by
  obtain ⟨m, hm⟩ := exists_eq_parallelBatchTime_term τ S
  rw [hm, parallelBatchTimeTerm_def]
  have hpos := prefixRateSum_pos hτ m
  positivity

/-- Nonnegativity of $T(S)$ when worker computation times are positive and $0 \le S$. -/
theorem parallelBatchTime_nonneg [NeZero n] {τ : Fin n → ℝ} {S : ℝ}
    (hτ : ∀ i, 0 < τ i) (hS : 0 ≤ S) : 0 ≤ parallelBatchTime τ S :=
  (parallelBatchTime_pos hτ hS).le

/-- Monotonicity of $T(S)$ in the batch size parameter $S$ under positive worker times. -/
theorem parallelBatchTime_mono_right [NeZero n] {τ : Fin n → ℝ} {S₁ S₂ : ℝ}
    (hτ : ∀ i, 0 < τ i) (hS : S₁ ≤ S₂) :
    parallelBatchTime τ S₁ ≤ parallelBatchTime τ S₂ := by
  rw [le_parallelBatchTime_iff]
  intro m
  refine (parallelBatchTime_le_term τ S₁ m).trans ?_
  rw [parallelBatchTimeTerm_def, parallelBatchTimeTerm_def]
  exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (prefixRateSum_pos hτ m).le)

/-- Scaling a batch parameter by `c ∈ [0, 1]` reduces `T(S)` by at most a factor of `c`:
`c * T(S) ≤ T(c * S)`. -/
theorem mul_parallelBatchTime_le [NeZero n] {τ : Fin n → ℝ} {c S : ℝ}
    (hτ : ∀ i, 0 < τ i) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * parallelBatchTime τ S ≤ parallelBatchTime τ (c * S) := by
  refine le_parallelBatchTime_iff.mpr fun m ↦
    (mul_le_mul_of_nonneg_left (parallelBatchTime_le_term τ S m) hc0).trans ?_
  rw [parallelBatchTimeTerm_def, parallelBatchTimeTerm_def]
  have hpos : 0 ≤ (prefixRateSum τ m)⁻¹ := inv_nonneg.mpr (prefixRateSum_pos hτ m).le
  have hm1 : 0 ≤ (m.val : ℝ) + 1 := by positivity
  linarith [mul_le_mul_of_nonneg_left
    (by nlinarith : c * (S + ((m.val : ℝ) + 1)) ≤ c * S + ((m.val : ℝ) + 1)) hpos]

/-- Scaling a batch parameter by `c ≥ 1` increases `T(S)` by at most a factor of `c`:
`T(c * S) ≤ c * T(S)`. -/
theorem parallelBatchTime_mul_le_of_one_le [NeZero n] {τ : Fin n → ℝ} {c S : ℝ}
    (hτ : ∀ i, 0 < τ i) (hc : 1 ≤ c) :
    parallelBatchTime τ (c * S) ≤ c * parallelBatchTime τ S := by
  obtain ⟨m, hm⟩ := exists_eq_parallelBatchTime_term τ S
  refine (parallelBatchTime_le_term τ (c * S) m).trans ?_
  rw [hm, parallelBatchTimeTerm_def, parallelBatchTimeTerm_def]
  have hpos : 0 ≤ (prefixRateSum τ m)⁻¹ := inv_nonneg.mpr (prefixRateSum_pos hτ m).le
  have hm1 : 0 ≤ (m.val : ℝ) + 1 := by positivity
  have hineq : c * S + ((m.val : ℝ) + 1) ≤ c * (S + ((m.val : ℝ) + 1)) := by nlinarith
  linarith [mul_le_mul_of_nonneg_left hineq hpos]

/-- Positive scalar homogeneity of $T(S)$ in the worker computation times $\tau$. -/
theorem parallelBatchTime_const_smul [NeZero n] {τ : Fin n → ℝ} {c : ℝ} (hc : 0 < c) (S : ℝ) :
    parallelBatchTime (fun i ↦ c * τ i) S = c * parallelBatchTime τ S := by
  have hterm : ∀ m : Fin n,
      parallelBatchTimeTerm (fun i ↦ c * τ i) S m = c * parallelBatchTimeTerm τ S m := fun m ↦ by
    rw [parallelBatchTimeTerm_def, parallelBatchTimeTerm_def, prefixRateSum_def, prefixRateSum_def]
    simp_rw [mul_inv, ← Finset.mul_sum]
    rw [mul_inv, inv_inv, mul_assoc]
  refine le_antisymm ?_ (le_parallelBatchTime_iff.mpr fun m ↦ ?_)
  · obtain ⟨m, hm⟩ := exists_eq_parallelBatchTime_term τ S
    rw [hm, ← hterm m]; exact parallelBatchTime_le_term _ S m
  · rw [hterm m]; exact mul_le_mul_of_nonneg_left (parallelBatchTime_le_term τ S m) hc.le

/-- Scaling worker computation times by $2$ doubles the equilibrium parallel batch time. -/
theorem parallelBatchTime_two_mul [NeZero n] (τ : Fin n → ℝ) (S : ℝ) :
    parallelBatchTime (fun i ↦ 2 * τ i) S = 2 * parallelBatchTime τ S :=
  parallelBatchTime_const_smul two_pos S

/-- Rounding a positive batch target $x > 0$ up to $\lceil x \rceil_+$ at most doubles $T(x)$. -/
theorem parallelBatchTime_ceil_le [NeZero n] {τ : Fin n → ℝ} {x : ℝ}
    (hx : 0 < x) (hτ : ∀ i, 0 < τ i) :
    parallelBatchTime τ (⌈x⌉₊ : ℝ) ≤ 2 * parallelBatchTime τ x := by
  obtain ⟨m, hm⟩ := exists_eq_parallelBatchTime_term τ x
  refine (parallelBatchTime_le_term τ (⌈x⌉₊ : ℝ) m).trans ?_
  rw [hm, parallelBatchTimeTerm_def, parallelBatchTimeTerm_def]
  have hceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
  have hm0 : (0 : ℝ) ≤ m.val := Nat.cast_nonneg m.val
  have hpos : 0 ≤ (prefixRateSum τ m)⁻¹ := inv_nonneg.mpr (prefixRateSum_pos hτ m).le
  linarith [mul_le_mul_of_nonneg_left
    (by linarith : (⌈x⌉₊ : ℝ) + ((m.val : ℝ) + 1) ≤ 2 * (x + ((m.val : ℝ) + 1))) hpos]

/-- Homogeneous-worker closed form: when $\tau_i = \tau_0 > 0$ for all $i$ and $0 \le S$,
$T(S) = (\tau_0 / n) S + \tau_0$, attained by using all $n$ workers. -/
theorem parallelBatchTime_const [NeZero n] {τ₀ S : ℝ} (hτ₀ : 0 < τ₀) (hS : 0 ≤ S) :
    parallelBatchTime (fun _ : Fin n ↦ τ₀) S = (τ₀ / n) * S + τ₀ := by
  have hterm : ∀ m : Fin n, parallelBatchTimeTerm (fun _ : Fin n ↦ τ₀) S m =
      (τ₀ / ((m.val : ℝ) + 1)) * S + τ₀ := fun m ↦ by
    have hmpos : (0 : ℝ) < (m.val : ℝ) + 1 := by positivity
    rw [parallelBatchTimeTerm_def, prefixRateSum_def, Finset.sum_const, card_filter_le_fin,
      nsmul_eq_mul]
    push_cast; field_simp [hτ₀.ne', hmpos.ne']
  refine le_antisymm ?_ (le_parallelBatchTime_iff.mpr fun m ↦ ?_)
  · let mLast : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
    have hmLast : ((mLast.val : ℝ) + 1) = n := by
      exact_mod_cast Nat.sub_add_cancel (NeZero.pos n)
    exact (parallelBatchTime_le_term _ S mLast).trans_eq (by rw [hterm mLast, hmLast])
  · rw [hterm m]
    have hmle : (m.val : ℝ) + 1 ≤ n := by exact_mod_cast m.isLt
    have hmpos : (0 : ℝ) < (m.val : ℝ) + 1 := by positivity
    linarith [mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hτ₀.le hmpos hmle) hS]

end ParallelBatchTime

/-! ### Asynchronous Batch Collection Under Fixed Worker Speeds -/

section BatchCollection
variable {n : ℕ}

/-- Worst-case number of fresh stochastic gradients
$n_i(t) = \lfloor (t - \tau_i) / \tau_i \rfloor_+$ guaranteed from worker $i$ within $t$ seconds
of an iteration boundary. -/
noncomputable def freshWorkerGrads (τ : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℕ :=
  ⌊(t - τ i) / τ i⌋₊

theorem freshWorkerGrads_def (τ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    freshWorkerGrads τ t i = ⌊(t - τ i) / τ i⌋₊ := rfl

@[simp, grind =] theorem freshWorkerGrads_apply (τ : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    freshWorkerGrads τ t i = ⌊(t - τ i) / τ i⌋₊ := rfl

/-- Integer-floor representation $\max(\lfloor t / \tau_i \rfloor - 1, 0)$ of `freshWorkerGrads`
for $\tau_i > 0$ and $t \ge 0$. -/
theorem freshWorkerGrads_coe_int_eq {τ : Fin n → ℝ} {t : ℝ} {i : Fin n}
    (hτ : 0 < τ i) (ht : 0 ≤ t) :
    (freshWorkerGrads τ t i : ℤ) = max (⌊t / τ i⌋ - 1) 0 := by
  have htdiv : 0 ≤ t / τ i := div_nonneg ht hτ.le
  rw [freshWorkerGrads_def, sub_div, div_self hτ.ne']
  rcases lt_or_ge (t / τ i) 1 with hlt1 | hge1
  · rw [Nat.floor_of_nonpos (by linarith), Nat.cast_zero]
    have hfl0 : ⌊t / τ i⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using htdiv, by simpa using hlt1⟩
    rw [hfl0]; decide
  · rw [Int.natCast_floor_eq_floor (by linarith), Int.floor_sub_one]
    have hfl1 : (1 : ℤ) ≤ ⌊t / τ i⌋ := Int.le_floor.mpr (by exact_mod_cast hge1)
    exact (max_eq_left (by omega)).symm

/-- Within any elapsed time $t \ge 2 T(B)$, $n \ge 1$ workers with positive computation times $\tau$
collectively complete at least $B \ge 1$ fresh stochastic gradients after an iteration boundary. -/
theorem le_sum_freshWorkerGrads_of_two_mul_parallelBatchTime [NeZero n]
    {τ : Fin n → ℝ} {B : ℕ} {t : ℝ}
    (hτ : ∀ i, 0 < τ i) (hB : 1 ≤ B) (ht : 2 * parallelBatchTime τ B ≤ t) :
    B ≤ ∑ i : Fin n, freshWorkerGrads τ t i := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have ht0 : 0 ≤ t := le_trans (by
    have := parallelBatchTime_pos hτ (Nat.cast_nonneg B); linarith) ht
  obtain ⟨m, hm⟩ := exists_eq_parallelBatchTime_term τ B
  have hsub : (B : ℝ) ≤ ∑ i : Fin n, (freshWorkerGrads τ t i : ℝ) := by
    calc
      (B : ℝ) ≤ 2 * (B : ℝ) := by linarith
      _ = 2 * parallelBatchTimeTerm τ B m * prefixRateSum τ m - 2 * ((m.val : ℝ) + 1) := by
        rw [parallelBatchTimeTerm_def]; have hpos := (prefixRateSum_pos hτ m).ne'
        field_simp [hpos]; ring
      _ ≤ t * prefixRateSum τ m - 2 * ((m.val : ℝ) + 1) := by
        rw [← hm]; have hpos := (prefixRateSum_pos hτ m).le; nlinarith
      _ = ∑ i ∈ Finset.univ.filter (· ≤ m), (t / τ i - 2) := by
        rw [prefixRateSum_def, Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          card_filter_le_fin, nsmul_eq_mul]
        push_cast; simp_rw [div_eq_mul_inv]; ring
      _ ≤ ∑ i ∈ Finset.univ.filter (· ≤ m), (freshWorkerGrads τ t i : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hcast : (freshWorkerGrads τ t i : ℝ) = ((freshWorkerGrads τ t i : ℤ) : ℝ) :=
          by norm_cast
        have hmax_real : ((⌊t / τ i⌋ - 1 : ℤ) : ℝ) ≤ ((max (⌊t / τ i⌋ - 1) 0 : ℤ) : ℝ) :=
          by exact_mod_cast le_max_left (⌊t / τ i⌋ - 1) 0
        rw [hcast, freshWorkerGrads_coe_int_eq (hτ i) ht0]
        have hcast_sub : ((⌊t / τ i⌋ - 1 : ℤ) : ℝ) = (⌊t / τ i⌋ : ℝ) - 1 := by push_cast; rfl
        linarith [Int.sub_one_lt_floor (t / τ i)]
      _ ≤ ∑ i : Fin n, (freshWorkerGrads τ t i : ℝ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
  exact_mod_cast hsub

/-- At elapsed time $t = 2 T(B)$, $n \ge 1$ workers with positive computation times $\tau$
have completed at least $B \ge 1$ fresh stochastic gradients. -/
theorem le_sum_freshWorkerGrads_two_mul_parallelBatchTime [NeZero n]
    {τ : Fin n → ℝ} {B : ℕ} (hτ : ∀ i, 0 < τ i) (hB : 1 ≤ B) :
    B ≤ ∑ i : Fin n, freshWorkerGrads τ (2 * parallelBatchTime τ B) i :=
  le_sum_freshWorkerGrads_of_two_mul_parallelBatchTime hτ hB le_rfl

/-- Gradient-pair collection bound: when each pair evaluation on worker $i$ takes $2 \tau_i$
seconds, any elapsed time $t \ge 4 T(B)$ yields at least $B \ge 1$ fresh gradient pairs. -/
theorem le_sum_freshWorkerGrads_two_mul_of_four_mul_parallelBatchTime [NeZero n]
    {τ : Fin n → ℝ} {B : ℕ} {t : ℝ}
    (hτ : ∀ i, 0 < τ i) (hB : 1 ≤ B) (ht : 4 * parallelBatchTime τ B ≤ t) :
    B ≤ ∑ i : Fin n, freshWorkerGrads (fun j ↦ 2 * τ j) t i := by
  refine le_sum_freshWorkerGrads_of_two_mul_parallelBatchTime
    (fun i ↦ mul_pos two_pos (hτ i)) hB ?_
  rw [parallelBatchTime_two_mul]; linarith

/-- At elapsed time $t = 4 T(B)$, workers with pair evaluation times $2 \tau_i$ have completed
at least $B \ge 1$ fresh gradient pairs. -/
theorem le_sum_freshWorkerGrads_two_mul_four_mul_parallelBatchTime [NeZero n]
    {τ : Fin n → ℝ} {B : ℕ} (hτ : ∀ i, 0 < τ i) (hB : 1 ≤ B) :
    B ≤ ∑ i : Fin n, freshWorkerGrads (fun j ↦ 2 * τ j) (4 * parallelBatchTime τ B) i :=
  le_sum_freshWorkerGrads_two_mul_of_four_mul_parallelBatchTime hτ hB le_rfl

end BatchCollection

/-! ### Completed-Sample Budget $N(t)$ and Tyurin–Richtárik Threshold Bounds -/

section CompletedSampleBudget
variable {n : ℕ}

/-- Maximal number of completed single-sample oracle evaluations
$N(t) = \sum_{i=1}^n \lfloor t / \tau_i \rfloor_+$ available across $n$ workers by time $t$. -/
noncomputable def completedSampleBudget (τ : Fin n → ℝ) (t : ℝ) : ℕ :=
  ∑ i : Fin n, ⌊t / τ i⌋₊

theorem completedSampleBudget_def (τ : Fin n → ℝ) (t : ℝ) :
    completedSampleBudget τ t = ∑ i : Fin n, ⌊t / τ i⌋₊ := rfl

@[simp, grind =] theorem completedSampleBudget_apply (τ : Fin n → ℝ) (t : ℝ) :
    completedSampleBudget τ t = ∑ i : Fin n, ⌊t / τ i⌋₊ := rfl

/-- Monotonicity of $N(t)$ with respect to elapsed time $t$ when worker times are nonnegative. -/
theorem completedSampleBudget_mono {τ : Fin n → ℝ} (hτ : ∀ i, 0 ≤ τ i) :
    Monotone (completedSampleBudget τ) := fun _ _ ht ↦
  Finset.sum_le_sum fun i _ ↦ Nat.floor_mono (div_le_div_of_nonneg_right ht (hτ i))

/-- Before the fastest worker finishes its first gradient ($0 \le t < \tau_0$ with $\tau$
nondecreasing), no samples have been completed: $N(t) = 0$. -/
theorem completedSampleBudget_eq_zero_of_lt_first [NeZero n] {τ : Fin n → ℝ} {t : ℝ}
    (hmono : Monotone τ) (ht0 : 0 ≤ t) (ht : t < τ 0) :
    completedSampleBudget τ t = 0 := by
  rw [completedSampleBudget_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hτi : τ 0 ≤ τ i := hmono (Fin.zero_le i)
  exact Nat.floor_eq_zero.mpr
    ((div_lt_one (lt_of_le_of_lt ht0 (lt_of_lt_of_le ht hτi))).mpr (lt_of_lt_of_le ht hτi))

/-- Positive completed-sample budget $N(t) \ge 1$ under nondecreasing positive worker times forces
$t \ge \tau_0$. -/
theorem tau_zero_le_of_completedSampleBudget_pos [NeZero n] {τ : Fin n → ℝ} {t : ℝ}
    (hτ : ∀ i, 0 < τ i) (hmono : Monotone τ) (ht0 : 0 ≤ t)
    (hN : 1 ≤ completedSampleBudget τ t) :
    τ 0 ≤ t := by
  rw [completedSampleBudget_def] at hN
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hN)
  have h1 : (1 : ℝ) ≤ (⌊t / τ i⌋₊ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hdiv : (1 : ℝ) ≤ t / τ i := le_trans h1 (Nat.floor_le (div_nonneg ht0 (hτ i).le))
  exact le_trans (hmono (Fin.zero_le i)) ((one_le_div (hτ i)).mp hdiv)

/-- Tyurin–Richtárik threshold lemma: for $n \ge 1$ workers with positive nondecreasing times
$0 < \tau_0 \le \dots \le \tau_{n-1}$ and any threshold $S \ge 1 / 4$, if $0 \le t \le T(S) / 6$
then $N(t) \le S$. -/
theorem completedSampleBudget_le_of_le_parallelBatchTime_div_six [NeZero n]
    {τ : Fin n → ℝ} {S t : ℝ}
    (hτ : ∀ i, 0 < τ i) (hmono : Monotone τ) (hS : 1 / 4 ≤ S)
    (ht0 : 0 ≤ t) (ht : t ≤ parallelBatchTime τ S / 6) :
    (completedSampleBudget τ t : ℝ) ≤ S := by
  classical
  let P : Fin n → Prop := fun m ↦ ∀ k : Fin n, m < k → S * (prefixRateSum τ m)⁻¹ < τ k
  have hP_ne : (Finset.univ.filter P).Nonempty := by
    refine ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Fin.lt_def]
    intro k hk; have := k.isLt; have := NeZero.pos n; omega
  let jStar : Fin n := (Finset.univ.filter P).min' hP_ne
  have hjStar_P : P jStar := (Finset.mem_filter.mp (Finset.min'_mem _ hP_ne)).2
  let t₁ : ℝ := S * (prefixRateSum τ jStar)⁻¹
  have hRstar_pos : 0 < prefixRateSum τ jStar := prefixRateSum_pos hτ jStar
  have ht₁_def : t₁ = S * (prefixRateSum τ jStar)⁻¹ := rfl
  have ht₁R_eq : t₁ * prefixRateSum τ jStar = S := by
    rw [ht₁_def, mul_assoc, inv_mul_cancel₀ hRstar_pos.ne', mul_one]
  have ht₂_le_six : parallelBatchTime τ S ≤ 6 * t₁ := by
    rcases eq_or_ne jStar 0 with hj0 | hjpos
    · calc
        parallelBatchTime τ S ≤ parallelBatchTimeTerm τ S 0 := parallelBatchTime_le_term τ S 0
        _ = τ 0 * (S + 1) := by
          rw [parallelBatchTimeTerm_def, prefixRateSum_zero, inv_inv, Fin.val_zero,
            Nat.cast_zero, zero_add]
        _ ≤ 6 * (τ 0 * S) := by have := hτ 0; nlinarith
        _ = 6 * t₁ := by rw [ht₁_def, hj0, prefixRateSum_zero, inv_inv]; ring
    · have hjval_pos : 0 < jStar.val :=
        Nat.pos_of_ne_zero fun hv ↦ hjpos (Fin.ext (by simpa using hv))
      let prev : Fin n := ⟨jStar.val - 1, lt_trans (Nat.sub_lt hjval_pos zero_lt_one) jStar.isLt⟩
      have hprev_lt : prev < jStar := Fin.lt_def.mpr (Nat.sub_lt hjval_pos zero_lt_one)
      have hnotP : ¬ P prev := fun hp ↦
        not_le_of_gt hprev_lt (Finset.min'_le (Finset.univ.filter P) prev (by simp [hp]))
      have hle_jStar : τ jStar ≤ S * (prefixRateSum τ prev)⁻¹ := by
        by_contra hlt; push Not at hlt
        exact hnotP fun k hk ↦ lt_of_lt_of_le hlt (hmono (Fin.le_iff_val_le_val.mpr
          (by rw [Fin.lt_def] at hk; dsimp [prev] at hk; omega)))
      have hRprev_pos : 0 < prefixRateSum τ prev := prefixRateSum_pos hτ prev
      have hsplit_R : prefixRateSum τ jStar = prefixRateSum τ prev + (τ jStar)⁻¹ := by
        rw [prefixRateSum_def, prefixRateSum_def]
        have hdisj : Disjoint (Finset.univ.filter (· ≤ prev)) {jStar} :=
          Finset.disjoint_singleton_right.mpr (by simp [not_le_of_gt hprev_lt])
        have hunion : Finset.univ.filter (· ≤ jStar) =
            Finset.univ.filter (· ≤ prev) ∪ {jStar} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_singleton, Fin.le_iff_val_le_val]
          dsimp [prev]; omega
        rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]
      have hτj_Rstar_le : τ jStar * prefixRateSum τ jStar ≤ S + 1 := by
        have hτj_pos : 0 < τ jStar := hτ jStar
        have hmul := mul_le_mul_of_nonneg_right hle_jStar hRprev_pos.le
        have hcancel : S * (prefixRateSum τ prev)⁻¹ * prefixRateSum τ prev = S := by
          rw [mul_assoc, inv_mul_cancel₀ hRprev_pos.ne', mul_one]
        have hexp : τ jStar * prefixRateSum τ jStar = τ jStar * prefixRateSum τ prev + 1 := by
          rw [hsplit_R, mul_add, mul_inv_cancel₀ hτj_pos.ne']
        linarith
      have hj_plus_one_le : ((jStar.val : ℝ) + 1) ≤ S + 1 := by
        have hsum_ge : ((jStar.val : ℝ) + 1) * (τ jStar)⁻¹ ≤ prefixRateSum τ jStar := by
          calc
            ((jStar.val : ℝ) + 1) * (τ jStar)⁻¹
              = ∑ _i ∈ Finset.univ.filter (· ≤ jStar), (τ jStar)⁻¹ := by
                rw [Finset.sum_const, card_filter_le_fin, nsmul_eq_mul]; push_cast; rfl
            _ ≤ prefixRateSum τ jStar :=
              Finset.sum_le_sum fun i hi ↦
                inv_anti₀ (hτ i) (hmono (Finset.mem_filter.mp hi).2)
        have hτj_pos : 0 < τ jStar := hτ jStar
        have hmul := mul_le_mul_of_nonneg_left hsum_ge hτj_pos.le
        have hcancel : τ jStar * (((jStar.val : ℝ) + 1) * (τ jStar)⁻¹) = (jStar.val : ℝ) + 1 := by
          field_simp [hτj_pos.ne']
        linarith
      calc
        parallelBatchTime τ S ≤ parallelBatchTimeTerm τ S jStar :=
          parallelBatchTime_le_term τ S jStar
        _ = (prefixRateSum τ jStar)⁻¹ * (S + ((jStar.val : ℝ) + 1)) :=
          parallelBatchTimeTerm_def τ S jStar
        _ ≤ (prefixRateSum τ jStar)⁻¹ * (6 * S) :=
          mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hRstar_pos.le)
        _ = 6 * t₁ := by rw [ht₁_def]; ring
  have ht₁_nonneg : 0 ≤ t₁ := le_trans ht0 (by linarith)
  have hNt_le : completedSampleBudget τ t ≤ completedSampleBudget τ t₁ :=
    completedSampleBudget_mono (fun i ↦ (hτ i).le) (by linarith)
  have hNt₁_le_S : (completedSampleBudget τ t₁ : ℝ) ≤ S := by
    rw [completedSampleBudget_def, Nat.cast_sum]
    have hsplit : (∑ i : Fin n, (⌊t₁ / τ i⌋₊ : ℝ)) =
        ∑ i ∈ Finset.univ.filter (· ≤ jStar), (⌊t₁ / τ i⌋₊ : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
      rw [Nat.floor_eq_zero.mpr ((div_lt_one (hτ i)).mpr (hjStar_P i hi)), Nat.cast_zero]
    rw [hsplit]
    calc
      ∑ i ∈ Finset.univ.filter (· ≤ jStar), (⌊t₁ / τ i⌋₊ : ℝ)
        ≤ ∑ i ∈ Finset.univ.filter (· ≤ jStar), (t₁ / τ i) :=
          Finset.sum_le_sum fun i _ ↦ Nat.floor_le (div_nonneg ht₁_nonneg (hτ i).le)
      _ = t₁ * prefixRateSum τ jStar := by
          rw [prefixRateSum_def, Finset.mul_sum]; simp_rw [div_eq_mul_inv]
      _ = S := ht₁R_eq
  exact le_trans (by exact_mod_cast hNt_le) hNt₁_le_S

/-- Statistical sample-budget lower bound consequence: for $n \ge 1$ workers with positive
nondecreasing computation times $\tau$, $\sigma > 0$, $\varepsilon > 0$, and $t \ge 0$, if
$N(t) \ge 1$ and we are not in the regime where both $\sigma^2 / (64 \varepsilon) \ge 1 / 4$ and
$N(t) \le \sigma^2 / (64 \varepsilon)$, then $t \ge \frac{1}{384} T(\sigma^2 / \varepsilon)$. -/
theorem parallelBatchTime_div_384_le_of_completedSampleBudget [NeZero n]
    {τ : Fin n → ℝ} {σ ε t : ℝ}
    (hτ : ∀ i, 0 < τ i) (hmono : Monotone τ) (hσ : 0 < σ) (hε : 0 < ε) (ht0 : 0 ≤ t)
    (hN1 : 1 ≤ completedSampleBudget τ t)
    (hN : ¬ (1 / 4 ≤ σ ^ 2 / (64 * ε) ∧ (completedSampleBudget τ t : ℝ) ≤ σ ^ 2 / (64 * ε))) :
    (1 / 384 : ℝ) * parallelBatchTime τ (σ ^ 2 / ε) ≤ t := by
  let Sε : ℝ := σ ^ 2 / (64 * ε)
  have hSε_pos : 0 < Sε := div_pos (sq_pos_of_pos hσ) (mul_pos (by positivity) hε)
  have hSε_eq : Sε = (1 / 64 : ℝ) * (σ ^ 2 / ε) := by dsimp [Sε]; ring
  rcases lt_or_ge Sε (1 / 4) with hSlt | hSge
  · have hτ0_le_t : τ 0 ≤ t := tau_zero_le_of_completedSampleBudget_pos hτ hmono ht0 hN1
    have hT_le : parallelBatchTime τ (σ ^ 2 / ε) ≤ τ 0 * (σ ^ 2 / ε + 1) := by
      refine (parallelBatchTime_le_term τ _ 0).trans_eq ?_
      rw [parallelBatchTimeTerm_def, prefixRateSum_zero, inv_inv, Fin.val_zero,
        Nat.cast_zero, zero_add]
    have hτ0_pos : 0 < τ 0 := hτ 0
    nlinarith
  · have hS_lt_N : Sε < (completedSampleBudget τ t : ℝ) := by
      by_contra hle; push Not at hle; exact hN ⟨hSge, hle⟩
    have ht_gt : parallelBatchTime τ Sε / 6 < t := by
      by_contra htle; push Not at htle
      linarith [completedSampleBudget_le_of_le_parallelBatchTime_div_six hτ hmono hSge ht0 htle]
    have hscale : (1 / 64 : ℝ) * parallelBatchTime τ (σ ^ 2 / ε) ≤ parallelBatchTime τ Sε := by
      rw [hSε_eq]
      exact mul_parallelBatchTime_le hτ (by positivity) (by norm_num)
    linarith

/-- Per-epoch waiting-time lower bound for probability-$p$ zero-chains ($0 < p \le 1$): if either
$p > 1 / 2$ and $N(\Delta t) \ge 1$, or $p \le 1 / 2$ and
$N(\Delta t) \ge \lfloor 1 / (2 p) \rfloor_+ + 1$, then $\Delta t \ge \frac{1}{12} T(p^{-1})$. -/
theorem parallelBatchTime_inv_le_of_completedSampleBudget_epoch [NeZero n]
    {τ : Fin n → ℝ} {p Δt : ℝ}
    (hτ : ∀ i, 0 < τ i) (hmono : Monotone τ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hΔt : 0 ≤ Δt)
    (hbudget : (1 / 2 < p ∧ 1 ≤ completedSampleBudget τ Δt) ∨
      (p ≤ 1 / 2 ∧ ⌊1 / (2 * p)⌋₊ + 1 ≤ completedSampleBudget τ Δt)) :
    (1 / 12 : ℝ) * parallelBatchTime τ p⁻¹ ≤ Δt := by
  rcases hbudget with ⟨hp_gt, hN1⟩ | ⟨hp_le, hN_gt⟩
  · have hτ0_le : τ 0 ≤ Δt := tau_zero_le_of_completedSampleBudget_pos hτ hmono hΔt hN1
    have hp_inv_lt : p⁻¹ < 2 := (inv_lt_comm₀ hp0 two_pos).mpr (by linarith)
    have h1_le_pinv : 1 ≤ p⁻¹ := (one_le_inv₀ hp0).mpr hp1
    have hT_le : parallelBatchTime τ p⁻¹ ≤ τ 0 * (p⁻¹ + 1) := by
      refine (parallelBatchTime_le_term τ p⁻¹ 0).trans_eq ?_
      rw [parallelBatchTimeTerm_def, prefixRateSum_zero, inv_inv, Fin.val_zero,
        Nat.cast_zero, zero_add]
    have hτ0_pos : 0 < τ 0 := hτ 0
    nlinarith
  · let S : ℝ := 1 / (2 * p)
    have hS_eq : S = (1 / 2 : ℝ) * p⁻¹ := by dsimp [S]; ring
    have hS_ge_quarter : 1 / 4 ≤ S := by
      have h1 : 1 ≤ S := by dsimp [S]; rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hS_lt_N : S < (completedSampleBudget τ Δt : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one S) (by exact_mod_cast hN_gt)
    have hΔt_gt : parallelBatchTime τ S / 6 < Δt := by
      by_contra hle; push Not at hle
      linarith [completedSampleBudget_le_of_le_parallelBatchTime_div_six
        hτ hmono hS_ge_quarter hΔt hle]
    have hscale : (1 / 2 : ℝ) * parallelBatchTime τ p⁻¹ ≤ parallelBatchTime τ S := by
      rw [hS_eq]
      exact mul_parallelBatchTime_le hτ (by positivity) (by norm_num)
    linarith

end CompletedSampleBudget

/-! ### Universal Computation Model with Time-Varying Worker Speeds -/

section UniversalComputationModel
variable {n : ℕ}

/-- Universal computation model (`assump:universal_time`): each worker $i \in \mathrm{Fin}\, n$ has
a rate function $\mathrm{rate}_i : \mathbb{R} \to \mathbb{R}$ that is nonnegative on $[0, \infty)$,
almost everywhere continuous on $[0, \infty)$, and locally Lebesgue integrable on $[0, \infty)$. -/
def IsUniversalComputationModel (rate : Fin n → ℝ → ℝ) : Prop :=
  (∀ i s, 0 ≤ s → 0 ≤ rate i s) ∧
    (∀ i, ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → ContinuousAt (rate i) s) ∧
    (∀ i, MeasureTheory.LocallyIntegrableOn (rate i) (Set.Ici 0) MeasureTheory.volume)

theorem isUniversalComputationModel_def (rate : Fin n → ℝ → ℝ) :
    IsUniversalComputationModel rate =
      ((∀ i s, 0 ≤ s → 0 ≤ rate i s) ∧
        (∀ i, ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → ContinuousAt (rate i) s) ∧
        (∀ i, MeasureTheory.LocallyIntegrableOn (rate i) (Set.Ici 0) MeasureTheory.volume)) := rfl

@[simp, grind =] theorem isUniversalComputationModel_iff (rate : Fin n → ℝ → ℝ) :
    IsUniversalComputationModel rate ↔
      (∀ i s, 0 ≤ s → 0 ≤ rate i s) ∧
        (∀ i, ∀ᵐ s ∂MeasureTheory.volume, 0 ≤ s → ContinuousAt (rate i) s) ∧
        (∀ i, MeasureTheory.LocallyIntegrableOn (rate i) (Set.Ici 0) MeasureTheory.volume) :=
  Iff.rfl

/-- Number of stochastic gradients $N_i(T_1, T_2) = \lfloor \int_{T_1}^{T_2} p_i(s)\, ds \rfloor_+$
completed by worker $i$ during $[T_1, T_2]$ in the universal computation model. -/
noncomputable def universalWorkerGrads (rate : Fin n → ℝ → ℝ) (T₁ T₂ : ℝ) (i : Fin n) : ℕ :=
  ⌊∫ s in T₁..T₂, rate i s⌋₊

theorem universalWorkerGrads_def (rate : Fin n → ℝ → ℝ) (T₁ T₂ : ℝ) (i : Fin n) :
    universalWorkerGrads rate T₁ T₂ i = ⌊∫ s in T₁..T₂, rate i s⌋₊ := rfl

@[simp, grind =] theorem universalWorkerGrads_apply (rate : Fin n → ℝ → ℝ) (T₁ T₂ : ℝ)
    (i : Fin n) :
    universalWorkerGrads rate T₁ T₂ i = ⌊∫ s in T₁..T₂, rate i s⌋₊ := rfl

/-- Number of stochastic gradient pairs
$\lfloor \frac{1}{2} \int_{T_1}^{T_2} p_i(s)\, ds \rfloor_+$ completed by worker $i$ during
$[T_1, T_2]$ in the universal computation model. -/
noncomputable def universalWorkerPairs (rate : Fin n → ℝ → ℝ) (T₁ T₂ : ℝ) (i : Fin n) : ℕ :=
  ⌊(1 / 2 : ℝ) * ∫ s in T₁..T₂, rate i s⌋₊

theorem universalWorkerPairs_def (rate : Fin n → ℝ → ℝ) (T₁ T₂ : ℝ) (i : Fin n) :
    universalWorkerPairs rate T₁ T₂ i = ⌊(1 / 2 : ℝ) * ∫ s in T₁..T₂, rate i s⌋₊ := rfl

@[simp, grind =] theorem universalWorkerPairs_apply (rate : Fin n → ℝ → ℝ) (T₁ T₂ : ℝ)
    (i : Fin n) :
    universalWorkerPairs rate T₁ T₂ i = ⌊(1 / 2 : ℝ) * ∫ s in T₁..T₂, rate i s⌋₊ := rfl

/-- Constant inverse computation times $p_i(s) = \tau_i^{-1}$ with $\tau_i > 0$ satisfy the
universal computation model assumptions. -/
theorem isUniversalComputationModel_const_inv {τ : Fin n → ℝ} (hτ : ∀ i, 0 < τ i) :
    IsUniversalComputationModel (fun i _ ↦ (τ i)⁻¹) :=
  ⟨fun i _ _ ↦ inv_nonneg.mpr (hτ i).le,
    fun _ ↦ Filter.Eventually.of_forall fun _ _ ↦ continuousAt_const,
    fun i ↦
      (continuous_const : Continuous fun _ : ℝ ↦ (τ i)⁻¹).locallyIntegrable.locallyIntegrableOn _⟩

/-- Under constant rates $p_i(s) = \tau_i^{-1}$, `universalWorkerGrads` over $[T_1, T_2]$
reduces to $\lfloor (T_2 - T_1) / \tau_i \rfloor_+$. -/
theorem universalWorkerGrads_const_inv (τ : Fin n → ℝ) (T₁ T₂ : ℝ) (i : Fin n) :
    universalWorkerGrads (fun j _ ↦ (τ j)⁻¹) T₁ T₂ i = ⌊(T₂ - T₁) / τ i⌋₊ := by
  rw [universalWorkerGrads_def, intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

/-- Under constant rates $p_i(s) = \tau_i^{-1}$, `universalWorkerPairs` over $[T_1, T_2]$
reduces to $\lfloor (T_2 - T_1) / (2 \tau_i) \rfloor_+$. -/
theorem universalWorkerPairs_const_inv (τ : Fin n → ℝ) (T₁ T₂ : ℝ) (i : Fin n) :
    universalWorkerPairs (fun j _ ↦ (τ j)⁻¹) T₁ T₂ i = ⌊(T₂ - T₁) / (2 * τ i)⌋₊ := by
  rw [universalWorkerPairs_def, intervalIntegral.integral_const, smul_eq_mul]
  congr 1; ring

/-- Implicit completion times $T_{\mathrm{MVR}}^k \in [0, \infty]$ of Rennala MVR in the universal
computation model, taking value `⊤` if an iteration's batch target is never reached. -/
noncomputable def universalMvrTime (rate : Fin n → ℝ → ℝ) (B₀ B : ℕ) : ℕ → ℝ≥0∞
  | 0 => sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ B₀ ≤ ∑ i : Fin n, universalWorkerGrads rate 0 t.toReal i}
  | k + 1 =>
    let prev := universalMvrTime rate B₀ B k
    if prev = ⊤ then ⊤
    else sInf {t : ℝ≥0∞ | prev ≤ t ∧ t ≠ ⊤ ∧
      B ≤ ∑ i : Fin n, universalWorkerPairs rate prev.toReal t.toReal i}

theorem universalMvrTime_zero_def (rate : Fin n → ℝ → ℝ) (B₀ B : ℕ) :
    universalMvrTime rate B₀ B 0 =
      sInf {t : ℝ≥0∞ | t ≠ ⊤ ∧ B₀ ≤ ∑ i : Fin n, universalWorkerGrads rate 0 t.toReal i} := rfl

theorem universalMvrTime_succ_def (rate : Fin n → ℝ → ℝ) (B₀ B k : ℕ) :
    universalMvrTime rate B₀ B (k + 1) =
      if universalMvrTime rate B₀ B k = ⊤ then ⊤
      else sInf {t : ℝ≥0∞ | universalMvrTime rate B₀ B k ≤ t ∧ t ≠ ⊤ ∧
        B ≤ ∑ i : Fin n,
          universalWorkerPairs rate (universalMvrTime rate B₀ B k).toReal t.toReal i} := rfl

/-- Implicit completion times $T_{\mathrm{SGD}}^k \in [0, \infty]$ of Rennala SGD in the universal
computation model, starting at $T_{\mathrm{SGD}}^0 = 0$ and waiting for $B_{\mathrm{SGD}}$
stochastic gradients per round. -/
noncomputable def universalSgdTime (rate : Fin n → ℝ → ℝ) (Bsgd : ℕ) : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 =>
    let prev := universalSgdTime rate Bsgd k
    if prev = ⊤ then ⊤
    else sInf {t : ℝ≥0∞ | prev ≤ t ∧ t ≠ ⊤ ∧
      Bsgd ≤ ∑ i : Fin n, universalWorkerGrads rate prev.toReal t.toReal i}

@[simp, grind =] theorem universalSgdTime_zero (rate : Fin n → ℝ → ℝ) (Bsgd : ℕ) :
    universalSgdTime rate Bsgd 0 = 0 := rfl

theorem universalSgdTime_succ_def (rate : Fin n → ℝ → ℝ) (Bsgd k : ℕ) :
    universalSgdTime rate Bsgd (k + 1) =
      if universalSgdTime rate Bsgd k = ⊤ then ⊤
      else sInf {t : ℝ≥0∞ | universalSgdTime rate Bsgd k ≤ t ∧ t ≠ ⊤ ∧
        Bsgd ≤ ∑ i : Fin n,
          universalWorkerGrads rate (universalSgdTime rate Bsgd k).toReal t.toReal i} := rfl

private lemma intervalIntegrable_of_universal {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) (i : Fin n) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (rate i) MeasureTheory.volume a b := by
  refine ((hU.2.2 i).integrableOn_compact_subset ?_ isCompact_uIcc).intervalIntegrable
  rw [Set.uIcc_of_le hb]
  exact fun x hx ↦ le_trans ha hx.1

private lemma continuousOn_scaled_work {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) (c : ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (i : Fin n) :
    ContinuousOn (fun t ↦ c * ∫ s in t₀..t, rate i s) (Set.Ici t₀) := by
  refine continuousOn_const.mul fun x hx ↦ ?_
  have hx0 : t₀ ≤ x := hx
  have ht₀_b : t₀ ≤ x + 1 := by linarith
  have hint : IntegrableOn (rate i) (Set.uIcc t₀ (x + 1)) MeasureTheory.volume :=
    (hU.2.2 i).integrableOn_compact_subset
      (by rw [Set.uIcc_of_le ht₀_b]; exact fun y hy ↦ le_trans ht₀ hy.1) isCompact_uIcc
  have hcont : ContinuousOn (fun t ↦ ∫ s in t₀..t, rate i s) (Set.Icc t₀ (x + 1)) := by
    simpa only [Set.uIcc_of_le ht₀_b] using intervalIntegral.continuousOn_primitive_interval hint
  exact (hcont x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Set.Iio (x + 1), isOpen_Iio, lt_add_one x, fun y hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩)

private lemma monotoneOn_scaled_work {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {c : ℝ} (hc : 0 ≤ c) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (i : Fin n) :
    MonotoneOn (fun t ↦ c * ∫ s in t₀..t, rate i s) (Set.Ici t₀) := by
  intro t₁ ht₁ t₂ _ hle
  refine mul_le_mul_of_nonneg_left ?_ hc
  refine intervalIntegral.integral_mono_interval le_rfl ht₁ hle ?_
    (intervalIntegrable_of_universal hU i ht₀ (le_trans ht₁ hle))
  exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
    hU.1 i s (le_trans ht₀ (le_of_lt hs.1))

private lemma isClosed_work_superlevel {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {c : ℝ} (hc : 0 ≤ c) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (M : ℕ) :
    IsClosed {t : ℝ | t₀ ≤ t ∧ M ≤ ∑ i : Fin n, ⌊c * ∫ s in t₀..t, rate i s⌋₊} := by
  let S : Set ℝ := {t : ℝ | t₀ ≤ t ∧ M ≤ ∑ i : Fin n, ⌊c * ∫ s in t₀..t, rate i s⌋₊}
  rw [← closure_subset_iff_isClosed]
  intro tStar htStar
  have htStar_ge : t₀ ≤ tStar := by
    have hsub : closure S ⊆ closure (Set.Ici t₀) := closure_mono fun x hx ↦ hx.1
    simpa [isClosed_Ici.closure_eq] using hsub htStar
  refine ⟨htStar_ge, ?_⟩
  by_contra hlt; push Not at hlt
  let f : Fin n → ℝ → ℝ := fun i t ↦ c * ∫ s in t₀..t, rate i s
  let U : Set ℝ := ⋂ i : Fin n, {t : ℝ | f i t < (⌊f i tStar⌋₊ : ℝ) + 1}
  have hU_mem : U ∈ 𝓝[Set.Ici t₀] tStar :=
    Filter.iInter_mem.mpr fun i ↦
      (continuousOn_scaled_work hU c ht₀ i tStar htStar_ge).eventually
        (Iio_mem_nhds (Nat.lt_floor_add_one _))
  rw [mem_nhdsWithin] at hU_mem
  obtain ⟨V, hV_open, htStar_V, hVU⟩ := hU_mem
  obtain ⟨y, hyV, hyS⟩ := mem_closure_iff.mp htStar V hV_open htStar_V
  have hyU : y ∈ U := hVU ⟨hyV, hyS.1⟩
  have hsum_le : (∑ i : Fin n, ⌊f i y⌋₊) ≤ ∑ i : Fin n, ⌊f i tStar⌋₊ := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hy_lt : f i y < (⌊f i tStar⌋₊ : ℝ) + 1 := Set.mem_iInter.mp hyU i
    have hf_nonneg : 0 ≤ f i y := by
      have h0 : f i t₀ = 0 := by simp [f]
      rw [← h0]
      exact monotoneOn_scaled_work hU hc ht₀ i Set.self_mem_Ici hyS.1 hyS.1
    by_contra hgt; push Not at hgt
    have hle_fy : ((⌊f i tStar⌋₊ + 1 : ℕ) : ℝ) ≤ f i y :=
      le_trans (Nat.cast_le.mpr hgt) (Nat.floor_le hf_nonneg)
    push_cast at hle_fy; linarith
  exact absurd (le_trans hyS.2 hsum_le) (not_le_of_gt hlt)

private lemma isLeast_ennreal_work_step {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {c : ℝ} (hc : 0 ≤ c) {prev : ℝ≥0∞}
    (hprev : prev ≠ ⊤) (M : ℕ)
    (hfin : sInf {t : ℝ≥0∞ | prev ≤ t ∧ t ≠ ⊤ ∧
      M ≤ ∑ i : Fin n, ⌊c * ∫ s in prev.toReal..t.toReal, rate i s⌋₊} < ⊤) :
    IsLeast {t : ℝ≥0∞ | prev ≤ t ∧ t ≠ ⊤ ∧
      M ≤ ∑ i : Fin n, ⌊c * ∫ s in prev.toReal..t.toReal, rate i s⌋₊}
      (sInf {t : ℝ≥0∞ | prev ≤ t ∧ t ≠ ⊤ ∧
        M ≤ ∑ i : Fin n, ⌊c * ∫ s in prev.toReal..t.toReal, rate i s⌋₊}) := by
  let E : Set ℝ≥0∞ := {t : ℝ≥0∞ | prev ≤ t ∧ t ≠ ⊤ ∧
    M ≤ ∑ i : Fin n, ⌊c * ∫ s in prev.toReal..t.toReal, rate i s⌋₊}
  have ht₀ : 0 ≤ prev.toReal := ENNReal.toReal_nonneg
  let S : Set ℝ :=
    {r : ℝ | prev.toReal ≤ r ∧ M ≤ ∑ i : Fin n, ⌊c * ∫ s in prev.toReal..r, rate i s⌋₊}
  have hE_ne : E.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [E, hemp] at hfin
  obtain ⟨t_wit, ht_wit⟩ := hE_ne
  have hleast_S : IsLeast S (sInf S) := (isClosed_work_superlevel hU hc ht₀ M).isLeast_csInf
    ⟨t_wit.toReal, ENNReal.toReal_mono ht_wit.2.1 ht_wit.1, ht_wit.2.2⟩
    ⟨prev.toReal, fun _ hr ↦ hr.1⟩
  have hmem_E : ENNReal.ofReal (sInf S) ∈ E := ⟨by
    rw [← ENNReal.ofReal_toReal hprev]; exact ENNReal.ofReal_le_ofReal hleast_S.1.1,
    ENNReal.ofReal_ne_top, by
    rw [ENNReal.toReal_ofReal (le_trans ht₀ hleast_S.1.1)]; exact hleast_S.1.2⟩
  have hlb_E : ∀ t ∈ E, ENNReal.ofReal (sInf S) ≤ t := fun t ht ↦
    (ENNReal.ofReal_le_ofReal (hleast_S.2 ⟨ENNReal.toReal_mono ht.2.1 ht.1, ht.2.2⟩)).trans_eq
      (ENNReal.ofReal_toReal ht.2.1)
  rw [le_antisymm (sInf_le hmem_E) (le_sInf hlb_E)]
  exact ⟨hmem_E, hlb_E⟩

/-- Whenever $T_{\mathrm{MVR}}^0 < \infty$ in the universal computation model, $T_{\mathrm{MVR}}^0$
attains the initialization batch threshold $B_0$. -/
theorem isLeast_universalMvrTime_zero {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {B₀ B : ℕ}
    (hfin : universalMvrTime rate B₀ B 0 < ⊤) :
    IsLeast {t : ℝ≥0∞ | t ≠ ⊤ ∧ B₀ ≤ ∑ i : Fin n, universalWorkerGrads rate 0 t.toReal i}
      (universalMvrTime rate B₀ B 0) := by
  have heq : {t : ℝ≥0∞ | t ≠ ⊤ ∧ B₀ ≤ ∑ i : Fin n, universalWorkerGrads rate 0 t.toReal i} =
      {t : ℝ≥0∞ | (0 : ℝ≥0∞) ≤ t ∧ t ≠ ⊤ ∧
        B₀ ≤ ∑ i : Fin n, ⌊(1 : ℝ) * ∫ s in (0 : ℝ≥0∞).toReal..t.toReal, rate i s⌋₊} := by
    ext t; simp
  rw [universalMvrTime_zero_def, heq] at hfin ⊢
  exact isLeast_ennreal_work_step hU zero_le_one ENNReal.zero_ne_top B₀ hfin

/-- Membership form of `isLeast_universalMvrTime_zero`: when $T_{\mathrm{MVR}}^0 < \infty$,
workers complete at least $B_0$ stochastic gradients on $[0, T_{\mathrm{MVR}}^0]$. -/
theorem universalMvrTime_zero_mem {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {B₀ B : ℕ}
    (hfin : universalMvrTime rate B₀ B 0 < ⊤) :
    universalMvrTime rate B₀ B 0 ≠ ⊤ ∧
      B₀ ≤ ∑ i : Fin n, universalWorkerGrads rate 0 (universalMvrTime rate B₀ B 0).toReal i :=
  (isLeast_universalMvrTime_zero hU hfin).1

/-- Whenever $T_{\mathrm{MVR}}^{k+1} < \infty$ in the universal computation model,
$T_{\mathrm{MVR}}^{k+1}$ is the least time $\ge T_{\mathrm{MVR}}^k$ at which at least $B$
gradient pairs have been completed over $[T_{\mathrm{MVR}}^k, T_{\mathrm{MVR}}^{k+1}]$. -/
theorem isLeast_universalMvrTime_succ {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {B₀ B k : ℕ}
    (hfin : universalMvrTime rate B₀ B (k + 1) < ⊤) :
    IsLeast {t : ℝ≥0∞ | universalMvrTime rate B₀ B k ≤ t ∧ t ≠ ⊤ ∧
      B ≤ ∑ i : Fin n,
        universalWorkerPairs rate (universalMvrTime rate B₀ B k).toReal t.toReal i}
      (universalMvrTime rate B₀ B (k + 1)) := by
  have hprev : universalMvrTime rate B₀ B k ≠ ⊤ := fun htop ↦ by
    rw [universalMvrTime_succ_def] at hfin; simp only [htop, ↓reduceIte, lt_self_iff_false] at hfin
  rw [universalMvrTime_succ_def] at hfin ⊢; simp only [hprev, ↓reduceIte] at hfin ⊢
  simpa only [universalWorkerPairs_def] using
    isLeast_ennreal_work_step hU (by positivity : (0 : ℝ) ≤ 1 / 2) hprev B hfin

/-- Membership form of `isLeast_universalMvrTime_succ`: when $T_{\mathrm{MVR}}^{k+1} < \infty$,
$T_{\mathrm{MVR}}^k \le T_{\mathrm{MVR}}^{k+1} < \infty$ and at least $B$ gradient pairs are
completed over $[T_{\mathrm{MVR}}^k, T_{\mathrm{MVR}}^{k+1}]$. -/
theorem universalMvrTime_succ_mem {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {B₀ B k : ℕ}
    (hfin : universalMvrTime rate B₀ B (k + 1) < ⊤) :
    universalMvrTime rate B₀ B k ≤ universalMvrTime rate B₀ B (k + 1) ∧
      universalMvrTime rate B₀ B (k + 1) ≠ ⊤ ∧
      B ≤ ∑ i : Fin n,
        universalWorkerPairs rate (universalMvrTime rate B₀ B k).toReal
          (universalMvrTime rate B₀ B (k + 1)).toReal i :=
  (isLeast_universalMvrTime_succ hU hfin).1

/-- Whenever $T_{\mathrm{SGD}}^{k+1} < \infty$ in the universal computation model,
$T_{\mathrm{SGD}}^{k+1}$ is the least time $\ge T_{\mathrm{SGD}}^k$ at which at least
$B_{\mathrm{SGD}}$ stochastic gradients are completed over
$[T_{\mathrm{SGD}}^k, T_{\mathrm{SGD}}^{k+1}]$. -/
theorem isLeast_universalSgdTime_succ {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {Bsgd k : ℕ}
    (hfin : universalSgdTime rate Bsgd (k + 1) < ⊤) :
    IsLeast {t : ℝ≥0∞ | universalSgdTime rate Bsgd k ≤ t ∧ t ≠ ⊤ ∧
      Bsgd ≤ ∑ i : Fin n,
        universalWorkerGrads rate (universalSgdTime rate Bsgd k).toReal t.toReal i}
      (universalSgdTime rate Bsgd (k + 1)) := by
  have hprev : universalSgdTime rate Bsgd k ≠ ⊤ := fun htop ↦ by
    rw [universalSgdTime_succ_def] at hfin; simp only [htop, ↓reduceIte, lt_self_iff_false] at hfin
  rw [universalSgdTime_succ_def] at hfin ⊢; simp only [hprev, ↓reduceIte] at hfin ⊢
  have heq : {t : ℝ≥0∞ | universalSgdTime rate Bsgd k ≤ t ∧ t ≠ ⊤ ∧
      Bsgd ≤ ∑ i : Fin n,
        universalWorkerGrads rate (universalSgdTime rate Bsgd k).toReal t.toReal i} =
    {t : ℝ≥0∞ | universalSgdTime rate Bsgd k ≤ t ∧ t ≠ ⊤ ∧
      Bsgd ≤ ∑ i : Fin n,
        ⌊(1 : ℝ) * ∫ s in (universalSgdTime rate Bsgd k).toReal..t.toReal, rate i s⌋₊} := by
    ext t; simp
  rw [heq] at hfin ⊢
  exact isLeast_ennreal_work_step hU zero_le_one hprev Bsgd hfin

/-- Membership form of `isLeast_universalSgdTime_succ`. -/
theorem universalSgdTime_succ_mem {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate) {Bsgd k : ℕ}
    (hfin : universalSgdTime rate Bsgd (k + 1) < ⊤) :
    universalSgdTime rate Bsgd k ≤ universalSgdTime rate Bsgd (k + 1) ∧
      universalSgdTime rate Bsgd (k + 1) ≠ ⊤ ∧
      Bsgd ≤ ∑ i : Fin n,
        universalWorkerGrads rate (universalSgdTime rate Bsgd k).toReal
          (universalSgdTime rate Bsgd (k + 1)).toReal i :=
  (isLeast_universalSgdTime_succ hU hfin).1

private lemma ennreal_work_step_le_of_sum_le {rate : Fin n → ℝ → ℝ}
    {prev : ℝ≥0∞} (hprev : prev ≠ ⊤) {cand : ℝ} (hcand : prev.toReal ≤ cand)
    {c : ℝ} {w : Fin n → ℕ} {M : ℕ} (hM : M ≤ ∑ i : Fin n, w i)
    (hw : ∀ i, w i ≤ ⌊c * ∫ s in prev.toReal..cand, rate i s⌋₊) :
    sInf {t : ℝ≥0∞ | prev ≤ t ∧ t ≠ ⊤ ∧
      M ≤ ∑ i : Fin n, ⌊c * ∫ s in prev.toReal..t.toReal, rate i s⌋₊} ≤
      ENNReal.ofReal cand := by
  refine sInf_le ⟨?_, ENNReal.ofReal_ne_top, ?_⟩
  · rw [← ENNReal.ofReal_toReal hprev]; exact ENNReal.ofReal_le_ofReal hcand
  · rw [ENNReal.toReal_ofReal (le_trans ENNReal.toReal_nonneg hcand)]
    exact le_trans hM (Finset.sum_le_sum fun i _ ↦ hw i)

private lemma exists_work_step_of_tendsto_atTop {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate)
    (hdiv : Filter.Tendsto (fun t : ℝ ↦ ∑ i : Fin n, ∫ s in (0 : ℝ)..t, rate i s)
      Filter.atTop Filter.atTop)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {c : ℝ} (hc : 0 < c) (M : ℕ) :
    ∃ t : ℝ, t₀ ≤ t ∧ M ≤ ∑ i : Fin n, ⌊c * ∫ s in t₀..t, rate i s⌋₊ := by
  let target : ℝ := ((M : ℝ) + n) / c + ∑ i : Fin n, ∫ s in (0 : ℝ)..t₀, rate i s
  have htarget_eq : target = ((M : ℝ) + n) / c + ∑ i : Fin n, ∫ s in (0 : ℝ)..t₀, rate i s := rfl
  obtain ⟨t, ht_sum, ht_ge⟩ :=
    ((Filter.tendsto_atTop.mp hdiv target).and (Filter.Ici_mem_atTop t₀)).exists
  refine ⟨t, ht_ge, ?_⟩
  have hsplit : (∑ i : Fin n, ∫ s in t₀..t, rate i s) =
      (∑ i : Fin n, ∫ s in (0 : ℝ)..t, rate i s) - ∑ i : Fin n, ∫ s in (0 : ℝ)..t₀, rate i s := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_of_universal hU i le_rfl (le_trans ht₀ ht_ge))
      (intervalIntegrable_of_universal hU i le_rfl ht₀)).symm
  have hge_Mn : (M : ℝ) + n ≤ ∑ i : Fin n, c * ∫ s in t₀..t, rate i s := by
    rw [← Finset.mul_sum, hsplit]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : ((M : ℝ) + n) / c ≤
      (∑ i : Fin n, ∫ s in (0 : ℝ)..t, rate i s) - ∑ i : Fin n, ∫ s in (0 : ℝ)..t₀, rate i s) hc.le
    have hc_cancel : c * (((M : ℝ) + n) / c) = (M : ℝ) + n := by field_simp [hc.ne']
    linarith
  let g : Fin n → ℝ := fun i ↦ c * ∫ s in t₀..t, rate i s
  have h2 : (∑ i : Fin n, (g i - 1)) ≤ ∑ i : Fin n, (⌊g i⌋₊ : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ le_of_lt (Nat.sub_one_lt_floor (g i))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h2
  exact_mod_cast (by linarith : (M : ℝ) ≤ ∑ i : Fin n, (⌊g i⌋₊ : ℝ))

/-- If the cumulative processing capacity $\sum_{i=1}^n \int_0^t p_i(s)\, ds$ diverges as
$t \to \infty$ under `IsUniversalComputationModel`, then every Rennala MVR completion time
$T_{\mathrm{MVR}}^k$ is finite. -/
theorem universalMvrTime_lt_top_of_tendsto_atTop {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate)
    (hdiv : Filter.Tendsto (fun t : ℝ ↦ ∑ i : Fin n, ∫ s in (0 : ℝ)..t, rate i s)
      Filter.atTop Filter.atTop) (B₀ B k : ℕ) :
    universalMvrTime rate B₀ B k < ⊤ := by
  induction k with
  | zero =>
    obtain ⟨t, ht0, hB0⟩ := exists_work_step_of_tendsto_atTop hU hdiv le_rfl one_pos B₀
    rw [universalMvrTime_zero_def]
    refine lt_of_le_of_lt (sInf_le (a := ENNReal.ofReal t) ⟨ENNReal.ofReal_ne_top, ?_⟩)
      ENNReal.ofReal_lt_top
    rw [ENNReal.toReal_ofReal ht0]; simpa [universalWorkerGrads_def] using hB0
  | succ k ih =>
    rw [universalMvrTime_succ_def]; simp only [ih.ne, ↓reduceIte, universalWorkerPairs_def]
    obtain ⟨t, ht0, hB⟩ := exists_work_step_of_tendsto_atTop hU hdiv
      ENNReal.toReal_nonneg (by positivity : (0 : ℝ) < 1 / 2) B
    exact lt_of_le_of_lt
      (ennreal_work_step_le_of_sum_le ih.ne ht0 hB fun _ ↦ le_rfl) ENNReal.ofReal_lt_top

/-- If the cumulative processing capacity $\sum_{i=1}^n \int_0^t p_i(s)\, ds$ diverges as
$t \to \infty$ under `IsUniversalComputationModel`, then every Rennala SGD completion time
$T_{\mathrm{SGD}}^k$ is finite. -/
theorem universalSgdTime_lt_top_of_tendsto_atTop {rate : Fin n → ℝ → ℝ}
    (hU : IsUniversalComputationModel rate)
    (hdiv : Filter.Tendsto (fun t : ℝ ↦ ∑ i : Fin n, ∫ s in (0 : ℝ)..t, rate i s)
      Filter.atTop Filter.atTop) (Bsgd k : ℕ) :
    universalSgdTime rate Bsgd k < ⊤ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [universalSgdTime_succ_def]; simp only [ih.ne, ↓reduceIte]
    obtain ⟨t, ht_ge, hB⟩ :=
      exists_work_step_of_tendsto_atTop hU hdiv ENNReal.toReal_nonneg one_pos Bsgd
    simpa [one_mul, universalWorkerGrads_def] using lt_of_le_of_lt
      (ennreal_work_step_le_of_sum_le ih.ne ht_ge hB fun _ ↦ le_rfl) ENNReal.ofReal_lt_top

/-- Fixed-rate upper bound for Rennala MVR in the universal computation model: when
$p_i(s) = \tau_i^{-1}$ ($\tau_i > 0$), $B_0 \ge 1$, and $B \ge 1$, the $K$-th completion time
satisfies $T_{\mathrm{MVR}}^K \le 2 T(B_0) + 4 K T(B)$. -/
theorem universalMvrTime_const_inv_le [NeZero n] {τ : Fin n → ℝ} {B₀ B : ℕ}
    (hτ : ∀ i, 0 < τ i) (hB₀ : 1 ≤ B₀) (hB : 1 ≤ B) (K : ℕ) :
    universalMvrTime (fun i _ ↦ (τ i)⁻¹) B₀ B K ≤
      ENNReal.ofReal (2 * parallelBatchTime τ B₀ + 4 * (K : ℝ) * parallelBatchTime τ B) := by
  induction K with
  | zero =>
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, universalMvrTime_zero_def]
    have ht₀ : 0 ≤ 2 * parallelBatchTime τ B₀ :=
      mul_nonneg zero_le_two (parallelBatchTime_nonneg hτ (Nat.cast_nonneg B₀))
    refine sInf_le ⟨ENNReal.ofReal_ne_top, ?_⟩
    rw [ENNReal.toReal_ofReal ht₀]
    refine le_trans (le_sum_freshWorkerGrads_two_mul_parallelBatchTime hτ hB₀)
      (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [universalWorkerGrads_const_inv, sub_zero, freshWorkerGrads_def]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (by have := hτ i; linarith) (hτ i).le)
  | succ k ih =>
    have hprev_ne := (lt_of_le_of_lt ih ENNReal.ofReal_lt_top).ne
    let prev := (universalMvrTime (fun i _ ↦ (τ i)⁻¹) B₀ B k).toReal
    have hTB : 0 ≤ parallelBatchTime τ B := parallelBatchTime_nonneg hτ (Nat.cast_nonneg B)
    have hTB₀ : 0 ≤ parallelBatchTime τ B₀ := parallelBatchTime_nonneg hτ (Nat.cast_nonneg B₀)
    have hprev_le : prev ≤ 2 * parallelBatchTime τ B₀ + 4 * (k : ℝ) * parallelBatchTime τ B :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) ih
    rw [universalMvrTime_succ_def]; simp only [hprev_ne, ↓reduceIte, universalWorkerPairs_def]
    refine le_trans (ennreal_work_step_le_of_sum_le hprev_ne
      (cand := prev + 4 * parallelBatchTime τ B) (by linarith)
      (le_sum_freshWorkerGrads_two_mul_four_mul_parallelBatchTime hτ hB) fun i ↦ ?_)
      (ENNReal.ofReal_le_ofReal (by push_cast; linarith))
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, freshWorkerGrads_def,
      show (1 / 2 : ℝ) * (4 * parallelBatchTime τ B * (τ i)⁻¹) =
        4 * parallelBatchTime τ B / (2 * τ i) by ring]
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (by have := hτ i; linarith) (by have := hτ i; positivity))

/-- Fixed-rate upper bound for Rennala SGD in the universal computation model: when
$p_i(s) = \tau_i^{-1}$ ($\tau_i > 0$) and $B_{\mathrm{SGD}} \ge 1$, the $K$-th completion time
satisfies $T_{\mathrm{SGD}}^K \le 2 K T(B_{\mathrm{SGD}})$. -/
theorem universalSgdTime_const_inv_le [NeZero n] {τ : Fin n → ℝ} {Bsgd : ℕ}
    (hτ : ∀ i, 0 < τ i) (hBsgd : 1 ≤ Bsgd) (K : ℕ) :
    universalSgdTime (fun i _ ↦ (τ i)⁻¹) Bsgd K ≤
      ENNReal.ofReal (2 * (K : ℝ) * parallelBatchTime τ Bsgd) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hprev_ne := (lt_of_le_of_lt ih ENNReal.ofReal_lt_top).ne
    let prev := (universalSgdTime (fun i _ ↦ (τ i)⁻¹) Bsgd k).toReal
    have hTB : 0 ≤ parallelBatchTime τ Bsgd := parallelBatchTime_nonneg hτ (Nat.cast_nonneg Bsgd)
    have hprev_le : prev ≤ 2 * (k : ℝ) * parallelBatchTime τ Bsgd :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) ih
    rw [universalSgdTime_succ_def]; simp only [hprev_ne, ↓reduceIte, universalWorkerGrads_def]
    refine le_trans (sInf_le (a := ENNReal.ofReal (prev + 2 * parallelBatchTime τ Bsgd))
      ⟨?_, ENNReal.ofReal_ne_top, ?_⟩) (ENNReal.ofReal_le_ofReal (by push_cast; linarith))
    · rw [← ENNReal.ofReal_toReal hprev_ne]; exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [ENNReal.toReal_ofReal (le_trans ENNReal.toReal_nonneg (by linarith))]
      refine le_trans (le_sum_freshWorkerGrads_two_mul_parallelBatchTime hτ hBsgd)
        (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
        ← div_eq_mul_inv, freshWorkerGrads_def]
      exact Nat.floor_mono (div_le_div_of_nonneg_right (by have := hτ i; linarith) (hτ i).le)

end UniversalComputationModel

end Papers.arxiv_2605_08871
