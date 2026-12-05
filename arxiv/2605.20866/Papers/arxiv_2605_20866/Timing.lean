module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worker Timing Model, Active Sets, and Aggregate Step Statistics for LOSCAR-SGD

Formalizes the synchronous clock grid, worker step counts ($N_i, Q_i, H_i$), active-worker sets
$A_t$, aggregate step statistics ($\bar H, H_{\max}, S_N, S_Q, \Psi_H$), round duration, and
harmonic-mean time identity for LOSCAR-SGD (`arXiv:2605.20866v1`, Sections 2–4).

## Main declarations

- **Worker timing & step counts**: `tauLcm`, `IsWorkerTiming`, `preCommSteps`, `overlapSteps`,
  `totalLocalSteps`, `dvd_tauLcm`, `IsWorkerTiming.totalLocalSteps_eq_div`.
- **Active workers & aggregates**: `activeWorkers`, `activeWorkerCount`, `avgSteps`, `maxSteps`,
  `sumSqSteps`, `psiDrift`, `psiDrift_eq_closed_form`, `roundDuration`, `harmonicMeanTime`,
  `sum_worker_range_eq_sum_activeWorkers`, `sum_activeWorkerCount_eq_mul_avgSteps`,
  `IsWorkerTiming.roundDuration_div_avgSteps_eq_harmonicMeanTime`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`):
- `\label{ass:worker_times}`,
  `\label{eq:A_t-89yf908df}`: `IsWorkerTiming`, `tauLcm`, `preCommSteps`, `overlapSteps`,
  `totalLocalSteps`, `activeWorkers`, `activeWorkerCount`.
- `\label{eq:-0-0-098uy8ygugf}`, `\label{eq:Psi_H-defn}`:
  `avgSteps`, `maxSteps`, `sumSqSteps`, `psiDrift`, `roundDuration`, `harmonicMeanTime`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_20866

/-! ### Worker timing model and step counts -/

/-- Least common multiple $\tau = \mathrm{lcm}(\tau_1, \dots, \tau_n)$ of worker computation
times. -/
def tauLcm {n : ℕ} (τWorker : Fin n → ℕ) : ℕ :=
  Finset.univ.lcm τWorker

theorem tauLcm_def {n : ℕ} (τWorker : Fin n → ℕ) :
    tauLcm τWorker = Finset.univ.lcm τWorker := by
  rw [tauLcm]

/-- Worker timing model on $n \ge 1$ workers with positive integer step durations $\tau_i$,
local-computation multiplier $M \ge 1$, and communication duration $\zeta$ divisible by
$\tau = \mathrm{lcm}(\tau_1, \dots, \tau_n)$. -/
def IsWorkerTiming {n : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ) : Prop :=
  1 ≤ n ∧ (∀ i : Fin n, 0 < τWorker i) ∧ 1 ≤ M ∧ tauLcm τWorker ∣ ζ

theorem isWorkerTiming_def {n : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ) :
    IsWorkerTiming τWorker M ζ =
      (1 ≤ n ∧ (∀ i : Fin n, 0 < τWorker i) ∧ 1 ≤ M ∧ tauLcm τWorker ∣ ζ) := by
  rw [IsWorkerTiming]

@[simp, grind =]
theorem isWorkerTiming_iff {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ} :
    IsWorkerTiming τWorker M ζ ↔
      1 ≤ n ∧ (∀ i : Fin n, 0 < τWorker i) ∧ 1 ≤ M ∧ tauLcm τWorker ∣ ζ := by
  rw [IsWorkerTiming]

/-- Number of pre-communication local SGD steps $N_i = (M \tau) / \tau_i$ for worker $i$. -/
def preCommSteps {n : ℕ} (τWorker : Fin n → ℕ) (M : ℕ) (i : Fin n) : ℕ :=
  (M * tauLcm τWorker) / τWorker i

theorem preCommSteps_def {n : ℕ} (τWorker : Fin n → ℕ) (M : ℕ) (i : Fin n) :
    preCommSteps τWorker M i = (M * tauLcm τWorker) / τWorker i := by
  rw [preCommSteps]

/-- Number of overlapped local SGD steps $Q_i = \zeta / \tau_i$ during communication for
worker $i$. -/
def overlapSteps {n : ℕ} (τWorker : Fin n → ℕ) (ζ : ℕ) (i : Fin n) : ℕ :=
  ζ / τWorker i

theorem overlapSteps_def {n : ℕ} (τWorker : Fin n → ℕ) (ζ : ℕ) (i : Fin n) :
    overlapSteps τWorker ζ i = ζ / τWorker i := by
  rw [overlapSteps]

/-- Total number of local SGD steps $H_i = N_i + Q_i$ performed by worker $i$ in one round. -/
def totalLocalSteps {n : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ) (i : Fin n) : ℕ :=
  preCommSteps τWorker M i + overlapSteps τWorker ζ i

theorem totalLocalSteps_def {n : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ) (i : Fin n) :
    totalLocalSteps τWorker M ζ i = preCommSteps τWorker M i + overlapSteps τWorker ζ i := by
  rw [totalLocalSteps]

@[simp, grind =]
theorem totalLocalSteps_apply {n : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ) (i : Fin n) :
    totalLocalSteps τWorker M ζ i = preCommSteps τWorker M i + overlapSteps τWorker ζ i := by
  rw [totalLocalSteps]

/-- Every worker's step time $\tau_i$ divides $\tau = \mathrm{lcm}(\tau_1, \dots, \tau_n)$. -/
theorem dvd_tauLcm {n : ℕ} (τWorker : Fin n → ℕ) (i : Fin n) :
    τWorker i ∣ tauLcm τWorker :=
  Finset.dvd_lcm (Finset.mem_univ i)

/-- Under `IsWorkerTiming`, $\tau = \mathrm{lcm}(\tau_1, \dots, \tau_n)$ is strictly positive. -/
theorem IsWorkerTiming.tauLcm_pos {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) : 0 < tauLcm τWorker := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  rw [tauLcm_def, Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨i, _, hi⟩
  exact (ht.2.1 i).ne' hi

/-- Under `IsWorkerTiming`, $N_i \tau_i = M \tau$ with zero floor-division remainder. -/
theorem IsWorkerTiming.preCommSteps_mul {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (_ht : IsWorkerTiming τWorker M ζ) (i : Fin n) :
    preCommSteps τWorker M i * τWorker i = M * tauLcm τWorker := by
  rw [preCommSteps_def]
  exact Nat.div_mul_cancel (dvd_mul_of_dvd_right (dvd_tauLcm τWorker i) M)

/-- Under `IsWorkerTiming`, $Q_i \tau_i = \zeta$ with zero floor-division remainder. -/
theorem IsWorkerTiming.overlapSteps_mul {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (i : Fin n) :
    overlapSteps τWorker ζ i * τWorker i = ζ := by
  rw [overlapSteps_def]
  exact Nat.div_mul_cancel (dvd_trans (dvd_tauLcm τWorker i) ht.2.2.2)

/-- Exact divisibility identity $H_i = (M \tau + \zeta) / \tau_i$ under `IsWorkerTiming`. -/
theorem IsWorkerTiming.totalLocalSteps_eq_div {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (i : Fin n) :
    totalLocalSteps τWorker M ζ i = (M * tauLcm τWorker + ζ) / τWorker i := by
  have hdvd₁ : τWorker i ∣ M * tauLcm τWorker := dvd_mul_of_dvd_right (dvd_tauLcm τWorker i) M
  have hdvd₂ : τWorker i ∣ ζ := dvd_trans (dvd_tauLcm τWorker i) ht.2.2.2
  rw [totalLocalSteps_def, preCommSteps_def, overlapSteps_def,
    ← Nat.add_div_of_dvd_right hdvd₁]

/-- Under `IsWorkerTiming`, $H_i \tau_i = M \tau + \zeta$. -/
theorem IsWorkerTiming.totalLocalSteps_mul {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (i : Fin n) :
    totalLocalSteps τWorker M ζ i * τWorker i = M * tauLcm τWorker + ζ := by
  rw [totalLocalSteps_def, add_mul, ht.preCommSteps_mul i, ht.overlapSteps_mul i]

/-- Under `IsWorkerTiming`, every worker performs at least $N_i \ge 1$ pre-communication local
steps and hence $H_i \ge 1$ total local steps per round. -/
theorem IsWorkerTiming.one_le_preCommSteps {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (i : Fin n) :
    1 ≤ preCommSteps τWorker M i := by
  have hle : τWorker i ≤ M * tauLcm τWorker := by
    calc
      τWorker i ≤ tauLcm τWorker := Nat.le_of_dvd ht.tauLcm_pos (dvd_tauLcm τWorker i)
      _ = 1 * tauLcm τWorker := (one_mul _).symm
      _ ≤ M * tauLcm τWorker := Nat.mul_le_mul_right _ ht.2.2.1
  rw [preCommSteps_def]
  exact (Nat.le_div_iff_mul_le (ht.2.1 i)).mpr (by simpa using hle)

/-- Under `IsWorkerTiming`, $1 \le H_i$ for every worker $i$. -/
theorem IsWorkerTiming.one_le_totalLocalSteps {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) (i : Fin n) :
    1 ≤ totalLocalSteps τWorker M ζ i :=
  le_trans (ht.one_le_preCommSteps i) (Nat.le_add_right _ _)

/-! ### Active worker sets and aggregate step statistics -/

/-- Active worker set $A_t = \{i \in \{1, \dots, n\} : H_i > t\}$ at local step index $t$. -/
def activeWorkers {n : ℕ} (H : Fin n → ℕ) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ t < H i

theorem activeWorkers_def {n : ℕ} (H : Fin n → ℕ) (t : ℕ) :
    activeWorkers H t = Finset.univ.filter fun i ↦ t < H i := by
  rw [activeWorkers]

@[simp, grind =]
theorem mem_activeWorkers {n : ℕ} {H : Fin n → ℕ} {t : ℕ} {i : Fin n} :
    i ∈ activeWorkers H t ↔ t < H i := by
  simp [activeWorkers_def]

/-- Number of active workers $m_t = |A_t|$ at local step index $t$. -/
def activeWorkerCount {n : ℕ} (H : Fin n → ℕ) (t : ℕ) : ℕ :=
  (activeWorkers H t).card

theorem activeWorkerCount_def {n : ℕ} (H : Fin n → ℕ) (t : ℕ) :
    activeWorkerCount H t = (activeWorkers H t).card := by
  rw [activeWorkerCount]

@[simp]
theorem activeWorkerCount_le {n : ℕ} (H : Fin n → ℕ) (t : ℕ) :
    activeWorkerCount H t ≤ n := by
  simpa [activeWorkerCount_def] using Finset.card_le_univ (activeWorkers H t)

/-- Arithmetic average $\frac{1}{n} \sum_{i=1}^n S_i$ of worker step counts. -/
def avgSteps {n : ℕ} (S : Fin n → ℕ) : ℝ :=
  (∑ i : Fin n, (S i : ℝ)) / (n : ℝ)

theorem avgSteps_def {n : ℕ} (S : Fin n → ℕ) :
    avgSteps S = (∑ i : Fin n, (S i : ℝ)) / (n : ℝ) := by
  rw [avgSteps]

/-- Maximum local step count $H_{\max} = \max_{1 \le i \le n} H_i$ across workers. -/
def maxSteps {n : ℕ} (H : Fin n → ℕ) : ℕ :=
  Finset.univ.sup H

theorem maxSteps_def {n : ℕ} (H : Fin n → ℕ) :
    maxSteps H = Finset.univ.sup H := by
  rw [maxSteps]

theorem le_maxSteps {n : ℕ} (H : Fin n → ℕ) (i : Fin n) :
    H i ≤ maxSteps H := by
  rw [maxSteps_def]
  exact Finset.le_sup (f := H) (Finset.mem_univ i)

/-- Sum of squared step counts $\sum_{i=1}^n S_i^2$ across workers. -/
def sumSqSteps {n : ℕ} (S : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, ((S i : ℝ)) ^ 2

theorem sumSqSteps_def {n : ℕ} (S : Fin n → ℕ) :
    sumSqSteps S = ∑ i : Fin n, ((S i : ℝ)) ^ 2 := by
  rw [sumSqSteps]

theorem sumSqSteps_nonneg {n : ℕ} (S : Fin n → ℕ) : 0 ≤ sumSqSteps S := by
  rw [sumSqSteps_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Cumulative within-round drift quantity $\Psi_H = \sum_{i=1}^n \sum_{t=0}^{H_i - 1} t^2$. -/
def psiDrift {n : ℕ} (H : Fin n → ℕ) : ℝ :=
  ∑ i : Fin n, ∑ t ∈ Finset.range (H i), (t : ℝ) ^ 2

theorem psiDrift_def {n : ℕ} (H : Fin n → ℕ) :
    psiDrift H = ∑ i : Fin n, ∑ t ∈ Finset.range (H i), (t : ℝ) ^ 2 := by
  rw [psiDrift]

theorem psiDrift_nonneg {n : ℕ} (H : Fin n → ℕ) : 0 ≤ psiDrift H := by
  rw [psiDrift_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_range_sq_real (m : ℕ) :
    ∑ t ∈ Finset.range m, (t : ℝ) ^ 2 = ((m : ℝ) - 1) * (m : ℝ) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- Closed-form polynomial identity
$\Psi_H = \sum_{i=1}^n \frac{(H_i - 1) H_i (2 H_i - 1)}{6}$. -/
theorem psiDrift_eq_closed_form {n : ℕ} (H : Fin n → ℕ) :
    psiDrift H = ∑ i : Fin n, ((H i : ℝ) - 1) * (H i : ℝ) * (2 * (H i : ℝ) - 1) / 6 := by
  rw [psiDrift_def]
  exact Finset.sum_congr rfl fun i _ ↦ sum_range_sq_real (H i)

/-- Wall-clock duration $T = M \tau + \zeta$ of one communication round. -/
def roundDuration {n : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ) : ℝ :=
  ((M * tauLcm τWorker + ζ : ℕ) : ℝ)

theorem roundDuration_def {n : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ) :
    roundDuration τWorker M ζ = ((M * tauLcm τWorker + ζ : ℕ) : ℝ) := by
  rw [roundDuration]

/-- Harmonic mean $\tau_H = \frac{n}{\sum_{i=1}^n \tau_i^{-1}}$ of worker computation times. -/
def harmonicMeanTime {n : ℕ} (τWorker : Fin n → ℕ) : ℝ :=
  (n : ℝ) / ∑ i : Fin n, ((τWorker i : ℝ))⁻¹

theorem harmonicMeanTime_def {n : ℕ} (τWorker : Fin n → ℕ) :
    harmonicMeanTime τWorker = (n : ℝ) / ∑ i : Fin n, ((τWorker i : ℝ))⁻¹ := by
  rw [harmonicMeanTime]

/-- Exchanging summation order between worker local steps and active worker sets:
$\sum_{i=1}^n \sum_{t=0}^{H_i - 1} \phi(i, t) =
\sum_{t=0}^{H_{\max} - 1} \sum_{i \in A_t} \phi(i, t)$. -/
theorem sum_worker_range_eq_sum_activeWorkers {n : ℕ} {M : Type*} [AddCommMonoid M]
    (H : Fin n → ℕ) (φ : Fin n → ℕ → M) :
    (∑ i : Fin n, ∑ t ∈ Finset.range (H i), φ i t) =
      ∑ t ∈ Finset.range (maxSteps H), ∑ i ∈ activeWorkers H t, φ i t := by
  have hsub : ∀ i : Fin n,
      (∑ t ∈ Finset.range (H i), φ i t) =
        ∑ t ∈ Finset.range (maxSteps H), if t < H i then φ i t else 0 := by
    intro i
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_range, Finset.mem_filter]
    exact iff_comm.mp (and_iff_right_iff_imp.mpr fun ht ↦ lt_of_lt_of_le ht (le_maxSteps H i))
  simp_rw [hsub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [activeWorkers_def, Finset.sum_filter]

/-- Counting active workers across local steps recovers total local steps:
$\sum_{t=0}^{H_{\max} - 1} m_t = \sum_{i=1}^n H_i$. -/
theorem sum_activeWorkerCount_eq_sum {n : ℕ} (H : Fin n → ℕ) :
    (∑ t ∈ Finset.range (maxSteps H), activeWorkerCount H t) = ∑ i : Fin n, H i := by
  have h := sum_worker_range_eq_sum_activeWorkers H (fun _ _ ↦ (1 : ℕ))
  simpa [activeWorkerCount_def] using h.symm

/-- Real-cast active-worker sum identity $\sum_{t=0}^{H_{\max} - 1} m_t = n \bar H$. -/
theorem sum_activeWorkerCount_eq_mul_avgSteps {n : ℕ} (hn : 1 ≤ n) (H : Fin n → ℕ) :
    (∑ t ∈ Finset.range (maxSteps H), (activeWorkerCount H t : ℝ)) = (n : ℝ) * avgSteps H := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnat : (∑ t ∈ Finset.range (maxSteps H), (activeWorkerCount H t : ℝ)) =
      ∑ i : Fin n, (H i : ℝ) := by
    exact_mod_cast sum_activeWorkerCount_eq_sum H
  rw [hnat, avgSteps_def, mul_div_cancel₀ _ hn_ne]

/-- Average local step count never exceeds the maximum local step count: $\bar H \le H_{\max}$. -/
theorem avgSteps_le_maxSteps {n : ℕ} (hn : 1 ≤ n) (H : Fin n → ℕ) :
    avgSteps H ≤ (maxSteps H : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [avgSteps_def, div_le_iff₀ hn_pos]
  calc
    (∑ i : Fin n, (H i : ℝ)) ≤ ∑ _i : Fin n, (maxSteps H : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ by exact_mod_cast le_maxSteps H i
    _ = (maxSteps H : ℝ) * (n : ℝ) := by simp [mul_comm]

/-- Under `IsWorkerTiming`, $\bar H > 0$. -/
theorem IsWorkerTiming.avgSteps_pos {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) :
    0 < avgSteps (totalLocalSteps τWorker M ζ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr ht.1
  rw [avgSteps_def]
  refine div_pos ?_ hn_pos
  have i0 : Fin n := ⟨0, ht.1⟩
  have hi0 : (1 : ℝ) ≤ (totalLocalSteps τWorker M ζ i0 : ℝ) := by
    exact_mod_cast ht.one_le_totalLocalSteps i0
  have hsum : (totalLocalSteps τWorker M ζ i0 : ℝ) ≤
      ∑ i : Fin n, (totalLocalSteps τWorker M ζ i : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i0)
  linarith

/-- Under `IsWorkerTiming`, $H_{\max} \ge 1$. -/
theorem IsWorkerTiming.one_le_maxSteps {n : ℕ} {τWorker : Fin n → ℕ} {M ζ : ℕ}
    (ht : IsWorkerTiming τWorker M ζ) :
    1 ≤ maxSteps (totalLocalSteps τWorker M ζ) := by
  have i0 : Fin n := ⟨0, ht.1⟩
  exact le_trans (ht.one_le_totalLocalSteps i0) (le_maxSteps _ i0)

/-- Exact harmonic-mean identity $\frac{M \tau + \zeta}{\bar H} = \tau_H$ under
`IsWorkerTiming`. -/
theorem IsWorkerTiming.roundDuration_div_avgSteps_eq_harmonicMeanTime {n : ℕ}
    {τWorker : Fin n → ℕ} {M ζ : ℕ} (ht : IsWorkerTiming τWorker M ζ) :
    roundDuration τWorker M ζ / avgSteps (totalLocalSteps τWorker M ζ) =
      harmonicMeanTime τWorker := by
  set T : ℝ := roundDuration τWorker M ζ
  have hT_pos : 0 < T := by
    dsimp [T]
    rw [roundDuration_def]
    have hpos : 0 < M * tauLcm τWorker + ζ :=
      Nat.add_pos_left (Nat.mul_pos ht.2.2.1 ht.tauLcm_pos) ζ
    exact_mod_cast hpos
  have hHi : ∀ i : Fin n, (totalLocalSteps τWorker M ζ i : ℝ) = T * ((τWorker i : ℝ))⁻¹ := by
    intro i
    have hτ_ne : (τWorker i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ht.2.1 i).ne'
    have hmul : (totalLocalSteps τWorker M ζ i : ℝ) * (τWorker i : ℝ) = T := by
      dsimp [T]
      rw [roundDuration_def]
      exact_mod_cast ht.totalLocalSteps_mul i
    exact (eq_mul_inv_iff_mul_eq₀ hτ_ne).mpr hmul
  have hsum_inv_pos : 0 < ∑ i : Fin n, ((τWorker i : ℝ))⁻¹ := by
    have i0 : Fin n := ⟨0, ht.1⟩
    have hi0 : 0 < ((τWorker i0 : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (ht.2.1 i0))
    have hle : ((τWorker i0 : ℝ))⁻¹ ≤ ∑ i : Fin n, ((τWorker i : ℝ))⁻¹ :=
      Finset.single_le_sum (f := fun i ↦ ((τWorker i : ℝ))⁻¹)
        (fun i _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.mem_univ i0)
    exact lt_of_lt_of_le hi0 hle
  have hn : 1 ≤ n := ht.1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [avgSteps_def, Finset.sum_congr rfl fun i _ ↦ hHi i, ← Finset.mul_sum, harmonicMeanTime_def]
  field_simp [hT_pos.ne', hsum_inv_pos.ne', hn_ne]

end Papers.arxiv_2605_20866
