module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soheyl Khalilpourazari, Hossein Hashemi
   Doulabi, "Stochastic Appointment Scheduling with Patient-and-Time-Dependent Probability
   Distributions", arXiv:2609.27016, https://arxiv.org/abs/2609.27016. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27016.DiscreteProb

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Basic Definitions for the Stochastic Appointment Scheduling Model (M1)

Defines the discrete time-grid sets `T`, `T_i`, `T_{i+1}`, `F_i`, recursive stochastic finish times,
cost coefficients `c^p`, `c^d`, `c^o`, and the state-variable mixed-integer linear programming
formulation (M1) from Section 3.1 of Khalilpourazari and Hashemi Doulabi (`arXiv:2609.27016`),
together with its exact bridge to `Scheduling.seqCompletionTime`, `Scheduling.seqWaitTime`,
`Scheduling.seqIdleTime`, and `Scheduling.seqOvertime`.

## Main declarations

- **Time sets**: `timeGrid`, `apptSlots`, `nextApptSlots`, `finishSlots`.
- **Stochastic dynamics & bridge to `Scheduling.SequentialSlot`**: `finishTime`,
  `measurable_finishTime`, `finishTime_succ_eq_seqCompletionTime`, `max_sub_eq_seqWaitTime`,
  `max_sub_eq_seqIdleTime`, `sum_overtimeIncrement_eq_seqOvertime`,
  `indepFun_finishTime_castSucc`.
- **Model (M1) formulation**: `waitCostCoeff`, `idleCostCoeff`, `overtimeCostCoeff`,
  `m1WaitCost`, `m1IdleCost`, `m1OvertimeCost`, `m1Objective`, `IsFeasibleM1`,
  `IsHorizonFeasibleSchedule`, `expectedTotalCost`, `scheduleToW`, `scheduleToZ`.

## Source correspondence

Corresponds to Section 3.1 (`POMS_Template_V1.tex`, lines 214–326, Equations (1)–(7)) of
`arXiv:2609.27016`.
-/

public section

namespace Papers.arxiv_2609_27016

open MeasureTheory ProbabilityTheory

/-! ### Discrete Time Sets `T`, `T_i`, `T_{i+1}`, and `F_i` -/

section TimeSets

/-- Discrete time-grid indices `{0, 1, ..., M}` representing `T = {0, θ, ..., L + O}` with
`L + O = θ * M`. -/
def timeGrid (M : ℕ) : Finset ℕ := Finset.range (M + 1)

lemma timeGrid_def (M : ℕ) : timeGrid M = Finset.range (M + 1) := by rfl

@[simp] lemma mem_timeGrid_iff {M k : ℕ} : k ∈ timeGrid M ↔ k ≤ M := by
  simp [timeGrid]

lemma zero_mem_timeGrid (M : ℕ) : 0 ∈ timeGrid M := by
  simp

@[simp] lemma card_timeGrid (M : ℕ) : (timeGrid M).card = M + 1 := by
  simp [timeGrid]

/-- Possible appointment slot indices `T_i` for patient `p : Fin n` (representing patient `p + 1`):
`T_1 = {0}` and `T_i = {t ∈ T | ∑_{i' < i} t^{min}_{i'} ≤ t}` for `i ≥ 2`. -/
def apptSlots {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (p : Fin n) : Finset ℕ :=
  if p.1 = 0 then {0}
  else (timeGrid M).filter (fun t ↦ ∑ q ∈ Finset.univ.filter (· < p), tMin q ≤ t)

lemma apptSlots_def {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (p : Fin n) :
    apptSlots M tMin p =
      if p.1 = 0 then {0}
      else (timeGrid M).filter (fun t ↦ ∑ q ∈ Finset.univ.filter (· < p), tMin q ≤ t) := by rfl

@[simp] lemma apptSlots_zero {n : ℕ} [NeZero n] (M : ℕ) (tMin : Fin n → ℕ) :
    apptSlots M tMin 0 = {0} := by
  simp [apptSlots]

lemma mem_apptSlots_of_pos {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) {p : Fin n} (hp : 0 < p.1)
    {t : ℕ} :
    t ∈ apptSlots M tMin p ↔ t ≤ M ∧ ∑ q ∈ Finset.univ.filter (· < p), tMin q ≤ t := by
  simp [apptSlots, hp.ne']

/-- Every allowed appointment slot belongs to `timeGrid M`. -/
theorem apptSlots_subset_timeGrid {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (p : Fin n) :
    apptSlots M tMin p ⊆ timeGrid M := by
  intro t ht
  by_cases hp : p.1 = 0
  · simp only [apptSlots, hp, ↓reduceIte, Finset.mem_singleton] at ht
    simp [ht]
  · simp only [apptSlots, hp, ↓reduceIte, Finset.mem_filter, mem_timeGrid_iff] at ht
    exact mem_timeGrid_iff.mpr ht.1

/-- Every allowed appointment slot satisfies `t ≤ M`. -/
theorem le_of_mem_apptSlots {n : ℕ} {M : ℕ} {tMin : Fin n → ℕ} {p : Fin n} {t : ℕ}
    (ht : t ∈ apptSlots M tMin p) : t ≤ M :=
  mem_timeGrid_iff.mp (apptSlots_subset_timeGrid M tMin p ht)

/-- Possible appointment slots `T_{i+1}` for the patient following `i : Fin (n + 1)`:
`some '' T_{i+1}` for `i < n`, and the dummy singleton `{none}` (representing `{"."}`)
for `i = n`. -/
def nextApptSlots {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (i : Fin (n + 1)) : Finset (Option ℕ) :=
  if h : i.1 < n then (apptSlots M tMin ⟨i.1, h⟩).image some else {none}

lemma nextApptSlots_def {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (i : Fin (n + 1)) :
    nextApptSlots M tMin i =
      if h : i.1 < n then (apptSlots M tMin ⟨i.1, h⟩).image some else {none} := by rfl

@[simp] lemma nextApptSlots_castSucc {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (p : Fin n) :
    nextApptSlots M tMin p.castSucc = (apptSlots M tMin p).image some := by
  simp [nextApptSlots, p.2]

@[simp] lemma nextApptSlots_last {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) :
    nextApptSlots M tMin (Fin.last n) = {none} := by
  simp [nextApptSlots]

/-- Possible finish time slot indices `F_i` for `i : Fin (n + 1)`:
`F_0 = {0}` and `F_i = {t ∈ T | ∑_{i' ≤ i} t^{min}_{i'} ≤ t}` for `i ≥ 1`. -/
def finishSlots {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (i : Fin (n + 1)) : Finset ℕ :=
  if i.1 = 0 then {0}
  else (timeGrid M).filter (fun f ↦ ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.1 < i.1),
    tMin q ≤ f)

lemma finishSlots_def {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (i : Fin (n + 1)) :
    finishSlots M tMin i =
      if i.1 = 0 then {0}
      else (timeGrid M).filter (fun f ↦ ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.1 < i.1),
        tMin q ≤ f) := by rfl

@[simp] lemma finishSlots_zero {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) :
    finishSlots M tMin 0 = {0} := by
  simp [finishSlots]

lemma finishSlots_succ {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (p : Fin n) :
    finishSlots M tMin p.succ =
      (timeGrid M).filter (fun f ↦ ∑ q ∈ Finset.Iic p, tMin q ≤ f) := by
  have hne : p.succ.1 ≠ 0 := Nat.succ_ne_zero p.1
  rw [finishSlots, ite_eq_right hne]
  have hset : Finset.univ.filter (fun q : Fin n ↦ q.1 < p.succ.1) = Finset.Iic p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.val_succ,
      Nat.lt_succ_iff]
    rfl
  rw [hset]

lemma mem_finishSlots_succ {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (p : Fin n) {f : ℕ} :
    f ∈ finishSlots M tMin p.succ ↔ f ≤ M ∧ ∑ q ∈ Finset.Iic p, tMin q ≤ f := by
  rw [finishSlots_succ]
  simp

/-- Every allowed finish slot belongs to `timeGrid M`. -/
theorem finishSlots_subset_timeGrid {n : ℕ} (M : ℕ) (tMin : Fin n → ℕ) (i : Fin (n + 1)) :
    finishSlots M tMin i ⊆ timeGrid M := by
  intro f hf
  by_cases hi : i.1 = 0
  · simp only [finishSlots, hi, ↓reduceIte, Finset.mem_singleton] at hf
    simp [hf]
  · simp only [finishSlots, hi, ↓reduceIte, Finset.mem_filter, mem_timeGrid_iff] at hf
    exact mem_timeGrid_iff.mpr hf.1

/-- Every allowed finish slot satisfies `f ≤ M`. -/
theorem le_of_mem_finishSlots {n : ℕ} {M : ℕ} {tMin : Fin n → ℕ} {i : Fin (n + 1)} {f : ℕ}
    (hf : f ∈ finishSlots M tMin i) : f ≤ M :=
  mem_timeGrid_iff.mp (finishSlots_subset_timeGrid M tMin i hf)

/-- Lower bound satisfied by every finish slot `f ∈ finishSlots M tMin i`. -/
theorem sum_tMin_le_of_mem_finishSlots {n : ℕ} {M : ℕ} {tMin : Fin n → ℕ} {i : Fin (n + 1)}
    {f : ℕ} (hf : f ∈ finishSlots M tMin i) :
    ∑ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.1 < i.1), tMin q ≤ f := by
  by_cases hi : i.1 = 0
  · simp [hi]
  · simp only [finishSlots, hi, ↓reduceIte, Finset.mem_filter] at hf
    exact hf.2

/-- When `tMin = 0`, `finishSlots M 0 p.succ` is the full time grid `timeGrid M`. -/
theorem finishSlots_succ_zero_tMin {n : ℕ} (M : ℕ) (p : Fin n) :
    finishSlots M (fun _ ↦ 0) p.succ = timeGrid M := by
  ext f
  rw [mem_finishSlots_succ, mem_timeGrid_iff]
  simp

end TimeSets

/-! ### Recursive Stochastic Finish Times and Bridge to `Scheduling.SequentialSlot` -/

section StochasticDynamics

private def finishTimeAux {n : ℕ} {Ω : Type*} (θ : ℝ) (x : Fin n → ℕ) (d : Fin n → Ω → ℝ) :
    (k : ℕ) → k ≤ n → Ω → ℝ
  | 0, _, _ => 0
  | k + 1, hk, ω =>
      max (gridTime θ (x ⟨k, hk⟩)) (finishTimeAux θ x d k (Nat.le_of_succ_le hk) ω) +
        d ⟨k, hk⟩ ω

/-- Recursive stochastic finish time `ỹ_i` for `i : Fin (n + 1)`: dummy patient `0` finishes at `0`,
and patient `p + 1` finishes at `max (gridTime θ (x p)) (ỹ_p) + d p ω`. -/
def finishTime {n : ℕ} {Ω : Type*} (θ : ℝ) (x : Fin n → ℕ) (d : Fin n → Ω → ℝ)
    (i : Fin (n + 1)) (ω : Ω) : ℝ :=
  finishTimeAux θ x d i.1 (Nat.lt_succ_iff.mp i.2) ω

@[simp] lemma finishTime_zero {n : ℕ} {Ω : Type*} (θ : ℝ) (x : Fin n → ℕ)
    (d : Fin n → Ω → ℝ) (ω : Ω) :
    finishTime θ x d 0 ω = 0 := by rfl

@[simp] lemma finishTime_succ {n : ℕ} {Ω : Type*} (θ : ℝ) (x : Fin n → ℕ)
    (d : Fin n → Ω → ℝ) (p : Fin n) (ω : Ω) :
    finishTime θ x d p.succ ω =
      max (gridTime θ (x p)) (finishTime θ x d p.castSucc ω) + d p ω := by rfl

/-- Measurability of `finishTime θ x d i` when each service duration `d p` is measurable. -/
theorem measurable_finishTime {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (x : Fin n → ℕ) {d : Fin n → Ω → ℝ} (hd : ∀ p, Measurable (d p))
    (i : Fin (n + 1)) : Measurable (finishTime θ x d i) := by
  induction i using Fin.induction with
  | zero =>
    have h0 : finishTime θ x d 0 = fun _ ↦ 0 := funext fun ω ↦ finishTime_zero θ x d ω
    rw [h0]
    exact measurable_const
  | succ p ih =>
    have heq : finishTime θ x d p.succ =
        fun ω ↦ max (gridTime θ (x p)) (finishTime θ x d p.castSucc ω) + d p ω := by
      funext ω
      exact finishTime_succ θ x d p ω
    rw [heq]
    exact (measurable_const.max ih).add (hd p)

/-- For a schedule starting patient `1` at slot `0` (`x 0 = 0`), the recursive finish time
`finishTime θ x d p.succ ω` coincides with `Scheduling.seqCompletionTime θ x (d · ω) p`. -/
theorem finishTime_succ_eq_seqCompletionTime {n : ℕ} {Ω : Type*} {θ : ℝ}
    {x : Fin n → ℕ} (hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0) (d : Fin n → Ω → ℝ) (p : Fin n) (ω : Ω) :
    finishTime θ x d p.succ ω = Scheduling.seqCompletionTime θ x (fun q ↦ d q ω) p := by
  cases p with
  | mk k hk =>
    induction k with
    | zero =>
      have h0 : x ⟨0, hk⟩ = 0 := hx0 hk
      have hc : (⟨0, hk⟩ : Fin n).castSucc = 0 := rfl
      rw [finishTime_succ, hc, finishTime_zero, Scheduling.seqCompletionTime_apply,
        Scheduling.seqStartTime_def]
      simp only [gridTime_def, h0, Nat.cast_zero, mul_zero, max_self, Scheduling.slotTime_apply]
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have h_prev := ih hk'
      rw [Scheduling.seqCompletionTime_apply, Scheduling.seqStartTime_succ,
        ← Scheduling.seqCompletionTime_apply, ← h_prev, finishTime_succ, ← gridTime_eq_slotTime]
      rfl

/-- Waiting time `[ỹ_{p} - t_{p+1}]^+` of patient `p + 1` coincides with
`Scheduling.seqWaitTime θ x (d · ω) p`. -/
theorem max_sub_eq_seqWaitTime {n : ℕ} {Ω : Type*} (θ : ℝ)
    {x : Fin n → ℕ} (hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0) (d : Fin n → Ω → ℝ) (p : Fin n) (ω : Ω) :
    max 0 (finishTime θ x d p.castSucc ω - gridTime θ (x p)) =
      Scheduling.seqWaitTime θ x (fun q ↦ d q ω) p := by
  cases p with
  | mk k hk =>
    cases k with
    | zero =>
      have h0 : x ⟨0, hk⟩ = 0 := hx0 hk
      have hc : (⟨0, hk⟩ : Fin n).castSucc = 0 := rfl
      rw [hc, finishTime_zero, Scheduling.seqWaitTime_apply, Scheduling.seqStartTime_def]
      simp [gridTime_def, h0]
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hcomp := finishTime_succ_eq_seqCompletionTime (θ := θ) hx0 d ⟨k, hk'⟩ ω
      rw [Scheduling.seqWaitTime_apply, Scheduling.seqStartTime_succ,
        ← Scheduling.seqCompletionTime_apply, ← hcomp, ← gridTime_eq_slotTime]
      change max 0 (finishTime θ x d ⟨k + 1, Nat.succ_lt_succ hk'⟩ ω -
          gridTime θ (x ⟨k + 1, hk⟩)) =
        max (gridTime θ (x ⟨k + 1, hk⟩))
          (finishTime θ x d ⟨k + 1, Nat.succ_lt_succ hk'⟩ ω) -
        gridTime θ (x ⟨k + 1, hk⟩)
      rw [← max_sub_sub_right, sub_self]

/-- Provider idle time `[t_{p+1} - ỹ_{p}]^+` before patient `p + 1` coincides with
`Scheduling.seqIdleTime θ x (d · ω) p`. -/
theorem max_sub_eq_seqIdleTime {n : ℕ} {Ω : Type*} (θ : ℝ)
    {x : Fin n → ℕ} (hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0) (d : Fin n → Ω → ℝ) (p : Fin n) (ω : Ω) :
    max 0 (gridTime θ (x p) - finishTime θ x d p.castSucc ω) =
      Scheduling.seqIdleTime θ x (fun q ↦ d q ω) p := by
  cases p with
  | mk k hk =>
    cases k with
    | zero =>
      have h0 : x ⟨0, hk⟩ = 0 := hx0 hk
      have hc : (⟨0, hk⟩ : Fin n).castSucc = 0 := rfl
      rw [hc, finishTime_zero, Scheduling.seqIdleTime_def]
      simp [gridTime_def, h0]
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hcomp := finishTime_succ_eq_seqCompletionTime (θ := θ) hx0 d ⟨k, hk'⟩ ω
      rw [Scheduling.seqIdleTime_succ_eq_max_sub, ← Scheduling.seqCompletionTime_apply, ← hcomp,
        ← gridTime_eq_slotTime]
      rfl

/-- Telescoping finite-difference sum over `Fin n`. -/
theorem sum_fin_sub_telescope {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ p : Fin n, (f p.succ - f p.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rfl
    rw [hsum, ih (fun i ↦ f i.castSucc)]
    have h2 : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have h3 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [h2, h3]
    ring

/-- Telescoping overtime identity: the sum of per-patient incremental overtimes
`max L ỹ_{p+1} - max L ỹ_p` equals the total clinic overtime `Scheduling.seqOvertime θ L x (d · ω)`
when `0 ≤ L` and `x 0 = 0`. -/
theorem sum_overtimeIncrement_eq_seqOvertime {n : ℕ} [NeZero n] {Ω : Type*} {θ L : ℝ}
    (hL : 0 ≤ L) {x : Fin n → ℕ} (hx0 : ∀ h : 0 < n, x ⟨0, h⟩ = 0)
    (d : Fin n → Ω → ℝ) (ω : Ω) :
    ∑ p : Fin n,
        (max L (finishTime θ x d p.succ ω) - max L (finishTime θ x d p.castSucc ω)) =
      Scheduling.seqOvertime θ L x (fun q ↦ d q ω) := by
  have htele := sum_fin_sub_telescope (fun i : Fin (n + 1) ↦ max L (finishTime θ x d i ω))
  rw [htele, finishTime_zero, max_eq_left hL]
  have hlast : (Fin.last n : Fin (n + 1)) = (⊤ : Fin n).succ := by
    apply Fin.ext
    simp [Fin.last, Fin.top_eq_last]
  rw [hlast, finishTime_succ_eq_seqCompletionTime hx0 d ⊤ ω,
    Scheduling.seqOvertime_eq, Scheduling.seqMakespan_def]
  rw [← max_sub_sub_right, sub_self, max_comm]

private def finishTimeOfPrefixAux {n : ℕ} (θ : ℝ) (x : Fin n → ℕ) :
    (k : ℕ) → k ≤ n → ({q : Fin n // q.1 < k} → ℝ) → ℝ
  | 0, _, _ => 0
  | k + 1, hk, v =>
      max (gridTime θ (x ⟨k, hk⟩))
        (finishTimeOfPrefixAux θ x k (Nat.le_of_succ_le hk)
          (fun q ↦ v ⟨q.1, Nat.lt_succ_of_lt q.2⟩)) +
        v ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩

private lemma measurable_finishTimeOfPrefixAux {n : ℕ} (θ : ℝ) (x : Fin n → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), Measurable (finishTimeOfPrefixAux θ x k hk)
  | 0, _ => measurable_const
  | k + 1, hk => by
    have ih := measurable_finishTimeOfPrefixAux θ x k (Nat.le_of_succ_le hk)
    have h_prev : Measurable
        (fun v : {q : Fin n // q.1 < k + 1} → ℝ ↦
          finishTimeOfPrefixAux θ x k (Nat.le_of_succ_le hk)
            (fun q ↦ v ⟨q.1, Nat.lt_succ_of_lt q.2⟩)) :=
      ih.comp (Measurable.of_eval fun q ↦ measurable_pi_apply _)
    have h_cur : Measurable
        (fun v : {q : Fin n // q.1 < k + 1} → ℝ ↦
          v ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩) :=
      measurable_pi_apply _
    exact (measurable_const.max h_prev).add h_cur

private lemma finishTimeAux_eq_prefix {n : ℕ} {Ω : Type*} (θ : ℝ) (x : Fin n → ℕ)
    (d : Fin n → Ω → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (ω : Ω),
      finishTimeAux θ x d k hk ω = finishTimeOfPrefixAux θ x k hk (fun q ↦ d q.1 ω)
  | 0, _, _ => rfl
  | k + 1, hk, ω => by
    simp only [finishTimeAux, finishTimeOfPrefixAux,
      finishTimeAux_eq_prefix θ x d k (Nat.le_of_succ_le hk) ω]

/-- Under mutually independent service durations `d`, the finish time `ỹ_{p}` of patient `p`
is independent of the next patient's service duration `d p`. -/
theorem indepFun_finishTime_castSucc {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (θ : ℝ) (x : Fin n → ℕ) {d : Fin n → Ω → ℝ}
    (hd_meas : ∀ p, Measurable (d p)) (hd_indep : iIndepFun d μ) (p : Fin n) :
    IndepFun (finishTime θ x d p.castSucc) (d p) μ := by
  let S : Finset (Fin n) := Finset.univ.filter (fun q : Fin n ↦ q.1 < p.1)
  let T : Finset (Fin n) := {p}
  have hST : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S]
  have h_fin := hd_indep.indepFun_finset S T hST hd_meas
  let φ : (S → ℝ) → ℝ := fun v ↦
    finishTimeOfPrefixAux θ x p.1 (Nat.le_of_lt p.2) (fun q ↦ v ⟨q.1, by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact q.2⟩)
  let ψ : (T → ℝ) → ℝ := fun v ↦ v ⟨p, Finset.mem_singleton_self p⟩
  have hφ : Measurable φ :=
    (measurable_finishTimeOfPrefixAux θ x p.1 (Nat.le_of_lt p.2)).comp
      (Measurable.of_eval fun q ↦ measurable_pi_apply _)
  have hψ : Measurable ψ := measurable_pi_apply _
  have hcomp := h_fin.comp hφ hψ
  have h1 : φ ∘ (fun ω (i : S) ↦ d i ω) = finishTime θ x d p.castSucc := by
    funext ω
    exact (finishTimeAux_eq_prefix θ x d p.1 (Nat.le_of_lt p.2) ω).symm
  have h2 : ψ ∘ (fun ω (i : T) ↦ d i ω) = d p := rfl
  rwa [h1, h2] at hcomp

end StochasticDynamics

/-! ### Cost Coefficients, Objective, and Constraints of Model (M1) -/

section ModelM1

/-- Waiting cost coefficient `c^p_{i f t} = α^p * [θ*f - θ*t]^+`. -/
def waitCostCoeff (αp θ : ℝ) (f t : ℕ) : ℝ :=
  αp * max 0 (gridTime θ f - gridTime θ t)

lemma waitCostCoeff_def (αp θ : ℝ) (f t : ℕ) :
    waitCostCoeff αp θ f t = αp * max 0 (gridTime θ f - gridTime θ t) := by rfl

/-- Provider idle cost coefficient `c^d_{i f t} = α^d * [θ*t - θ*f]^+`. -/
def idleCostCoeff (αd θ : ℝ) (f t : ℕ) : ℝ :=
  αd * max 0 (gridTime θ t - gridTime θ f)

lemma idleCostCoeff_def (αd θ : ℝ) (f t : ℕ) :
    idleCostCoeff αd θ f t = αd * max 0 (gridTime θ t - gridTime θ f) := by rfl

/-- Expected incremental overtime cost coefficient
`c^o_{i f t} = α^o * E[max(L, max(θ*f, θ*t) + d̃_{i+1}) - max(L, θ*f)]`. -/
noncomputable def overtimeCostCoeff {Ω : Type*} [MeasurableSpace Ω]
    (αo θ L : ℝ) (μ : Measure Ω) (dp : Ω → ℝ) (f t : ℕ) : ℝ :=
  αo * ∫ ω, (max L (max (gridTime θ f) (gridTime θ t) + dp ω) - max L (gridTime θ f)) ∂μ

lemma overtimeCostCoeff_def {Ω : Type*} [MeasurableSpace Ω]
    (αo θ L : ℝ) (μ : Measure Ω) (dp : Ω → ℝ) (f t : ℕ) :
    overtimeCostCoeff αo θ L μ dp f t =
      αo * ∫ ω, (max L (max (gridTime θ f) (gridTime θ t) + dp ω) -
        max L (gridTime θ f)) ∂μ := by rfl

/-- Indexed waiting cost `c^p_{i f t}` in Model (M1), vanishing at the terminal dummy slot. -/
def m1WaitCost {n : ℕ} (αp θ : ℝ) (i : Fin (n + 1)) (f : ℕ) (t : Option ℕ) : ℝ :=
  match t with
  | some k => if _ : i.1 < n then waitCostCoeff αp θ f k else 0
  | none => 0

@[simp] lemma m1WaitCost_castSucc_some {n : ℕ} (αp θ : ℝ) (p : Fin n) (f k : ℕ) :
    m1WaitCost αp θ p.castSucc f (some k) = waitCostCoeff αp θ f k := by
  simp [m1WaitCost, p.2]

@[simp] lemma m1WaitCost_none {n : ℕ} (αp θ : ℝ) (i : Fin (n + 1)) (f : ℕ) :
    m1WaitCost αp θ i f none = 0 := by rfl

/-- Indexed idle cost `c^d_{i f t}` in Model (M1), vanishing at the terminal dummy slot. -/
def m1IdleCost {n : ℕ} (αd θ : ℝ) (i : Fin (n + 1)) (f : ℕ) (t : Option ℕ) : ℝ :=
  match t with
  | some k => if _ : i.1 < n then idleCostCoeff αd θ f k else 0
  | none => 0

@[simp] lemma m1IdleCost_castSucc_some {n : ℕ} (αd θ : ℝ) (p : Fin n) (f k : ℕ) :
    m1IdleCost αd θ p.castSucc f (some k) = idleCostCoeff αd θ f k := by
  simp [m1IdleCost, p.2]

@[simp] lemma m1IdleCost_none {n : ℕ} (αd θ : ℝ) (i : Fin (n + 1)) (f : ℕ) :
    m1IdleCost αd θ i f none = 0 := by rfl

/-- Indexed expected overtime cost `c^o_{i f t}` in Model (M1), vanishing at the terminal
dummy slot. -/
noncomputable def m1OvertimeCost {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (αo θ L : ℝ) (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (i : Fin (n + 1)) (f : ℕ) (t : Option ℕ) : ℝ :=
  match t with
  | some k => if h : i.1 < n then overtimeCostCoeff αo θ L μ (d ⟨i.1, h⟩) f k else 0
  | none => 0

@[simp] lemma m1OvertimeCost_castSucc_some {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (αo θ L : ℝ) (μ : Measure Ω) (d : Fin n → Ω → ℝ) (p : Fin n) (f k : ℕ) :
    m1OvertimeCost αo θ L μ d p.castSucc f (some k) =
      overtimeCostCoeff αo θ L μ (d p) f k := by
  simp [m1OvertimeCost, p.2]

@[simp] lemma m1OvertimeCost_none {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (αo θ L : ℝ) (μ : Measure Ω) (d : Fin n → Ω → ℝ) (i : Fin (n + 1)) (f : ℕ) :
    m1OvertimeCost αo θ L μ d i f none = 0 := by rfl

/-- Objective function of Model (M1): weighted sum of waiting, idle, and incremental overtime costs
across all patient stages, finish-time slots, and next-appointment slots. -/
noncomputable def m1Objective {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ L αp αd αo : ℝ) (M : ℕ) (tMin : Fin n → ℕ)
    (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) : ℝ :=
  ∑ i : Fin (n + 1), ∑ f ∈ finishSlots M tMin i, ∑ t ∈ nextApptSlots M tMin i,
    (m1WaitCost αp θ i f t + m1IdleCost αd θ i f t + m1OvertimeCost αo θ L μ d i f t) * z i f t

lemma m1Objective_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ L αp αd αo : ℝ) (M : ℕ) (tMin : Fin n → ℕ)
    (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) :
    m1Objective θ L αp αd αo M tMin μ d z =
      ∑ i : Fin (n + 1), ∑ f ∈ finishSlots M tMin i, ∑ t ∈ nextApptSlots M tMin i,
        (m1WaitCost αp θ i f t + m1IdleCost αd θ i f t +
          m1OvertimeCost αo θ L μ d i f t) * z i f t := by rfl

/-- Feasibility predicate for Model (M1), enforcing single-slot patient assignment, linking
between state variables `z` and binary assignments `w`, Markov finish-time transition flow
equations, zero clinic closing-time exceedance probability, binary assignment variables
`w_{i t_i} ∈ {0, 1}`, and state-variable bounds `0 ≤ z_{i f_i t_{i+1}} ≤ 1`. -/
def IsFeasibleM1 {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (w : Fin n → ℕ → ℝ) (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) : Prop :=
  (∀ p : Fin n, ∑ t ∈ apptSlots M tMin p, w p t = 1) ∧
  (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p,
    ∑ f ∈ finishSlots M tMin p.castSucc, z p.castSucc f (some t) = w p t) ∧
  (∀ p : Fin n, ∀ f ∈ finishSlots M tMin p.succ,
    ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
      z p.castSucc fPrev (some t) *
        μ.real {ω | max (gridTime θ t) (gridTime θ fPrev) + d p ω = gridTime θ f} =
    ∑ tNext ∈ nextApptSlots M tMin p.succ, z p.succ f tNext) ∧
  (∀ p : Fin n,
    ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
      z p.castSucc fPrev (some t) *
        μ.real {ω | gridTime θ M < max (gridTime θ t) (gridTime θ fPrev) + d p ω} = 0) ∧
  (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p, w p t = 0 ∨ w p t = 1) ∧
  (∀ i : Fin (n + 1), ∀ f ∈ finishSlots M tMin i, ∀ t ∈ nextApptSlots M tMin i,
    0 ≤ z i f t ∧ z i f t ≤ 1)

lemma isFeasibleM1_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (w : Fin n → ℕ → ℝ) (z : Fin (n + 1) → ℕ → Option ℕ → ℝ) :
    IsFeasibleM1 θ M tMin μ d w z ↔
      (∀ p : Fin n, ∑ t ∈ apptSlots M tMin p, w p t = 1) ∧
      (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p,
        ∑ f ∈ finishSlots M tMin p.castSucc, z p.castSucc f (some t) = w p t) ∧
      (∀ p : Fin n, ∀ f ∈ finishSlots M tMin p.succ,
        ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
          z p.castSucc fPrev (some t) *
            μ.real {ω | max (gridTime θ t) (gridTime θ fPrev) + d p ω = gridTime θ f} =
        ∑ tNext ∈ nextApptSlots M tMin p.succ, z p.succ f tNext) ∧
      (∀ p : Fin n,
        ∑ fPrev ∈ finishSlots M tMin p.castSucc, ∑ t ∈ apptSlots M tMin p,
          z p.castSucc fPrev (some t) *
            μ.real {ω | gridTime θ M < max (gridTime θ t) (gridTime θ fPrev) + d p ω} = 0) ∧
      (∀ p : Fin n, ∀ t ∈ apptSlots M tMin p, w p t = 0 ∨ w p t = 1) ∧
      (∀ i : Fin (n + 1), ∀ f ∈ finishSlots M tMin i, ∀ t ∈ nextApptSlots M tMin i,
        0 ≤ z i f t ∧ z i f t ≤ 1) := by rfl

/-- A deterministic appointment schedule `x : Fin n → ℕ` is horizon-feasible if each patient is
assigned a slot in `apptSlots M tMin p` and finishes within the clinic horizon `L + O = θ * M`
almost surely. -/
def IsHorizonFeasibleSchedule {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (x : Fin n → ℕ) : Prop :=
  (∀ p : Fin n, x p ∈ apptSlots M tMin p) ∧
  ∀ p : Fin n, μ.real {ω | gridTime θ M < finishTime θ x d p.succ ω} = 0

lemma isHorizonFeasibleSchedule_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (M : ℕ) (tMin : Fin n → ℕ) (μ : Measure Ω) (d : Fin n → Ω → ℝ)
    (x : Fin n → ℕ) :
    IsHorizonFeasibleSchedule θ M tMin μ d x ↔
      (∀ p : Fin n, x p ∈ apptSlots M tMin p) ∧
      ∀ p : Fin n, μ.real {ω | gridTime θ M < finishTime θ x d p.succ ω} = 0 := by rfl

/-- True expected total cost (weighted waiting, provider idle, and clinic overtime) of schedule
`x : Fin n → ℕ`, expressed directly on `Scheduling.seqWaitTime`, `Scheduling.seqIdleTime`, and
`Scheduling.seqOvertime`. -/
noncomputable def expectedTotalCost {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (θ L αp αd αo : ℝ) (μ : Measure Ω) (d : Fin n → Ω → ℝ) (x : Fin n → ℕ) : ℝ :=
  ∫ ω, (∑ p : Fin n,
      (αp * Scheduling.seqWaitTime θ x (fun q ↦ d q ω) p +
       αd * Scheduling.seqIdleTime θ x (fun q ↦ d q ω) p) +
    αo * Scheduling.seqOvertime θ L x (fun q ↦ d q ω)) ∂μ

lemma expectedTotalCost_def {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (θ L αp αd αo : ℝ) (μ : Measure Ω) (d : Fin n → Ω → ℝ) (x : Fin n → ℕ) :
    expectedTotalCost θ L αp αd αo μ d x =
      ∫ ω, (∑ p : Fin n,
          (αp * Scheduling.seqWaitTime θ x (fun q ↦ d q ω) p +
           αd * Scheduling.seqIdleTime θ x (fun q ↦ d q ω) p) +
        αo * Scheduling.seqOvertime θ L x (fun q ↦ d q ω)) ∂μ := by rfl

/-- Binary assignment variables `w_{p t}` induced by a schedule `x : Fin n → ℕ`. -/
def scheduleToW {n : ℕ} (x : Fin n → ℕ) (p : Fin n) (t : ℕ) : ℝ :=
  if t = x p then 1 else 0

lemma scheduleToW_def {n : ℕ} (x : Fin n → ℕ) (p : Fin n) (t : ℕ) :
    scheduleToW x p t = if t = x p then 1 else 0 := by rfl

@[simp] lemma scheduleToW_self {n : ℕ} (x : Fin n → ℕ) (p : Fin n) :
    scheduleToW x p (x p) = 1 := by
  simp [scheduleToW]

lemma scheduleToW_of_ne {n : ℕ} (x : Fin n → ℕ) {p : Fin n} {t : ℕ} (h : t ≠ x p) :
    scheduleToW x p t = 0 := by
  simp [scheduleToW, h]

/-- State variables `z_{i f t}` induced by a schedule `x : Fin n → ℕ`:
`P(ỹ_i = θ*f) * w_{(i+1) t}` for `i < n` and `P(ỹ_n = θ*f)` at the terminal dummy slot. -/
noncomputable def scheduleToZ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (x : Fin n → ℕ) (d : Fin n → Ω → ℝ) (μ : Measure Ω)
    (i : Fin (n + 1)) (f : ℕ) (t : Option ℕ) : ℝ :=
  match t with
  | some k =>
      if h : i.1 < n then
        μ.real {ω | finishTime θ x d i ω = gridTime θ f} * scheduleToW x ⟨i.1, h⟩ k
      else 0
  | none =>
      if i.1 = n then μ.real {ω | finishTime θ x d i ω = gridTime θ f} else 0

lemma scheduleToZ_castSucc_some {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (x : Fin n → ℕ) (d : Fin n → Ω → ℝ) (μ : Measure Ω)
    (p : Fin n) (f k : ℕ) :
    scheduleToZ θ x d μ p.castSucc f (some k) =
      μ.real {ω | finishTime θ x d p.castSucc ω = gridTime θ f} * scheduleToW x p k := by
  simp [scheduleToZ, p.2]

lemma scheduleToZ_last_none {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (θ : ℝ) (x : Fin n → ℕ) (d : Fin n → Ω → ℝ) (μ : Measure Ω) (f : ℕ) :
    scheduleToZ θ x d μ (Fin.last n) f none =
      μ.real {ω | finishTime θ x d (Fin.last n) ω = gridTime θ f} := by
  simp [scheduleToZ]

end ModelM1

end Papers.arxiv_2609_27016
