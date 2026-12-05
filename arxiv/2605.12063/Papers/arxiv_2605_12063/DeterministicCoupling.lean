module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Papers.arxiv_2605_12063.DeterministicFSM

/-!
# Monotone Coupling and Padding for Deterministic FSMs

This module formalizes the monotone coupling argument in Section VII (`\label{eq:coupling}`–
`\label{eq:automata_regularity}`) of Managoli and Prabhakaran (`arXiv:2605.12063v2`) under
standard Lean axioms, together with monotone DFSM padding (`padMonotoneDFSM`).

## Main declarations
* `dpValue`, `dpValue_monotone`, `dpValue_antitone`, `sum_stateProb_mul_dpValue_eq_of_const`,
  `sum_stateProb_mul_le_of_berIntervalP0`, `sum_stateProb_mul_le_of_berIntervalP1`.
* `stepErrorProb_le_ber_of_isMonotoneDFSM_zero`, `stepErrorProb_le_ber_of_isMonotoneDFSM_one`,
  `asymptoticErrorProb_le_ber_of_isMonotoneDFSM`, `advStrategy_ext`,
  `advStrategy_singleton_eq_const`, `detectorRisk_singleton_eq_ber`,
  `detectorRisk_berInterval_le_singleton_of_isMonotoneDFSM`.
* `padMonotoneDFSM`, `isMonotoneDFSM_padMonotoneDFSM`,
  `detectorRisk_padMonotoneDFSM_singleton`.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`), Section VII
  (`\label{eq:coupling}`–`\label{eq:automata_regularity}`, lines 691–727): `dpValue`,
  `asymptoticErrorProb_le_ber_of_isMonotoneDFSM`,
  `detectorRisk_berInterval_le_singleton_of_isMonotoneDFSM`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Backward Dynamic-Programming Value Function -/

/-- Backward dynamic-programming value function `V_k(s)` for a binary DFSM `D` under `Ber(r)`
with terminal payoff `φ : Fin S → ℝ`. -/
def dpValue {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (φ : Fin S → ℝ) : ℕ → Fin S → ℝ
  | 0, s => φ s
  | k + 1, s => (1 - r) * dpValue D r φ k (D.trans s 0) + r * dpValue D r φ k (D.trans s 1)

@[simp]
theorem dpValue_zero {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (φ : Fin S → ℝ) (s : Fin S) :
    dpValue D r φ 0 s = φ s := by rfl

@[simp]
theorem dpValue_succ {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (φ : Fin S → ℝ) (k : ℕ) (s : Fin S) :
    dpValue D r φ (k + 1) s =
      (1 - r) * dpValue D r φ k (D.trans s 0) + r * dpValue D r φ k (D.trans s 1) := by rfl

/-- Monotonicity of `dpValue D r φ k` when `D` is monotone, `r ∈ [0, 1]`, and `φ` is monotone. -/
theorem dpValue_monotone {S : ℕ} {D : DFSM S (Fin 2)} (hD : IsMonotoneDFSM D)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {φ : Fin S → ℝ} (hφ : Monotone φ) :
    ∀ k : ℕ, Monotone (dpValue D r φ k)
  | 0 => hφ
  | k + 1 => fun _ _ hss' ↦ by
      have ih := dpValue_monotone hD hr0 hr1 hφ k
      simp only [dpValue_succ]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih (hD.trans_mono_state hss' 0)) (by linarith))
        (mul_le_mul_of_nonneg_left (ih (hD.trans_mono_state hss' 1)) hr0)

/-- Antitonicity of `dpValue D r φ k` when `D` is monotone, `r ∈ [0, 1]`, and `φ` is antitone. -/
theorem dpValue_antitone {S : ℕ} {D : DFSM S (Fin 2)} (hD : IsMonotoneDFSM D)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {φ : Fin S → ℝ} (hφ : Antitone φ) :
    ∀ k : ℕ, Antitone (dpValue D r φ k)
  | 0 => hφ
  | k + 1 => fun _ _ hss' ↦ by
      have ih := dpValue_antitone hD hr0 hr1 hφ k
      simp only [dpValue_succ]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih (hD.trans_mono_state hss' 0)) (by linarith))
        (mul_le_mul_of_nonneg_left (ih (hD.trans_mono_state hss' 1)) hr0)

/-- Under the stationary `Ber(r)` adversary, `∑ s, P[R_j = s] * V_{n - j}(s) = V_n(R_0)` for
every `j ≤ n`. -/
theorem sum_stateProb_mul_dpValue_eq_of_const {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ)
    {P : Set (Fin 2 → ℝ)} (hr : berDist r ∈ P) (φ : Fin S → ℝ) {n : ℕ} :
    ∀ {j : ℕ}, j ≤ n →
      (∑ s : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) j s *
        dpValue D r φ (n - j) s) = dpValue D r φ n D.init
  | 0, _ => by simp [stateProb_zero]
  | j + 1, hjn => by
      have ih := sum_stateProb_mul_dpValue_eq_of_const D r hr φ (n := n) (j := j) (by omega)
      simp_rw [stateProb_constAdvStrategy_succ, sum_mul]; rw [sum_comm]
      refine (sum_congr rfl fun s _ ↦ ?_).trans ih
      have h_inner : (∑ t : Fin S, (∑ x : Fin 2, berDist r x * D.toDetector.trans s x t) *
          dpValue D r φ (n - (j + 1)) t) = dpValue D r φ (n - j) s := by
        rw [show n - j = n - (j + 1) + 1 by omega, dpValue_succ]
        simp [Fin.sum_univ_two, berDist_apply_zero, berDist_apply_one,
          DFSM.toDetector_trans, mul_ite, add_mul, sum_add_distrib]
      rw [← h_inner, mul_sum]; exact sum_congr rfl fun t _ ↦ by ring

private lemma sum_stateProb_mul_eq_sum_trajectoryProb {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {P : Set (X → ℝ)} (A : AdvStrategy S X P) (φ : Fin S → ℝ) (n : ℕ) :
    (∑ s : Fin S, stateProb D A n s * φ s) =
      ∑ h : History S X n, trajectoryProb D A n h * φ (h.2 (Fin.last n)) := by
  simp only [stateProb_def, sum_mul]; rw [sum_comm]
  exact sum_congr rfl fun h _ ↦ by simp [ite_mul]

private lemma sum_trajectoryProb_mul_dpValue_le {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ)
    {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) (A : AdvStrategy S (Fin 2) P)
    (φ : Fin S → ℝ) {n : ℕ}
    (hstep : ∀ j : ℕ, j < n → ∀ h₀ : History S (Fin 2) j,
      (∑ x : Fin 2, A.chooseDist j h₀ x *
        dpValue D r φ (n - (j + 1)) (D.trans (h₀.2 (Fin.last j)) x)) ≤
        dpValue D r φ (n - j) (h₀.2 (Fin.last j))) :
    ∀ j : ℕ, j ≤ n →
      (∑ h : History S (Fin 2) j,
        trajectoryProb D.toDetector A j h * dpValue D r φ (n - j) (h.2 (Fin.last j))) ≤
        dpValue D r φ n D.init
  | 0, _ => by rw [← sum_stateProb_mul_eq_sum_trajectoryProb]; simp [stateProb_zero]
  | j + 1, hjn => by
      have ih := sum_trajectoryProb_mul_dpValue_le D r hP A φ hstep j (by omega)
      rw [← Equiv.sum_comp (historySuccEquiv S (Fin 2) j), Fintype.sum_prod_type]
      refine le_trans (sum_le_sum fun h₀ _ ↦ ?_) ih
      rw [Fintype.sum_prod_type]
      have h_t : ∀ x : Fin 2, (∑ t : Fin S, trajectoryProb D.toDetector A (j + 1)
          (historySuccEquiv S (Fin 2) j (h₀, (x, t))) * dpValue D r φ (n - (j + 1))
          ((historySuccEquiv S (Fin 2) j (h₀, (x, t))).2 (Fin.last (j + 1)))) =
          trajectoryProb D.toDetector A j h₀ * (A.chooseDist j h₀ x *
            dpValue D r φ (n - (j + 1)) (D.trans (h₀.2 (Fin.last j)) x)) := fun x ↦ by
        simp [historySuccEquiv_apply, trajectoryProb_historySnoc, historySnoc_snd_last,
          DFSM.toDetector_trans, mul_assoc]
      simp_rw [h_t, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hstep j (by omega) h₀)
        (trajectoryProb_nonneg D.toDetector hP A j h₀)

private lemma sum_stateProb_mul_le_of_step {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ)
    {P Q : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) (A : AdvStrategy S (Fin 2) P)
    (φ : Fin S → ℝ) (hr_mem : berDist r ∈ Q) (n : ℕ)
    (hstep : ∀ j : ℕ, j < n → ∀ h₀ : History S (Fin 2) j,
      (∑ x : Fin 2, A.chooseDist j h₀ x *
        dpValue D r φ (n - (j + 1)) (D.trans (h₀.2 (Fin.last j)) x)) ≤
        dpValue D r φ (n - j) (h₀.2 (Fin.last j))) :
    (∑ s : Fin S, stateProb D.toDetector A n s * φ s) ≤
      ∑ s : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist r) hr_mem) n s * φ s := by
  have h_lhs := sum_trajectoryProb_mul_dpValue_le D r hP A φ hstep n le_rfl
  simp only [Nat.sub_self, dpValue_zero] at h_lhs
  rw [← sum_stateProb_mul_eq_sum_trajectoryProb] at h_lhs
  have h_rhs := sum_stateProb_mul_dpValue_eq_of_const D r hr_mem φ (n := n) (j := n) le_rfl
  simp only [Nat.sub_self, dpValue_zero] at h_rhs
  exact h_lhs.trans_eq h_rhs.symm

/-- Monotone expectation coupling under `H = 0`: any strategy in `berIntervalP0 p` has at most
the expected monotone payoff of i.i.d. `Ber(p)`. -/
theorem sum_stateProb_mul_le_of_berIntervalP0 {S : ℕ} {D : DFSM S (Fin 2)} (hD : IsMonotoneDFSM D)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A0 : AdvStrategy S (Fin 2) (berIntervalP0 p))
    {φ : Fin S → ℝ} (hφ : Monotone φ) {Q0 : Set (Fin 2 → ℝ)} (hp_mem : berDist p ∈ Q0) (n : ℕ) :
    (∑ s : Fin S, stateProb D.toDetector A0 n s * φ s) ≤
      ∑ s : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist p) hp_mem) n s * φ s := by
  refine sum_stateProb_mul_le_of_step D p (isHypothesisSet_berIntervalP0 hp0 hp1).subset_probSimplex
    A0 φ hp_mem n fun j hj h₀ ↦ ?_
  rcases show A0.chooseDist j h₀ ∈ berDist '' Set.Icc 0 p from
      berIntervalP0_def p ▸ A0.chooseDist_mem j h₀ with ⟨θ, hθ, hθ_eq⟩
  rw [← hθ_eq, Fin.sum_univ_two, berDist_apply_zero, berDist_apply_one,
    show n - j = n - (j + 1) + 1 by omega, dpValue_succ]
  have hmono :=
    dpValue_monotone hD hp0 hp1 hφ (n - (j + 1)) (hD.trans_mono_input (h₀.2 (Fin.last j)))
  nlinarith [hθ.2]

/-- Antitone expectation coupling under `H = 1`: any strategy in `berIntervalP1 q` has at most
the expected antitone payoff of i.i.d. `Ber(q)`. -/
theorem sum_stateProb_mul_le_of_berIntervalP1 {S : ℕ} {D : DFSM S (Fin 2)} (hD : IsMonotoneDFSM D)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (A1 : AdvStrategy S (Fin 2) (berIntervalP1 q))
    {φ : Fin S → ℝ} (hφ : Antitone φ) {Q1 : Set (Fin 2 → ℝ)} (hq_mem : berDist q ∈ Q1) (n : ℕ) :
    (∑ s : Fin S, stateProb D.toDetector A1 n s * φ s) ≤
      ∑ s : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist q) hq_mem) n s * φ s := by
  refine sum_stateProb_mul_le_of_step D q (isHypothesisSet_berIntervalP1 hq0 hq1).subset_probSimplex
    A1 φ hq_mem n fun j hj h₀ ↦ ?_
  rcases show A1.chooseDist j h₀ ∈ berDist '' Set.Icc q 1 from
      berIntervalP1_def q ▸ A1.chooseDist_mem j h₀ with ⟨θ, hθ, hθ_eq⟩
  rw [← hθ_eq, Fin.sum_univ_two, berDist_apply_zero, berDist_apply_one,
    show n - j = n - (j + 1) + 1 by omega, dpValue_succ]
  have hanti :=
    dpValue_antitone hD hq0 hq1 hφ (n - (j + 1)) (hD.trans_mono_input (h₀.2 (Fin.last j)))
  nlinarith [hθ.1]

/-! ### Section 2: Coupling Theorems for Error Probabilities and Detector Risk -/

private lemma stepErrorProb_eq_sum_mul {S : ℕ} {X : Type*} [Fintype X] (D : DFSM S X)
    {P : Set (X → ℝ)} (A : AdvStrategy S X P) (hyp : Fin 2) (n : ℕ) :
    stepErrorProb D.toDetector A hyp n =
      ∑ s : Fin S, stateProb D.toDetector A n s * (if D.decide s ≠ hyp then (1 : ℝ) else 0) := by
  rw [stepErrorProb_def]
  exact sum_congr rfl fun s _ ↦ by simp only [DFSM.toDetector_decide]; split_ifs <;> simp

private lemma stateProb_constAdvStrategy_congr {S : ℕ} {X : Type*} [Fintype X] (D : Detector S X)
    {P Q : Set (X → ℝ)} {p : X → ℝ} (hp : p ∈ P) (hq : p ∈ Q) (n : ℕ) (s : Fin S) :
    stateProb D (constAdvStrategy S p hp) n s = stateProb D (constAdvStrategy S p hq) n s := by
  have htraj : ∀ m (h : History S X m),
      trajectoryProb D (constAdvStrategy S p hp) m h =
        trajectoryProb D (constAdvStrategy S p hq) m h := by
    intro m; induction m with
    | zero => intro h; rw [trajectoryProb_zero, trajectoryProb_zero]
    | succ m ih =>
        intro h; rw [trajectoryProb_succ, trajectoryProb_succ, ih (historyInit h),
          constAdvStrategy_chooseDist, constAdvStrategy_chooseDist]
  simp only [stateProb_def, htraj]

/-- Step-`n` `H = 0` error probability of a monotone DFSM against any `A0` on `berIntervalP0 p`
is bounded above by that of i.i.d. `Ber(p)`. -/
theorem stepErrorProb_le_ber_of_isMonotoneDFSM_zero {S : ℕ} {D : DFSM S (Fin 2)}
    (hD : IsMonotoneDFSM D) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A0 : AdvStrategy S (Fin 2) (berIntervalP0 p)) {Q0 : Set (Fin 2 → ℝ)}
    (hp_mem : berDist p ∈ Q0) (n : ℕ) :
    stepErrorProb D.toDetector A0 0 n ≤
      stepErrorProb D.toDetector (constAdvStrategy S (berDist p) hp_mem) 0 n := by
  have hφ0 : Monotone fun s : Fin S ↦ if D.decide s ≠ 0 then (1 : ℝ) else 0 := fun s s' hss' ↦ by
    by_cases h0 : D.decide s = 0
    · simp [h0]; split_ifs <;> norm_num
    · have h1 : D.decide s' ≠ 0 := fun h ↦ h0 <| Fin.ext <| by
        have := hD.decide_mono hss'; have := congrArg Fin.val h; simp at *; omega
      simp [h0, h1]
  rw [stepErrorProb_eq_sum_mul, stepErrorProb_eq_sum_mul]
  exact sum_stateProb_mul_le_of_berIntervalP0 hD hp0 hp1 A0 hφ0 hp_mem n

/-- Step-`n` `H = 1` error probability of a monotone DFSM against any `A1` on `berIntervalP1 q`
is bounded above by that of i.i.d. `Ber(q)`. -/
theorem stepErrorProb_le_ber_of_isMonotoneDFSM_one {S : ℕ} {D : DFSM S (Fin 2)}
    (hD : IsMonotoneDFSM D) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (A1 : AdvStrategy S (Fin 2) (berIntervalP1 q)) {Q1 : Set (Fin 2 → ℝ)}
    (hq_mem : berDist q ∈ Q1) (n : ℕ) :
    stepErrorProb D.toDetector A1 1 n ≤
      stepErrorProb D.toDetector (constAdvStrategy S (berDist q) hq_mem) 1 n := by
  have hφ1 : Antitone fun s : Fin S ↦ if D.decide s ≠ 1 then (1 : ℝ) else 0 := fun s s' hss' ↦ by
    by_cases h1 : D.decide s' = 1
    · simp [h1]; split_ifs <;> norm_num
    · have h0 : D.decide s ≠ 1 := fun h ↦ h1 <| Fin.ext <| by
        have := hD.decide_mono hss'; have := (D.decide s').2; have := congrArg Fin.val h
        simp at *; omega
      simp [h0, h1]
  rw [stepErrorProb_eq_sum_mul, stepErrorProb_eq_sum_mul]
  exact sum_stateProb_mul_le_of_berIntervalP1 hD hq0 hq1 A1 hφ1 hq_mem n

private lemma branchAsymptoticError_le_ber_aux {S : ℕ} (D : DFSM S (Fin 2))
    {P Q : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) (A : AdvStrategy S (Fin 2) P)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr_mem : berDist r ∈ Q) (hyp : Fin 2)
    (hstep : ∀ i, stepErrorProb D.toDetector A hyp i ≤
      stepErrorProb D.toDetector (constAdvStrategy S (berDist r) (Set.mem_singleton _)) hyp i) :
    branchAsymptoticError D.toDetector A hyp ≤
      branchAsymptoticError D.toDetector (constAdvStrategy S (berDist r) hr_mem) hyp := by
  rw [branchAsymptoticError_def, branchAsymptoticError_def]
  have hcongr :
      (fun n ↦ cesaroErrorProb D.toDetector (constAdvStrategy S (berDist r) hr_mem) hyp n) =
        fun n ↦ cesaroErrorProb D.toDetector
          (constAdvStrategy S (berDist r) (Set.mem_singleton _)) hyp n := by
    ext n; simp only [cesaroErrorProb_def, stepErrorProb_def,
      stateProb_constAdvStrategy_congr D.toDetector hr_mem (Set.mem_singleton _)]
  rw [hcongr]
  refine limsup_le_limsup (Filter.Eventually.of_forall fun n ↦ ?_)
    (isCoboundedUnder_le_cesaroErrorProb D.toDetector hP A hyp)
    (isBoundedUnder_le_cesaroErrorProb D.toDetector
      (isHypothesisSet_singleton_berDist hr0 hr1).subset_probSimplex
      (constAdvStrategy S (berDist r) (Set.mem_singleton _)) hyp)
  rw [cesaroErrorProb_def, cesaroErrorProb_def]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hstep i) (by positivity)

/-- Asymptotic error probability of a monotone DFSM against any `(A₀, A₁)` on
`(berIntervalP0 p, berIntervalP1 q)` is bounded above by the i.i.d. `(Ber(p), Ber(q))` value. -/
theorem asymptoticErrorProb_le_ber_of_isMonotoneDFSM {S : ℕ} {D : DFSM S (Fin 2)}
    (hD : IsMonotoneDFSM D) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (A0 : AdvStrategy S (Fin 2) (berIntervalP0 p))
    (A1 : AdvStrategy S (Fin 2) (berIntervalP1 q))
    {Q0 Q1 : Set (Fin 2 → ℝ)} (hp_mem : berDist p ∈ Q0) (hq_mem : berDist q ∈ Q1) :
    asymptoticErrorProb D.toDetector A0 A1 ≤
      asymptoticErrorProb D.toDetector
        (constAdvStrategy S (berDist p) hp_mem) (constAdvStrategy S (berDist q) hq_mem) := by
  rw [asymptoticErrorProb_def, asymptoticErrorProb_def]
  exact max_le_max
    (branchAsymptoticError_le_ber_aux D (isHypothesisSet_berIntervalP0 hp0 hp1).subset_probSimplex
      A0 hp0 hp1 hp_mem 0 fun i ↦
        stepErrorProb_le_ber_of_isMonotoneDFSM_zero hD hp0 hp1 A0 (Set.mem_singleton _) i)
    (branchAsymptoticError_le_ber_aux D (isHypothesisSet_berIntervalP1 hq0 hq1).subset_probSimplex
      A1 hq0 hq1 hq_mem 1 fun i ↦
        stepErrorProb_le_ber_of_isMonotoneDFSM_one hD hq0 hq1 A1 (Set.mem_singleton _) i)

/-- Extensionality for `AdvStrategy`: two strategies with identical `chooseDist` maps are equal. -/
theorem advStrategy_ext {S : ℕ} {X : Type*} {P : Set (X → ℝ)} {A B : AdvStrategy S X P}
    (h : ∀ n h₀, A.chooseDist n h₀ = B.chooseDist n h₀) : A = B := by
  rcases A with ⟨f, hf⟩; rcases B with ⟨g, hg⟩
  have hfg : f = g := funext fun n ↦ funext fun h₀ ↦ h n h₀
  subst hfg; rfl

/-- Every adversarial strategy over a singleton `{p₀}` coincides with the stationary strategy
`constAdvStrategy S p₀ (Set.mem_singleton p₀)`. -/
theorem advStrategy_singleton_eq_const {S : ℕ} {X : Type*} {p₀ : X → ℝ}
    (A : AdvStrategy S X ({p₀} : Set (X → ℝ))) :
    A = constAdvStrategy S p₀ (Set.mem_singleton p₀) :=
  advStrategy_ext fun n h₀ ↦ by
    rw [constAdvStrategy_chooseDist]; exact Set.mem_singleton_iff.mp (A.chooseDist_mem n h₀)

/-- For singleton Bernoulli hypotheses `{berDist p}` and `{berDist q}`, the detector risk equals
the asymptotic error probability against the unique stationary strategies. -/
theorem detectorRisk_singleton_eq_ber {S : ℕ} (D : DFSM S (Fin 2)) (p q : ℝ) :
    detectorRisk D.toDetector ({berDist p} : Set (Fin 2 → ℝ)) {berDist q} =
      asymptoticErrorProb D.toDetector
        (constAdvStrategy S (berDist p) (Set.mem_singleton _))
        (constAdvStrategy S (berDist q) (Set.mem_singleton _)) := by
  rw [detectorRisk_def]
  have hset :
      {r : ℝ | ∃ (A0 : AdvStrategy S (Fin 2) {berDist p}) (A1 : AdvStrategy S (Fin 2) {berDist q}),
        r = asymptoticErrorProb D.toDetector A0 A1} =
        {asymptoticErrorProb D.toDetector (constAdvStrategy S (berDist p) (Set.mem_singleton _))
          (constAdvStrategy S (berDist q) (Set.mem_singleton _))} := by
    ext r; constructor
    · rintro ⟨A0, A1, rfl⟩
      rw [advStrategy_singleton_eq_const A0, advStrategy_singleton_eq_const A1]; rfl
    · rintro rfl; exact ⟨_, _, rfl⟩
  rw [hset, csSup_singleton]

/-- For a monotone DFSM `D`, the composite Bernoulli interval risk over
`(berIntervalP0 p, berIntervalP1 q)` is bounded above by the singleton risk at `(p, q)`. -/
theorem detectorRisk_berInterval_le_singleton_of_isMonotoneDFSM {S : ℕ} {D : DFSM S (Fin 2)}
    (hD : IsMonotoneDFSM D) {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    detectorRisk D.toDetector (berIntervalP0 p) (berIntervalP1 q) ≤
      detectorRisk D.toDetector ({berDist p} : Set (Fin 2 → ℝ)) {berDist q} := by
  refine detectorRisk_le D.toDetector ⟨berDist p, berDist_mem_berIntervalP0 hp0⟩
    ⟨berDist q, berDist_mem_berIntervalP1 hq1⟩ fun A0 A1 ↦ ?_
  rw [detectorRisk_singleton_eq_ber]
  exact asymptoticErrorProb_le_ber_of_isMonotoneDFSM hD hp0 hp1 hq0 hq1 A0 A1
    (Set.mem_singleton _) (Set.mem_singleton _)

/-! ### Section 3: Monotone Padding for DFSMs -/

/-- Pad a binary `S₀`-state DFSM `D` to `S ≥ S₀` states by making extra states `s ≥ S₀`
self-absorbing with decision `1`, preserving monotonicity. -/
def padMonotoneDFSM {S₀ S : ℕ} (hS : S₀ ≤ S) (D : DFSM S₀ (Fin 2)) : DFSM S (Fin 2) where
  trans s x := if hs : s.1 < S₀ then Fin.castLE hS (D.trans ⟨s.1, hs⟩ x) else s
  decide s := if hs : s.1 < S₀ then D.decide ⟨s.1, hs⟩ else 1
  init := Fin.castLE hS D.init

@[simp] theorem padMonotoneDFSM_trans {S₀ S : ℕ} (hS : S₀ ≤ S) (D : DFSM S₀ (Fin 2))
    (s : Fin S) (x : Fin 2) :
    (padMonotoneDFSM hS D).trans s x =
      if hs : s.1 < S₀ then Fin.castLE hS (D.trans ⟨s.1, hs⟩ x) else s := by rfl

@[simp] theorem padMonotoneDFSM_decide {S₀ S : ℕ} (hS : S₀ ≤ S) (D : DFSM S₀ (Fin 2))
    (s : Fin S) :
    (padMonotoneDFSM hS D).decide s = if hs : s.1 < S₀ then D.decide ⟨s.1, hs⟩ else 1 := by rfl

@[simp] theorem padMonotoneDFSM_init {S₀ S : ℕ} (hS : S₀ ≤ S) (D : DFSM S₀ (Fin 2)) :
    (padMonotoneDFSM hS D).init = Fin.castLE hS D.init := by rfl

/-- Padding via `padMonotoneDFSM` preserves the `IsMonotoneDFSM` regularity property. -/
theorem isMonotoneDFSM_padMonotoneDFSM {S₀ S : ℕ} (hS : S₀ ≤ S) {D : DFSM S₀ (Fin 2)}
    (hD : IsMonotoneDFSM D) : IsMonotoneDFSM (padMonotoneDFSM hS D) where
  trans_mono_state {s s'} hss' x := by
    simp only [padMonotoneDFSM_trans]
    split_ifs with hs hs' hs'
    · exact hD.trans_mono_state hss' x
    · exact Fin.le_def.mpr (le_of_lt (lt_of_lt_of_le (D.trans ⟨s.1, hs⟩ x).2
        (not_lt.mp (show ¬ s'.1 < S₀ from hs'))))
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hss') hs') hs
    · exact hss'
  trans_mono_input s := by
    simp only [padMonotoneDFSM_trans]
    split_ifs with hs
    · exact hD.trans_mono_input ⟨s.1, hs⟩
    · exact le_rfl
  decide_mono {s s'} hss' := by
    simp only [padMonotoneDFSM_decide]
    split_ifs with hs hs' hs'
    · exact hD.decide_mono hss'
    · exact Fin.is_le _
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hss') hs') hs
    · exact le_rfl

private lemma not_lt_of_not_mem_map_castLE {S₀ S : ℕ} (hS : S₀ ≤ S) {u : Fin S}
    (hu : u ∉ Finset.univ.map (Fin.castLEEmb hS)) : ¬ u.1 < S₀ :=
  fun hlt ↦ hu (Finset.mem_map.mpr ⟨⟨u.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)

private lemma stateProb_padMonotoneDFSM_const {S₀ S : ℕ} (hS : S₀ ≤ S) (D : DFSM S₀ (Fin 2))
    {P : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ} (hp : p ∈ P) :
    ∀ n : ℕ,
      (∀ s : Fin S₀,
        stateProb (padMonotoneDFSM hS D).toDetector (constAdvStrategy S p hp) n (Fin.castLE hS s) =
          stateProb D.toDetector (constAdvStrategy S₀ p hp) n s) ∧
      (∀ s' : Fin S, ¬ s'.1 < S₀ →
        stateProb (padMonotoneDFSM hS D).toDetector (constAdvStrategy S p hp) n s' = 0)
  | 0 => by
      refine ⟨fun s ↦ ?_, fun s' hs' ↦ ?_⟩
      · simp only [stateProb_zero, DFSM.toDetector_init, padMonotoneDFSM_init,
          (Fin.castLE_injective hS).eq_iff]
      · simp only [stateProb_zero, DFSM.toDetector_init, padMonotoneDFSM_init]
        have hne : s' ≠ Fin.castLE hS D.init := fun h ↦ hs' (congrArg Fin.val h ▸ D.init.2)
        simp [hne]
  | n + 1 => by
      have ih := stateProb_padMonotoneDFSM_const hS D hp n
      refine ⟨fun t ↦ ?_, fun s' hs' ↦ ?_⟩
      · rw [stateProb_constAdvStrategy_succ, stateProb_constAdvStrategy_succ]
        have hzero : ∀ u ∈ (Finset.univ : Finset (Fin S)),
            u ∉ Finset.univ.map (Fin.castLEEmb hS) →
            stateProb (padMonotoneDFSM hS D).toDetector (constAdvStrategy S p hp) n u *
              (∑ x : Fin 2, p x * (padMonotoneDFSM hS D).toDetector.trans u x (Fin.castLE hS t)) =
              0 := fun u _ hu ↦ by rw [ih.2 u (not_lt_of_not_mem_map_castLE hS hu), zero_mul]
        rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
        refine sum_congr rfl fun s _ ↦ ?_
        simp only [Fin.castLEEmb_apply]; rw [ih.1 s]; congr 1
        exact sum_congr rfl fun x _ ↦ by
          simp only [DFSM.toDetector_trans, padMonotoneDFSM_trans, Fin.val_castLE, Fin.is_lt,
            ↓reduceDIte, (Fin.castLE_injective hS).eq_iff]
      · rw [stateProb_constAdvStrategy_succ]
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        by_cases hu : u.1 < S₀
        · have hzero : ∀ x : Fin 2, (padMonotoneDFSM hS D).toDetector.trans u x s' = 0 := by
            intro x; simp only [DFSM.toDetector_trans, padMonotoneDFSM_trans, hu, ↓reduceDIte]
            have hne : Fin.castLE hS (D.trans ⟨u.1, hu⟩ x) ≠ s' :=
              fun h ↦ hs' (congrArg Fin.val h ▸ (D.trans ⟨u.1, hu⟩ x).2)
            simp [hne]
          simp_rw [hzero]; simp
        · rw [ih.2 u hu, zero_mul]

private lemma stepErrorProb_padMonotoneDFSM_const {S₀ S : ℕ} (hS : S₀ ≤ S) (D : DFSM S₀ (Fin 2))
    {P : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ} (hp : p ∈ P) (hyp : Fin 2) (n : ℕ) :
    stepErrorProb (padMonotoneDFSM hS D).toDetector (constAdvStrategy S p hp) hyp n =
      stepErrorProb D.toDetector (constAdvStrategy S₀ p hp) hyp n := by
  rw [stepErrorProb_def, stepErrorProb_def]
  have hzero : ∀ u ∈ (Finset.univ : Finset (Fin S)), u ∉ Finset.univ.map (Fin.castLEEmb hS) →
      (if (padMonotoneDFSM hS D).toDetector.decide u ≠ hyp then
        stateProb (padMonotoneDFSM hS D).toDetector (constAdvStrategy S p hp) n u else 0) = 0 := by
    intro u _ hu
    rw [(stateProb_padMonotoneDFSM_const hS D hp n).2 u (not_lt_of_not_mem_map_castLE hS hu)]
    split_ifs <;> rfl
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_map]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [Fin.castLEEmb_apply, DFSM.toDetector_decide, padMonotoneDFSM_decide, Fin.val_castLE,
    Fin.is_lt, ↓reduceDIte]
  rw [(stateProb_padMonotoneDFSM_const hS D hp n).1 s]

/-- Padding a DFSM via `padMonotoneDFSM` preserves the exact singleton Bernoulli detector risk. -/
theorem detectorRisk_padMonotoneDFSM_singleton {S₀ S : ℕ} (hS : S₀ ≤ S)
    (D : DFSM S₀ (Fin 2)) (p q : ℝ) :
    detectorRisk (padMonotoneDFSM hS D).toDetector ({berDist p} : Set (Fin 2 → ℝ)) {berDist q} =
      detectorRisk D.toDetector ({berDist p} : Set (Fin 2 → ℝ)) {berDist q} := by
  rw [detectorRisk_singleton_eq_ber, detectorRisk_singleton_eq_ber]
  simp only [asymptoticErrorProb_def, branchAsymptoticError_def, cesaroErrorProb_def,
    stepErrorProb_padMonotoneDFSM_const]

end Papers.arxiv_2605_12063

end
