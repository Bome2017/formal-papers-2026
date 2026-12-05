module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Ola Svensson, Morteza Zadimoghaddam, "A General Framework for
   Dynamic Consistent Submodular Maximization", arXiv:2606.04946,
   https://arxiv.org/abs/2606.04946. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2606_04946.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Scheduling (`Random-Scheduling`, Section 3 & Remark 3.1)

Formalization of `Random-Scheduling` (Section 3, `Remark 3.1`, and `Lemma 3.2` / `lem:schedule`)
from *A General Framework for Dynamic Consistent Submodular Maximization* (`arXiv:2606.04946`).

## Main definitions

* `ScheduleParams`: exact integer parameters for `ℓ + 1` halving robustness levels
  `d_i = 2^{ℓ - i} d_ℓ` and transition window widths `w_i = 2^{ℓ - i} w_ℓ`.
* `ScheduleParams.baseStart`: recursive binary-tree transition start times in `[0, d_0)`, matching
  `Random-Scheduling` line 9 (`t + ε' d_{i-1}` and `t + (ε' d_{i-1} + Δ_{i-1}) / 2`).
* `isTransStart`, `inLevelWindow`, `isInTransWindow`, `isNonTrans`, `lastTransBefore`,
  and `randomSchedulingPMF` (periodic cyclic shift per `Remark 3.1`).
* `matroidScheduleParams`: exact `ScheduleParams` instantiation for `ConsistentMatroid`.

## Main results

* `schedule_windows_disjoint`, `schedule_window_intervals_disjoint`: `Lemma 3.2 (i)`.
* `schedule_last_transition_dist`, `lastTransBefore_ancestor_eq`: `Lemma 3.2 (ii)` and ancestor
  consistency across robustness levels.
* `schedule_transition_fraction`, `schedule_nontransition_prob`: `Lemma 3.2 (iii)` and the
  marginal non-transition probability `1 - effEps ≥ 1 - ε` for every time `t`.
-/

public section

namespace Papers.arxiv_2606_04946

open scoped ENNReal

section ScheduleDefinitions

/-- Exact integer parameters for `Random-Scheduling` (Section 3): `maxLevel + 1` robustness levels
`d_i = 2^{maxLevel - i} * baseRobust` with transition window widths
`w_i = 2^{maxLevel - i} * baseWindow` and effective transition fraction
`(maxLevel + 1) * baseWindow / baseRobust < 1`. -/
@[ext] structure ScheduleParams where
  /-- Top level index `ℓ` (there are `ℓ + 1` robustness levels `0, ..., ℓ`). -/
  maxLevel : ℕ
  /-- Target robustness parameter `d_ℓ` at level `ℓ`. -/
  baseRobust : ℕ
  /-- Transition window length `w_ℓ = ε' · d_ℓ` at level `ℓ`. -/
  baseWindow : ℕ
  /-- Finest-level transition window has positive integer length. -/
  baseWindow_pos : 0 < baseWindow
  /-- Total fraction of transition times `(ℓ + 1) * w_ℓ / d_ℓ` is strictly less than `1`. -/
  totalWindow_lt : (maxLevel + 1) * baseWindow < baseRobust

namespace ScheduleParams

/-- Robustness parameter `d_i = 2^{ℓ - i} d_ℓ` at level `i`. -/
@[expose] def d (P : ScheduleParams) (i : ℕ) : ℕ :=
  2 ^ (P.maxLevel - i) * P.baseRobust

/-- Transition window length `w_i = ε' d_i = 2^{ℓ - i} w_ℓ` at level `i`. -/
@[expose] def winLen (P : ScheduleParams) (i : ℕ) : ℕ :=
  2 ^ (P.maxLevel - i) * P.baseWindow

/-- Block length `Δ_i = (1 - i ε') d_i = 2^{ℓ - i} (d_ℓ - i w_ℓ)` at level `i`. -/
@[expose] def delta (P : ScheduleParams) (i : ℕ) : ℕ :=
  2 ^ (P.maxLevel - i) * (P.baseRobust - i * P.baseWindow)

/-- Period length `d_0 = 2^ℓ d_ℓ` of the deterministic base schedule. -/
@[expose] def period (P : ScheduleParams) : ℕ := P.d 0

/-- Effective transition fraction `ε_sched = (ℓ + 1) * w_ℓ / d_ℓ ∈ (0, 1)`. -/
@[expose] noncomputable def effEps (P : ScheduleParams) : ℝ :=
  (((P.maxLevel + 1) * P.baseWindow : ℕ) : ℝ) / (P.baseRobust : ℝ)

theorem baseRobust_pos (P : ScheduleParams) : 0 < P.baseRobust := by
  have h1 : 0 < (P.maxLevel + 1) * P.baseWindow :=
    Nat.mul_pos (Nat.succ_pos _) P.baseWindow_pos
  exact lt_trans h1 P.totalWindow_lt

theorem period_pos (P : ScheduleParams) : 0 < P.period :=
  Nat.mul_pos (pow_pos (by norm_num) _) P.baseRobust_pos

theorem d_pos (P : ScheduleParams) (i : ℕ) : 0 < P.d i :=
  Nat.mul_pos (pow_pos (by norm_num) _) P.baseRobust_pos

theorem winLen_pos (P : ScheduleParams) (i : ℕ) : 0 < P.winLen i :=
  Nat.mul_pos (pow_pos (by norm_num) _) P.baseWindow_pos

theorem delta_le_d (P : ScheduleParams) (i : ℕ) : P.delta i ≤ P.d i :=
  Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem winLen_lt_delta (P : ScheduleParams) {i : ℕ} (hi : i ≤ P.maxLevel) :
    P.winLen i < P.delta i := by
  simp only [winLen, delta]
  apply Nat.mul_lt_mul_of_pos_left _ (pow_pos (by norm_num) _)
  have hmul : (i + 1) * P.baseWindow ≤ (P.maxLevel + 1) * P.baseWindow :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hi 1)
  have hlt : (i + 1) * P.baseWindow < P.baseRobust := lt_of_le_of_lt hmul P.totalWindow_lt
  rw [Nat.add_mul, one_mul] at hlt
  omega

theorem d_eq_two_mul_succ (P : ScheduleParams) {i : ℕ} (hi : i < P.maxLevel) :
    P.d i = 2 * P.d (i + 1) := by
  simp only [d]
  have hsub : P.maxLevel - i = (P.maxLevel - (i + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

theorem winLen_eq_two_mul_succ (P : ScheduleParams) {i : ℕ} (hi : i < P.maxLevel) :
    P.winLen i = 2 * P.winLen (i + 1) := by
  simp only [winLen]
  have hsub : P.maxLevel - i = (P.maxLevel - (i + 1)) + 1 := by omega
  rw [hsub, pow_succ]
  ring

theorem delta_sub_winLen (P : ScheduleParams) {i : ℕ} (hi : i < P.maxLevel) :
    P.delta i = P.winLen i + 2 * P.delta (i + 1) := by
  simp only [delta, winLen]
  have hsub : P.maxLevel - i = (P.maxLevel - (i + 1)) + 1 := by omega
  have hlt : (i + 1) * P.baseWindow < P.baseRobust :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) P.totalWindow_lt
  rw [hsub, pow_succ]
  have h1 : P.baseRobust - i * P.baseWindow =
      P.baseWindow + (P.baseRobust - (i + 1) * P.baseWindow) := by
    rw [Nat.add_mul, one_mul] at hlt ⊢
    omega
  rw [h1]
  ring

theorem delta_zero (P : ScheduleParams) : P.delta 0 = P.period := by
  simp [delta, period, d]

theorem d_maxLevel (P : ScheduleParams) : P.d P.maxLevel = P.baseRobust := by
  simp [d]

theorem winLen_maxLevel (P : ScheduleParams) : P.winLen P.maxLevel = P.baseWindow := by
  simp [winLen]

theorem d_div_winLen_of_baseWindow_one (P : ScheduleParams) (hbw : P.baseWindow = 1) (i : ℕ) :
    (P.d i : ℝ) / (P.winLen i : ℝ) = (P.baseRobust : ℝ) := by
  simp only [d, winLen, hbw, mul_one]
  have hpow : ((2 : ℝ) ^ (P.maxLevel - i)) ≠ 0 := by positivity
  push_cast
  field_simp [hpow]

theorem d_zero_of_maxLevel_zero {P : ScheduleParams} (h0 : P.maxLevel = 0) :
    P.d 0 = P.baseRobust := by
  simp [d, h0]

theorem winLen_zero_of_maxLevel_zero {P : ScheduleParams} (h0 : P.maxLevel = 0) :
    P.winLen 0 = P.baseWindow := by
  simp [winLen, h0]

theorem period_eq_baseRobust_of_maxLevel_zero {P : ScheduleParams} (h0 : P.maxLevel = 0) :
    P.period = P.baseRobust := by
  simp [period, d, h0]

theorem effEps_eq_of_maxLevel_zero {P : ScheduleParams} (h0 : P.maxLevel = 0) :
    P.effEps = (P.baseWindow : ℝ) / (P.baseRobust : ℝ) := by
  simp [effEps, h0]

theorem effEps_pos (P : ScheduleParams) : 0 < P.effEps := by
  unfold effEps
  apply div_pos
  · exact_mod_cast Nat.mul_pos (Nat.succ_pos _) P.baseWindow_pos
  · exact_mod_cast P.baseRobust_pos

theorem effEps_lt_one (P : ScheduleParams) : P.effEps < 1 := by
  unfold effEps
  rw [div_lt_one (by exact_mod_cast P.baseRobust_pos)]
  exact_mod_cast P.totalWindow_lt

/-- The `j`-th unshifted transition start time at level `i` within `[0, d_0)` (`j < 2 ^ i`),
matching `Random-Scheduling` line 9 (`t + ε' d_{i-1}` and `t + (ε' d_{i-1} + Δ_{i-1}) / 2`). -/
@[expose] def baseStart (P : ScheduleParams) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, j =>
    let parent := P.baseStart i (j / 2)
    if j % 2 = 0 then
      parent + P.winLen i
    else
      parent + P.winLen i + P.delta (i + 1)

theorem baseStart_zero (P : ScheduleParams) (j : ℕ) : P.baseStart 0 j = 0 := by
  simp [baseStart]

theorem baseStart_succ_even (P : ScheduleParams) (i j : ℕ) :
    P.baseStart (i + 1) (2 * j) = P.baseStart i j + P.winLen i := by
  simp [baseStart]

theorem baseStart_succ_odd (P : ScheduleParams) (i j : ℕ) :
    P.baseStart (i + 1) (2 * j + 1) = P.baseStart i j + P.winLen i + P.delta (i + 1) := by
  have hdiv : (2 * j + 1) / 2 = j := by omega
  have hmod : (2 * j + 1) % 2 = 1 := by omega
  simp [baseStart, hdiv, hmod]

theorem baseStart_succ_of_mod_zero (P : ScheduleParams) (i j : ℕ) (h : j % 2 = 0) :
    P.baseStart (i + 1) j = P.baseStart i (j / 2) + P.winLen i := by
  simp [baseStart, h]

theorem baseStart_succ_pos_of_mod_one (P : ScheduleParams) (i j : ℕ) (h : j % 2 = 1) :
    1 ≤ P.baseStart (i + 1) j := by
  have hw := P.winLen_pos i
  simp only [baseStart, h, one_ne_zero, ↓reduceIte]
  omega

/-- Exact match with `Random-Scheduling` line 9: the second child start is
`parent + (winLen i + delta i) / 2`. -/
theorem baseStart_succ_odd_eq_midpoint (P : ScheduleParams) {i : ℕ} (hi : i < P.maxLevel)
    (j : ℕ) :
    P.baseStart (i + 1) (2 * j + 1) = P.baseStart i j + (P.winLen i + P.delta i) / 2 := by
  rw [P.baseStart_succ_odd, P.delta_sub_winLen hi]
  omega

/-- Every block `[baseStart i j, baseStart i j + delta i)` lies inside `[0, period)`. -/
theorem baseStart_add_delta_le_period (P : ScheduleParams) :
    ∀ (i : ℕ), i ≤ P.maxLevel → ∀ j < 2 ^ i, P.baseStart i j + P.delta i ≤ P.period
  | 0, _, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp [baseStart, delta_zero]
  | i + 1, hi, j, hj => by
    have hi' : i < P.maxLevel := by omega
    have hj' : j / 2 < 2 ^ i := by
      rw [pow_succ] at hj
      omega
    have ih := P.baseStart_add_delta_le_period i (le_of_lt hi') (j / 2) hj'
    have hsplit := P.delta_sub_winLen hi'
    simp only [baseStart]
    split_ifs <;> omega

/-- Consecutive blocks at level `i` are strictly ordered and non-overlapping. -/
theorem baseStart_add_delta_le_of_lt (P : ScheduleParams) :
    ∀ (i : ℕ), i ≤ P.maxLevel → ∀ {j₁ j₂ : ℕ}, j₁ < j₂ → j₂ < 2 ^ i →
      P.baseStart i j₁ + P.delta i ≤ P.baseStart i j₂
  | 0, _, j₁, j₂, h12, h2 => by omega
  | i + 1, hi, j₁, j₂, h12, h2 => by
    have hi' : i < P.maxLevel := by omega
    have hsplit := P.delta_sub_winLen hi'
    have h2' : j₂ / 2 < 2 ^ i := by
      rw [pow_succ] at h2
      omega
    by_cases hdiv : j₁ / 2 = j₂ / 2
    · have hm1 : j₁ % 2 = 0 := by omega
      have hm2 : j₂ % 2 = 1 := by omega
      simp only [baseStart, hdiv, hm1, hm2, ↓reduceIte, one_ne_zero]
      omega
    · have hlt : j₁ / 2 < j₂ / 2 := by omega
      have ih := P.baseStart_add_delta_le_of_lt i (le_of_lt hi') hlt h2'
      simp only [baseStart]
      split_ifs <;> omega

/-- Every level-`(i + 1)` block is strictly nested inside its parent level-`i` block. -/
theorem baseStart_parent_bounds (P : ScheduleParams) {i : ℕ} (hi : i < P.maxLevel) (j : ℕ) :
    P.baseStart i (j / 2) + P.winLen i ≤ P.baseStart (i + 1) j ∧
      P.baseStart (i + 1) j + P.delta (i + 1) ≤ P.baseStart i (j / 2) + P.delta i := by
  have hsplit := P.delta_sub_winLen hi
  simp only [baseStart]
  split_ifs <;> omega

/-- Unshifted window predicate at level `i` for residue `r < period`. -/
@[expose] def inBaseWindow (P : ScheduleParams) (i r : ℕ) : Prop :=
  i ≤ P.maxLevel ∧ ∃ j < 2 ^ i, P.baseStart i j ≤ r ∧ r < P.baseStart i j + P.winLen i

/-- Whether residue `r` falls inside any transition window in `[0, period)`. -/
@[expose] def isBaseTrans (P : ScheduleParams) (r : ℕ) : Prop :=
  ∃ i ≤ P.maxLevel, P.inBaseWindow i r

instance instDecidableInBaseWindow (P : ScheduleParams) (i r : ℕ) :
    Decidable (P.inBaseWindow i r) :=
  decidable_of_iff
    (i ≤ P.maxLevel ∧ ∃ j < 2 ^ i, P.baseStart i j ≤ r ∧ r < P.baseStart i j + P.winLen i)
    (by rfl)

instance instDecidableIsBaseTrans (P : ScheduleParams) (r : ℕ) :
    Decidable (P.isBaseTrans r) :=
  decidable_of_iff (∃ i < P.maxLevel + 1, P.inBaseWindow i r)
    (by simp [isBaseTrans])

/-- Key tree-partition theorem: for every `i ≤ maxLevel` and `r < period`, either `r` lies in a
transition window of some level `l < i`, or `r` lies in a unique level-`i` block
`[baseStart i j, baseStart i j + delta i)`. -/
theorem base_block_partition (P : ScheduleParams) :
    ∀ (i : ℕ), i ≤ P.maxLevel → ∀ r < P.period,
      (∃ l < i, P.inBaseWindow l r) ∨
        (∃ j < 2 ^ i, P.baseStart i j ≤ r ∧ r < P.baseStart i j + P.delta i)
  | 0, _, r, hr => Or.inr ⟨0, by simp, by simp [baseStart], by simpa [baseStart, delta_zero]⟩
  | i + 1, hi, r, hr => by
    have hi' : i < P.maxLevel := by omega
    rcases P.base_block_partition i (le_of_lt hi') r hr with ⟨l, hl, hwin⟩ | ⟨j, hj, hlo, hhi⟩
    · exact Or.inl ⟨l, Nat.lt_succ_of_lt hl, hwin⟩
    · by_cases hw : r < P.baseStart i j + P.winLen i
      · exact Or.inl ⟨i, Nat.lt_succ_self i, le_of_lt hi', j, hj, hlo, hw⟩
      · have hsplit := P.delta_sub_winLen hi'
        by_cases hmid : r < P.baseStart i j + P.winLen i + P.delta (i + 1)
        · refine Or.inr ⟨2 * j, ?_, ?_, ?_⟩
          · rw [pow_succ]; omega
          · rw [P.baseStart_succ_even]; omega
          · rw [P.baseStart_succ_even]; omega
        · refine Or.inr ⟨2 * j + 1, ?_, ?_, ?_⟩
          · rw [pow_succ]; omega
          · rw [P.baseStart_succ_odd]; omega
          · rw [P.baseStart_succ_odd]; omega

/-- A residue inside a level-`i` block cannot lie in any strictly coarser window `l < i`. -/
theorem not_inBaseWindow_of_mem_block (P : ScheduleParams) :
    ∀ {l i : ℕ}, l < i → i ≤ P.maxLevel → ∀ {j r : ℕ}, j < 2 ^ i →
      P.baseStart i j ≤ r → r < P.baseStart i j + P.delta i → ¬ P.inBaseWindow l r := by
  intro l i hli hi j r hj hlo hhi ⟨hlm, j', hj', hlo', hhi'⟩
  have hwalk : ∀ (d : ℕ), l + d ≤ P.maxLevel → ∀ (m : ℕ), m < 2 ^ (l + d) →
      P.baseStart (l + d) m ≤ r → r < P.baseStart (l + d) m + P.delta (l + d) →
      1 ≤ d → ∃ m' < 2 ^ (l + 1),
        P.baseStart (l + 1) m' ≤ r ∧ r < P.baseStart (l + 1) m' + P.delta (l + 1) := by
    intro d
    induction d with
    | zero => intro _ _ _ _ _ h1; omega
    | succ d ih =>
      intro hk m hm hml hmh _
      by_cases hd0 : d = 0
      · subst hd0; exact ⟨m, hm, hml, hmh⟩
      · have hstep := P.baseStart_parent_bounds (i := l + d) (by omega) m
        have hm' : m / 2 < 2 ^ (l + d) := by
          rw [← Nat.add_assoc, pow_succ] at hm; omega
        rw [← Nat.add_assoc] at hml hmh
        exact ih (by omega) (m / 2) hm' (le_trans (Nat.le_of_add_right_le hstep.1) hml)
          (lt_of_lt_of_le hmh hstep.2) (by omega)
  have heq : l + (i - l) = i := by omega
  obtain ⟨m', hm', hml, hmh⟩ := hwalk (i - l) (by omega) j (by simpa [heq] using hj)
    (by simpa [heq] using hlo) (by simpa [heq] using hhi) (by omega)
  have hp := P.baseStart_parent_bounds (i := l) (by omega) m'
  have hm'2 : m' / 2 < 2 ^ l := by rw [pow_succ] at hm'; omega
  have hr_ge : P.baseStart l (m' / 2) + P.winLen l ≤ r := le_trans hp.1 hml
  have hr_lt : r < P.baseStart l (m' / 2) + P.delta l := lt_of_lt_of_le hmh hp.2
  rcases lt_trichotomy j' (m' / 2) with hlt | rfl | hgt
  · have hsep := P.baseStart_add_delta_le_of_lt l hlm hlt hm'2
    have hw := P.winLen_lt_delta hlm
    omega
  · omega
  · have hsep := P.baseStart_add_delta_le_of_lt l hlm hgt hj'
    omega

/-- Unshifted transition windows are pairwise disjoint across levels. -/
theorem inBaseWindow_unique (P : ScheduleParams) {i₁ i₂ r : ℕ}
    (h1 : P.inBaseWindow i₁ r) (h2 : P.inBaseWindow i₂ r) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exfalso
    obtain ⟨hi2, j₂, hj₂, hlo₂, hhi₂⟩ := h2
    have hw := P.winLen_lt_delta hi2
    exact P.not_inBaseWindow_of_mem_block hlt hi2 hj₂ hlo₂ (lt_trans hhi₂ (by omega)) h1
  · rfl
  · exfalso
    obtain ⟨hi1, j₁, hj₁, hlo₁, hhi₁⟩ := h1
    have hw := P.winLen_lt_delta hi1
    exact P.not_inBaseWindow_of_mem_block hgt hi1 hj₁ hlo₁ (lt_trans hhi₁ (by omega)) h2

/-- Within a single level `i`, blocks `[baseStart i j, baseStart i j + delta i)` are disjoint. -/
theorem base_block_index_unique (P : ScheduleParams) {i j₁ j₂ r : ℕ}
    (hi : i ≤ P.maxLevel) (hj₁ : j₁ < 2 ^ i) (hj₂ : j₂ < 2 ^ i)
    (h1 : P.baseStart i j₁ ≤ r ∧ r < P.baseStart i j₁ + P.delta i)
    (h2 : P.baseStart i j₂ ≤ r ∧ r < P.baseStart i j₂ + P.delta i) : j₁ = j₂ := by
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hsep := P.baseStart_add_delta_le_of_lt i hi hlt hj₂
    omega
  · rfl
  · have hsep := P.baseStart_add_delta_le_of_lt i hi hgt hj₁
    omega

/-- Every non-transition residue `r < period` lies strictly after the transition window inside a
unique block `[baseStart i j, baseStart i j + delta i)` at every level `i ≤ maxLevel`. -/
theorem nonTrans_mem_block (P : ScheduleParams) {r : ℕ} (hr : r < P.period)
    (hnt : ¬ P.isBaseTrans r) {i : ℕ} (hi : i ≤ P.maxLevel) :
    ∃ j < 2 ^ i, P.baseStart i j + P.winLen i ≤ r ∧ r < P.baseStart i j + P.delta i := by
  rcases P.base_block_partition i hi r hr with ⟨l, hli, hwin⟩ | ⟨j, hj, hlo, hhi⟩
  · exact absurd ⟨l, le_trans (le_of_lt hli) hi, hwin⟩ hnt
  · refine ⟨j, hj, ?_, hhi⟩
    by_contra hlt
    exact hnt ⟨i, hi, hi, j, hj, hlo, Nat.lt_of_not_ge hlt⟩

/-- The finset of transition residues in `[0, period)`. -/
def baseTransFinset (P : ScheduleParams) : Finset ℕ :=
  (Finset.range (P.maxLevel + 1)).biUnion fun i =>
    (Finset.range (2 ^ i)).biUnion fun j =>
      Finset.Ico (P.baseStart i j) (P.baseStart i j + P.winLen i)

theorem mem_baseTransFinset_iff (P : ScheduleParams) (r : ℕ) :
    r ∈ P.baseTransFinset ↔ P.isBaseTrans r := by
  simp only [baseTransFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico,
    isBaseTrans, inBaseWindow, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, hi, j, hj, hlo, hhi⟩
    exact ⟨i, hi, hi, j, hj, hlo, hhi⟩
  · rintro ⟨i, hi, _, j, hj, hlo, hhi⟩
    exact ⟨i, hi, j, hj, hlo, hhi⟩

theorem baseTransFinset_subset_range (P : ScheduleParams) :
    P.baseTransFinset ⊆ Finset.range P.period := by
  intro r hr
  rw [mem_baseTransFinset_iff] at hr
  obtain ⟨i, hi, _, j, hj, _, hhi⟩ := hr
  rw [Finset.mem_range]
  have hw := P.winLen_lt_delta hi
  have hp := P.baseStart_add_delta_le_period i hi j hj
  omega

/-- Exact count of transition residues in `[0, period)`:
`|baseTransFinset| = (maxLevel + 1) * 2^maxLevel * baseWindow`. -/
theorem card_baseTransFinset (P : ScheduleParams) :
    P.baseTransFinset.card = (P.maxLevel + 1) * (2 ^ P.maxLevel * P.baseWindow) := by
  unfold baseTransFinset
  rw [Finset.card_biUnion]
  · have hlevel : ∀ i ∈ Finset.range (P.maxLevel + 1),
        ((Finset.range (2 ^ i)).biUnion fun j =>
          Finset.Ico (P.baseStart i j) (P.baseStart i j + P.winLen i)).card =
          2 ^ P.maxLevel * P.baseWindow := by
      intro i hi
      rw [Finset.mem_range, Nat.lt_succ_iff] at hi
      rw [Finset.card_biUnion]
      · have hterm : ∀ j ∈ Finset.range (2 ^ i),
            (Finset.Ico (P.baseStart i j) (P.baseStart i j + P.winLen i)).card = P.winLen i := by
          intro j _
          rw [Nat.card_Ico]
          omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
        simp only [winLen, ← mul_assoc, ← pow_add]
        have hadd : i + (P.maxLevel - i) = P.maxLevel := Nat.add_sub_of_le hi
        rw [hadd]
      · intro j₁ hj₁ j₂ hj₂ hne
        rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rw [Finset.mem_Ico] at hr1 hr2
        have hw := P.winLen_lt_delta hi
        have heq := P.base_block_index_unique hi hj₁ hj₂
          ⟨hr1.1, lt_trans hr1.2 (by omega)⟩ ⟨hr2.1, lt_trans hr2.2 (by omega)⟩
        exact hne heq
    rw [Finset.sum_congr rfl hlevel, Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro i₁ hi₁ i₂ hi₂ hne
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] at hi₁ hi₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico] at hr1 hr2
    obtain ⟨j₁, hj₁, h1⟩ := hr1
    obtain ⟨j₂, hj₂, h2⟩ := hr2
    exact hne (P.inBaseWindow_unique ⟨hi₁, j₁, hj₁, h1⟩ ⟨hi₂, j₂, hj₂, h2⟩)

/-- The rightmost residue `period - 1` of `[0, period)` is always a non-transition residue. -/
theorem period_sub_one_not_baseTrans (P : ScheduleParams) :
    ¬ P.isBaseTrans (P.period - 1) := by
  rintro ⟨i, hi, _, j, hj, _, hhi⟩
  have hw := P.winLen_lt_delta hi
  have hp := P.baseStart_add_delta_le_period i hi j hj
  omega

/-- For odd `j`, the predecessor residue `baseStart i j - 1` is always a non-transition residue. -/
theorem pred_baseStart_odd_not_baseTrans (P : ScheduleParams) {i j : ℕ}
    (hi : i ≤ P.maxLevel) (hj : j < 2 ^ i) (hodd : j % 2 = 1) :
    ¬ P.isBaseTrans (P.baseStart i j - 1) := by
  cases i with
  | zero => omega
  | succ i' =>
    have hge : 1 ≤ P.baseStart (i' + 1) j := by
      have hw := P.winLen_pos i'
      simp only [baseStart, hodd, one_ne_zero, ↓reduceIte]
      omega
    have hprev_eq : P.baseStart (i' + 1) j = P.baseStart (i' + 1) (j - 1) + P.delta (i' + 1) := by
      have heven : (j - 1) % 2 = 0 := by omega
      have hdiv : (j - 1) / 2 = j / 2 := by omega
      simp only [baseStart, hodd, heven, hdiv, one_ne_zero, ↓reduceIte]
    rintro ⟨l, hl, _, k, hk, hlo, hhi⟩
    have hwl := P.winLen_lt_delta hl
    rcases lt_trichotomy l (i' + 1) with hlt | rfl | hgt
    · have hjprev : j - 1 < 2 ^ (i' + 1) := by omega
      have hpos : 0 < P.delta (i' + 1) := lt_trans (P.winLen_pos _) (P.winLen_lt_delta hi)
      exact P.not_inBaseWindow_of_mem_block hlt hi hjprev
        (by omega) (by omega) ⟨hl, k, hk, hlo, hhi⟩
    · have hjprev : j - 1 < 2 ^ (i' + 1) := by omega
      have hpos : 0 < P.delta (i' + 1) := lt_trans (P.winLen_pos _) (P.winLen_lt_delta hi)
      have heq := P.base_block_index_unique hi hjprev hk
        ⟨by omega, by omega⟩ ⟨hlo, lt_trans hhi (by omega)⟩
      subst heq
      omega
    · have hbound : ∀ (d : ℕ) (m : ℕ), (i' + 1) + d ≤ P.maxLevel → m < 2 ^ ((i' + 1) + d) →
          P.baseStart ((i' + 1) + d) m ≤ P.baseStart (i' + 1) j - 1 →
          P.baseStart ((i' + 1) + d) m + P.delta ((i' + 1) + d) ≤ P.baseStart (i' + 1) j := by
        intro d
        induction d with
        | zero =>
          intro m _ hm hle
          simp only [Nat.add_zero] at hm hle ⊢
          by_cases hmj : m < j
          · exact P.baseStart_add_delta_le_of_lt (i' + 1) hi hmj hj
          · rcases eq_or_lt_of_le (Nat.le_of_not_lt hmj) with rfl | hjm
            · omega
            · have hsep := P.baseStart_add_delta_le_of_lt (i' + 1) hi hjm hm
              have hpos : 0 < P.delta (i' + 1) := lt_trans (P.winLen_pos _) (P.winLen_lt_delta hi)
              omega
        | succ d ih =>
          intro m hmd hm hle
          have hp := P.baseStart_parent_bounds (i := (i' + 1) + d) (by omega) m
          have hm' : m / 2 < 2 ^ ((i' + 1) + d) := by
            rw [← Nat.add_assoc, pow_succ] at hm
            omega
          rw [← Nat.add_assoc] at hle ⊢
          have hpar_le : P.baseStart ((i' + 1) + d) (m / 2) ≤ P.baseStart (i' + 1) j - 1 := by
            omega
          exact le_trans hp.2 (ih (m / 2) (by omega) hm' hpar_le)
      have heql : (i' + 1) + (l - (i' + 1)) = l := by omega
      have hblk := hbound (l - (i' + 1)) k (by omega) (by simpa [heql] using hk)
        (by simpa [heql] using hlo)
      rw [heql] at hblk
      omega

end ScheduleParams

/-! ## Shifted Periodic Schedule (`Random-Scheduling`, Section 3 & Remark 3.1) -/

/-- Unshifted residue in `[0, P.period)` corresponding to time `t` under cyclic shift `τ`. -/
@[expose] def unshiftedPos (P : ScheduleParams) (τ : Fin P.period) (t : ℕ) : ℕ :=
  (t + (P.period - τ.1)) % P.period

theorem unshiftedPos_lt (P : ScheduleParams) (τ : Fin P.period) (t : ℕ) :
    unshiftedPos P τ t < P.period :=
  Nat.mod_lt _ P.period_pos

theorem unshiftedPos_zero_shift (P : ScheduleParams) (t : ℕ) :
    unshiftedPos P ⟨0, P.period_pos⟩ t = t % P.period := by
  simp [unshiftedPos]

/-- Whether time `t` is a transition start time at level `i` (`t ∈ T_i`) under shift `τ`. -/
@[expose] def isTransStart (P : ScheduleParams) (τ : Fin P.period) (i t : ℕ) : Prop :=
  i ≤ P.maxLevel ∧ ∃ j < 2 ^ i, unshiftedPos P τ t = P.baseStart i j

/-- Whether time `t` lies in a level-`i` transition window under shift `τ`. -/
@[expose] def inLevelWindow (P : ScheduleParams) (τ : Fin P.period) (i t : ℕ) : Prop :=
  P.inBaseWindow i (unshiftedPos P τ t)

/-- Whether time `t` lies in any transition window under shift `τ`. -/
@[expose] def isInTransWindow (P : ScheduleParams) (τ : Fin P.period) (t : ℕ) : Prop :=
  P.isBaseTrans (unshiftedPos P τ t)

/-- Whether time `t` is a non-transition time under shift `τ`. -/
@[expose] def isNonTrans (P : ScheduleParams) (τ : Fin P.period) (t : ℕ) : Prop :=
  ¬ isInTransWindow P τ t

theorem isInTransWindow_of_not_isNonTrans {P : ScheduleParams} {τ : Fin P.period} {t : ℕ}
    (h : ¬ isNonTrans P τ t) : isInTransWindow P τ t :=
  not_not.mp h

theorem isNonTrans_of_not_isBaseTrans {P : ScheduleParams} {τ : Fin P.period} {t : ℕ}
    (h : ¬ P.isBaseTrans (unshiftedPos P τ t)) : isNonTrans P τ t :=
  h

instance instDecidableIsTransStart (P : ScheduleParams) (τ : Fin P.period) (i t : ℕ) :
    Decidable (isTransStart P τ i t) :=
  decidable_of_iff
    (i ≤ P.maxLevel ∧ ∃ j < 2 ^ i, unshiftedPos P τ t = P.baseStart i j)
    (by rfl)

instance instDecidableInLevelWindow (P : ScheduleParams) (τ : Fin P.period) (i t : ℕ) :
    Decidable (inLevelWindow P τ i t) :=
  inferInstanceAs (Decidable (P.inBaseWindow i (unshiftedPos P τ t)))

instance instDecidableIsInTransWindow (P : ScheduleParams) (τ : Fin P.period) (t : ℕ) :
    Decidable (isInTransWindow P τ t) :=
  inferInstanceAs (Decidable (P.isBaseTrans (unshiftedPos P τ t)))

instance instDecidableIsNonTrans (P : ScheduleParams) (τ : Fin P.period) (t : ℕ) :
    Decidable (isNonTrans P τ t) :=
  inferInstanceAs (Decidable (¬ isInTransWindow P τ t))

/-- The last transition time strictly before `t` at level `i` (`max {s < t | s ∈ T_i}`). -/
def lastTransBefore (P : ScheduleParams) (τ : Fin P.period) (i t : ℕ) : Option ℕ :=
  let S := (Finset.range t).filter (fun s => isTransStart P τ i s)
  if h : S.Nonempty then some (S.max' h) else none

/-- Distribution of the random cyclic shift `τ ∼ Uniform(Fin P.period)` (`Random-Scheduling`
line 12 and `Remark 3.1`). -/
noncomputable def randomSchedulingPMF (P : ScheduleParams) : PMF (Fin P.period) :=
  let _ : Nonempty (Fin P.period) := ⟨⟨0, P.period_pos⟩⟩
  Cslib.Probability.PMF.uniformOfFintype (Fin P.period)

theorem support_randomSchedulingPMF_finite (P : ScheduleParams) :
    (randomSchedulingPMF P).support.Finite :=
  Set.toFinite _

theorem lastTransBefore_eq_some_iff (P : ScheduleParams) (τ : Fin P.period) (i t s : ℕ) :
    lastTransBefore P τ i t = some s ↔
      s < t ∧ isTransStart P τ i s ∧ ∀ s' < t, isTransStart P τ i s' → s' ≤ s := by
  unfold lastTransBefore
  dsimp only
  set S := (Finset.range t).filter (fun u => isTransStart P τ i u)
  constructor
  · intro h
    split_ifs at h with hne
    simp only [Option.some.injEq] at h
    subst h
    have hmem := Finset.max'_mem S hne
    simp only [S, Finset.mem_filter, Finset.mem_range] at hmem
    refine ⟨hmem.1, hmem.2, fun s' hs' ht' => Finset.le_max' S s' ?_⟩
    simp [S, hs', ht']
  · rintro ⟨hst, hs, hmax⟩
    have hmem : s ∈ S := by simp [S, hst, hs]
    have hne : S.Nonempty := ⟨s, hmem⟩
    simp only [hne, ↓reduceDIte, Option.some.injEq]
    apply le_antisymm
    · apply Finset.max'_le
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_range] at hu
      exact hmax u hu.1 hu.2
    · exact Finset.le_max' S s hmem

theorem lastTransBefore_eq_none_iff (P : ScheduleParams) (τ : Fin P.period) (i t : ℕ) :
    lastTransBefore P τ i t = none ↔ ∀ s < t, ¬ isTransStart P τ i s := by
  unfold lastTransBefore
  dsimp only
  set S := (Finset.range t).filter (fun u => isTransStart P τ i u)
  constructor
  · intro h
    split_ifs at h with hne
    intro s hs hts
    exact hne ⟨s, by simp [S, hs, hts]⟩
  · intro hall
    have hempty : ¬ S.Nonempty := by
      rintro ⟨s, hs⟩
      simp only [S, Finset.mem_filter, Finset.mem_range] at hs
      exact hall s hs.1 hs.2
    simp only [hempty, ↓reduceDIte]

/-- Shifting back by `δ ≤ unshiftedPos P τ t` reduces `unshiftedPos` by `δ`. -/
theorem unshiftedPos_sub (P : ScheduleParams) (τ : Fin P.period) {t δ : ℕ}
    (hδt : δ ≤ t) (hδu : δ ≤ unshiftedPos P τ t) :
    unshiftedPos P τ (t - δ) = unshiftedPos P τ t - δ := by
  unfold unshiftedPos at hδu ⊢
  have hp := P.period_pos
  have h1 : t - δ + (P.period - τ.1) + δ = t + (P.period - τ.1) := by omega
  have hmod : ((t - δ + (P.period - τ.1)) % P.period + δ) % P.period =
      (t + (P.period - τ.1)) % P.period := by
    rw [Nat.mod_add_mod, h1]
  have hlt : (t - δ + (P.period - τ.1)) % P.period < P.period := Nat.mod_lt _ hp
  have hsum_lt : (t - δ + (P.period - τ.1)) % P.period + δ < P.period := by
    by_contra hge
    have hge' : P.period ≤ (t - δ + (P.period - τ.1)) % P.period + δ := Nat.le_of_not_lt hge
    have hlt_u : (t + (P.period - τ.1)) % P.period < P.period := Nat.mod_lt _ hp
    have hmod2 : ((t - δ + (P.period - τ.1)) % P.period + δ) % P.period =
        (t - δ + (P.period - τ.1)) % P.period + δ - P.period := by
      rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.mod_eq_of_lt hsum_lt] at hmod
  omega

/-- Advancing time by `δ` inside a period advances `unshiftedPos` by `δ`. -/
theorem unshiftedPos_add (P : ScheduleParams) (τ : Fin P.period) {t δ : ℕ}
    (hsum : unshiftedPos P τ t + δ < P.period) :
    unshiftedPos P τ (t + δ) = unshiftedPos P τ t + δ := by
  unfold unshiftedPos at hsum ⊢
  have h1 : t + δ + (P.period - τ.1) = (t + (P.period - τ.1)) + δ := by omega
  have hδ : δ < P.period := by omega
  rw [h1, Nat.add_mod, Nat.mod_eq_of_lt hδ, Nat.mod_eq_of_lt hsum]

/-! ## Lemma 3.2 (`lem:schedule`): Core Scheduling Properties -/

/-- **Lemma 3.2 (i)** (`lem:schedule`, `main.tex:469-475`): For every realization `τ` of
`Random-Scheduling`, transition windows across all levels are pairwise non-overlapping. -/
theorem schedule_windows_disjoint (P : ScheduleParams) (τ : Fin P.period)
    {i₁ i₂ t : ℕ} (h1 : inLevelWindow P τ i₁ t) (h2 : inLevelWindow P τ i₂ t) :
    i₁ = i₂ :=
  P.inBaseWindow_unique h1 h2

/-- **Lemma 3.2 (i), explicit window-interval form**: Distinct transition start pairs `(i₁, s₁)`
and `(i₂, s₂)` have disjoint transition intervals `[s₁, s₁ + winLen i₁)` and
`[s₂, s₂ + winLen i₂)`. -/
theorem schedule_window_intervals_disjoint (P : ScheduleParams) (τ : Fin P.period)
    {i₁ i₂ s₁ s₂ t : ℕ}
    (hs1 : isTransStart P τ i₁ s₁) (hs2 : isTransStart P τ i₂ s₂)
    (ht1 : s₁ ≤ t ∧ t < s₁ + P.winLen i₁) (ht2 : s₂ ≤ t ∧ t < s₂ + P.winLen i₂) :
    i₁ = i₂ ∧ s₁ = s₂ := by
  obtain ⟨hi1, j₁, hj₁, hu1⟩ := hs1
  obtain ⟨hi2, j₂, hj₂, hu2⟩ := hs2
  have hlt1 : P.baseStart i₁ j₁ + (t - s₁) < P.period := by
    have := P.winLen_lt_delta hi1
    have := P.baseStart_add_delta_le_period i₁ hi1 j₁ hj₁
    omega
  have hlt2 : P.baseStart i₂ j₂ + (t - s₂) < P.period := by
    have := P.winLen_lt_delta hi2
    have := P.baseStart_add_delta_le_period i₂ hi2 j₂ hj₂
    omega
  have heq1 : unshiftedPos P τ t = P.baseStart i₁ j₁ + (t - s₁) := by
    have h := unshiftedPos_add P τ (t := s₁) (δ := t - s₁) (by rw [hu1]; exact hlt1)
    rwa [Nat.add_sub_cancel' ht1.1, hu1] at h
  have heq2 : unshiftedPos P τ t = P.baseStart i₂ j₂ + (t - s₂) := by
    have h := unshiftedPos_add P τ (t := s₂) (δ := t - s₂) (by rw [hu2]; exact hlt2)
    rwa [Nat.add_sub_cancel' ht2.1, hu2] at h
  have hw1 : inLevelWindow P τ i₁ t := ⟨hi1, j₁, hj₁, by omega, by omega⟩
  have hw2 : inLevelWindow P τ i₂ t := ⟨hi2, j₂, hj₂, by omega, by omega⟩
  have hi_eq : i₁ = i₂ := P.inBaseWindow_unique hw1 hw2
  subst hi_eq
  have hw_lt := P.winLen_lt_delta hi1
  have hj_eq : j₁ = j₂ := P.base_block_index_unique (r := unshiftedPos P τ t) hi1 hj₁ hj₂
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  subst hj_eq
  refine ⟨rfl, ?_⟩
  omega

/-- **Lemma 3.2 (ii)** (`lem:schedule`, `main.tex:469-475`): For any realization `τ`, any
non-transition time `t`, and any robustness level `i ≤ maxLevel`, the last transition time `t_i`
in `T_i` before `t` satisfies `t - t_i ≤ d_i`, and if no such `t_i` exists, then `t < d_i`. -/
theorem schedule_last_transition_dist (P : ScheduleParams) (τ : Fin P.period)
    {t i : ℕ} (hnt : isNonTrans P τ t) (hi : i ≤ P.maxLevel) :
    match lastTransBefore P τ i t with
    | some ti => ti < t ∧ t - ti ≤ P.d i
    | none => t < P.d i := by
  obtain ⟨j, hj, hlo, hhi⟩ := P.nonTrans_mem_block (unshiftedPos_lt P τ t) hnt hi
  set δ := unshiftedPos P τ t - P.baseStart i j
  have hδ_pos : 0 < δ := by have := P.winLen_pos i; omega
  have hδ_lt_delta : δ < P.delta i := by omega
  have hδ_lt_d : δ < P.d i := lt_of_lt_of_le hδ_lt_delta (P.delta_le_d i)
  cases hlast : lastTransBefore P τ i t with
  | none =>
    rw [lastTransBefore_eq_none_iff] at hlast
    by_contra hge
    have hδt : δ ≤ t := by omega
    have hs : isTransStart P τ i (t - δ) := by
      refine ⟨hi, j, hj, ?_⟩
      rw [unshiftedPos_sub P τ hδt (by omega)]
      omega
    exact hlast (t - δ) (by omega) hs
  | some ti =>
    rw [lastTransBefore_eq_some_iff] at hlast
    refine ⟨hlast.1, ?_⟩
    by_cases hδt : δ ≤ t
    · have hs : isTransStart P τ i (t - δ) := by
        refine ⟨hi, j, hj, ?_⟩
        rw [unshiftedPos_sub P τ hδt (by omega)]
        omega
      have hle := hlast.2.2 (t - δ) (by omega) hs
      omega
    · omega

/-- Exact block-ancestor characterization for any time `t` whose unshifted residue lies in block
`(i, j)` strictly after `baseStart i j`: `lastTransBefore P τ i t` equals `some (t - δ)` if
`δ ≤ t` and `none` otherwise. -/
theorem lastTransBefore_of_mem_block (P : ScheduleParams) (τ : Fin P.period)
    {t i j : ℕ} (hi : i ≤ P.maxLevel) (hj : j < 2 ^ i)
    (hlo : P.baseStart i j < unshiftedPos P τ t)
    (hhi : unshiftedPos P τ t < P.baseStart i j + P.delta i) :
    let δ := unshiftedPos P τ t - P.baseStart i j
    (δ ≤ t → lastTransBefore P τ i t = some (t - δ)) ∧
      (t < δ → lastTransBefore P τ i t = none) := by
  intro δ
  have hδ_pos : 0 < δ := by omega
  have hno_between : ∀ s, t < s + δ → s < t → ¬ isTransStart P τ i s := by
    intro s hs1 hs2 ⟨_, j', hj', hus⟩
    have hd : t - s < δ := by omega
    have hu : unshiftedPos P τ s = unshiftedPos P τ t - (t - s) := by
      have h := unshiftedPos_sub P τ (t := t) (δ := t - s) (by omega) (by omega)
      rwa [Nat.sub_sub_self (le_of_lt hs2)] at h
    have hgt : P.baseStart i j < P.baseStart i j' := by omega
    have hlt_blk : P.baseStart i j' < P.baseStart i j + P.delta i := by omega
    have hjj' : j < j' := by
      by_contra hle
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hlt
      · omega
      · have hsep := P.baseStart_add_delta_le_of_lt i hi hlt hj
        have hpos : 0 < P.delta i := lt_trans (P.winLen_pos i) (P.winLen_lt_delta hi)
        omega
    have hsep := P.baseStart_add_delta_le_of_lt i hi hjj' hj'
    omega
  constructor
  · intro hδt
    rw [lastTransBefore_eq_some_iff]
    refine ⟨by omega, ⟨hi, j, hj, ?_⟩, ?_⟩
    · rw [unshiftedPos_sub P τ hδt (by omega)]
      omega
    · intro s' hs' hts'
      by_contra hgt
      exact hno_between s' (by omega) hs' hts'
  · intro htd
    rw [lastTransBefore_eq_none_iff]
    intro s hs hts
    exact hno_between s (by omega) hs hts

/-- Nested ancestor consistency for `lastTransBefore`: for any non-transition time `t` and
`i < maxLevel`, if `lastTransBefore P τ (i + 1) t = some t₁`, then
`lastTransBefore P τ i t = lastTransBefore P τ i t₁`; and if it is `none`, then
`lastTransBefore P τ i t = none`. -/
theorem lastTransBefore_ancestor_eq (P : ScheduleParams) (τ : Fin P.period)
    {t i : ℕ} (hnt : isNonTrans P τ t) (hi : i < P.maxLevel) :
    match lastTransBefore P τ (i + 1) t with
    | some t1 => lastTransBefore P τ i t = lastTransBefore P τ i t1
    | none => lastTransBefore P τ i t = none := by
  obtain ⟨j, hj, hlo1, hhi1⟩ :=
    P.nonTrans_mem_block (unshiftedPos_lt P τ t) hnt (i := i + 1) (by omega)
  have hp := P.baseStart_parent_bounds hi j
  have hj2 : j / 2 < 2 ^ i := by rw [pow_succ] at hj; omega
  have h1 := lastTransBefore_of_mem_block P τ (by omega : i + 1 ≤ P.maxLevel) hj
    (by have := P.winLen_pos (i + 1); omega) hhi1
  have h0 := lastTransBefore_of_mem_block P τ (le_of_lt hi) hj2
    (by have := P.winLen_pos i; omega) (lt_of_lt_of_le hhi1 hp.2)
  set δ1 := unshiftedPos P τ t - P.baseStart (i + 1) j
  set δ0 := unshiftedPos P τ t - P.baseStart i (j / 2)
  have hδ1_lt_δ0 : δ1 < δ0 := by
    have := P.winLen_pos i
    omega
  by_cases h1le : δ1 ≤ t
  · rw [h1.1 h1le]
    dsimp only
    have ht1_u : unshiftedPos P τ (t - δ1) = P.baseStart (i + 1) j := by
      rw [unshiftedPos_sub P τ h1le (by omega)]
      omega
    have h0_t1 := lastTransBefore_of_mem_block P τ (le_of_lt hi) hj2
      (by rw [ht1_u]; have := P.winLen_pos i; omega)
      (by rw [ht1_u]; have := P.winLen_pos (i + 1)
          have := P.winLen_lt_delta (by omega : i + 1 ≤ P.maxLevel); omega)
    set δ01 := unshiftedPos P τ (t - δ1) - P.baseStart i (j / 2)
    have hδ01 : δ01 = δ0 - δ1 := by omega
    by_cases h0le : δ0 ≤ t
    · rw [h0.1 h0le, h0_t1.1 (by omega)]
      congr 1
      omega
    · rw [h0.2 (by omega), h0_t1.2 (by omega)]
  · rw [h1.2 (by omega), h0.2 (by omega)]

/-- Distance from a level-`(i + 1)` transition start `t1` to its parent level-`i` transition start
is bounded by `d_i`. -/
theorem schedule_parent_transition_dist (P : ScheduleParams) (τ : Fin P.period)
    {i t1 : ℕ} (hi : i < P.maxLevel) (ht1 : isTransStart P τ (i + 1) t1) :
    match lastTransBefore P τ i t1 with
    | some t0 => t0 < t1 ∧ t1 - t0 ≤ P.d i
    | none => t1 < P.d i := by
  obtain ⟨_, j, hj, hu1⟩ := ht1
  have hp := P.baseStart_parent_bounds hi j
  have hj2 : j / 2 < 2 ^ i := by rw [pow_succ] at hj; omega
  have h0 := lastTransBefore_of_mem_block P τ (le_of_lt hi) hj2
    (by rw [hu1]; have := P.winLen_pos i; omega)
    (by rw [hu1]; have := P.winLen_pos (i + 1)
        have := P.winLen_lt_delta (by omega : i + 1 ≤ P.maxLevel); omega)
  set δ := unshiftedPos P τ t1 - P.baseStart i (j / 2)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [hu1]; have := P.winLen_pos i; omega
  have hδ_lt_d : δ < P.d i := by
    dsimp only [δ]; rw [hu1]
    have hd := P.delta_le_d i
    have := P.winLen_pos (i + 1)
    have := P.winLen_lt_delta (by omega : i + 1 ≤ P.maxLevel)
    omega
  by_cases hle : δ ≤ t1
  · rw [h0.1 hle]
    exact ⟨by omega, by omega⟩
  · rw [h0.2 (by omega)]
    omega

/-- Predecessor classification of a transition start `t > 0` at level `i`:
either `t - 1` is non-transition, or `i > 0` and `t - 1` is the last step of the level-`(i - 1)`
transition window (starting at `t - winLen (i - 1)` if `winLen (i - 1) ≤ t`, or wrapped across `0`
if `t < winLen (i - 1)`). -/
theorem pred_of_transStart (P : ScheduleParams) (τ : Fin P.period)
    {i t : ℕ} (ht : 0 < t) (hs : isTransStart P τ i t) :
    isNonTrans P τ (t - 1) ∨
      (0 < i ∧
        ((P.winLen (i - 1) ≤ t ∧ isTransStart P τ (i - 1) (t - P.winLen (i - 1)) ∧
            lastTransBefore P τ (i - 1) t = some (t - P.winLen (i - 1))) ∨
         (t < P.winLen (i - 1) ∧ lastTransBefore P τ (i - 1) t = none ∧
            ∀ s < t, isInTransWindow P τ s))) := by
  obtain ⟨hi, j, hj, hu⟩ := hs
  cases i with
  | zero =>
    left
    have hj0 : j = 0 := by omega
    subst hj0
    rw [P.baseStart_zero] at hu
    have hpred : unshiftedPos P τ (t - 1) = P.period - 1 := by
      unfold unshiftedPos at hu ⊢
      have hp := P.period_pos
      have hdiv : P.period ∣ t + (P.period - τ.1) := Nat.dvd_of_mod_eq_zero hu
      obtain ⟨q, hq⟩ := hdiv
      have hqcomm : P.period * q = q * P.period := mul_comm _ _
      have hqpos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        omega
      have h2 : t - 1 + (P.period - τ.1) = (q - 1) * P.period + (P.period - 1) := by
        have hsucc : q * P.period = (q - 1) * P.period + P.period := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.succ_mul]
        omega
      rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    unfold isNonTrans isInTransWindow
    rw [hpred]
    exact P.period_sub_one_not_baseTrans
  | succ i' =>
    by_cases hmod : j % 2 = 1
    · left
      have hge1 : 1 ≤ P.baseStart (i' + 1) j := by
        have hw := P.winLen_pos i'
        simp only [ScheduleParams.baseStart, hmod, one_ne_zero, ↓reduceIte]
        omega
      have hpred : unshiftedPos P τ (t - 1) = P.baseStart (i' + 1) j - 1 := by
        rw [unshiftedPos_sub P τ (by omega) (by omega), hu]
      unfold isNonTrans isInTransWindow
      rw [hpred]
      exact P.pred_baseStart_odd_not_baseTrans hi hj hmod
    · right
      have heven : j % 2 = 0 := by omega
      have hu_eq : P.baseStart (i' + 1) j = P.baseStart i' (j / 2) + P.winLen i' := by
        simp [ScheduleParams.baseStart, heven]
      have hj2 : j / 2 < 2 ^ i' := by rw [pow_succ] at hj; omega
      have hblk := lastTransBefore_of_mem_block P τ (by omega : i' ≤ P.maxLevel) hj2
        (by rw [hu, hu_eq]; have := P.winLen_pos i'; omega)
        (by rw [hu, hu_eq]; have := P.winLen_lt_delta (by omega : i' ≤ P.maxLevel); omega)
      have hδ : unshiftedPos P τ t - P.baseStart i' (j / 2) = P.winLen i' := by omega
      refine ⟨Nat.succ_pos _, ?_⟩
      simp only [Nat.add_sub_cancel]
      by_cases hwle : P.winLen i' ≤ t
      · left
        refine ⟨hwle, ⟨by omega, j / 2, hj2, ?_⟩, ?_⟩
        · rw [unshiftedPos_sub P τ hwle (by omega), hu, hu_eq]
          omega
        · simpa [hδ] using hblk.1 (by omega)
      · right
        have hlt : t < P.winLen i' := Nat.lt_of_not_ge hwle
        refine ⟨hlt, by simpa [hδ] using hblk.2 (by omega), ?_⟩
        intro s hs
        have hts : t - s ≤ t := by omega
        have hts_u : t - s ≤ unshiftedPos P τ t := by omega
        have hus : unshiftedPos P τ s = P.baseStart i' (j / 2) + P.winLen i' - (t - s) := by
          have h := unshiftedPos_sub P τ (t := t) (δ := t - s) hts hts_u
          rw [Nat.sub_sub_self (le_of_lt hs), hu, hu_eq] at h
          exact h
        exact ⟨i', by omega, by omega, j / 2, hj2, by omega, by omega⟩

/-- **Lemma 3.2 (iii), per-period exact count** (`lem:schedule`, `main.tex:469-475`): In every
period `[q * P.period, (q + 1) * P.period)`, the number of transition-window time steps is
`(maxLevel + 1) * 2^maxLevel * baseWindow`. -/
theorem schedule_transition_count_period (P : ScheduleParams) (τ : Fin P.period) (q : ℕ) :
    ((Finset.Ico (q * P.period) ((q + 1) * P.period)).filter
      (fun t => isInTransWindow P τ t)).card =
      (P.maxLevel + 1) * (2 ^ P.maxLevel * P.baseWindow) := by
  rw [← P.card_baseTransFinset]
  apply Finset.card_bij (fun t _ => unshiftedPos P τ t)
  · intro t ht
    simp only [Finset.mem_filter] at ht
    exact (P.mem_baseTransFinset_iff _).mpr ht.2
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht₁ ht₂
    unfold unshiftedPos at heq
    have hp := P.period_pos
    have hsucc : (q + 1) * P.period = q * P.period + P.period := Nat.succ_mul q P.period
    have hd1 : t₁ - q * P.period < P.period := by omega
    have hd2 : t₂ - q * P.period < P.period := by omega
    have hm1 : (t₁ + (P.period - τ.1)) % P.period =
        ((t₁ - q * P.period) + (P.period - τ.1)) % P.period := by
      have : t₁ + (P.period - τ.1) = q * P.period + ((t₁ - q * P.period) + (P.period - τ.1)) := by
        omega
      rw [this, Nat.mul_add_mod_self_right]
    have hm2 : (t₂ + (P.period - τ.1)) % P.period =
        ((t₂ - q * P.period) + (P.period - τ.1)) % P.period := by
      have : t₂ + (P.period - τ.1) = q * P.period + ((t₂ - q * P.period) + (P.period - τ.1)) := by
        omega
      rw [this, Nat.mul_add_mod_self_right]
    rw [hm1, hm2] at heq
    have hdiv_eq : (t₁ - q * P.period) % P.period = (t₂ - q * P.period) % P.period := by
      have hadd := congrArg (fun x => (x + τ.1) % P.period) heq
      have hs1 : ((t₁ - q * P.period + (P.period - τ.1)) % P.period + τ.1) % P.period =
          (t₁ - q * P.period) % P.period := by
        rw [Nat.mod_add_mod]
        have : t₁ - q * P.period + (P.period - τ.1) + τ.1 =
            (t₁ - q * P.period) + 1 * P.period := by omega
        rw [this, Nat.add_mul_mod_self_right]
      have hs2 : ((t₂ - q * P.period + (P.period - τ.1)) % P.period + τ.1) % P.period =
          (t₂ - q * P.period) % P.period := by
        rw [Nat.mod_add_mod]
        have : t₂ - q * P.period + (P.period - τ.1) + τ.1 =
            (t₂ - q * P.period) + 1 * P.period := by omega
        rw [this, Nat.add_mul_mod_self_right]
      rw [hs1, hs2] at hadd
      exact hadd
    rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hdiv_eq
    omega
  · intro r hr
    have hrlt : r < P.period := Finset.mem_range.mp (P.baseTransFinset_subset_range hr)
    let off := (r + τ.1) % P.period
    have hoff : off < P.period := Nat.mod_lt _ P.period_pos
    have hu : unshiftedPos P τ (q * P.period + off) = r := by
      unfold unshiftedPos
      have : q * P.period + off + (P.period - τ.1) =
          q * P.period + (off + (P.period - τ.1)) := by omega
      rw [this, Nat.mul_add_mod_self_right]
      change ((r + τ.1) % P.period + (P.period - τ.1)) % P.period = r
      rw [Nat.mod_add_mod]
      have hadd : r + τ.1 + (P.period - τ.1) = r + 1 * P.period := by omega
      rw [hadd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
    have hsucc : (q + 1) * P.period = q * P.period + P.period := Nat.succ_mul q P.period
    refine ⟨q * P.period + off, ?_, hu⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    unfold isInTransWindow
    rw [hu]
    exact (P.mem_baseTransFinset_iff r).mp hr

/-- **Lemma 3.2 (iii)** (`lem:schedule`, `main.tex:469-475`): Whenever `P.period ∣ n`, the fraction
of time steps in `[0, n)` belonging to transition windows is exactly `P.effEps`. -/
theorem schedule_transition_fraction (P : ScheduleParams) (τ : Fin P.period)
    {n : ℕ} (hn : P.period ∣ n) :
    (((Finset.range n).filter (fun t => isInTransWindow P τ t)).card : ℝ) =
      P.effEps * (n : ℝ) := by
  obtain ⟨q, rfl⟩ := hn
  have hcount : ∀ m : ℕ,
      ((Finset.range (P.period * m)).filter (fun t => isInTransWindow P τ t)).card =
        m * ((P.maxLevel + 1) * (2 ^ P.maxLevel * P.baseWindow)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsucc : (m + 1) * P.period = m * P.period + P.period := Nat.succ_mul m P.period
      have h1 : P.period * (m + 1) = (m + 1) * P.period := mul_comm _ _
      have h2 : P.period * m = m * P.period := mul_comm _ _
      have hsplit : Finset.range (P.period * (m + 1)) =
          Finset.range (P.period * m) ∪ Finset.Ico (m * P.period) ((m + 1) * P.period) := by
        ext t
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (P.period * m))
          (Finset.Ico (m * P.period) ((m + 1) * P.period)) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
        omega
      rw [hsplit, Finset.filter_union,
        Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)), ih, schedule_transition_count_period]
      ring
  rw [hcount q]
  simp only [ScheduleParams.effEps, ScheduleParams.period, ScheduleParams.d, Nat.sub_zero]
  have hbr : (P.baseRobust : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt P.baseRobust_pos
  push_cast
  field_simp [hbr]

/-- Marginal non-transition probability for any time `t : ℕ` under `randomSchedulingPMF P`:
`𝔼_{τ}[1_{t non-transition}] = 1 - P.effEps` (holds for every `t`, without assuming `d_0 ∣ n`,
per `Remark 3.1`). -/
theorem schedule_nontransition_prob (P : ScheduleParams) (t : ℕ) :
    expectedVal (randomSchedulingPMF P) (fun τ => if isNonTrans P τ t then (1 : ℝ) else 0) =
      1 - P.effEps := by
  let _ : Nonempty (Fin P.period) := ⟨⟨0, P.period_pos⟩⟩
  rw [expectedVal_eq_sum _ _ Finset.univ (fun _ _ => Finset.mem_univ _)]
  have happly : ∀ τ : Fin P.period, (randomSchedulingPMF P τ).toReal = (P.period : ℝ)⁻¹ := by
    intro τ
    unfold randomSchedulingPMF
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum_ind : ∑ τ : Fin P.period, (randomSchedulingPMF P τ).toReal *
        (if isNonTrans P τ t then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun τ : Fin P.period => isNonTrans P τ t)).card : ℝ) /
        (P.period : ℝ) := by
    have hterm : ∀ τ : Fin P.period,
        (randomSchedulingPMF P τ).toReal * (if isNonTrans P τ t then (1 : ℝ) else 0) =
          if isNonTrans P τ t then (P.period : ℝ)⁻¹ else 0 := by
      intro τ
      rw [happly τ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun τ _ => hterm τ), ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum_ind]
  have hcard_trans :
      (Finset.univ.filter (fun τ : Fin P.period => isInTransWindow P τ t)).card =
        P.baseTransFinset.card := by
    apply Finset.card_bij (fun τ _ => unshiftedPos P τ t)
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      exact (P.mem_baseTransFinset_iff _).mpr hτ
    · intro τ₁ _ τ₂ _ heq
      unfold unshiftedPos at heq
      have hadd1 : ((t % P.period) + (P.period - τ₁.1)) % P.period =
          ((t % P.period) + (P.period - τ₂.1)) % P.period := by
        simpa [Nat.add_mod] using heq
      set a := t % P.period
      have ha : a < P.period := Nat.mod_lt _ P.period_pos
      ext
      by_cases h1lt : a + (P.period - τ₁.1) < P.period
      · by_cases h2lt : a + (P.period - τ₂.1) < P.period
        · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hadd1; omega
        · have h2ge : P.period ≤ a + (P.period - τ₂.1) := Nat.le_of_not_lt h2lt
          rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_sub_mod h2ge,
            Nat.mod_eq_of_lt (by omega)] at hadd1
          omega
      · have h1ge : P.period ≤ a + (P.period - τ₁.1) := Nat.le_of_not_lt h1lt
        by_cases h2lt : a + (P.period - τ₂.1) < P.period
        · rw [Nat.mod_eq_sub_mod h1ge, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt h2lt] at hadd1
          omega
        · have h2ge : P.period ≤ a + (P.period - τ₂.1) := Nat.le_of_not_lt h2lt
          rw [Nat.mod_eq_sub_mod h1ge, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod h2ge, Nat.mod_eq_of_lt (by omega)] at hadd1
          omega
    · intro r hr
      have hrlt : r < P.period := Finset.mem_range.mp (P.baseTransFinset_subset_range hr)
      let τval := (t % P.period + (P.period - r)) % P.period
      have hτlt : τval < P.period := Nat.mod_lt _ P.period_pos
      have hu : unshiftedPos P ⟨τval, hτlt⟩ t = r := by
        unfold unshiftedPos
        have hmod_t : (t + (P.period - τval)) % P.period =
            (t % P.period + (P.period - τval)) % P.period := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hmod_t]
        set a := t % P.period
        have ha : a < P.period := Nat.mod_lt _ P.period_pos
        have hτeq : τval = (a + (P.period - r)) % P.period := rfl
        by_cases hlt : a + (P.period - r) < P.period
        · rw [Nat.mod_eq_of_lt hlt] at hτeq
          rw [hτeq]
          have : a + (P.period - (a + (P.period - r))) = r := by omega
          rw [this, Nat.mod_eq_of_lt hrlt]
        · have hge : P.period ≤ a + (P.period - r) := Nat.le_of_not_lt hlt
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hτeq
          rw [hτeq]
          have : a + (P.period - (a + (P.period - r) - P.period)) = r + 1 * P.period := by omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
      refine ⟨⟨τval, hτlt⟩, ?_, hu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold isInTransWindow
      rw [hu]
      exact (P.mem_baseTransFinset_iff r).mp hr
  have hcomp :
      (Finset.univ.filter (fun τ : Fin P.period => isNonTrans P τ t)).card +
        (Finset.univ.filter (fun τ : Fin P.period => isInTransWindow P τ t)).card =
        P.period := by
    have hunion : Finset.univ.filter (fun τ : Fin P.period => isNonTrans P τ t) ∪
        Finset.univ.filter (fun τ : Fin P.period => isInTransWindow P τ t) = Finset.univ := by
      ext τ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, isNonTrans]
      tauto
    have hdisj : Disjoint (Finset.univ.filter (fun τ : Fin P.period => isNonTrans P τ t))
        (Finset.univ.filter (fun τ : Fin P.period => isInTransWindow P τ t)) := by
      rw [Finset.disjoint_left]
      intro τ h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rw [hcard_trans, P.card_baseTransFinset] at hcomp
  have hnt_card : ((Finset.univ.filter (fun τ : Fin P.period => isNonTrans P τ t)).card : ℝ) =
      (P.period : ℝ) - ((P.maxLevel + 1) * (2 ^ P.maxLevel * P.baseWindow) : ℕ) := by
    have hle : (P.maxLevel + 1) * (2 ^ P.maxLevel * P.baseWindow) ≤ P.period := by omega
    have heq : (Finset.univ.filter (fun τ : Fin P.period => isNonTrans P τ t)).card =
        P.period - (P.maxLevel + 1) * (2 ^ P.maxLevel * P.baseWindow) := by omega
    rw [heq, Nat.cast_sub hle]
  rw [hnt_card]
  simp only [ScheduleParams.effEps, ScheduleParams.period, ScheduleParams.d, Nat.sub_zero]
  have hbr : (P.baseRobust : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt P.baseRobust_pos
  have hpow : ((2 : ℝ) ^ P.maxLevel) ≠ 0 := by positivity
  push_cast
  field_simp [hbr, hpow]

/-! ## Matroid Parameter Calibration (Section 4) -/

/-- Threshold base robustness `d_ℓ = ⌈(⌊log₂ k⌋ + 1) / ε⌉ + 1` used by `ConsistentMatroid`. -/
noncomputable def matroidBaseRobust (k : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (((Nat.log 2 k + 1 : ℕ) : ℝ) / ε) + 1

theorem matroidBaseRobust_ge_two (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    2 ≤ matroidBaseRobust k ε := by
  unfold matroidBaseRobust
  have hL : (1 : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have h1 : (1 : ℝ) < ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε := by
    rw [one_lt_div hε0]
    linarith
  have hc : 1 ≤ Nat.ceil (((Nat.log 2 k + 1 : ℕ) : ℝ) / ε) := by
    by_contra h0
    have hzero : Nat.ceil (((Nat.log 2 k + 1 : ℕ) : ℝ) / ε) = 0 := by omega
    have hle := Nat.le_ceil (((Nat.log 2 k + 1 : ℕ) : ℝ) / ε)
    rw [hzero, Nat.cast_zero] at hle
    linarith
  omega

theorem matroidBaseRobust_le (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (matroidBaseRobust k ε : ℝ) ≤ 3 * ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε := by
  unfold matroidBaseRobust
  set L : ℕ := Nat.log 2 k + 1
  have hL : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.log 2 k)
  have hceil : (Nat.ceil ((L : ℝ) / ε) : ℝ) < (L : ℝ) / ε + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) (le_of_lt hε0))
  have h2 : (2 : ℝ) ≤ 2 * (L : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  have h3 : (L : ℝ) / ε + 2 * (L : ℝ) / ε = 3 * (L : ℝ) / ε := by ring
  rw [Nat.cast_add, Nat.cast_one]
  linarith

/-- Exact `ScheduleParams` for `ConsistentMatroid` whenever `matroidBaseRobust k ε ≤ k`:
`baseWindow = 1`, `baseRobust = matroidBaseRobust k ε`, `maxLevel = ⌊log₂(k / baseRobust)⌋`,
satisfying `k / 2 < d_0 ≤ k` and `effEps ≤ ε`. -/
@[expose] noncomputable def matroidScheduleParams (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : matroidBaseRobust k ε ≤ k) : ScheduleParams where
  maxLevel := Nat.log 2 (k / matroidBaseRobust k ε)
  baseRobust := matroidBaseRobust k ε
  baseWindow := 1
  baseWindow_pos := Nat.one_pos
  totalWindow_lt := by
    have hbr2 := matroidBaseRobust_ge_two k hε0 hε1
    have hq_pos : 0 < k / matroidBaseRobust k ε := Nat.div_pos hk (by omega)
    have hpow : 2 ^ Nat.log 2 (k / matroidBaseRobust k ε) ≤ k / matroidBaseRobust k ε :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
    have hmul : 2 ^ (Nat.log 2 (k / matroidBaseRobust k ε) + 1) ≤ k := by
      calc
        2 ^ (Nat.log 2 (k / matroidBaseRobust k ε) + 1)
            = 2 ^ Nat.log 2 (k / matroidBaseRobust k ε) * 2 := by rw [pow_succ]
        _ ≤ (k / matroidBaseRobust k ε) * matroidBaseRobust k ε :=
            Nat.mul_le_mul hpow hbr2
        _ ≤ k := Nat.div_mul_le_self k _
    have hlog_le : Nat.log 2 (k / matroidBaseRobust k ε) + 1 ≤ Nat.log 2 k :=
      Nat.le_log_of_pow_le (by norm_num) hmul
    have hL_lt : ((Nat.log 2 k + 1 : ℕ) : ℝ) < (matroidBaseRobust k ε : ℝ) := by
      have hceil : ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ≤
          (Nat.ceil (((Nat.log 2 k + 1 : ℕ) : ℝ) / ε) : ℝ) :=
        Nat.le_ceil _
      have hpos : (0 : ℝ) < ((Nat.log 2 k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos (Nat.log 2 k)
      have hlt : ((Nat.log 2 k + 1 : ℕ) : ℝ) < ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε := by
        rw [lt_div_iff₀ hε0]; nlinarith
      unfold matroidBaseRobust
      push_cast at hceil hlt ⊢
      linarith
    have hL_nat : Nat.log 2 k + 1 < matroidBaseRobust k ε := by exact_mod_cast hL_lt
    omega

theorem matroidScheduleParams_effEps_le (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : matroidBaseRobust k ε ≤ k) :
    (matroidScheduleParams k ε hε0 hε1 hk).effEps ≤ ε := by
  unfold ScheduleParams.effEps matroidScheduleParams
  simp only [mul_one]
  have hbr2 := matroidBaseRobust_ge_two k hε0 hε1
  have hq_pos : 0 < k / matroidBaseRobust k ε := Nat.div_pos hk (by omega)
  have hpow : 2 ^ Nat.log 2 (k / matroidBaseRobust k ε) ≤ k / matroidBaseRobust k ε :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
  have hmul : 2 ^ (Nat.log 2 (k / matroidBaseRobust k ε) + 1) ≤ k := by
    calc
      2 ^ (Nat.log 2 (k / matroidBaseRobust k ε) + 1)
          = 2 ^ Nat.log 2 (k / matroidBaseRobust k ε) * 2 := by rw [pow_succ]
      _ ≤ (k / matroidBaseRobust k ε) * matroidBaseRobust k ε := Nat.mul_le_mul hpow hbr2
      _ ≤ k := Nat.div_mul_le_self k _
  have hlog_le : Nat.log 2 (k / matroidBaseRobust k ε) + 1 ≤ Nat.log 2 k + 1 :=
    le_trans (Nat.le_log_of_pow_le (by norm_num) hmul) (Nat.le_succ _)
  rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < matroidBaseRobust k ε))]
  have hceil : ((Nat.log 2 k + 1 : ℕ) : ℝ) / ε ≤ (matroidBaseRobust k ε : ℝ) := by
    unfold matroidBaseRobust
    have h := Nat.le_ceil (((Nat.log 2 k + 1 : ℕ) : ℝ) / ε)
    push_cast at h ⊢
    linarith
  have h1 : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ ε * (matroidBaseRobust k ε : ℝ) := by
    rwa [div_le_iff₀ hε0, mul_comm] at hceil
  have h2 : ((Nat.log 2 (k / matroidBaseRobust k ε) + 1 : ℕ) : ℝ) ≤
      ((Nat.log 2 k + 1 : ℕ) : ℝ) := by exact_mod_cast hlog_le
  linarith

theorem matroidScheduleParams_period_bounds (k : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : matroidBaseRobust k ε ≤ k) :
    (matroidScheduleParams k ε hε0 hε1 hk).period ≤ k ∧
      k < 2 * (matroidScheduleParams k ε hε0 hε1 hk).period := by
  simp only [ScheduleParams.period, ScheduleParams.d, Nat.sub_zero, matroidScheduleParams]
  have hbr2 := matroidBaseRobust_ge_two k hε0 hε1
  have hq_pos : 0 < k / matroidBaseRobust k ε := Nat.div_pos hk (by omega)
  have hpow : 2 ^ Nat.log 2 (k / matroidBaseRobust k ε) ≤ k / matroidBaseRobust k ε :=
    Nat.pow_log_le_self 2 (Nat.ne_of_gt hq_pos)
  have hlt : k / matroidBaseRobust k ε < 2 ^ (Nat.log 2 (k / matroidBaseRobust k ε) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  constructor
  · exact le_trans (Nat.mul_le_mul_right _ hpow) (Nat.div_mul_le_self k _)
  · have hdiv_lt : k < (k / matroidBaseRobust k ε + 1) * matroidBaseRobust k ε := by
      have hdm := Nat.div_add_mod k (matroidBaseRobust k ε)
      have hmod := Nat.mod_lt k (by omega : 0 < matroidBaseRobust k ε)
      have hcomm : matroidBaseRobust k ε * (k / matroidBaseRobust k ε) =
          (k / matroidBaseRobust k ε) * matroidBaseRobust k ε := mul_comm _ _
      rw [Nat.add_mul, one_mul]
      omega
    have hle : k / matroidBaseRobust k ε + 1 ≤
        2 * 2 ^ Nat.log 2 (k / matroidBaseRobust k ε) := by
      rw [pow_succ, mul_comm] at hlt
      omega
    calc
      k < (k / matroidBaseRobust k ε + 1) * matroidBaseRobust k ε := hdiv_lt
      _ ≤ (2 * 2 ^ Nat.log 2 (k / matroidBaseRobust k ε)) * matroidBaseRobust k ε :=
        Nat.mul_le_mul_right _ hle
      _ = 2 * (2 ^ Nat.log 2 (k / matroidBaseRobust k ε) * matroidBaseRobust k ε) := by ring

end ScheduleDefinitions

end Papers.arxiv_2606_04946
