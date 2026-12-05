module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keramat Hasani, Frank Werner, "Parallel
   Machine Scheduling with a Singler Server and Loading-Unloading Operations", arXiv:2608.12087,
   https://arxiv.org/abs/2608.12087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12087.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Five-Halves Approximation of List Scheduling on Three Machines

This module formalizes the three-machine list scheduling (LS) performance analysis for
$P3, S1 \mid s_j = t_j = 1 \mid C_{\max}$ under standard Lean axioms. Using the prefix terminal
property and blocking cover, we establish the two-terminal endpoint structure above the minimum
machine completion time, local blocking density, local minimum-increase density, global
minimum-frontier density, and the $5/2$-approximation guarantee $C_{\max}^{\mathrm{LS}} \le
\frac{5}{2} C^*$.

## Main declarations

- `Papers.arxiv_2608_12087.relevantJobs`,
  `Papers.arxiv_2608_12087.card_relevantJobs_le_two`: prefix jobs active at or after the
  minimum machine completion time $a$, bounded by $2$ on three machines.
- `Papers.arxiv_2608_12087.two_terminal_endpoint_three`,
  `Papers.arxiv_2608_12087.two_terminal_endpoint_three_int`: two-terminal endpoint bounds
  $L_X \le 0 \le U_X$, $L_Y \le 2$ when $L_Y > 0$, and the boundary characterization
  $L_Y = 2 \implies L_X = 0 \land U_X = d_Y + 1$.
- `Papers.arxiv_2608_12087.local_blocking_density_three`,
  `Papers.arxiv_2608_12087.local_blocking_density_three_nat`: local blocking density
  $\sum_{t=a}^{S-1} R(t) \ge 2(S - a) - 1$ before inserting a job at slot $S$.
- `Papers.arxiv_2608_12087.local_minimum_increase_density_three`,
  `Papers.arxiv_2608_12087.minimum_frontier_density_three`: local minimum-increase density
  $\sum_{t=a}^{a'-1} R_{\mathrm{new}}(t) \ge 2(a' - a)$ and global frontier density
  $\sum_{t=0}^{a-1} R(t) \ge 2a$.
- `Papers.arxiv_2608_12087.two_mul_makespan_le_of_isLSSchedule`,
  `Papers.arxiv_2608_12087.ls_three_machines_five_halves`,
  `Papers.arxiv_2608_12087.lsSchedule_three_machines_five_halves`: the intermediate bound
  $2 C_{\max}^{\mathrm{LS}} \le E + 2n + e_{\max}$ and the $5/2$-approximation guarantee on
  three machines.
- `Papers.arxiv_2608_12087.fig3Proc`, `Papers.arxiv_2608_12087.fig3Schedule`,
  `Papers.arxiv_2608_12087.fig3_boundary_witness`,
  `Papers.arxiv_2608_12087.fig3_five_halves_witness`: concrete five-job three-machine witness
  realizing the two-terminal boundary configuration and the $5/2$-guarantee.

## Source correspondence

- : `relevantJobs`, `card_relevantJobs_le_two`,
  `two_terminal_endpoint_three`, `two_terminal_endpoint_three_int`.
- : `fig3Proc`, `fig3Schedule`, `fig3_boundary_witness`.
- : `local_blocking_density_three`,
  `local_blocking_density_three_nat`, `local_blocking_density_three_earliest`.
- : `local_minimum_increase_density_three`,
  `local_minimum_increase_density_three_int`.
- : `minimum_frontier_density_three`.
- : `two_mul_makespan_add_one_le_of_isLSSchedule`,
  `two_mul_makespan_le_of_isLSSchedule`, `two_mul_makespan_le_five_mul_optMakespan_three`,
  `ls_three_machines_five_halves`, `lsSchedule_three_machines_five_halves`,
  `fig3_five_halves_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12087

/-! ### 1. Two-Terminal Endpoint Structure on Three Machines -/

/-- Prefix jobs ($j < k$) whose completion time strictly exceeds the current minimum machine
completion time $a = \min_i c_i$, equivalently those with an occupation or server slot at some
time $t \ge a$. -/
def relevantJobs {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) : Finset (Fin n) :=
  (prefixJobs n k).filter (fun j ↦ prefixMinComp p σ k < compTime p σ j)

theorem relevantJobs_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) :
    relevantJobs p σ k =
      (prefixJobs n k).filter (fun j ↦ prefixMinComp p σ k < compTime p σ j) := by rfl

@[simp, grind =]
theorem mem_relevantJobs {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k : ℕ} {j : Fin n} :
    j ∈ relevantJobs p σ k ↔ j.1 < k ∧ prefixMinComp p σ k < compTime p σ j := by
  simp [relevantJobs_def]

theorem mem_relevantJobs_iff_le_unloadTime {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} {j : Fin n} :
    j ∈ relevantJobs p σ k ↔ j.1 < k ∧ prefixMinComp p σ k ≤ unloadTime p σ j := by
  rw [mem_relevantJobs, le_unloadTime_iff_lt_compTime]

theorem mem_relevantJobs_iff_exists_ge_slot {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} {j : Fin n} :
    j ∈ relevantJobs p σ k ↔
      j.1 < k ∧ ∃ t, prefixMinComp p σ k ≤ t ∧
        (t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j) ∨
          t = σ.loadTime j ∨ t = unloadTime p σ j) := by
  rw [mem_relevantJobs_iff_le_unloadTime, exists_ge_slot_iff_le_unloadTime]

theorem IsLSPrefix.isTerminalInPrefix_of_mem_relevantJobs {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {k : ℕ} (hLS : IsLSPrefix p σ k) {j : Fin n}
    (hj : j ∈ relevantJobs p σ k) : IsTerminalInPrefix σ k j := by
  rw [mem_relevantJobs] at hj
  exact hLS.isTerminalInPrefix_of_lt_compTime hj.1 hj.2

theorem IsLSPrefix.machine_injOn_relevantJobs {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {k : ℕ} (hLS : IsLSPrefix p σ k) :
    Set.InjOn σ.machine (relevantJobs p σ k) := by
  intro j₁ hj₁ j₂ hj₂ hmach
  exact (hLS.isTerminalInPrefix_of_mem_relevantJobs hj₁).eq_of_machine_eq
    (hLS.isTerminalInPrefix_of_mem_relevantJobs hj₂) hmach

/-- On three machines, since at least one machine attains the minimum prefix completion time
$a$, at most two prefix jobs can remain active at or after time $a$. -/
theorem IsLSPrefix.card_relevantJobs_le_two {n : ℕ} {p : Fin n → ℕ} {σ : Schedule 3 n} {k : ℕ}
    (hLS : IsLSPrefix p σ k) : (relevantJobs p σ k).card ≤ 2 := by
  obtain ⟨i₀, hi₀⟩ := exists_prefixMachineComp_eq_prefixMinComp (by decide : 0 < 3) p σ k
  have hsub : (relevantJobs p σ k).image σ.machine ⊆ Finset.univ.erase i₀ := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro hmach
    rw [mem_relevantJobs] at hj
    have hle := compTime_le_prefixMachineComp p σ hj.1 hmach
    rw [hi₀] at hle
    omega
  calc (relevantJobs p σ k).card
      = ((relevantJobs p σ k).image σ.machine).card :=
        (Finset.card_image_of_injOn hLS.machine_injOn_relevantJobs).symm
    _ ≤ (Finset.univ.erase i₀).card := Finset.card_le_card hsub
    _ = 2 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]

theorem IsLSPrefix.relevantJobs_eq_pair_of_lt {n : ℕ} {p : Fin n → ℕ} {σ : Schedule 3 n} {k : ℕ}
    (hLS : IsLSPrefix p σ k) {X Y : Fin n}
    (hX : X ∈ relevantJobs p σ k) (hY : Y ∈ relevantJobs p σ k) (hXY : X < Y) :
    relevantJobs p σ k = {X, Y} := by
  have hsub : ({X, Y} : Finset (Fin n)) ⊆ relevantJobs p σ k := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    exact hj.elim (fun h ↦ h ▸ hX) (fun h ↦ h ▸ hY)
  have hcard_pair : ({X, Y} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt hXY)
  have hle : (relevantJobs p σ k).card ≤ ({X, Y} : Finset (Fin n)).card :=
    hcard_pair ▸ hLS.card_relevantJobs_le_two
  exact (Finset.eq_of_subset_of_card_le hsub hle).symm

private theorem exists_blocker_of_ge_minComp_lt_earliest {m n : ℕ} (p : Fin n → ℕ)
    (σ : Schedule m n) (k d t : ℕ)
    (hat : prefixMinComp p σ k ≤ t)
    (ht : t < earliestFeasible (prefixBusySlots p σ k) d (prefixMinComp p σ k)) :
    ∃ r ∈ relevantJobs p σ k,
      σ.loadTime r = t ∨ unloadTime p σ r = t ∨
        σ.loadTime r = t + d ∨ unloadTime p σ r = t + d := by
  rcases mem_or_add_mem_of_lt_earliestFeasible hat ht with hdir | hsh
  · rw [mem_prefixBusySlots] at hdir
    obtain ⟨r, hrk, hrt⟩ := hdir
    have hrU : prefixMinComp p σ k ≤ unloadTime p σ r := by
      have := loadTime_lt_unloadTime p σ r
      rcases hrt with h | h <;> omega
    refine ⟨r, mem_relevantJobs_iff_le_unloadTime.mpr ⟨hrk, hrU⟩, ?_⟩
    rcases hrt with h | h <;> tauto
  · rw [mem_prefixBusySlots] at hsh
    obtain ⟨r, hrk, hrt⟩ := hsh
    have hrU : prefixMinComp p σ k ≤ unloadTime p σ r := by
      have := loadTime_lt_unloadTime p σ r
      rcases hrt with h | h <;> omega
    refine ⟨r, mem_relevantJobs_iff_le_unloadTime.mpr ⟨hrk, hrU⟩, ?_⟩
    rcases hrt with h | h <;> tauto

private theorem loadTime_le_minComp_of_min_relevant {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} (hLS : IsLSPrefix p σ k) {X : Fin n} (hX : X ∈ relevantJobs p σ k)
    (hmin : ∀ j ∈ relevantJobs p σ k, X ≤ j) :
    σ.loadTime X ≤ prefixMinComp p σ k ∧ prefixMinComp p σ k ≤ unloadTime p σ X := by
  have hX' := mem_relevantJobs_iff_le_unloadTime.mp hX
  refine ⟨?_, hX'.2⟩
  by_contra hlt
  push Not at hlt
  have hload := hLS.loadTime_eq_of_prefixMinComp hX'.1
  have hmono : prefixMinComp p σ X.1 ≤ prefixMinComp p σ k := prefixMinComp_mono p σ hX'.1.le
  have hnot := not_isServerFeasible_of_lt_earliestFeasible hmono (hload ▸ hlt)
  rw [isServerFeasible_iff] at hnot
  have hmem : prefixMinComp p σ k ∈ prefixBusySlots p σ X.1 ∨
      prefixMinComp p σ k + offset p X ∈ prefixBusySlots p σ X.1 := by
    by_contra hcon; push Not at hcon; exact hnot hcon
  rcases hmem with hdir | hsh
  · rw [mem_prefixBusySlots] at hdir
    obtain ⟨j, hjX, hjt⟩ := hdir
    have hjU : prefixMinComp p σ k ≤ unloadTime p σ j := by
      have := loadTime_lt_unloadTime p σ j
      rcases hjt with hL | hU <;> omega
    have hj_rel : j ∈ relevantJobs p σ k :=
      mem_relevantJobs_iff_le_unloadTime.mpr ⟨hjX.trans hX'.1, hjU⟩
    have hXj := hmin j hj_rel
    rw [Fin.le_def] at hXj
    omega
  · rw [mem_prefixBusySlots] at hsh
    obtain ⟨j, hjX, hjt⟩ := hsh
    have hjU : prefixMinComp p σ k ≤ unloadTime p σ j := by
      have := loadTime_lt_unloadTime p σ j
      rcases hjt with hL | hU <;> omega
    have hj_rel : j ∈ relevantJobs p σ k :=
      mem_relevantJobs_iff_le_unloadTime.mpr ⟨hjX.trans hX'.1, hjU⟩
    have hXj := hmin j hj_rel
    rw [Fin.le_def] at hXj
    omega

private theorem two_terminal_pair_three {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {k : ℕ} (hLS : IsLSPrefix p σ k) {X Y : Fin n}
    (hX : X ∈ relevantJobs p σ k) (hY : Y ∈ relevantJobs p σ k) (hXY : X < Y) :
    (prefixMinComp p σ k < σ.loadTime Y → σ.loadTime Y ≤ prefixMinComp p σ k + 2) ∧
      (σ.loadTime Y = prefixMinComp p σ k + 2 →
        σ.loadTime X = prefixMinComp p σ k ∧
          unloadTime p σ X = prefixMinComp p σ k + offset p Y + 1) := by
  have hpair := hLS.relevantJobs_eq_pair_of_lt hX hY hXY
  have hmin : ∀ j ∈ relevantJobs p σ k, X ≤ j := by
    intro j hj
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hj
    exact hj.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ hXY.le)
  obtain ⟨hLX_le, hUX_ge⟩ := loadTime_le_minComp_of_min_relevant hLS hX hmin
  have hY' := mem_relevantJobs_iff_le_unloadTime.mp hY
  have hdX : 2 ≤ offset p X := two_le_offset hp X
  have hdY : 2 ≤ offset p Y := two_le_offset hp Y
  have hUX_def : unloadTime p σ X = σ.loadTime X + offset p X := unloadTime_def p σ X
  have hblock : ∀ t, prefixMinComp p σ k ≤ t → t < σ.loadTime Y →
      t = σ.loadTime X ∨ t = unloadTime p σ X ∨ t + offset p Y = unloadTime p σ X := by
    intro t hat ht
    have hload := hLS.loadTime_eq_of_prefixMinComp hY'.1
    have hmono : prefixMinComp p σ Y.1 ≤ prefixMinComp p σ k := prefixMinComp_mono p σ hY'.1.le
    have hnot := not_isServerFeasible_of_lt_earliestFeasible (hmono.trans hat) (hload ▸ ht)
    rw [isServerFeasible_iff] at hnot
    have hmem : t ∈ prefixBusySlots p σ Y.1 ∨
        t + offset p Y ∈ prefixBusySlots p σ Y.1 := by
      by_contra hcon; push Not at hcon; exact hnot hcon
    rcases hmem with hdir | hsh
    · rw [mem_prefixBusySlots] at hdir
      obtain ⟨j, hjY, hjt⟩ := hdir
      have hjU : prefixMinComp p σ k ≤ unloadTime p σ j := by
        have := loadTime_lt_unloadTime p σ j
        rcases hjt with h | h <;> omega
      have hj_rel : j ∈ relevantJobs p σ k :=
        mem_relevantJobs_iff_le_unloadTime.mpr ⟨hjY.trans hY'.1, hjU⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hj_rel
      rcases hj_rel with h | h
      · rw [h] at hjt
        rcases hjt with hL | hU <;> [exact Or.inl hL.symm; exact Or.inr (Or.inl hU.symm)]
      · rw [h] at hjY; exact False.elim (lt_irrefl Y.1 hjY)
    · rw [mem_prefixBusySlots] at hsh
      obtain ⟨j, hjY, hjt⟩ := hsh
      have hjU : prefixMinComp p σ k ≤ unloadTime p σ j := by
        have := loadTime_lt_unloadTime p σ j
        rcases hjt with h | h <;> omega
      have hj_rel : j ∈ relevantJobs p σ k :=
        mem_relevantJobs_iff_le_unloadTime.mpr ⟨hjY.trans hY'.1, hjU⟩
      rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hj_rel
      rcases hj_rel with h | h
      · rw [h] at hjt
        rcases hjt with hL | hU
        · omega
        · exact Or.inr (Or.inr hU.symm)
      · rw [h] at hjY; exact False.elim (lt_irrefl Y.1 hjY)
  refine ⟨fun _ ↦ ?_, fun hLY ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hb1 := hblock (prefixMinComp p σ k + 1) (by omega) (by omega)
    have hb2 := hblock (prefixMinComp p σ k + 2) (by omega) (by omega)
    omega
  · have hb0 := hblock (prefixMinComp p σ k) le_rfl (by omega)
    have hb1 := hblock (prefixMinComp p σ k + 1) (by omega) (by omega)
    rcases hb1 with hL | hU | hsh
    · omega
    · have : prefixMinComp p σ k = σ.loadTime X := by omega
      omega
    · have hUX_eq : unloadTime p σ X = prefixMinComp p σ k + offset p Y + 1 := by omega
      have hLX_eq : σ.loadTime X = prefixMinComp p σ k := by omega
      exact ⟨hLX_eq, hUX_eq⟩

/-- **Two-terminal endpoint structure on three machines**: in an LS prefix on three machines with
minimum machine completion time $a = \min_i c_i$, the first relevant job $X$ satisfies
$S_X \le a \le U_X$; if a second relevant job $Y$ ($X < Y$) exists with $a < S_Y$, then
$S_Y \le a + 2$, and the boundary case $S_Y = a + 2$ forces $S_X = a$ and
$U_X = a + d_Y + 1$. -/
theorem two_terminal_endpoint_three {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {k : ℕ} (hLS : IsLSPrefix p σ k) {X : Fin n}
    (hX : X ∈ relevantJobs p σ k) (hmin : ∀ j ∈ relevantJobs p σ k, X ≤ j) :
    (σ.loadTime X ≤ prefixMinComp p σ k ∧ prefixMinComp p σ k ≤ unloadTime p σ X) ∧
      ∀ {Y : Fin n}, Y ∈ relevantJobs p σ k → X < Y →
        (prefixMinComp p σ k < σ.loadTime Y → σ.loadTime Y ≤ prefixMinComp p σ k + 2) ∧
          (σ.loadTime Y = prefixMinComp p σ k + 2 →
            σ.loadTime X = prefixMinComp p σ k ∧
              unloadTime p σ X = prefixMinComp p σ k + offset p Y + 1) :=
  ⟨loadTime_le_minComp_of_min_relevant hLS hX hmin,
    fun hY hXY ↦ two_terminal_pair_three hp hLS hX hY hXY⟩

/-- Shifted-by-$a$ integer form of the two-terminal endpoint structure: setting
$L_j = S_j - a$ and $U_j = U_j^{\mathrm{abs}} - a$, we have $L_X \le 0 \le U_X$,
$0 < L_Y \implies L_Y \le 2$, and $L_Y = 2 \implies L_X = 0 \land U_X = d_Y + 1$. -/
theorem two_terminal_endpoint_three_int {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {k : ℕ} (hLS : IsLSPrefix p σ k) {X : Fin n}
    (hX : X ∈ relevantJobs p σ k) (hmin : ∀ j ∈ relevantJobs p σ k, X ≤ j) :
    let a : ℤ := prefixMinComp p σ k
    ((σ.loadTime X : ℤ) - a ≤ 0 ∧ 0 ≤ (unloadTime p σ X : ℤ) - a) ∧
      ∀ {Y : Fin n}, Y ∈ relevantJobs p σ k → X < Y →
        (0 < (σ.loadTime Y : ℤ) - a → (σ.loadTime Y : ℤ) - a ≤ 2) ∧
          ((σ.loadTime Y : ℤ) - a = 2 →
            (σ.loadTime X : ℤ) - a = 0 ∧
              (unloadTime p σ X : ℤ) - a = (offset p Y : ℤ) + 1) := by
  have h := two_terminal_endpoint_three hp hLS hX hmin
  dsimp only
  refine ⟨⟨by omega, by omega⟩, fun hY hXY ↦ ?_⟩
  have h2 := h.2 hY hXY
  refine ⟨fun hgt ↦ by have := h2.1 (by omega); omega, fun heq ↦ ?_⟩
  have h3 := h2.2 (by omega)
  omega

/-! ### 2. Local Blocking Density on Three Machines -/

private theorem prefixServerBusy_eq_one {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k t : ℕ} (ht : t ∈ prefixBusySlots p σ k) : prefixServerBusy p σ k t = 1 := by
  rw [prefixServerBusy_def]
  split_ifs
  rfl

private theorem sum_natCast_int (s : Finset ℕ) (f : ℕ → ℕ) :
    ((∑ t ∈ s, f t : ℕ) : ℤ) = ∑ t ∈ s, (f t : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem exists_pair_of_card_eq_two {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.card = 2) : ∃ x y, x < y ∧ s = {x, y} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x, y, hlt, rfl⟩
  · exact ⟨y, x, hgt, Finset.pair_comm x y⟩

private theorem one_le_prefixMachineOcc_of_mem {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k t : ℕ} {j : Fin n} (hj : j.1 < k) (ht : t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j)) :
    1 ≤ prefixMachineOcc p σ k t := by
  rw [prefixMachineOcc_def]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨mem_prefixJobs.mpr hj, ht⟩⟩

private theorem two_le_prefixMachineOcc_of_mem {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} {j₁ j₂ : Fin n} (t : ℕ) (hne : j₁ ≠ j₂) (hj₁ : j₁.1 < k) (hj₂ : j₂.1 < k)
    (ht₁ : t ∈ Finset.Ico (σ.loadTime j₁) (compTime p σ j₁))
    (ht₂ : t ∈ Finset.Ico (σ.loadTime j₂) (compTime p σ j₂)) :
    2 ≤ prefixMachineOcc p σ k t := by
  rw [prefixMachineOcc_def]
  have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆
      (prefixJobs n k).filter (fun j ↦ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨mem_prefixJobs.mpr hj₁, ht₁⟩
    · exact Finset.mem_filter.mpr ⟨mem_prefixJobs.mpr hj₂, ht₂⟩
  calc 2 = ({j₁, j₂} : Finset (Fin n)).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

private theorem blocking_interval_structure {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {k d : ℕ} (hpre : IsLSPrefix p σ k) (hd : 2 ≤ d) :
    let a := prefixMinComp p σ k
    let S := earliestFeasible (prefixBusySlots p σ k) d a
    (∀ t ∈ Finset.Ico a S, 1 ≤ prefixMachineOcc p σ k t) ∧
      (∀ t₁ ∈ Finset.Ico a (S - 1), prefixResource p σ k t₁ = 1 →
        ∀ t₂ ∈ Finset.Ico a (S - 1), prefixResource p σ k t₂ = 1 → t₁ = t₂) ∧
      (∀ t ∈ Finset.Ico a (S - 1), prefixResource p σ k t = 1 →
        3 ≤ prefixResource p σ k (t + 1)) := by
  intro a S
  have hcard : (relevantJobs p σ k).card ≤ 2 := hpre.card_relevantJobs_le_two
  rcases Nat.le_iff_lt_or_eq.mp hcard with hlt2 | hcard2
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_lt_of_le hlt2 (by omega : 2 ≤ 2)) with
        hcard0 | hcard1
    · have h0 : (relevantJobs p σ k).card = 0 := by omega
      have hempty : relevantJobs p σ k = ∅ := Finset.card_eq_zero.mp h0
      have haS : S ≤ a := by
        by_contra hlt
        push Not at hlt
        obtain ⟨r, hr, _⟩ :=
          exists_blocker_of_ge_minComp_lt_earliest p σ k d a le_rfl (by omega)
        rw [hempty] at hr
        exact Finset.notMem_empty r hr
      refine ⟨fun t ht ↦ ?_, fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩ <;>
        · simp only [Finset.mem_Ico] at ht; omega
    · obtain ⟨X, hrel⟩ := Finset.card_eq_one.mp hcard1
      have hX : X ∈ relevantJobs p σ k := hrel ▸ Finset.mem_singleton_self X
      have hmin : ∀ j ∈ relevantJobs p σ k, X ≤ j := fun j hj ↦ by
        rw [hrel, Finset.mem_singleton] at hj; exact hj ▸ le_rfl
      obtain ⟨hLX_le, hUX_ge⟩ := loadTime_le_minComp_of_min_relevant hpre hX hmin
      have hX_mem := mem_relevantJobs.mp hX
      have hCX_eq := compTime_eq_unloadTime_add_one p σ X
      have hdX : 2 ≤ offset p X := two_le_offset hp X
      have hUX_def := unloadTime_def p σ X
      have hblock : ∀ t, a ≤ t → t < S →
          t = σ.loadTime X ∨ t = unloadTime p σ X ∨ t + d = unloadTime p σ X := by
        intro t hat ht
        obtain ⟨r, hr, hrt⟩ := exists_blocker_of_ge_minComp_lt_earliest p σ k d t hat ht
        rw [hrel, Finset.mem_singleton] at hr; subst hr
        rcases hrt with h1 | h2 | h3 | h4
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl h2.symm)
        · omega
        · exact Or.inr (Or.inr h4.symm)
      have hS_le : S ≤ a + 2 := by
        by_contra hgt
        push Not at hgt
        have hb1 := hblock (a + 1) (by omega) (by omega)
        have hb2 := hblock (a + 2) (by omega) (by omega)
        omega
      have ha_ge2 : S = a + 2 → 2 ≤ prefixResource p σ k a := by
        intro hSa2
        have hb0 := hblock a le_rfl (by omega)
        have hb1 := hblock (a + 1) (by omega) (by omega)
        have hLX_eq : σ.loadTime X = a := by
          rcases hb1 with h1 | h2 | h3
          · omega
          · rcases hb0 with h0 | h0 | h0 <;> omega
          · rcases hb0 with h0 | h0 | h0 <;> omega
        have hOcc : 1 ≤ prefixMachineOcc p σ k a :=
          one_le_prefixMachineOcc_of_mem hX_mem.1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        have hSrv : prefixServerBusy p σ k a = 1 :=
          prefixServerBusy_eq_one (hLX_eq ▸ loadTime_mem_prefixBusySlots p σ hX_mem.1)
        rw [prefixResource_def]; omega
      refine ⟨fun t ht ↦ ?_, fun t₁ ht₁ hR₁ ↦ ?_, fun t ht hR ↦ ?_⟩
      · rw [Finset.mem_Ico] at ht
        have := hblock t ht.1 ht.2
        exact one_le_prefixMachineOcc_of_mem hX_mem.1 (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      · rw [Finset.mem_Ico] at ht₁
        have h2 := ha_ge2 (by omega)
        rw [show t₁ = a by omega] at hR₁
        omega
      · rw [Finset.mem_Ico] at ht
        have h2 := ha_ge2 (by omega)
        rw [show t = a by omega] at hR
        omega
  · obtain ⟨X, Y, hXY, hrel⟩ := exists_pair_of_card_eq_two hcard2
    have hX : X ∈ relevantJobs p σ k := hrel ▸ Finset.mem_insert_self X {Y}
    have hY : Y ∈ relevantJobs p σ k :=
      hrel ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self Y)
    have hmin : ∀ j ∈ relevantJobs p σ k, X ≤ j := fun j hj ↦ by
      rw [hrel, Finset.mem_insert, Finset.mem_singleton] at hj
      exact hj.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ hXY.le)
    obtain ⟨⟨hLX_le, hUX_ge⟩, h2⟩ := two_terminal_endpoint_three hp hpre hX hmin
    obtain ⟨hLY_le2, hLY_eq2⟩ := h2 hY hXY
    have hX_mem := mem_relevantJobs.mp hX
    have hY_mem := mem_relevantJobs.mp hY
    have hUY_ge : a ≤ unloadTime p σ Y :=
      (le_unloadTime_iff_lt_compTime p σ Y a).mpr hY_mem.2
    have hCX_eq := compTime_eq_unloadTime_add_one p σ X
    have hCY_eq := compTime_eq_unloadTime_add_one p σ Y
    have hdY : 2 ≤ offset p Y := two_le_offset hp Y
    have hOcc : ∀ t ∈ Finset.Ico a S, 1 ≤ prefixMachineOcc p σ k t := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      obtain ⟨r, hr, hrt⟩ := exists_blocker_of_ge_minComp_lt_earliest p σ k d t ht.1 ht.2
      rw [hrel, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h
      · rw [h] at hrt
        have hUC : t < compTime p σ X := by
          have := loadTime_lt_unloadTime p σ X
          rcases hrt with h1 | h1 | h1 | h1 <;> omega
        exact one_le_prefixMachineOcc_of_mem hX_mem.1 (Finset.mem_Ico.mpr ⟨by omega, hUC⟩)
      · rw [h] at hrt
        have hUC : t < compTime p σ Y := by
          have := loadTime_lt_unloadTime p σ Y
          rcases hrt with h1 | h1 | h1 | h1 <;> omega
        by_cases hLYt : σ.loadTime Y ≤ t
        · exact one_le_prefixMachineOcc_of_mem hY_mem.1 (Finset.mem_Ico.mpr ⟨hLYt, hUC⟩)
        · have haLY : a < σ.loadTime Y := by omega
          have hle2 := hLY_le2 haLY
          have hsub : σ.loadTime X ≤ t ∧ t < compTime p σ X := by
            rcases Nat.lt_or_eq_of_le hle2 with h1 | h2'
            · omega
            · obtain ⟨hLXa, hUXa⟩ := hLY_eq2 h2'
              omega
          exact one_le_prefixMachineOcc_of_mem hX_mem.1 (Finset.mem_Ico.mpr hsub)
    have hsparse_next : ∀ t ∈ Finset.Ico a (S - 1), prefixResource p σ k t = 1 →
        t + 1 = σ.loadTime Y ∧ 3 ≤ prefixResource p σ k (t + 1) := by
      intro t ht hR
      rw [Finset.mem_Ico] at ht
      have hOcc_t : 1 ≤ prefixMachineOcc p σ k t := hOcc t (Finset.mem_Ico.mpr ⟨ht.1, by omega⟩)
      rw [prefixResource_def] at hR
      have hOcc1 : prefixMachineOcc p σ k t = 1 := by omega
      have hSrv0 : prefixServerBusy p σ k t = 0 := by omega
      have ht_not_mem : t ∉ prefixBusySlots p σ k := by
        intro hmem
        have := prefixServerBusy_eq_one hmem
        omega
      have ht_ne_LX : t ≠ σ.loadTime X :=
        fun h ↦ ht_not_mem (h ▸ loadTime_mem_prefixBusySlots p σ hX_mem.1)
      have ht_ne_UX : t ≠ unloadTime p σ X :=
        fun h ↦ ht_not_mem (h ▸ unloadTime_mem_prefixBusySlots p σ hX_mem.1)
      have ht_ne_LY : t ≠ σ.loadTime Y :=
        fun h ↦ ht_not_mem (h ▸ loadTime_mem_prefixBusySlots p σ hY_mem.1)
      have ht_ne_UY : t ≠ unloadTime p σ Y :=
        fun h ↦ ht_not_mem (h ▸ unloadTime_mem_prefixBusySlots p σ hY_mem.1)
      by_cases htLY : t < σ.loadTime Y
      · have haLY : a < σ.loadTime Y := by omega
        have hle2 := hLY_le2 haLY
        have ht1 : t + 1 = σ.loadTime Y := by
          rcases Nat.lt_or_eq_of_le hle2 with h1 | h2'
          · omega
          · obtain ⟨hLXa, _⟩ := hLY_eq2 h2'
            omega
        have hX_active : t + 1 ∈ Finset.Ico (σ.loadTime X) (compTime p σ X) := by
          rw [Finset.mem_Ico]
          rcases Nat.lt_or_eq_of_le hle2 with h1 | h2'
          · omega
          · obtain ⟨hLXa, hUXa⟩ := hLY_eq2 h2'
            omega
        have hY_active : t + 1 ∈ Finset.Ico (σ.loadTime Y) (compTime p σ Y) := by
          rw [Finset.mem_Ico]
          have := loadTime_lt_compTime p σ Y
          omega
        have hOcc2 := two_le_prefixMachineOcc_of_mem (t + 1) (ne_of_lt hXY) hX_mem.1 hY_mem.1
          hX_active hY_active
        have hSrv1 : prefixServerBusy p σ k (t + 1) = 1 :=
          prefixServerBusy_eq_one (ht1 ▸ loadTime_mem_prefixBusySlots p σ hY_mem.1)
        refine ⟨ht1, ?_⟩
        rw [prefixResource_def]
        omega
      · exfalso
        have hLYt : σ.loadTime Y ≤ t := by omega
        have hnot_both : ¬ (t < compTime p σ X ∧ t < compTime p σ Y) := by
          rintro ⟨hCX, hCY⟩
          have hOcc2 := two_le_prefixMachineOcc_of_mem t (ne_of_lt hXY) hX_mem.1 hY_mem.1
            (Finset.mem_Ico.mpr ⟨by omega, hCX⟩) (Finset.mem_Ico.mpr ⟨hLYt, hCY⟩)
          omega
        have hsh : t + d ∈ prefixBusySlots p σ k := by
          have := mem_or_add_mem_of_lt_earliestFeasible ht.1 (by omega : t < S)
          exact this.resolve_left ht_not_mem
        rw [mem_prefixBusySlots] at hsh
        obtain ⟨r, hrk, hr_eq⟩ := hsh
        have hrU : a ≤ unloadTime p σ r := by
          have := loadTime_lt_unloadTime p σ r
          rcases hr_eq with h | h <;> omega
        have hr_rel : r ∈ relevantJobs p σ k :=
          mem_relevantJobs_iff_le_unloadTime.mpr ⟨hrk, hrU⟩
        rw [hrel, Finset.mem_insert, Finset.mem_singleton] at hr_rel
        have ht1_lt : t + 1 < S := by omega
        obtain ⟨r', hr'rel, hr't⟩ :=
          exists_blocker_of_ge_minComp_lt_earliest p σ k d (t + 1) (by omega) ht1_lt
        rw [hrel, Finset.mem_insert, Finset.mem_singleton] at hr'rel
        rcases hr_rel with h | h
        · rw [h] at hr_eq
          have hUX_eq : unloadTime p σ X = t + d := by
            rcases hr_eq with h1 | h1 <;> omega
          have hCY_le : compTime p σ Y ≤ t := by omega
          rcases hr'rel with h' | h'
          · rw [h'] at hr't; rcases hr't with h1 | h1 | h1 | h1 <;> omega
          · rw [h'] at hr't; rcases hr't with h1 | h1 | h1 | h1 <;> omega
        · rw [h] at hr_eq
          have hUY_eq : unloadTime p σ Y = t + d := by
            rcases hr_eq with h1 | h1 <;> omega
          have hCX_le : compTime p σ X ≤ t := by omega
          rcases hr'rel with h' | h'
          · rw [h'] at hr't; rcases hr't with h1 | h1 | h1 | h1 <;> omega
          · rw [h'] at hr't; rcases hr't with h1 | h1 | h1 | h1 <;> omega
    refine ⟨hOcc, fun t₁ ht₁ hR₁ t₂ ht₂ hR₂ ↦ ?_, fun t ht hR ↦ (hsparse_next t ht hR).2⟩
    have h1 := (hsparse_next t₁ ht₁ hR₁).1
    have h2 := (hsparse_next t₂ ht₂ hR₂).1
    omega

private theorem sum_Ico_charge_cases {f : ℕ → ℕ} {a T : ℕ} (haT : a < T)
    (h1 : ∀ t ∈ Finset.Ico a T, 1 ≤ f t)
    (hsparse : ∀ t₁ ∈ Finset.Ico a (T - 1), f t₁ = 1 →
      ∀ t₂ ∈ Finset.Ico a (T - 1), f t₂ = 1 → t₁ = t₂)
    (hnext : ∀ t ∈ Finset.Ico a (T - 1), f t = 1 → 3 ≤ f (t + 1)) :
    2 * (T - a) ≤ ∑ t ∈ Finset.Ico a T, f t ∨
      2 * (T - 1 - a) ≤ ∑ t ∈ Finset.Ico a (T - 1), f t := by
  classical
  have hsplit : Finset.Ico a T = insert (T - 1) (Finset.Ico a (T - 1)) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : T - 1 ∉ Finset.Ico a (T - 1) := by simp
  by_cases hex : ∃ t₀ ∈ Finset.Ico a (T - 1), f t₀ = 1
  · obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hex
    have ht₀_ico := Finset.mem_Ico.mp ht₀_mem
    have h3 : 3 ≤ f (t₀ + 1) := hnext t₀ ht₀_mem ht₀_eq
    by_cases htop : t₀ + 1 = T - 1
    · left
      rw [hsplit, Finset.sum_insert hnotmem]
      have hsplit2 := Finset.add_sum_erase (Finset.Ico a (T - 1)) f ht₀_mem
      have hmid : ∑ t ∈ (Finset.Ico a (T - 1)).erase t₀, 2 ≤
          ∑ t ∈ (Finset.Ico a (T - 1)).erase t₀, f t := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mem_erase] at ht
        have ht_ico := Finset.mem_Ico.mp ht.2
        have hft1 : 1 ≤ f t := h1 t (Finset.mem_Ico.mpr ⟨ht_ico.1, by omega⟩)
        have hft_ne : f t ≠ 1 := fun heq ↦ ht.1 (hsparse t ht.2 heq t₀ ht₀_mem ht₀_eq)
        omega
      simp only [Finset.sum_const, Finset.card_erase_of_mem ht₀_mem, Nat.card_Ico,
        smul_eq_mul] at hmid
      have hlast_eq : f (T - 1) = f (t₀ + 1) := congrArg f htop.symm
      omega
    · right
      have ht₁_mem : t₀ + 1 ∈ (Finset.Ico a (T - 1)).erase t₀ := by
        rw [Finset.mem_erase, Finset.mem_Ico]; omega
      have hsplit1 := Finset.add_sum_erase (Finset.Ico a (T - 1)) f ht₀_mem
      have hsplit2 := Finset.add_sum_erase ((Finset.Ico a (T - 1)).erase t₀) f ht₁_mem
      have hmid : ∑ t ∈ ((Finset.Ico a (T - 1)).erase t₀).erase (t₀ + 1), 2 ≤
          ∑ t ∈ ((Finset.Ico a (T - 1)).erase t₀).erase (t₀ + 1), f t := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at ht
        have ht_ico := Finset.mem_Ico.mp ht.2.2
        have hft1 : 1 ≤ f t := h1 t (Finset.mem_Ico.mpr ⟨ht_ico.1, by omega⟩)
        have hft_ne : f t ≠ 1 := fun heq ↦ ht.2.1 (hsparse t ht.2.2 heq t₀ ht₀_mem ht₀_eq)
        omega
      simp only [Finset.sum_const, Finset.card_erase_of_mem ht₁_mem,
        Finset.card_erase_of_mem ht₀_mem, Nat.card_Ico, smul_eq_mul] at hmid
      omega
  · push Not at hex
    right
    have hmid : ∑ t ∈ Finset.Ico a (T - 1), 2 ≤ ∑ t ∈ Finset.Ico a (T - 1), f t := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht_ico := Finset.mem_Ico.mp ht
      have hft1 : 1 ≤ f t := h1 t (Finset.mem_Ico.mpr ⟨ht_ico.1, by omega⟩)
      have hft_ne : f t ≠ 1 := hex t ht
      omega
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hmid
    rw [Nat.mul_comm] at hmid
    exact hmid

private theorem sum_Ico_ge_two_mul_sub_one {f : ℕ → ℕ} {a T : ℕ}
    (h1 : ∀ t ∈ Finset.Ico a T, 1 ≤ f t)
    (hsparse : ∀ t₁ ∈ Finset.Ico a (T - 1), f t₁ = 1 →
      ∀ t₂ ∈ Finset.Ico a (T - 1), f t₂ = 1 → t₁ = t₂)
    (hnext : ∀ t ∈ Finset.Ico a (T - 1), f t = 1 → 3 ≤ f (t + 1)) :
    2 * ((T : ℤ) - (a : ℤ)) - 1 ≤ ∑ t ∈ Finset.Ico a T, (f t : ℤ) := by
  rw [← sum_natCast_int]
  rcases le_or_gt T a with hTa | haT
  · rw [Finset.Ico_eq_empty_of_le hTa, Finset.sum_empty]
    omega
  · have hsplit : ∑ t ∈ Finset.Ico a T, f t =
        f (T - 1) + ∑ t ∈ Finset.Ico a (T - 1), f t := by
      have h := Finset.insert_Ico_right_eq_Ico_add_one (show a ≤ T - 1 by omega)
      rw [show T - 1 + 1 = T by omega] at h
      rw [← h, Finset.sum_insert (by simp)]
    have htop1 : 1 ≤ f (T - 1) := h1 (T - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    rcases sum_Ico_charge_cases haT h1 hsparse hnext with hfull | hpref
    · omega
    · omega

private theorem sum_Ico_ge_two_mul_of_last_ge_two {f : ℕ → ℕ} {a T : ℕ} (haT : a < T)
    (h1 : ∀ t ∈ Finset.Ico a T, 1 ≤ f t)
    (hsparse : ∀ t₁ ∈ Finset.Ico a (T - 1), f t₁ = 1 →
      ∀ t₂ ∈ Finset.Ico a (T - 1), f t₂ = 1 → t₁ = t₂)
    (hnext : ∀ t ∈ Finset.Ico a (T - 1), f t = 1 → 3 ≤ f (t + 1))
    (hlast : 2 ≤ f (T - 1)) :
    2 * (T - a) ≤ ∑ t ∈ Finset.Ico a T, f t := by
  have hsplit : ∑ t ∈ Finset.Ico a T, f t =
      f (T - 1) + ∑ t ∈ Finset.Ico a (T - 1), f t := by
    have h := Finset.insert_Ico_right_eq_Ico_add_one (show a ≤ T - 1 by omega)
    rw [show T - 1 + 1 = T by omega] at h
    rw [← h, Finset.sum_insert (by simp)]
  rcases sum_Ico_charge_cases haT h1 hsparse hnext with hfull | hpref
  · exact hfull
  · omega

/-- **Local blocking density on three machines** (earliest-feasible version): when inserting a job
with offset $d \ge 2$ at the earliest server-feasible slot $S \ge a$ after prefix $k$, the
partial resource profile satisfies $\sum_{t=a}^{S-1} R_k(t) \ge 2(S - a) - 1$ in $\mathbb{Z}$. -/
theorem local_blocking_density_three_earliest {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {j : Fin n} (hpre : IsLSPrefix p σ j.1)
    (hS : σ.loadTime j =
      earliestFeasible (prefixBusySlots p σ j.1) (offset p j) (prefixMinComp p σ j.1)) :
    2 * ((σ.loadTime j : ℤ) - (prefixMinComp p σ j.1 : ℤ)) - 1 ≤
      ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (σ.loadTime j),
        (prefixResource p σ j.1 t : ℤ) := by
  have hd : 2 ≤ offset p j := two_le_offset hp j
  obtain ⟨hOcc, hsparse, hnext⟩ := blocking_interval_structure hp hpre hd
  rw [hS]
  refine sum_Ico_ge_two_mul_sub_one (fun t ht ↦ ?_) hsparse hnext
  have := hOcc t ht
  rw [prefixResource_def]
  omega

/-- **Local blocking density on three machines**: immediately before inserting job $j$ at loading
time $S_j$ on a machine available at $a = \min_i c_i$, the prefix resource profile satisfies
$\sum_{t=a}^{S_j - 1} R_j(t) \ge 2(S_j - a) - 1$ in $\mathbb{Z}$. -/
theorem local_blocking_density_three {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {j : Fin n} (hLS : IsLSPrefix p σ (j.1 + 1)) :
    2 * ((σ.loadTime j : ℤ) - (prefixMinComp p σ j.1 : ℤ)) - 1 ≤
      ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (σ.loadTime j),
        (prefixResource p σ j.1 t : ℤ) :=
  local_blocking_density_three_earliest hp (hLS.mono (Nat.le_succ j.1))
    (hLS.loadTime_eq_of_prefixMinComp (Nat.lt_succ_self j.1))

/-- Natural-number form of local blocking density when $a < S_j$. -/
theorem local_blocking_density_three_nat {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {j : Fin n} (hLS : IsLSPrefix p σ (j.1 + 1))
    (hlt : prefixMinComp p σ j.1 < σ.loadTime j) :
    2 * (σ.loadTime j - prefixMinComp p σ j.1) ≤
      (∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (σ.loadTime j), prefixResource p σ j.1 t) + 1 := by
  have hZ := local_blocking_density_three hp hLS
  rw [← sum_natCast_int] at hZ
  omega

/-! ### 3. Local Minimum-Increase Density on Three Machines -/

private theorem prefixMachineComp_succ_eq_compTime {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {j : Fin n} (hLS : IsLSPrefix p σ (j.1 + 1)) :
    prefixMachineComp p σ (j.1 + 1) (σ.machine j) = compTime p σ j := by
  apply le_antisymm
  · rw [prefixMachineComp_le_iff]
    intro j' hj' hmach
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
    · exact (hLS.compTime_le_loadTime_of_lt hlt (Nat.lt_succ_self j.1) hmach).trans
        (loadTime_lt_compTime p σ j).le
    · cases Fin.ext heq; exact le_rfl
  · exact compTime_le_prefixMachineComp p σ (Nat.lt_succ_self j.1) rfl

private theorem prefixMachineComp_succ_eq_of_ne {m n : ℕ} (p : Fin n → ℕ)
    (σ : Schedule m n) (j : Fin n) {i : Fin m} (hi : i ≠ σ.machine j) :
    prefixMachineComp p σ (j.1 + 1) i = prefixMachineComp p σ j.1 i := by
  apply le_antisymm
  · rw [prefixMachineComp_le_iff]
    intro j' hj' hmach
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | heq
    · exact compTime_le_prefixMachineComp p σ hlt hmach
    · exfalso; apply hi; rw [← hmach, Fin.ext heq]
  · exact prefixMachineComp_mono p σ (Nat.le_succ j.1) i

/-- **Local minimum-increase density on three machines**: if $a$ and $a'$ are the minimum machine
completion times before and after inserting job $j$, then the updated resource profile satisfies
$\sum_{t=a}^{a'-1} R_{\mathrm{new}}(t) \ge 2(a' - a)$. -/
theorem local_minimum_increase_density_three {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {j : Fin n} (hLS : IsLSPrefix p σ (j.1 + 1)) :
    2 * (prefixMinComp p σ (j.1 + 1) - prefixMinComp p σ j.1) ≤
      ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (prefixMinComp p σ (j.1 + 1)),
        prefixResource p σ (j.1 + 1) t := by
  set a := prefixMinComp p σ j.1
  set a' := prefixMinComp p σ (j.1 + 1)
  have ha_le : a ≤ a' := prefixMinComp_mono p σ (Nat.le_succ j.1)
  rcases eq_or_lt_of_le ha_le with heq | ha
  · rw [heq, Nat.sub_self, Nat.mul_zero]
    exact Nat.zero_le _
  · have hpre : IsLSPrefix p σ j.1 := hLS.mono (Nat.le_succ j.1)
    have hload := hLS.loadTime_eq_of_prefixMinComp (Nat.lt_succ_self j.1)
    have ha_le_S : a ≤ σ.loadTime j := by rw [hload]; exact le_earliestFeasible _ _ _
    have hCj_ge : a' ≤ compTime p σ j := by
      have h1 := prefixMinComp_le_prefixMachineComp p σ (j.1 + 1) (σ.machine j)
      rwa [prefixMachineComp_succ_eq_compTime hLS] at h1
    by_cases hSa' : σ.loadTime j < a'
    · obtain ⟨i₁, hi₁⟩ : ∃ i : Fin 3, i ≠ σ.machine j := by
        rcases eq_or_ne (σ.machine j) 0 with h | h
        · exact ⟨1, by rw [h]; decide⟩
        · exact ⟨0, h.symm⟩
      have ha'_le_i₁ : a' ≤ prefixMachineComp p σ j.1 i₁ := by
        have h1 := prefixMinComp_le_prefixMachineComp p σ (j.1 + 1) i₁
        rwa [prefixMachineComp_succ_eq_of_ne p σ j hi₁] at h1
      have hex₁ : ∃ r : Fin n, r.1 < j.1 ∧ σ.machine r = i₁ := by
        by_contra hno
        push Not at hno
        have hc0 : prefixMachineComp p σ j.1 i₁ ≤ 0 := by
          rw [prefixMachineComp_le_iff]
          intro r hr hmach
          exact False.elim (hno r hr hmach)
        omega
      obtain ⟨r₁, _, hterm₁, hcomp₁⟩ := hpre.exists_isTerminalInPrefix_of_exists_lt hex₁
      have hr₁_rel : r₁ ∈ relevantJobs p σ j.1 :=
        mem_relevantJobs.mpr ⟨(isTerminalInPrefix_iff.mp hterm₁).1, by omega⟩
      have hrel_ne : (relevantJobs p σ j.1).Nonempty := ⟨r₁, hr₁_rel⟩
      let X := (relevantJobs p σ j.1).min' hrel_ne
      have hX_mem : X ∈ relevantJobs p σ j.1 := Finset.min'_mem _ hrel_ne
      have hX_min : ∀ r ∈ relevantJobs p σ j.1, X ≤ r := fun r hr ↦ Finset.min'_le _ r hr
      obtain ⟨hLX_le, _⟩ := loadTime_le_minComp_of_min_relevant hpre hX_mem hX_min
      have hX_lt : X.1 < j.1 := (mem_relevantJobs.mp hX_mem).1
      have hX_term := hpre.isTerminalInPrefix_of_mem_relevantJobs hX_mem
      have hX_comp := hpre.compTime_eq_prefixMachineComp_of_isTerminal hX_term
      have hX_mach_ne : σ.machine X ≠ σ.machine j := by
        intro hmach
        have hcj := hLS.prefixMachineComp_eq_prefixMinComp (Nat.lt_succ_self j.1)
        rw [← hmach, hX_comp] at hcj
        have := (mem_relevantJobs.mp hX_mem).2
        omega
      have ha'_le_CX : a' ≤ compTime p σ X := by
        have h1 := prefixMinComp_le_prefixMachineComp p σ (j.1 + 1) (σ.machine X)
        rwa [prefixMachineComp_succ_eq_of_ne p σ j hX_mach_ne, hX_comp] at h1
      have hX_ne_j : X ≠ j := fun h ↦ by rw [h] at hX_lt; exact Nat.lt_irrefl j.1 hX_lt
      have hIco_ge2 : ∀ t ∈ Finset.Ico (σ.loadTime j) a',
          2 ≤ prefixResource p σ (j.1 + 1) t := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        have hOcc := two_le_prefixMachineOcc_of_mem (p := p) (σ := σ) (k := j.1 + 1) t hX_ne_j
          (Nat.lt_trans hX_lt (Nat.lt_succ_self j.1)) (Nat.lt_succ_self j.1)
          (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (Finset.mem_Ico.mpr ⟨ht.1, by omega⟩)
        rw [prefixResource_def]
        omega
      have hS_at : 3 ≤ prefixResource p σ (j.1 + 1) (σ.loadTime j) := by
        have hOcc := two_le_prefixMachineOcc_of_mem (p := p) (σ := σ) (k := j.1 + 1)
          (σ.loadTime j) hX_ne_j (Nat.lt_trans hX_lt (Nat.lt_succ_self j.1))
          (Nat.lt_succ_self j.1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
        have hSrv : prefixServerBusy p σ (j.1 + 1) (σ.loadTime j) = 1 :=
          prefixServerBusy_eq_one (loadTime_mem_prefixBusySlots p σ (Nat.lt_succ_self j.1))
        rw [prefixResource_def]
        omega
      have hsum_right :
          2 * ((a' : ℤ) - (σ.loadTime j : ℤ)) + 1 ≤
            ∑ t ∈ Finset.Ico (σ.loadTime j) a', (prefixResource p σ (j.1 + 1) t : ℤ) := by
        have hS_mem : σ.loadTime j ∈ Finset.Ico (σ.loadTime j) a' :=
          Finset.mem_Ico.mpr ⟨le_rfl, hSa'⟩
        have hsplit := Finset.add_sum_erase (Finset.Ico (σ.loadTime j) a')
          (fun t ↦ (prefixResource p σ (j.1 + 1) t : ℤ)) hS_mem
        have hrest : ∑ t ∈ (Finset.Ico (σ.loadTime j) a').erase (σ.loadTime j), (2 : ℤ) ≤
            ∑ t ∈ (Finset.Ico (σ.loadTime j) a').erase (σ.loadTime j),
              (prefixResource p σ (j.1 + 1) t : ℤ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht' := (Finset.mem_erase.mp ht).2
          exact_mod_cast hIco_ge2 t ht'
        simp only [Finset.sum_const, Finset.card_erase_of_mem hS_mem, Nat.card_Ico,
          nsmul_eq_mul] at hrest
        omega
      have hsum_left :
          2 * ((σ.loadTime j : ℤ) - (a : ℤ)) - 1 ≤
            ∑ t ∈ Finset.Ico a (σ.loadTime j), (prefixResource p σ (j.1 + 1) t : ℤ) := by
        have hcongr :
            ∑ t ∈ Finset.Ico a (σ.loadTime j), (prefixResource p σ (j.1 + 1) t : ℤ) =
              ∑ t ∈ Finset.Ico a (σ.loadTime j), (prefixResource p σ j.1 t : ℤ) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          rw [Finset.mem_Ico] at ht
          rw [prefixResource_succ_eq_of_lt_loadTime p σ j ht.2]
        rw [hcongr]
        exact local_blocking_density_three hp hLS
      have hcomb :=
        Finset.sum_Ico_consecutive (fun t ↦ (prefixResource p σ (j.1 + 1) t : ℤ)) ha_le_S hSa'.le
      have hZ : 2 * ((a' : ℤ) - (a : ℤ)) ≤
          ∑ t ∈ Finset.Ico a a', (prefixResource p σ (j.1 + 1) t : ℤ) := by
        linarith
      rw [← sum_natCast_int] at hZ
      omega
    · have ha'S : a' ≤ σ.loadTime j := by omega
      have hcongr :
          ∑ t ∈ Finset.Ico a a', prefixResource p σ (j.1 + 1) t =
            ∑ t ∈ Finset.Ico a a', prefixResource p σ j.1 t := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.mem_Ico] at ht
        exact prefixResource_succ_eq_of_lt_loadTime p σ j (lt_of_lt_of_le ht.2 ha'S)
      rw [hcongr]
      obtain ⟨i₀, hi₀⟩ :=
        exists_prefixMachineComp_eq_prefixMinComp (by decide : 0 < 3) p σ (j.1 + 1)
      have hi₀_ne : i₀ ≠ σ.machine j := by
        intro hmach
        rw [hmach, prefixMachineComp_succ_eq_compTime hLS] at hi₀
        have := loadTime_lt_compTime p σ j
        omega
      have hi₀_old : prefixMachineComp p σ j.1 i₀ = a' := by
        rw [← prefixMachineComp_succ_eq_of_ne p σ j hi₀_ne, hi₀]
      have hex₀ : ∃ r : Fin n, r.1 < j.1 ∧ σ.machine r = i₀ := by
        by_contra hno
        push Not at hno
        have hc0 : prefixMachineComp p σ j.1 i₀ ≤ 0 := by
          rw [prefixMachineComp_le_iff]
          intro r hr hmach
          exact False.elim (hno r hr hmach)
        omega
      obtain ⟨r, _, hterm, hcomp⟩ := hpre.exists_isTerminalInPrefix_of_exists_lt hex₀
      have hr_lt : r.1 < j.1 := (isTerminalInPrefix_iff.mp hterm).1
      have hr_C : compTime p σ r = a' := hcomp.trans hi₀_old
      have hr_U : unloadTime p σ r = a' - 1 := by
        have := compTime_eq_unloadTime_add_one p σ r
        omega
      have hlast_occ : 1 ≤ prefixMachineOcc p σ j.1 (a' - 1) := by
        have := loadTime_lt_unloadTime p σ r
        exact one_le_prefixMachineOcc_of_mem hr_lt (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hlast_srv : prefixServerBusy p σ j.1 (a' - 1) = 1 :=
        prefixServerBusy_eq_one (hr_U ▸ unloadTime_mem_prefixBusySlots p σ hr_lt)
      have hlast : 2 ≤ prefixResource p σ j.1 (a' - 1) := by
        rw [prefixResource_def]
        omega
      obtain ⟨hOcc, hsparse, hnext⟩ := blocking_interval_structure hp hpre (two_le_offset hp j)
      rw [← hload] at hOcc hsparse hnext
      refine sum_Ico_ge_two_mul_of_last_ge_two ha
        (fun t ht ↦ ?_) (fun t₁ ht₁ hR₁ t₂ ht₂ hR₂ ↦ ?_) (fun t ht hR ↦ ?_) hlast
      · have ht' := Finset.mem_Ico.mp ht
        have := hOcc t (Finset.mem_Ico.mpr ⟨ht'.1, lt_of_lt_of_le ht'.2 ha'S⟩)
        rw [prefixResource_def]
        omega
      · have ht₁' := Finset.mem_Ico.mp ht₁
        have ht₂' := Finset.mem_Ico.mp ht₂
        exact hsparse t₁ (Finset.mem_Ico.mpr ⟨ht₁'.1, by omega⟩) hR₁
          t₂ (Finset.mem_Ico.mpr ⟨ht₂'.1, by omega⟩) hR₂
      · have ht' := Finset.mem_Ico.mp ht
        exact hnext t (Finset.mem_Ico.mpr ⟨ht'.1, by omega⟩) hR

/-- Integer-cast form of the local minimum-increase density lemma. -/
theorem local_minimum_increase_density_three_int {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} {j : Fin n} (hLS : IsLSPrefix p σ (j.1 + 1)) :
    2 * ((prefixMinComp p σ (j.1 + 1) : ℤ) - (prefixMinComp p σ j.1 : ℤ)) ≤
      ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (prefixMinComp p σ (j.1 + 1)),
        (prefixResource p σ (j.1 + 1) t : ℤ) := by
  have hN := local_minimum_increase_density_three hp hLS
  have hmono := prefixMinComp_mono p σ (Nat.le_succ j.1)
  rw [← sum_natCast_int]
  omega

/-! ### 4. Minimum-Frontier Density on Three Machines -/

private theorem prefixJobs_succ_of_le {n k : ℕ} (hk : n ≤ k) :
    prefixJobs n (k + 1) = prefixJobs n k := by
  rw [prefixJobs_eq_univ_of_le hk, prefixJobs_eq_univ_of_le (hk.trans (Nat.le_succ k))]

private theorem prefixBusySlots_succ_of_le {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k : ℕ} (hk : n ≤ k) : prefixBusySlots p σ (k + 1) = prefixBusySlots p σ k := by
  simp only [prefixBusySlots_def, prefixJobs_succ_of_le hk]

private theorem prefixMachineComp_succ_of_le {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k : ℕ} (hk : n ≤ k) (i : Fin m) :
    prefixMachineComp p σ (k + 1) i = prefixMachineComp p σ k i := by
  simp only [prefixMachineComp_def, prefixJobs_succ_of_le hk]

private theorem prefixMinComp_succ_of_le {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k : ℕ} (hk : n ≤ k) : prefixMinComp p σ (k + 1) = prefixMinComp p σ k := by
  simp only [prefixMinComp_def, funext (prefixMachineComp_succ_of_le p σ hk)]

private theorem prefixResource_succ_of_le {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k : ℕ} (hk : n ≤ k) (t : ℕ) :
    prefixResource p σ (k + 1) t = prefixResource p σ k t := by
  simp only [prefixResource_def, prefixMachineOcc_def, prefixServerBusy_def,
    prefixJobs_succ_of_le hk, prefixBusySlots_succ_of_le p σ hk]

/-- **Minimum-frontier density on three machines**: for every LS prefix $k$, the cumulative
aggregate resource strictly before the minimum machine completion time $a = \min_i c_i$ satisfies
$\sum_{t=0}^{a-1} R_k(t) \ge 2a$. -/
theorem minimum_frontier_density_three {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} : ∀ {k : ℕ}, IsLSPrefix p σ k →
      2 * prefixMinComp p σ k ≤
        ∑ t ∈ Finset.range (prefixMinComp p σ k), prefixResource p σ k t
  | 0, _ => by simp
  | k + 1, hLS => by
    have ih := minimum_frontier_density_three hp (hLS.mono (Nat.le_succ k))
    by_cases hkn : k < n
    · let j : Fin n := ⟨k, hkn⟩
      change 2 * prefixMinComp p σ j.1 ≤
        ∑ t ∈ Finset.range (prefixMinComp p σ j.1), prefixResource p σ j.1 t at ih
      change IsLSPrefix p σ (j.1 + 1) at hLS
      have hinc := local_minimum_increase_density_three hp hLS
      have ha_le : prefixMinComp p σ j.1 ≤ prefixMinComp p σ (j.1 + 1) :=
        prefixMinComp_mono p σ (Nat.le_succ j.1)
      have hleft :
          ∑ t ∈ Finset.range (prefixMinComp p σ j.1), prefixResource p σ j.1 t ≤
            ∑ t ∈ Finset.range (prefixMinComp p σ j.1), prefixResource p σ (j.1 + 1) t :=
        Finset.sum_le_sum fun t _ ↦ prefixResource_mono p σ (Nat.le_succ j.1) t
      have hsplit :
          ∑ t ∈ Finset.range (prefixMinComp p σ j.1), prefixResource p σ (j.1 + 1) t +
              ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (prefixMinComp p σ (j.1 + 1)),
                prefixResource p σ (j.1 + 1) t =
            ∑ t ∈ Finset.range (prefixMinComp p σ (j.1 + 1)), prefixResource p σ (j.1 + 1) t := by
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact Finset.sum_Ico_consecutive (prefixResource p σ (j.1 + 1)) (Nat.zero_le _) ha_le
      change 2 * prefixMinComp p σ (j.1 + 1) ≤
        ∑ t ∈ Finset.range (prefixMinComp p σ (j.1 + 1)), prefixResource p σ (j.1 + 1) t
      omega
    · have hnk : n ≤ k := by omega
      rwa [prefixMinComp_succ_of_le p σ hnk,
        Finset.sum_congr rfl (fun t _ ↦ prefixResource_succ_of_le p σ hnk t)]

/-! ### 5. The 5/2-Approximation Guarantee for LS on Three Machines -/

private theorem sum_Ico_resourceProfile_job_tail {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (j : Fin n) :
    execLen p j + 2 ≤
      ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), resourceProfile p σ t := by
  have hOcc :
      execLen p j ≤
        ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), machineOcc p σ t := by
    have h1 : ∀ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), 1 ≤ machineOcc p σ t := by
      intro t ht
      rw [machineOcc_def]
      exact one_le_prefixMachineOcc_of_mem j.2 ht
    calc execLen p j
        = (Finset.Ico (σ.loadTime j) (compTime p σ j)).card := by
          rw [Nat.card_Ico, compTime_def]; omega
      _ = ∑ _t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), 1 := by simp
      _ ≤ ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), machineOcc p σ t :=
          Finset.sum_le_sum h1
  have hSrv :
      2 ≤ ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), serverBusy p σ t := by
    have hLU := loadTime_lt_unloadTime p σ j
    have hUC := compTime_eq_unloadTime_add_one p σ j
    have hL_mem : σ.loadTime j ∈ Finset.Ico (σ.loadTime j) (compTime p σ j) :=
      Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hU_mem : unloadTime p σ j ∈ Finset.Ico (σ.loadTime j) (compTime p σ j) :=
      Finset.mem_Ico.mpr ⟨hLU.le, by omega⟩
    have hsub : ({σ.loadTime j, unloadTime p σ j} : Finset ℕ) ⊆
        Finset.Ico (σ.loadTime j) (compTime p σ j) := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      exact ht.elim (fun h ↦ h ▸ hL_mem) (fun h ↦ h ▸ hU_mem)
    have hL_busy : serverBusy p σ (σ.loadTime j) = 1 := by
      rw [serverBusy_def]; exact prefixServerBusy_eq_one (loadTime_mem_prefixBusySlots p σ j.2)
    have hU_busy : serverBusy p σ (unloadTime p σ j) = 1 := by
      rw [serverBusy_def]; exact prefixServerBusy_eq_one (unloadTime_mem_prefixBusySlots p σ j.2)
    have hsum_pair :
        ∑ t ∈ ({σ.loadTime j, unloadTime p σ j} : Finset ℕ), serverBusy p σ t = 2 := by
      rw [Finset.sum_pair (ne_of_lt hLU), hL_busy, hU_busy]
    calc 2 = ∑ t ∈ ({σ.loadTime j, unloadTime p σ j} : Finset ℕ), serverBusy p σ t :=
          hsum_pair.symm
      _ ≤ ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), serverBusy p σ t :=
          Finset.sum_le_sum_of_subset hsub
  have hadd :
      ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), resourceProfile p σ t =
        ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), machineOcc p σ t +
          ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), serverBusy p σ t := by
    simp only [resourceProfile_eq_add, Finset.sum_add_distrib]
  omega

/-- Sharp intermediate structural bound for any nonempty three-machine LS schedule:
$2 C_{\max}^{\mathrm{LS}} + 1 \le E + 2n + e_{\max}$. -/
theorem two_mul_makespan_add_one_le_of_isLSSchedule {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hp : IsPosProc p) {σ : Schedule 3 n} (hLS : IsLSSchedule p σ) :
    2 * makespan p σ + 1 ≤ totalExecLen p + 2 * n + maxExecLen p := by
  obtain ⟨j, hj⟩ := exists_compTime_eq_makespan hn p σ
  have hpre_j : IsLSPrefix p σ (j.1 + 1) := hLS.isLSPrefix (j.1 + 1)
  have hpre : IsLSPrefix p σ j.1 := hLS.isLSPrefix j.1
  have ha_le : prefixMinComp p σ j.1 ≤ σ.loadTime j := by
    rw [hpre_j.loadTime_eq_of_prefixMinComp (Nat.lt_succ_self j.1)]
    exact le_earliestFeasible _ _ _
  have hfront := minimum_frontier_density_three hp hpre
  have hblock := local_blocking_density_three hp hpre_j
  have hfront_full :
      2 * (prefixMinComp p σ j.1 : ℤ) ≤
        ∑ t ∈ Finset.range (prefixMinComp p σ j.1), (resourceProfile p σ t : ℤ) := by
    have hle :
        ∑ t ∈ Finset.range (prefixMinComp p σ j.1), (prefixResource p σ j.1 t : ℤ) ≤
          ∑ t ∈ Finset.range (prefixMinComp p σ j.1), (resourceProfile p σ t : ℤ) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [resourceProfile_def]
      exact_mod_cast prefixResource_mono p σ j.2.le t
    have hfrontZ : (2 * prefixMinComp p σ j.1 : ℤ) ≤
        ∑ t ∈ Finset.range (prefixMinComp p σ j.1), (prefixResource p σ j.1 t : ℤ) := by
      rw [← sum_natCast_int]
      exact_mod_cast hfront
    omega
  have hblock_full :
      2 * ((σ.loadTime j : ℤ) - (prefixMinComp p σ j.1 : ℤ)) - 1 ≤
        ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (σ.loadTime j), (resourceProfile p σ t : ℤ) := by
    have hle :
        ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (σ.loadTime j), (prefixResource p σ j.1 t : ℤ) ≤
          ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (σ.loadTime j), (resourceProfile p σ t : ℤ) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      rw [resourceProfile_def]
      exact_mod_cast prefixResource_mono p σ j.2.le t
    omega
  have hsplit_S :
      ∑ t ∈ Finset.range (prefixMinComp p σ j.1), (resourceProfile p σ t : ℤ) +
          ∑ t ∈ Finset.Ico (prefixMinComp p σ j.1) (σ.loadTime j), (resourceProfile p σ t : ℤ) =
        ∑ t ∈ Finset.range (σ.loadTime j), (resourceProfile p σ t : ℤ) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_Ico_consecutive (fun t ↦ (resourceProfile p σ t : ℤ)) (Nat.zero_le _) ha_le
  have htail := sum_Ico_resourceProfile_job_tail (p := p) (σ := σ) j
  have htailZ : (execLen p j : ℤ) + 2 ≤
      ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), (resourceProfile p σ t : ℤ) := by
    rw [← sum_natCast_int]
    exact_mod_cast htail
  have hsplit_C :
      ∑ t ∈ Finset.range (σ.loadTime j), (resourceProfile p σ t : ℤ) +
          ∑ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j), (resourceProfile p σ t : ℤ) =
        ∑ t ∈ Finset.range (compTime p σ j), (resourceProfile p σ t : ℤ) := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact Finset.sum_Ico_consecutive (fun t ↦ (resourceProfile p σ t : ℤ))
      (Nat.zero_le _) (loadTime_lt_compTime p σ j).le
  have htot := hLS.isFeasible.sum_resourceProfile_makespan
  rw [← hj] at htot
  have htotZ :
      ∑ t ∈ Finset.range (compTime p σ j), (resourceProfile p σ t : ℤ) =
        (totalExecLen p : ℤ) + 2 * n := by
    rw [← sum_natCast_int, htot]
    push_cast
    rfl
  have hemax : execLen p j ≤ maxExecLen p := execLen_le_maxExecLen p j
  have hCj_def : compTime p σ j = σ.loadTime j + execLen p j := compTime_def p σ j
  have hZ : 2 * (σ.loadTime j : ℤ) + (execLen p j : ℤ) + 1 ≤ (totalExecLen p : ℤ) + 2 * n := by
    linarith
  have hN : 2 * σ.loadTime j + execLen p j + 1 ≤ totalExecLen p + 2 * n := by omega
  omega

/-- Structural bound for every three-machine LS schedule:
$2 C_{\max}^{\mathrm{LS}} \le E + 2n + e_{\max}$. -/
theorem two_mul_makespan_le_of_isLSSchedule {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} (hLS : IsLSSchedule p σ) :
    2 * makespan p σ ≤ totalExecLen p + 2 * n + maxExecLen p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [makespan_def]
  · have := two_mul_makespan_add_one_le_of_isLSSchedule hn hp hLS
    omega

/-- Natural-number $5/2$-approximation bound for every three-machine LS schedule:
$2 C_{\max}^{\mathrm{LS}} \le 5 C^*$. -/
theorem two_mul_makespan_le_five_mul_optMakespan_three {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} (hLS : IsLSSchedule p σ) :
    2 * makespan p σ ≤ 5 * optMakespan 3 p := by
  have h1 := two_mul_makespan_le_of_isLSSchedule hp hLS
  have hE := totalExecLen_le_mul_optMakespan (m := 3) (by decide : 1 ≤ 3) p
  have hn := two_mul_le_optMakespan (m := 3) (by decide : 1 ≤ 3) p
  have he := maxExecLen_le_optMakespan (m := 3) (by decide : 1 ≤ 3) p
  omega

/-- **$5/2$-Approximation Guarantee for List Scheduling on Three Machines**: for any positive
integral processing times and any three-machine LS schedule $\sigma$,
$C_{\max}(\sigma) \le \frac{5}{2} C^*$. -/
theorem ls_three_machines_five_halves {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p)
    {σ : Schedule 3 n} (hLS : IsLSSchedule p σ) :
    (makespan p σ : ℝ) ≤ (5 / 2 : ℝ) * (optMakespan 3 p : ℝ) := by
  have hN : ((2 * makespan p σ : ℕ) : ℝ) ≤ ((5 * optMakespan 3 p : ℕ) : ℝ) := by
    exact_mod_cast two_mul_makespan_le_five_mul_optMakespan_three hp hLS
  push_cast at hN
  linarith

/-- Specialization of the $5/2$-approximation guarantee on three machines to the canonical
computable deterministic LS algorithm `lsSchedule`. -/
theorem lsSchedule_three_machines_five_halves {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p) :
    (makespan p (lsSchedule (by decide : 0 < 3) p) : ℝ) ≤ (5 / 2 : ℝ) * (optMakespan 3 p : ℝ) :=
  ls_three_machines_five_halves hp (isLSSchedule_lsSchedule (by decide : 0 < 3) p)

/-! ### 6. Concrete Boundary and Non-Vacuity Witnesses -/

/-- Five-job positive processing-time instance witnessing the two-terminal boundary configuration
and the $5/2$-approximation guarantee on three machines: $p = (4, 1, 1, 2, 1)$. -/
def fig3Proc : Fin 5 → ℕ
  | 0 => 4
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1

/-- Canonical deterministic three-machine LS schedule for `fig3Proc`. -/
def fig3Schedule : Schedule 3 5 := lsSchedule (by decide : 0 < 3) fig3Proc

private theorem fig3Proc_vals :
    fig3Proc 0 = 4 ∧ fig3Proc 1 = 1 ∧ fig3Proc 2 = 1 ∧ fig3Proc 3 = 2 ∧ fig3Proc 4 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem isPosProc_fig3Proc : IsPosProc fig3Proc := by
  rw [isPosProc_iff]
  intro j
  fin_cases j <;> simp [fig3Proc_vals]

theorem isLSSchedule_fig3Schedule : IsLSSchedule fig3Proc fig3Schedule :=
  isLSSchedule_lsSchedule (by decide : 0 < 3) fig3Proc

private theorem lsSchedule_machine_eq_of_spec {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ)
    (j : Fin n) (i₀ : Fin m)
    (hle : ∀ i : Fin m, prefixMachineComp p (lsSchedule hm p) j.1 i₀ ≤
      prefixMachineComp p (lsSchedule hm p) j.1 i)
    (hlt : ∀ i : Fin m, i < i₀ → prefixMachineComp p (lsSchedule hm p) j.1 i₀ <
      prefixMachineComp p (lsSchedule hm p) j.1 i) :
    (lsSchedule hm p).machine j = i₀ := by
  have hLS := (isLSSchedule_lsSchedule hm p).isLSPrefix n
  rcases lt_trichotomy ((lsSchedule hm p).machine j) i₀ with hlt' | heq | hgt'
  · have := hlt _ hlt'
    have := hLS.prefixMachineComp_le j.2 i₀
    omega
  · exact heq
  · have := lsSchedule_tie_break hm p j hgt'
    have := hle ((lsSchedule hm p).machine j)
    omega

private theorem earliestFeasible_eq_of_spec (B : Finset ℕ) (d a s : ℕ) (has : a ≤ s)
    (hfeas : s ∉ B ∧ s + d ∉ B)
    (hfail : ∀ t, a ≤ t → t < s → t ∈ B ∨ t + d ∈ B) :
    earliestFeasible B d a = s := by
  apply le_antisymm
  · exact earliestFeasible_le_of_isServerFeasible has (isServerFeasible_iff.mpr hfeas)
  · by_contra hlt
    push Not at hlt
    have hfs := isServerFeasible_iff.mp (isServerFeasible_earliestFeasible B d a)
    rcases hfail _ (le_earliestFeasible B d a) hlt with h | h
    · exact hfs.1 h
    · exact hfs.2 h

private theorem fig3_machine_step (j : Fin 5) (k : ℕ) (hk : j.1 = k) (i₀ : Fin 3)
    (hle : prefixMachineComp fig3Proc fig3Schedule k i₀ ≤
        prefixMachineComp fig3Proc fig3Schedule k 0 ∧
      prefixMachineComp fig3Proc fig3Schedule k i₀ ≤
        prefixMachineComp fig3Proc fig3Schedule k 1 ∧
      prefixMachineComp fig3Proc fig3Schedule k i₀ ≤
        prefixMachineComp fig3Proc fig3Schedule k 2)
    (hlt : ((0 : Fin 3) < i₀ → prefixMachineComp fig3Proc fig3Schedule k i₀ <
        prefixMachineComp fig3Proc fig3Schedule k 0) ∧
      ((1 : Fin 3) < i₀ → prefixMachineComp fig3Proc fig3Schedule k i₀ <
        prefixMachineComp fig3Proc fig3Schedule k 1)) :
    fig3Schedule.machine j = i₀ := by
  subst hk
  change (lsSchedule (by decide : 0 < 3) fig3Proc).machine j = i₀
  refine lsSchedule_machine_eq_of_spec (by decide : 0 < 3) fig3Proc j i₀ ?_ ?_
  · intro i
    fin_cases i
    · exact hle.1
    · exact hle.2.1
    · exact hle.2.2
  · intro i hi
    fin_cases i
    · exact hlt.1 hi
    · exact hlt.2 hi
    · exact False.elim (not_lt_of_ge (Fin.le_last i₀) hi)

private theorem fig3_prefixMachineComp_eq (k : ℕ) (i : Fin 3) (c : ℕ)
    (hle : ∀ j : Fin 5, j.1 < k → fig3Schedule.machine j = i → compTime fig3Proc fig3Schedule j ≤ c)
    (hge : c = 0 ∨ ∃ j : Fin 5, j.1 < k ∧ fig3Schedule.machine j = i ∧
      compTime fig3Proc fig3Schedule j = c) :
    prefixMachineComp fig3Proc fig3Schedule k i = c := by
  apply le_antisymm
  · rw [prefixMachineComp_le_iff]; exact hle
  · rcases hge with rfl | ⟨j, hj, hm, hc⟩
    · exact Nat.zero_le _
    · exact hc ▸ compTime_le_prefixMachineComp fig3Proc fig3Schedule hj hm

private theorem fig3_job0 :
    fig3Schedule.machine 0 = 0 ∧ fig3Schedule.loadTime 0 = 0 ∧
      unloadTime fig3Proc fig3Schedule 0 = 5 ∧ compTime fig3Proc fig3Schedule 0 = 6 := by
  have hc0 : ∀ i : Fin 3, prefixMachineComp fig3Proc fig3Schedule 0 i = 0 := by
    intro i; simp [prefixMachineComp_def]
  have hm0 : fig3Schedule.machine 0 = 0 :=
    fig3_machine_step 0 0 rfl 0 (by simp [hc0]) ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩
  have hB0 : prefixBusySlots fig3Proc fig3Schedule 0 = ∅ := by simp
  have hs0 : fig3Schedule.loadTime 0 = 0 := by
    have hload :=
      (isLSSchedule_fig3Schedule.isLSPrefix 5).loadTime_eq (by decide : (0 : Fin 5).1 < 5)
    rw [show ((0 : Fin 5) : ℕ) = 0 from rfl, hm0, hc0 0, hB0] at hload
    have hd0 : offset fig3Proc 0 = 5 := by rw [offset_def, fig3Proc_vals.1]
    rw [hload, hd0]
    exact earliestFeasible_eq_of_spec ∅ 5 0 0 le_rfl (by simp) (fun t _ ht ↦ by omega)
  have hu0 : unloadTime fig3Proc fig3Schedule 0 = 5 := by
    rw [unloadTime_def, hs0, offset_def, fig3Proc_vals.1]
  exact ⟨hm0, hs0, hu0, by rw [compTime_eq_unloadTime_add_one, hu0]⟩

private theorem fig3_job1 :
    fig3Schedule.machine 1 = 1 ∧ fig3Schedule.loadTime 1 = 1 ∧
      unloadTime fig3Proc fig3Schedule 1 = 3 ∧ compTime fig3Proc fig3Schedule 1 = 4 := by
  obtain ⟨hm0, hs0, hu0, hc0'⟩ := fig3_job0
  have hc1_0 : prefixMachineComp fig3Proc fig3Schedule 1 0 = 6 :=
    fig3_prefixMachineComp_eq 1 0 6 (fun j hj _ ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨0, by decide, hm0, hc0'⟩)
  have hc1_1 : prefixMachineComp fig3Proc fig3Schedule 1 1 = 0 :=
    fig3_prefixMachineComp_eq 1 1 0 (fun j hj hm ↦ by fin_cases j <;> simp_all) (Or.inl rfl)
  have hc1_2 : prefixMachineComp fig3Proc fig3Schedule 1 2 = 0 :=
    fig3_prefixMachineComp_eq 1 2 0 (fun j hj hm ↦ by fin_cases j <;> simp_all) (Or.inl rfl)
  have hm1 : fig3Schedule.machine 1 = 1 :=
    fig3_machine_step 1 1 rfl 1 (by simp [hc1_0, hc1_1, hc1_2])
      ⟨fun _ ↦ by rw [hc1_1, hc1_0]; decide, fun h ↦ by simp at h⟩
  have hB1 : prefixBusySlots fig3Proc fig3Schedule 1 = {0, 5} := by
    ext t; simp only [mem_prefixBusySlots, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨j, hj, h⟩ ↦ by fin_cases j <;> simp_all; omega, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨0, by decide, Or.inl hs0⟩
    · exact ⟨0, by decide, Or.inr hu0⟩
  have hs1 : fig3Schedule.loadTime 1 = 1 := by
    have hload :=
      (isLSSchedule_fig3Schedule.isLSPrefix 5).loadTime_eq (by decide : (1 : Fin 5).1 < 5)
    rw [show ((1 : Fin 5) : ℕ) = 1 from rfl, hm1, hc1_1, hB1] at hload
    have hd1 : offset fig3Proc 1 = 2 := by rw [offset_def, fig3Proc_vals.2.1]
    rw [hload, hd1]
    refine earliestFeasible_eq_of_spec {0, 5} 2 0 1 (by decide) (by simp) ?_
    intro t _ ht
    rw [show t = 0 by omega]
    simp
  have hu1 : unloadTime fig3Proc fig3Schedule 1 = 3 := by
    rw [unloadTime_def, hs1, offset_def, fig3Proc_vals.2.1]
  exact ⟨hm1, hs1, hu1, by rw [compTime_eq_unloadTime_add_one, hu1]⟩

private theorem fig3_job2 :
    fig3Schedule.machine 2 = 2 ∧ fig3Schedule.loadTime 2 = 2 ∧
      unloadTime fig3Proc fig3Schedule 2 = 4 ∧ compTime fig3Proc fig3Schedule 2 = 5 := by
  obtain ⟨hm0, hs0, hu0, hc0'⟩ := fig3_job0
  obtain ⟨hm1, hs1, hu1, hc1'⟩ := fig3_job1
  have hc2_0 : prefixMachineComp fig3Proc fig3Schedule 2 0 = 6 :=
    fig3_prefixMachineComp_eq 2 0 6 (fun j hj hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨0, by decide, hm0, hc0'⟩)
  have hc2_1 : prefixMachineComp fig3Proc fig3Schedule 2 1 = 4 :=
    fig3_prefixMachineComp_eq 2 1 4 (fun j hj hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨1, by decide, hm1, hc1'⟩)
  have hc2_2 : prefixMachineComp fig3Proc fig3Schedule 2 2 = 0 :=
    fig3_prefixMachineComp_eq 2 2 0 (fun j hj hm ↦ by fin_cases j <;> simp_all) (Or.inl rfl)
  have hm2 : fig3Schedule.machine 2 = 2 :=
    fig3_machine_step 2 2 rfl 2 (by simp [hc2_0, hc2_1, hc2_2])
      ⟨fun _ ↦ by rw [hc2_2, hc2_0]; decide, fun _ ↦ by rw [hc2_2, hc2_1]; decide⟩
  have hB2 : prefixBusySlots fig3Proc fig3Schedule 2 = {0, 1, 3, 5} := by
    ext t; simp only [mem_prefixBusySlots, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨j, hj, h⟩ ↦ by fin_cases j <;> simp_all <;> omega, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, Or.inl hs0⟩
    · exact ⟨1, by decide, Or.inl hs1⟩
    · exact ⟨1, by decide, Or.inr hu1⟩
    · exact ⟨0, by decide, Or.inr hu0⟩
  have hs2 : fig3Schedule.loadTime 2 = 2 := by
    have hload :=
      (isLSSchedule_fig3Schedule.isLSPrefix 5).loadTime_eq (by decide : (2 : Fin 5).1 < 5)
    rw [show ((2 : Fin 5) : ℕ) = 2 from rfl, hm2, hc2_2, hB2] at hload
    have hd2 : offset fig3Proc 2 = 2 := by rw [offset_def, fig3Proc_vals.2.2.1]
    rw [hload, hd2]
    refine earliestFeasible_eq_of_spec {0, 1, 3, 5} 2 0 2 (by decide) (by simp) ?_
    intro t _ ht; rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp
  have hu2 : unloadTime fig3Proc fig3Schedule 2 = 4 := by
    rw [unloadTime_def, hs2, offset_def, fig3Proc_vals.2.2.1]
  exact ⟨hm2, hs2, hu2, by rw [compTime_eq_unloadTime_add_one, hu2]⟩

private theorem fig3_job3 :
    fig3Schedule.machine 3 = 1 ∧ fig3Schedule.loadTime 3 = 6 ∧
      unloadTime fig3Proc fig3Schedule 3 = 9 ∧ compTime fig3Proc fig3Schedule 3 = 10 := by
  obtain ⟨hm0, hs0, hu0, hc0'⟩ := fig3_job0
  obtain ⟨hm1, hs1, hu1, hc1'⟩ := fig3_job1
  obtain ⟨hm2, hs2, hu2, hc2'⟩ := fig3_job2
  have hc3_0 : prefixMachineComp fig3Proc fig3Schedule 3 0 = 6 :=
    fig3_prefixMachineComp_eq 3 0 6 (fun j hj hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨0, by decide, hm0, hc0'⟩)
  have hc3_1 : prefixMachineComp fig3Proc fig3Schedule 3 1 = 4 :=
    fig3_prefixMachineComp_eq 3 1 4 (fun j hj hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨1, by decide, hm1, hc1'⟩)
  have hc3_2 : prefixMachineComp fig3Proc fig3Schedule 3 2 = 5 :=
    fig3_prefixMachineComp_eq 3 2 5 (fun j hj hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨2, by decide, hm2, hc2'⟩)
  have hm3 : fig3Schedule.machine 3 = 1 :=
    fig3_machine_step 3 3 rfl 1 (by simp [hc3_0, hc3_1, hc3_2])
      ⟨fun _ ↦ by rw [hc3_1, hc3_0]; decide, fun h ↦ by simp at h⟩
  have hB3 : prefixBusySlots fig3Proc fig3Schedule 3 = {0, 1, 2, 3, 4, 5} := by
    ext t; simp only [mem_prefixBusySlots, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨j, hj, h⟩ ↦ by fin_cases j <;> simp_all <;> omega, ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, Or.inl hs0⟩
    · exact ⟨1, by decide, Or.inl hs1⟩
    · exact ⟨2, by decide, Or.inl hs2⟩
    · exact ⟨1, by decide, Or.inr hu1⟩
    · exact ⟨2, by decide, Or.inr hu2⟩
    · exact ⟨0, by decide, Or.inr hu0⟩
  have hs3 : fig3Schedule.loadTime 3 = 6 := by
    have hload :=
      (isLSSchedule_fig3Schedule.isLSPrefix 5).loadTime_eq (by decide : (3 : Fin 5).1 < 5)
    rw [show ((3 : Fin 5) : ℕ) = 3 from rfl, hm3, hc3_1, hB3] at hload
    have hd3 : offset fig3Proc 3 = 3 := by rw [offset_def, fig3Proc_vals.2.2.2.1]
    rw [hload, hd3]
    refine earliestFeasible_eq_of_spec {0, 1, 2, 3, 4, 5} 3 4 6 (by decide) (by simp) ?_
    intro t ht1 ht2; rcases (by omega : t = 4 ∨ t = 5) with rfl | rfl <;> simp
  have hu3 : unloadTime fig3Proc fig3Schedule 3 = 9 := by
    rw [unloadTime_def, hs3, offset_def, fig3Proc_vals.2.2.2.1]
  exact ⟨hm3, hs3, hu3, by rw [compTime_eq_unloadTime_add_one, hu3]⟩

private theorem fig3_job4 :
    fig3Schedule.machine 4 = 2 ∧ fig3Schedule.loadTime 4 = 8 ∧
      unloadTime fig3Proc fig3Schedule 4 = 10 ∧ compTime fig3Proc fig3Schedule 4 = 11 := by
  obtain ⟨hm0, hs0, hu0, hc0'⟩ := fig3_job0
  obtain ⟨hm1, hs1, hu1, hc1'⟩ := fig3_job1
  obtain ⟨hm2, hs2, hu2, hc2'⟩ := fig3_job2
  obtain ⟨hm3, hs3, hu3, hc3'⟩ := fig3_job3
  have hc4_0 : prefixMachineComp fig3Proc fig3Schedule 4 0 = 6 :=
    fig3_prefixMachineComp_eq 4 0 6 (fun j hj hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨0, by decide, hm0, hc0'⟩)
  have hc4_1 : prefixMachineComp fig3Proc fig3Schedule 4 1 = 10 :=
    fig3_prefixMachineComp_eq 4 1 10 (fun j hj hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨3, by decide, hm3, hc3'⟩)
  have hc4_2 : prefixMachineComp fig3Proc fig3Schedule 4 2 = 5 :=
    fig3_prefixMachineComp_eq 4 2 5 (fun j hj hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨2, by decide, hm2, hc2'⟩)
  have hm4 : fig3Schedule.machine 4 = 2 :=
    fig3_machine_step 4 4 rfl 2 (by simp [hc4_0, hc4_1, hc4_2])
      ⟨fun _ ↦ by rw [hc4_2, hc4_0]; decide, fun _ ↦ by rw [hc4_2, hc4_1]; decide⟩
  have hB4 : prefixBusySlots fig3Proc fig3Schedule 4 = {0, 1, 2, 3, 4, 5, 6, 9} := by
    ext t; simp only [mem_prefixBusySlots, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨j, hj, h⟩ ↦ by fin_cases j <;> simp_all <;> omega, ?_⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, Or.inl hs0⟩
    · exact ⟨1, by decide, Or.inl hs1⟩
    · exact ⟨2, by decide, Or.inl hs2⟩
    · exact ⟨1, by decide, Or.inr hu1⟩
    · exact ⟨2, by decide, Or.inr hu2⟩
    · exact ⟨0, by decide, Or.inr hu0⟩
    · exact ⟨3, by decide, Or.inl hs3⟩
    · exact ⟨3, by decide, Or.inr hu3⟩
  have hs4 : fig3Schedule.loadTime 4 = 8 := by
    have hload :=
      (isLSSchedule_fig3Schedule.isLSPrefix 5).loadTime_eq (by decide : (4 : Fin 5).1 < 5)
    rw [show ((4 : Fin 5) : ℕ) = 4 from rfl, hm4, hc4_2, hB4] at hload
    have hd4 : offset fig3Proc 4 = 2 := by rw [offset_def, fig3Proc_vals.2.2.2.2]
    rw [hload, hd4]
    refine earliestFeasible_eq_of_spec {0, 1, 2, 3, 4, 5, 6, 9} 2 5 8 (by decide) (by simp) ?_
    intro t ht1 ht2; rcases (by omega : t = 5 ∨ t = 6 ∨ t = 7) with rfl | rfl | rfl <;> simp
  have hu4 : unloadTime fig3Proc fig3Schedule 4 = 10 := by
    rw [unloadTime_def, hs4, offset_def, fig3Proc_vals.2.2.2.2]
  exact ⟨hm4, hs4, hu4, by rw [compTime_eq_unloadTime_add_one, hu4]⟩

private theorem fig3_minComp_five : prefixMinComp fig3Proc fig3Schedule 5 = 6 := by
  obtain ⟨hm0, _, _, hc0'⟩ := fig3_job0
  obtain ⟨hm1, _, _, hc1'⟩ := fig3_job1
  obtain ⟨hm2, _, _, hc2'⟩ := fig3_job2
  obtain ⟨hm3, _, _, hc3'⟩ := fig3_job3
  obtain ⟨hm4, _, _, hc4'⟩ := fig3_job4
  have hc5_0 : prefixMachineComp fig3Proc fig3Schedule 5 0 = 6 :=
    fig3_prefixMachineComp_eq 5 0 6 (fun j _ hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨0, by decide, hm0, hc0'⟩)
  have hc5_1 : prefixMachineComp fig3Proc fig3Schedule 5 1 = 10 :=
    fig3_prefixMachineComp_eq 5 1 10 (fun j _ hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨3, by decide, hm3, hc3'⟩)
  have hc5_2 : prefixMachineComp fig3Proc fig3Schedule 5 2 = 11 :=
    fig3_prefixMachineComp_eq 5 2 11 (fun j _ hm ↦ by fin_cases j <;> simp_all)
      (Or.inr ⟨4, by decide, hm4, hc4'⟩)
  apply le_antisymm
  · exact hc5_0 ▸ prefixMinComp_le_prefixMachineComp fig3Proc fig3Schedule 5 0
  · rw [le_prefixMinComp_iff (by decide : 0 < 3)]
    intro i; fin_cases i <;> simp [hc5_0, hc5_1, hc5_2]

/-- Concrete witness realizing the exact two-terminal boundary configuration on three machines:
at prefix $k = 5$ of `fig3Schedule` on `fig3Proc`, the minimum completion time is $a = 6$, the
relevant jobs are $\{3, 4\}$, and in shifted coordinates $L_X = 0$, $L_Y = 2$, and
$U_X = d_Y + 1$. -/
theorem fig3_boundary_witness :
    prefixMinComp fig3Proc fig3Schedule 5 = 6 ∧
      relevantJobs fig3Proc fig3Schedule 5 = {3, 4} ∧
      fig3Schedule.loadTime 3 = prefixMinComp fig3Proc fig3Schedule 5 ∧
      fig3Schedule.loadTime 4 = prefixMinComp fig3Proc fig3Schedule 5 + 2 ∧
      unloadTime fig3Proc fig3Schedule 3 =
        prefixMinComp fig3Proc fig3Schedule 5 + offset fig3Proc 4 + 1 := by
  have ha := fig3_minComp_five
  obtain ⟨_, _, _, hc0'⟩ := fig3_job0
  obtain ⟨_, _, _, hc1'⟩ := fig3_job1
  obtain ⟨_, _, _, hc2'⟩ := fig3_job2
  obtain ⟨_, hs3, hu3, hc3'⟩ := fig3_job3
  obtain ⟨_, hs4, _, hc4'⟩ := fig3_job4
  have hrel : relevantJobs fig3Proc fig3Schedule 5 = {3, 4} := by
    ext j
    simp only [mem_relevantJobs, Finset.mem_insert, Finset.mem_singleton, ha]
    fin_cases j <;> simp [hc0', hc1', hc2', hc3', hc4']
  have hd4 : offset fig3Proc 4 = 2 := by rw [offset_def, fig3Proc_vals.2.2.2.2]
  exact ⟨ha, hrel, by rw [hs3, ha], by rw [hs4, ha], by rw [hu3, ha, hd4]⟩

/-- Concrete non-vacuity witness for the three-machine $5/2$-approximation theorem: `fig3Proc`
and `fig3Schedule` satisfy `IsPosProc` and `IsLSSchedule`, with $C_{\max}(\sigma) = 11$,
$10 \le C^* \le 11$, and $C_{\max}(\sigma) \le \frac{5}{2} C^*$. -/
theorem fig3_five_halves_witness :
    IsPosProc fig3Proc ∧
      IsLSSchedule fig3Proc fig3Schedule ∧
      makespan fig3Proc fig3Schedule = 11 ∧
      10 ≤ optMakespan 3 fig3Proc ∧
      optMakespan 3 fig3Proc ≤ 11 ∧
      (makespan fig3Proc fig3Schedule : ℝ) ≤ (5 / 2 : ℝ) * (optMakespan 3 fig3Proc : ℝ) := by
  obtain ⟨_, _, _, hc0'⟩ := fig3_job0
  obtain ⟨_, _, _, hc1'⟩ := fig3_job1
  obtain ⟨_, _, _, hc2'⟩ := fig3_job2
  obtain ⟨_, _, _, hc3'⟩ := fig3_job3
  obtain ⟨_, _, _, hc4'⟩ := fig3_job4
  have hmake : makespan fig3Proc fig3Schedule = 11 := by
    apply le_antisymm
    · rw [makespan_le_iff]; intro j
      fin_cases j <;> simp [hc0', hc1', hc2', hc3', hc4']
    · exact hc4' ▸ compTime_le_makespan fig3Proc fig3Schedule 4
  have hlb := two_mul_le_optMakespan (m := 3) (by decide : 1 ≤ 3) fig3Proc
  have hub := optMakespan_le_makespan isLSSchedule_fig3Schedule.isFeasible
  exact ⟨isPosProc_fig3Proc, isLSSchedule_fig3Schedule, hmake, by omega, by omega,
    ls_three_machines_five_halves isPosProc_fig3Proc isLSSchedule_fig3Schedule⟩

end Papers.arxiv_2608_12087
