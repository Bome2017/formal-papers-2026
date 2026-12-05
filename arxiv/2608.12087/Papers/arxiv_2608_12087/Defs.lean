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

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.MinMax
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Problem Model, Lower Bounds, and List Scheduling Preliminaries

This module formalizes the integral-time parallel-machine single-server scheduling model
$P, S1 \mid s_j = t_j = 1 \mid C_{\max}$, its elementary and startup-termination makespan lower
bounds, and the list scheduling (LS), server-blocking, terminal-job, and aggregate resource-profile
foundations under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_12087.IsPosProc`, `execLen`, `offset`, `totalExecLen`, `maxExecLen`:
  positivity of processing times, execution lengths $e_j = p_j + 2$, offsets $d_j = p_j + 1$,
  total execution length $E$, and maximum execution length $e_{\max}$.
- `Papers.arxiv_2608_12087.Schedule`, `unloadTime`, `compTime`, `makespan`, `IsFeasible`,
  `seqSchedule`, `feasibleMakespans`, `optMakespan`: integral schedules, $U_j$, $C_j$, $C_{\max}$,
  feasibility, sequential schedules, and optimal makespan $C^*$.
- `Papers.arxiv_2608_12087.optMakespan_lower_bounds`: workload, server-operation, maximum-job,
  and startup-and-termination lower bounds on $C^*$.
- `Papers.arxiv_2608_12087.prefixJobs`, `prefixBusySlots`, `prefixMachineComp`, `prefixMinComp`,
  `IsServerFeasible`, `earliestFeasible`, `IsLSPrefix`, `IsLSSchedule`, `lsSchedule`:
  LS prefix state, earliest server-feasible slot, LS predicates, and deterministic LS algorithm.
- `Papers.arxiv_2608_12087.directSet`, `shiftedSet`, `blocking_cover_earliestFeasible`,
  `IsLSPrefix.blocking_cover`, `IsTerminalInPrefix`, `IsLSPrefix.isTerminalInPrefix_of_ge_minComp`:
  blocking cover and LS terminal-job property above minimum machine completion time.
- `Papers.arxiv_2608_12087.prefixMachineOcc`, `prefixServerBusy`, `prefixResource`,
  `machineOcc`, `serverBusy`, `resourceProfile`: aggregate resource profiles $M(t)$, $\chi(t)$,
  $R(t)$ and exact conservation laws.

## Source correspondence

- : `IsPosProc`, `execLen`, `offset`, `totalExecLen`,
  `maxExecLen`, `Schedule`, `unloadTime`, `compTime`, `makespan`, `IsFeasible`, `optMakespan`.
- , : `totalExecLen_le_mul_makespan`,
  `two_mul_le_makespan`, `maxExecLen_le_makespan`,
  `totalExecLen_add_two_mul_sub_one_le_mul_makespan`, `optMakespan_lower_bounds`.
- , : `prefixJobs`,
  `prefixBusySlots`, `prefixMachineComp`, `prefixMinComp`, `IsServerFeasible`, `earliestFeasible`,
  `IsLSPrefix`, `IsLSSchedule`, `lsSchedule`, `prefixResource`, `resourceProfile`,
  `IsLSPrefix.sum_prefixResource_eq`, `IsFeasible.sum_resourceProfile_eq`.
- : `directSet`, `shiftedSet`, `blocking_cover_earliestFeasible`,
  `IsLSPrefix.blocking_cover`.
- : `IsTerminalInPrefix`,
  `IsLSPrefix.compTime_eq_prefixMachineComp_of_isTerminal`,
  `IsLSPrefix.isTerminalInPrefix_of_ge_minComp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_12087

/-! ### 1. Problem Model ($P, S1 \mid s_j = t_j = 1 \mid C_{\max}$) -/

/-- Every job has strictly positive integral processing time $p_j \ge 1$. -/
def IsPosProc {n : ℕ} (p : Fin n → ℕ) : Prop := ∀ j, 1 ≤ p j

theorem isPosProc_def {n : ℕ} (p : Fin n → ℕ) : IsPosProc p = ∀ j, 1 ≤ p j := by rfl

@[simp, grind =]
theorem isPosProc_iff {n : ℕ} {p : Fin n → ℕ} : IsPosProc p ↔ ∀ j, 1 ≤ p j := by rfl

/-- Job-permutation invariance of `IsPosProc`. -/
theorem isPosProc_comp_equiv {n : ℕ} {p : Fin n → ℕ} (e : Equiv.Perm (Fin n)) :
    IsPosProc (p ∘ e) ↔ IsPosProc p := by
  simp only [isPosProc_iff, Function.comp_apply]
  exact ⟨fun h j ↦ by simpa using h (e.symm j), fun h j ↦ h (e j)⟩

/-- Execution length $e_j = p_j + 2$ of job $j$, including unit loading and unloading. -/
def execLen {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : ℕ := p j + 2

theorem execLen_def {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : execLen p j = p j + 2 := by rfl

theorem two_le_execLen {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : 2 ≤ execLen p j := by
  rw [execLen_def]; omega

theorem execLen_pos {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : 0 < execLen p j := by
  have := two_le_execLen p j; omega

theorem three_le_execLen {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p) (j : Fin n) :
    3 ≤ execLen p j := by have := hp j; rw [execLen_def]; omega

@[simp]
theorem execLen_comp_equiv {n : ℕ} (p : Fin n → ℕ) (e : Equiv.Perm (Fin n)) (j : Fin n) :
    execLen (p ∘ e) j = execLen p (e j) := by rfl

/-- Loading-to-unloading offset $d_j = p_j + 1 = e_j - 1$ of job $j$. -/
def offset {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : ℕ := p j + 1

theorem offset_def {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : offset p j = p j + 1 := by rfl

theorem offset_eq_execLen_sub_one {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    offset p j = execLen p j - 1 := by rw [offset_def, execLen_def]; omega

theorem execLen_eq_offset_add_one {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    execLen p j = offset p j + 1 := by rw [offset_def, execLen_def]

theorem one_le_offset {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : 1 ≤ offset p j := by
  rw [offset_def]; omega

theorem two_le_offset {n : ℕ} {p : Fin n → ℕ} (hp : IsPosProc p) (j : Fin n) :
    2 ≤ offset p j := by have := hp j; rw [offset_def]; omega

@[simp]
theorem offset_comp_equiv {n : ℕ} (p : Fin n → ℕ) (e : Equiv.Perm (Fin n)) (j : Fin n) :
    offset (p ∘ e) j = offset p (e j) := by rfl

/-- Total execution length $E = \sum_{j=1}^n e_j$ across all jobs. -/
def totalExecLen {n : ℕ} (p : Fin n → ℕ) : ℕ := ∑ j, execLen p j

theorem totalExecLen_def {n : ℕ} (p : Fin n → ℕ) : totalExecLen p = ∑ j, execLen p j := by rfl

theorem totalExecLen_eq_sum_add_two_mul {n : ℕ} (p : Fin n → ℕ) :
    totalExecLen p = (∑ j, p j) + 2 * n := by
  simp only [totalExecLen_def, execLen_def, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega

@[simp]
theorem totalExecLen_comp_equiv {n : ℕ} (p : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    totalExecLen (p ∘ e) = totalExecLen p := by
  simp only [totalExecLen_def, execLen_comp_equiv]; exact Equiv.sum_comp e (execLen p)

/-- Maximum execution length $e_{\max} = \max_{1 \le j \le n} e_j$ (equal to $0$ when $n = 0$). -/
def maxExecLen {n : ℕ} (p : Fin n → ℕ) : ℕ := Finset.univ.sup (execLen p)

theorem maxExecLen_def {n : ℕ} (p : Fin n → ℕ) :
    maxExecLen p = Finset.univ.sup (execLen p) := by rfl

theorem execLen_le_maxExecLen {n : ℕ} (p : Fin n → ℕ) (j : Fin n) :
    execLen p j ≤ maxExecLen p := by exact Finset.le_sup (f := execLen p) (Finset.mem_univ j)

@[simp, grind =]
theorem maxExecLen_le_iff {n : ℕ} {p : Fin n → ℕ} {B : ℕ} :
    maxExecLen p ≤ B ↔ ∀ j, execLen p j ≤ B := by simp [maxExecLen_def]

theorem exists_execLen_eq_maxExecLen {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ) :
    ∃ j, execLen p j = maxExecLen p := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne (execLen p)
  exact ⟨j, hj.symm⟩

@[simp]
theorem maxExecLen_comp_equiv {n : ℕ} (p : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    maxExecLen (p ∘ e) = maxExecLen p := by
  apply le_antisymm <;> rw [maxExecLen_le_iff] <;> intro j
  · exact execLen_le_maxExecLen p (e j)
  · simpa using execLen_le_maxExecLen (p ∘ e) (e.symm j)

/-- An integral schedule assigning each of the $n$ jobs an integer loading start slot and one of
the $m$ parallel machines. -/
@[ext]
structure Schedule (m n : ℕ) where
  /-- Integer loading slot $S_j$ of job $j$. -/
  loadTime : Fin n → ℕ
  /-- Assigned machine $M_j \in \{0, \ldots, m - 1\}$ of job $j$. -/
  machine : Fin n → Fin m

/-- Reindex a schedule along a permutation of the jobs. -/
def Schedule.compEquiv {m n : ℕ} (σ : Schedule m n) (e : Equiv.Perm (Fin n)) : Schedule m n where
  loadTime := σ.loadTime ∘ e
  machine := σ.machine ∘ e

@[simp]
theorem Schedule.compEquiv_loadTime {m n : ℕ} (σ : Schedule m n) (e : Equiv.Perm (Fin n))
    (j : Fin n) : (σ.compEquiv e).loadTime j = σ.loadTime (e j) := by rfl

@[simp]
theorem Schedule.compEquiv_machine {m n : ℕ} (σ : Schedule m n) (e : Equiv.Perm (Fin n))
    (j : Fin n) : (σ.compEquiv e).machine j = σ.machine (e j) := by rfl

/-- Unloading server slot $U_j = S_j + d_j = S_j + e_j - 1$ of job $j$. -/
def unloadTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) : ℕ :=
  σ.loadTime j + offset p j

theorem unloadTime_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) :
    unloadTime p σ j = σ.loadTime j + offset p j := by rfl

theorem loadTime_lt_unloadTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) :
    σ.loadTime j < unloadTime p σ j := by have := one_le_offset p j; rw [unloadTime_def]; omega

@[simp]
theorem unloadTime_compEquiv {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (e : Equiv.Perm (Fin n)) (j : Fin n) :
    unloadTime (p ∘ e) (σ.compEquiv e) j = unloadTime p σ (e j) := by rfl

/-- Completion time $C_j = S_j + e_j = U_j + 1$ of job $j$. -/
def compTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) : ℕ :=
  σ.loadTime j + execLen p j

theorem compTime_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) :
    compTime p σ j = σ.loadTime j + execLen p j := by rfl

theorem compTime_eq_unloadTime_add_one {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) :
    compTime p σ j = unloadTime p σ j + 1 := by
  rw [compTime_def, unloadTime_def, execLen_eq_offset_add_one, add_assoc]

theorem unloadTime_lt_compTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) :
    unloadTime p σ j < compTime p σ j := by rw [compTime_eq_unloadTime_add_one]; omega

theorem loadTime_lt_compTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) :
    σ.loadTime j < compTime p σ j :=
  (loadTime_lt_unloadTime p σ j).trans (unloadTime_lt_compTime p σ j)

@[simp]
theorem compTime_compEquiv {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (e : Equiv.Perm (Fin n)) (j : Fin n) :
    compTime (p ∘ e) (σ.compEquiv e) j = compTime p σ (e j) := by rfl

/-- Makespan $C_{\max} = \max_{1 \le j \le n} C_j$ of a schedule (equal to $0$ when $n = 0$). -/
def makespan {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) : ℕ := Finset.univ.sup (compTime p σ)

theorem makespan_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) :
    makespan p σ = Finset.univ.sup (compTime p σ) := by rfl

theorem compTime_le_makespan {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) :
    compTime p σ j ≤ makespan p σ := by exact Finset.le_sup (f := compTime p σ) (Finset.mem_univ j)

@[simp, grind =]
theorem makespan_le_iff {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {B : ℕ} :
    makespan p σ ≤ B ↔ ∀ j, compTime p σ j ≤ B := by simp [makespan_def]

theorem exists_compTime_eq_makespan {m n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ) (σ : Schedule m n) :
    ∃ j, compTime p σ j = makespan p σ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne (compTime p σ)
  exact ⟨j, hj.symm⟩

@[simp]
theorem makespan_compEquiv {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (e : Equiv.Perm (Fin n)) : makespan (p ∘ e) (σ.compEquiv e) = makespan p σ := by
  apply le_antisymm <;> rw [makespan_le_iff] <;> intro j
  · exact compTime_le_makespan p σ (e j)
  · simpa using compTime_le_makespan (p ∘ e) (σ.compEquiv e) (e.symm j)

/-- Disjointness of two job machine-occupation intervals $[S_{j_1}, C_{j_1})$ and
$[S_{j_2}, C_{j_2})$ is equivalent to non-overlapping ordering $C_{j_1} \le S_{j_2}$ or
$C_{j_2} \le S_{j_1}$. -/
theorem disjoint_Ico_loadTime_compTime_iff {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (j₁ j₂ : Fin n) :
    Disjoint (Finset.Ico (σ.loadTime j₁) (compTime p σ j₁))
        (Finset.Ico (σ.loadTime j₂) (compTime p σ j₂)) ↔
      compTime p σ j₁ ≤ σ.loadTime j₂ ∨ compTime p σ j₂ ≤ σ.loadTime j₁ := by
  have h₁ := loadTime_lt_compTime p σ j₁
  have h₂ := loadTime_lt_compTime p σ j₂
  refine ⟨fun hdisj ↦ ?_, fun h ↦ Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_⟩
  · by_contra h; push Not at h
    exact (Finset.disjoint_left.mp hdisj)
      (a := max (σ.loadTime j₁) (σ.loadTime j₂))
      (by simp only [Finset.mem_Ico]; omega) (by simp only [Finset.mem_Ico]; omega)
  · simp only [Finset.mem_Ico] at ht₁ ht₂; omega

/-- Feasibility of an integral schedule: all $2n$ server slots $S_j, U_j$ are pairwise distinct,
and distinct jobs assigned to the same machine occupy disjoint intervals $[S_j, C_j)$. -/
def IsFeasible {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) : Prop :=
  Function.Injective (Sum.elim σ.loadTime (unloadTime p σ)) ∧
    ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → σ.machine j₁ = σ.machine j₂ →
      Disjoint (Finset.Ico (σ.loadTime j₁) (compTime p σ j₁))
        (Finset.Ico (σ.loadTime j₂) (compTime p σ j₂))

theorem isFeasible_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) :
    IsFeasible p σ =
      (Function.Injective (Sum.elim σ.loadTime (unloadTime p σ)) ∧
        ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → σ.machine j₁ = σ.machine j₂ →
          Disjoint (Finset.Ico (σ.loadTime j₁) (compTime p σ j₁))
            (Finset.Ico (σ.loadTime j₂) (compTime p σ j₂))) := by rfl

theorem isFeasible_iff_nonOverlap {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} :
    IsFeasible p σ ↔
      Function.Injective (Sum.elim σ.loadTime (unloadTime p σ)) ∧
        ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → σ.machine j₁ = σ.machine j₂ →
          compTime p σ j₁ ≤ σ.loadTime j₂ ∨ compTime p σ j₂ ≤ σ.loadTime j₁ := by
  simp only [isFeasible_def, disjoint_Ico_loadTime_compTime_iff]

theorem IsFeasible.server_injective {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) : Function.Injective (Sum.elim σ.loadTime (unloadTime p σ)) := by
  exact hσ.1

theorem IsFeasible.loadTime_injective {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) : Function.Injective σ.loadTime := by
  intro j₁ j₂ h; exact Sum.inl.inj (hσ.server_injective (by simpa using h))

theorem IsFeasible.unloadTime_injective {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) : Function.Injective (unloadTime p σ) := by
  intro j₁ j₂ h; exact Sum.inr.inj (hσ.server_injective (by simpa using h))

theorem IsFeasible.loadTime_ne_unloadTime {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) (j₁ j₂ : Fin n) : σ.loadTime j₁ ≠ unloadTime p σ j₂ := by
  intro h; exact Sum.inl_ne_inr (hσ.server_injective (by simpa using h))

theorem IsFeasible.disjoint_Ico {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hmach : σ.machine j₁ = σ.machine j₂) :
    Disjoint (Finset.Ico (σ.loadTime j₁) (compTime p σ j₁))
      (Finset.Ico (σ.loadTime j₂) (compTime p σ j₂)) := by exact hσ.2 j₁ j₂ hne hmach

theorem IsFeasible.compTime_le_loadTime_or {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (hmach : σ.machine j₁ = σ.machine j₂) :
    compTime p σ j₁ ≤ σ.loadTime j₂ ∨ compTime p σ j₂ ≤ σ.loadTime j₁ :=
  (disjoint_Ico_loadTime_compTime_iff p σ j₁ j₂).mp (hσ.disjoint_Ico hne hmach)

theorem IsFeasible.compEquiv {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) (e : Equiv.Perm (Fin n)) : IsFeasible (p ∘ e) (σ.compEquiv e) := by
  refine ⟨?_, fun j₁ j₂ hne hmach ↦ hσ.disjoint_Ico (e.injective.ne hne) hmach⟩
  intro x y hxy
  rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂
  · exact congrArg Sum.inl (e.injective (hσ.loadTime_injective hxy))
  · exact False.elim (hσ.loadTime_ne_unloadTime (e j₁) (e j₂) hxy)
  · exact False.elim (hσ.loadTime_ne_unloadTime (e j₂) (e j₁) hxy.symm)
  · exact congrArg Sum.inr (e.injective (hσ.unloadTime_injective hxy))

/-- Canonical sequential schedule placing all jobs one after another on machine $0$. -/
def seqSchedule {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) : Schedule m n where
  loadTime j := ∑ k ∈ Finset.univ.filter (· < j), execLen p k
  machine _ := ⟨0, hm⟩

private theorem compTime_seqSchedule_le_loadTime {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ)
    {j₁ j₂ : Fin n} (hlt : j₁ < j₂) :
    compTime p (seqSchedule hm p) j₁ ≤ (seqSchedule hm p).loadTime j₂ := by
  have hsub : insert j₁ (Finset.univ.filter (· < j₁)) ⊆ Finset.univ.filter (· < j₂) := by
    intro k hk; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.elim (fun h ↦ h ▸ hlt) (fun h ↦ h.trans hlt)
  have hsum := Finset.sum_le_sum_of_subset (f := execLen p) hsub
  rw [Finset.sum_insert (by simp)] at hsum
  dsimp only [compTime, seqSchedule]; omega

/-- The sequential schedule on machine $0$ is unconditionally feasible whenever $m > 0$. -/
theorem isFeasible_seqSchedule {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    IsFeasible p (seqSchedule hm p) := by
  set σ := seqSchedule hm p
  rw [isFeasible_iff_nonOverlap]
  have hord : ∀ {j₁ j₂ : Fin n}, j₁ < j₂ →
      σ.loadTime j₁ < unloadTime p σ j₁ ∧ unloadTime p σ j₁ < compTime p σ j₁ ∧
        compTime p σ j₁ ≤ σ.loadTime j₂ :=
    fun hlt ↦ ⟨loadTime_lt_unloadTime p σ _, unloadTime_lt_compTime p σ _,
      compTime_seqSchedule_le_loadTime hm p hlt⟩
  refine ⟨?_, fun j₁ j₂ hne _ ↦ ?_⟩
  · intro x y hxy
    rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂ <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at hxy <;>
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · have := hord hlt; omega
    · rfl
    · have := hord hgt; omega
    · have := hord hlt; have := loadTime_lt_unloadTime p σ j₂; omega
    · have := loadTime_lt_unloadTime p σ j₁; omega
    · have := hord hgt; omega
    · have := hord hlt; omega
    · have := loadTime_lt_unloadTime p σ j₁; omega
    · have := hord hgt; have := loadTime_lt_unloadTime p σ j₁; omega
    · have := hord hlt; have := loadTime_lt_unloadTime p σ j₂; omega
    · rfl
    · have := hord hgt; have := loadTime_lt_unloadTime p σ j₁; omega
  · rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact Or.inl (compTime_seqSchedule_le_loadTime hm p hlt)
    · exact False.elim (hne rfl)
    · exact Or.inr (compTime_seqSchedule_le_loadTime hm p hgt)

/-- Set of makespans achieved by feasible integral schedules on $m$ machines. -/
def feasibleMakespans (m : ℕ) {n : ℕ} (p : Fin n → ℕ) : Set ℕ :=
  {C | ∃ σ : Schedule m n, IsFeasible p σ ∧ makespan p σ = C}

theorem feasibleMakespans_def (m : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    feasibleMakespans m p = {C | ∃ σ : Schedule m n, IsFeasible p σ ∧ makespan p σ = C} := by rfl

@[simp, grind =]
theorem mem_feasibleMakespans {m n : ℕ} {p : Fin n → ℕ} {C : ℕ} :
    C ∈ feasibleMakespans m p ↔ ∃ σ : Schedule m n, IsFeasible p σ ∧ makespan p σ = C := by rfl

theorem feasibleMakespans_nonempty {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    (feasibleMakespans m p).Nonempty :=
  ⟨makespan p (seqSchedule hm p), seqSchedule hm p, isFeasible_seqSchedule hm p, rfl⟩

@[simp]
theorem feasibleMakespans_comp_equiv (m : ℕ) {n : ℕ} (p : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    feasibleMakespans m (p ∘ e) = feasibleMakespans m p := by
  ext C; simp only [mem_feasibleMakespans]
  have hp : (p ∘ e) ∘ e.symm = p := by ext j; simp
  refine ⟨?_, fun ⟨σ, hσ, hC⟩ ↦ ⟨σ.compEquiv e, hσ.compEquiv e,
    (makespan_compEquiv p σ e).trans hC⟩⟩
  rintro ⟨σ, hσ, rfl⟩
  exact ⟨σ.compEquiv e.symm, hp ▸ hσ.compEquiv e.symm,
    by simpa [hp] using makespan_compEquiv (p ∘ e) σ e.symm⟩

/-- Optimal integral makespan $C^* = \inf \{C_{\max}(\sigma) \mid \sigma \text{ feasible}\}$. -/
noncomputable def optMakespan (m : ℕ) {n : ℕ} (p : Fin n → ℕ) : ℕ := sInf (feasibleMakespans m p)

theorem optMakespan_def (m : ℕ) {n : ℕ} (p : Fin n → ℕ) :
    optMakespan m p = sInf (feasibleMakespans m p) := by rfl

theorem exists_isFeasible_makespan_eq_optMakespan {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    ∃ σ : Schedule m n, IsFeasible p σ ∧ makespan p σ = optMakespan m p := by
  exact Nat.sInf_mem (feasibleMakespans_nonempty hm p)

theorem optMakespan_le_makespan {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) : optMakespan m p ≤ makespan p σ := by exact Nat.sInf_le ⟨σ, hσ, rfl⟩

theorem le_optMakespan_iff {m n : ℕ} (hm : 0 < m) {p : Fin n → ℕ} {B : ℕ} :
    B ≤ optMakespan m p ↔ ∀ σ : Schedule m n, IsFeasible p σ → B ≤ makespan p σ := by
  refine ⟨fun hB σ hσ ↦ hB.trans (optMakespan_le_makespan hσ), fun h ↦ ?_⟩
  obtain ⟨σ, hσ, hC⟩ := exists_isFeasible_makespan_eq_optMakespan hm p
  exact hC ▸ h σ hσ

theorem optMakespan_pos {m n : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (p : Fin n → ℕ) :
    0 < optMakespan m p := by
  obtain ⟨σ, _, hC⟩ := exists_isFeasible_makespan_eq_optMakespan hm p
  have := loadTime_lt_compTime p σ ⟨0, by omega⟩
  have := compTime_le_makespan p σ ⟨0, by omega⟩; omega

@[simp]
theorem optMakespan_comp_equiv (m : ℕ) {n : ℕ} (p : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    optMakespan m (p ∘ e) = optMakespan m p := by simp [optMakespan_def]

/-! ### 2. Makespan Lower Bounds -/

private def activeJobsAt {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j ↦ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j))

private theorem card_activeJobsAt_le {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) (t : ℕ) : (activeJobsAt p σ t).card ≤ m := by
  have hinj : Set.InjOn σ.machine (activeJobsAt p σ t) := fun j₁ hj₁ j₂ hj₂ hmach ↦ by
    by_contra hne
    simp only [activeJobsAt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hj₁ hj₂
    exact Finset.disjoint_left.mp (hσ.disjoint_Ico hne hmach) hj₁ hj₂
  calc
    (activeJobsAt p σ t).card = ((activeJobsAt p σ t).image σ.machine).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := by simp

private theorem sum_card_activeJobsAt_Ico {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {a b : ℕ} (ha : ∀ j, a ≤ σ.loadTime j) (hb : ∀ j, compTime p σ j ≤ b) :
    ∑ t ∈ Finset.Ico a b, (activeJobsAt p σ t).card = totalExecLen p := by
  simp only [activeJobsAt, Finset.card_filter]; rw [Finset.sum_comm, totalExecLen_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : Finset.Ico (σ.loadTime j) (compTime p σ j) ⊆ Finset.Ico a b := fun t ht ↦ by
    simp only [Finset.mem_Ico] at ht ⊢; exact ⟨(ha j).trans ht.1, ht.2.trans_le (hb j)⟩
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    Nat.card_Ico, compTime_def]; omega

/-- Machine-workload lower bound for any feasible schedule: $E \le m C_{\max}$. -/
theorem totalExecLen_le_mul_makespan {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) : totalExecLen p ≤ m * makespan p σ := by
  rw [← sum_card_activeJobsAt_Ico p σ (fun _ ↦ Nat.zero_le _) (compTime_le_makespan p σ)]
  calc ∑ t ∈ Finset.Ico 0 (makespan p σ), (activeJobsAt p σ t).card
      ≤ ∑ _t ∈ Finset.Ico 0 (makespan p σ), m :=
        Finset.sum_le_sum fun t _ ↦ card_activeJobsAt_le hσ t
    _ = m * makespan p σ := by simp [Nat.mul_comm]

theorem totalExecLen_le_mul_optMakespan {m n : ℕ} (hm : 1 ≤ m) (p : Fin n → ℕ) :
    totalExecLen p ≤ m * optMakespan m p := by
  obtain ⟨σ, hσ, hC⟩ := exists_isFeasible_makespan_eq_optMakespan (Nat.zero_lt_of_lt hm) p
  exact hC ▸ totalExecLen_le_mul_makespan hσ

/-- Machine-workload lower bound on the optimal makespan: $E / m \le C^*$. -/
theorem div_totalExecLen_le_optMakespan {m n : ℕ} (hm : 1 ≤ m) (p : Fin n → ℕ) :
    (totalExecLen p : ℝ) / m ≤ (optMakespan m p : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have hR : (totalExecLen p : ℝ) ≤ (m : ℝ) * (optMakespan m p : ℝ) := by
    exact_mod_cast totalExecLen_le_mul_optMakespan hm p
  linarith

/-- Common-server lower bound for any feasible schedule: $2n \le C_{\max}$. -/
theorem two_mul_le_makespan {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) : 2 * n ≤ makespan p σ := by
  let f : Fin n ⊕ Fin n → ℕ := Sum.elim σ.loadTime (unloadTime p σ)
  have hsub : Finset.univ.image f ⊆ Finset.range (makespan p σ) := fun t ht ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht; rw [Finset.mem_range]
    exact x.casesOn (fun j ↦ (loadTime_lt_compTime p σ j).trans_le (compTime_le_makespan p σ j))
      (fun j ↦ (unloadTime_lt_compTime p σ j).trans_le (compTime_le_makespan p σ j))
  calc 2 * n = Fintype.card (Fin n ⊕ Fin n) := by simp [two_mul]
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hσ.server_injective).symm
    _ ≤ (Finset.range (makespan p σ)).card := Finset.card_le_card hsub
    _ = makespan p σ := Finset.card_range _

/-- Common-server lower bound on the optimal makespan: $2n \le C^*$. -/
theorem two_mul_le_optMakespan {m n : ℕ} (hm : 1 ≤ m) (p : Fin n → ℕ) :
    2 * n ≤ optMakespan m p := by
  obtain ⟨σ, hσ, hC⟩ := exists_isFeasible_makespan_eq_optMakespan (Nat.zero_lt_of_lt hm) p
  exact hC ▸ two_mul_le_makespan hσ

/-- Maximum-job lower bound for any schedule: $e_{\max} \le C_{\max}$. -/
theorem maxExecLen_le_makespan {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) :
    maxExecLen p ≤ makespan p σ := by
  rw [maxExecLen_le_iff]; intro j
  exact (by rw [compTime_def]; omega : execLen p j ≤ compTime p σ j).trans
    (compTime_le_makespan p σ j)

/-- Maximum-job lower bound on the optimal makespan: $e_{\max} \le C^*$. -/
theorem maxExecLen_le_optMakespan {m n : ℕ} (hm : 1 ≤ m) (p : Fin n → ℕ) :
    maxExecLen p ≤ optMakespan m p := by
  obtain ⟨σ, _, hC⟩ := exists_isFeasible_makespan_eq_optMakespan (Nat.zero_lt_of_lt hm) p
  exact hC ▸ maxExecLen_le_makespan p σ

/-- Startup-and-termination lower bound for any feasible schedule: when $m \ge 1$, $n \ge 1$, and
$p_j \ge 1$ for all $j$, at most one machine is occupied in the earliest active slot and in the
final slot before $C_{\max}$, yielding $E + 2(m - 1) \le m C_{\max}$. -/
theorem totalExecLen_add_two_mul_sub_one_le_mul_makespan {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {p : Fin n → ℕ} (hp : IsPosProc p) {σ : Schedule m n} (hσ : IsFeasible p σ) :
    totalExecLen p + 2 * (m - 1) ≤ m * makespan p σ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let t₀ : ℕ := Finset.univ.inf' hne σ.loadTime
  let t₁ : ℕ := makespan p σ
  have ht₀_le : ∀ j, t₀ ≤ σ.loadTime j := fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' hne σ.loadTime
  have ht₀_t₁ : t₀ + 3 ≤ t₁ := by
    have := three_le_execLen hp j₀; have hc := compTime_le_makespan p σ j₀
    rw [compTime_def, ← hj₀] at hc; omega
  have hcard_first : (activeJobsAt p σ t₀).card ≤ 1 := Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
    simp only [activeJobsAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico] at hj₁ hj₂
    exact hσ.loadTime_injective ((le_antisymm hj₁.1 (ht₀_le j₁)).trans
      (le_antisymm hj₂.1 (ht₀_le j₂)).symm)
  have hcard_last : (activeJobsAt p σ (t₁ - 1)).card ≤ 1 :=
    Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ by
      simp only [activeJobsAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Ico] at hj₁ hj₂
      have hu₁ : unloadTime p σ j₁ = t₁ - 1 := by
        have := compTime_le_makespan p σ j₁; have := compTime_eq_unloadTime_add_one p σ j₁; omega
      have hu₂ : unloadTime p σ j₂ = t₁ - 1 := by
        have := compTime_le_makespan p σ j₂; have := compTime_eq_unloadTime_add_one p σ j₂; omega
      exact hσ.unloadTime_injective (hu₁.trans hu₂.symm)
  have hsum := sum_card_activeJobsAt_Ico p σ ht₀_le (compTime_le_makespan p σ)
  have hsplit₁ : Finset.Ico t₀ t₁ = insert t₀ (Finset.Ico (t₀ + 1) t₁) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hsplit₂ : Finset.Ico (t₀ + 1) t₁ = insert (t₁ - 1) (Finset.Ico (t₀ + 1) (t₁ - 1)) := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit₁, Finset.sum_insert (by simp), hsplit₂, Finset.sum_insert (by simp)] at hsum
  have hmid : ∑ t ∈ Finset.Ico (t₀ + 1) (t₁ - 1), (activeJobsAt p σ t).card ≤
      (t₁ - 1 - (t₀ + 1)) * m := by
    calc ∑ t ∈ Finset.Ico (t₀ + 1) (t₁ - 1), (activeJobsAt p σ t).card
        ≤ ∑ _t ∈ Finset.Ico (t₀ + 1) (t₁ - 1), m :=
          Finset.sum_le_sum fun t _ ↦ card_activeJobsAt_le hσ t
      _ = (t₁ - 1 - (t₀ + 1)) * m := by simp
  have hmul : (t₁ - t₀) * m ≤ t₁ * m := Nat.mul_le_mul_right m (Nat.sub_le t₁ t₀)
  have hexpand : 1 + (1 + (t₁ - 1 - (t₀ + 1)) * m) + 2 * (m - 1) = (t₁ - t₀) * m := by
    rw [show t₁ - 1 - (t₀ + 1) = t₁ - t₀ - 2 by omega, Nat.sub_mul]
    have := Nat.mul_le_mul_right m (show 2 ≤ t₁ - t₀ by omega); omega
  change totalExecLen p + 2 * (m - 1) ≤ m * t₁; rw [Nat.mul_comm m t₁]; omega

theorem totalExecLen_add_two_mul_sub_one_le_mul_optMakespan {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {p : Fin n → ℕ} (hp : IsPosProc p) :
    totalExecLen p + 2 * (m - 1) ≤ m * optMakespan m p := by
  obtain ⟨σ, hσ, hC⟩ := exists_isFeasible_makespan_eq_optMakespan (Nat.zero_lt_of_lt hm) p
  exact hC ▸ totalExecLen_add_two_mul_sub_one_le_mul_makespan hm hn hp hσ

/-- Startup-and-termination lower bound on the optimal makespan:
$(E + 2(m - 1)) / m \le C^*$. -/
theorem startup_termination_bound_optMakespan {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {p : Fin n → ℕ} (hp : IsPosProc p) :
    ((totalExecLen p : ℝ) + 2 * ((m : ℝ) - 1)) / m ≤ (optMakespan m p : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have hR : ((totalExecLen p + 2 * (m - 1) : ℕ) : ℝ) ≤ ((m * optMakespan m p : ℕ) : ℝ) := by
    exact_mod_cast totalExecLen_add_two_mul_sub_one_le_mul_optMakespan hm hn hp
  push_cast [Nat.cast_sub hm] at hR; linarith

/-- Combined elementary and startup-termination lower bounds on the optimal integral makespan $C^*$:
$E / m \le C^*$, $2n \le C^*$, $e_{\max} \le C^*$, and $(E + 2(m - 1)) / m \le C^*$. -/
theorem optMakespan_lower_bounds {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {p : Fin n → ℕ} (hp : IsPosProc p) :
    (totalExecLen p : ℝ) / m ≤ (optMakespan m p : ℝ) ∧ 2 * n ≤ optMakespan m p ∧
      maxExecLen p ≤ optMakespan m p ∧
      ((totalExecLen p : ℝ) + 2 * ((m : ℝ) - 1)) / m ≤ (optMakespan m p : ℝ) :=
  ⟨div_totalExecLen_le_optMakespan hm p, two_mul_le_optMakespan hm p,
   maxExecLen_le_optMakespan hm p, startup_termination_bound_optMakespan hm hn hp⟩

/-! ### 3. List Scheduling (LS) Prefixes and Server Blocking -/

/-- Prefix job set $\{j \in \{0, \ldots, n - 1\} \mid j < k\}$ before step $k$. -/
def prefixJobs (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun j ↦ j.1 < k)

theorem prefixJobs_def (n k : ℕ) :
    prefixJobs n k = Finset.univ.filter (fun j ↦ j.1 < k) := by rfl

@[simp, grind =]
theorem mem_prefixJobs {n k : ℕ} {j : Fin n} : j ∈ prefixJobs n k ↔ j.1 < k := by
  simp [prefixJobs_def]

@[simp]
theorem prefixJobs_zero (n : ℕ) : prefixJobs n 0 = ∅ := by ext j; simp

theorem prefixJobs_eq_univ_of_le {n k : ℕ} (hk : n ≤ k) : prefixJobs n k = Finset.univ := by
  ext j; simp only [mem_prefixJobs, Finset.mem_univ, iff_true]; exact j.2.trans_le hk

@[simp]
theorem prefixJobs_self (n : ℕ) : prefixJobs n n = Finset.univ := prefixJobs_eq_univ_of_le le_rfl

theorem prefixJobs_mono {n : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixJobs n k₁ ⊆ prefixJobs n k₂ := by
  intro j hj; rw [mem_prefixJobs] at hj ⊢; exact hj.trans_le hk

theorem prefixJobs_succ {n : ℕ} (j : Fin n) :
    prefixJobs n (j.1 + 1) = insert j (prefixJobs n j.1) := by
  ext j'; simp only [mem_prefixJobs, Finset.mem_insert, Fin.ext_iff]; omega

theorem notMem_prefixJobs_self {n : ℕ} (j : Fin n) : j ∉ prefixJobs n j.1 := by simp

theorem card_prefixJobs_of_le {n k : ℕ} (hk : k ≤ n) : (prefixJobs n k).card = k := by
  let emb : Fin k ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1, i.2.trans_le hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have heq : prefixJobs n k = Finset.univ.map emb := by
    ext j; simp only [mem_prefixJobs, Finset.mem_map, Finset.mem_univ, true_and, emb]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Occupied server slots $B_k = \{S_j, U_j \mid j < k\}$ of the first $k$ jobs. -/
def prefixBusySlots {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) : Finset ℕ :=
  (prefixJobs n k).image σ.loadTime ∪ (prefixJobs n k).image (unloadTime p σ)

theorem prefixBusySlots_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) :
    prefixBusySlots p σ k =
      (prefixJobs n k).image σ.loadTime ∪ (prefixJobs n k).image (unloadTime p σ) := by rfl

@[simp, grind =]
theorem mem_prefixBusySlots {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k t : ℕ} :
    t ∈ prefixBusySlots p σ k ↔
      ∃ j : Fin n, j.1 < k ∧ (σ.loadTime j = t ∨ unloadTime p σ j = t) := by
  simp only [prefixBusySlots_def, Finset.mem_union, Finset.mem_image, mem_prefixJobs]
  exact ⟨fun h ↦ h.elim (fun ⟨j, hj, hL⟩ ↦ ⟨j, hj, Or.inl hL⟩)
      (fun ⟨j, hj, hU⟩ ↦ ⟨j, hj, Or.inr hU⟩),
    fun ⟨j, hj, hLU⟩ ↦ hLU.elim (fun hL ↦ Or.inl ⟨j, hj, hL⟩) (fun hU ↦ Or.inr ⟨j, hj, hU⟩)⟩

@[simp]
theorem prefixBusySlots_zero {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) :
    prefixBusySlots p σ 0 = ∅ := by simp [prefixBusySlots_def]

theorem prefixBusySlots_mono {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : prefixBusySlots p σ k₁ ⊆ prefixBusySlots p σ k₂ := by
  intro t ht; rw [mem_prefixBusySlots] at ht ⊢
  obtain ⟨j, hj, hjt⟩ := ht; exact ⟨j, hj.trans_le hk, hjt⟩

theorem loadTime_mem_prefixBusySlots {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k : ℕ} {j : Fin n} (hj : j.1 < k) : σ.loadTime j ∈ prefixBusySlots p σ k :=
  mem_prefixBusySlots.mpr ⟨j, hj, Or.inl rfl⟩

theorem unloadTime_mem_prefixBusySlots {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k : ℕ} {j : Fin n} (hj : j.1 < k) : unloadTime p σ j ∈ prefixBusySlots p σ k :=
  mem_prefixBusySlots.mpr ⟨j, hj, Or.inr rfl⟩

theorem prefixBusySlots_succ {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (j : Fin n) :
    prefixBusySlots p σ (j.1 + 1) =
      insert (σ.loadTime j) (insert (unloadTime p σ j) (prefixBusySlots p σ j.1)) := by
  ext t
  simp only [prefixBusySlots_def, prefixJobs_succ, Finset.image_insert, Finset.mem_union,
    Finset.mem_insert]
  tauto

/-- Completion time $c_i$ of machine $i$ across prefix jobs $\{j \mid j < k\}$. -/
def prefixMachineComp {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) (i : Fin m) : ℕ :=
  ((prefixJobs n k).filter (fun j ↦ σ.machine j = i)).sup (compTime p σ)

theorem prefixMachineComp_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) (i : Fin m) :
    prefixMachineComp p σ k i =
      ((prefixJobs n k).filter (fun j ↦ σ.machine j = i)).sup (compTime p σ) := by rfl

@[simp]
theorem prefixMachineComp_zero {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (i : Fin m) :
    prefixMachineComp p σ 0 i = 0 := by simp [prefixMachineComp_def]

@[simp, grind =]
theorem prefixMachineComp_le_iff {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} {i : Fin m} {B : ℕ} :
    prefixMachineComp p σ k i ≤ B ↔
      ∀ j : Fin n, j.1 < k → σ.machine j = i → compTime p σ j ≤ B := by
  simp [prefixMachineComp_def]

theorem compTime_le_prefixMachineComp {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k : ℕ} {j : Fin n} {i : Fin m} (hj : j.1 < k) (hmach : σ.machine j = i) :
    compTime p σ j ≤ prefixMachineComp p σ k i := by
  exact Finset.le_sup (f := compTime p σ) (by simp [hj, hmach])

theorem prefixMachineComp_mono {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin m) :
    prefixMachineComp p σ k₁ i ≤ prefixMachineComp p σ k₂ i := by
  rw [prefixMachineComp_le_iff]
  exact fun j hj hmach ↦ compTime_le_prefixMachineComp p σ (hj.trans_le hk) hmach

/-- Minimum current machine completion time $a_k = \min_{0 \le i < m} c_i$ in prefix $k$
(defaulting to $0$ when $m = 0$). -/
def prefixMinComp {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) : ℕ :=
  ((List.finRange m).map (prefixMachineComp p σ k)).min?.getD 0

theorem prefixMinComp_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) :
    prefixMinComp p σ k = ((List.finRange m).map (prefixMachineComp p σ k)).min?.getD 0 := by rfl

private theorem prefixMinComp_spec {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ)
    (σ : Schedule m n) (k : ℕ) :
    (∃ i : Fin m, prefixMachineComp p σ k i = prefixMinComp p σ k) ∧
      ∀ i : Fin m, prefixMinComp p σ k ≤ prefixMachineComp p σ k i := by
  rw [prefixMinComp_def]
  have hl_ne : (List.finRange m).map (prefixMachineComp p σ k) ≠ [] :=
    List.ne_nil_of_length_pos (by simp [hm])
  cases hmin : ((List.finRange m).map (prefixMachineComp p σ k)).min? with
  | none => exact False.elim (hl_ne (List.min?_eq_none_iff.mp hmin))
  | some a =>
    simp only [Option.getD_some]; rw [List.min?_eq_some_iff] at hmin
    obtain ⟨i₀, _, hi₀⟩ := List.mem_map.mp hmin.1
    exact ⟨⟨i₀, hi₀⟩, fun i ↦ hmin.2 _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)⟩

theorem prefixMinComp_le_prefixMachineComp {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (k : ℕ) (i : Fin m) : prefixMinComp p σ k ≤ prefixMachineComp p σ k i :=
  (prefixMinComp_spec i.pos p σ k).2 i

theorem exists_prefixMachineComp_eq_prefixMinComp {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ)
    (σ : Schedule m n) (k : ℕ) :
    ∃ i : Fin m, prefixMachineComp p σ k i = prefixMinComp p σ k :=
  (prefixMinComp_spec hm p σ k).1

theorem le_prefixMinComp_iff {m n : ℕ} (hm : 0 < m) {p : Fin n → ℕ} {σ : Schedule m n}
    {k B : ℕ} : B ≤ prefixMinComp p σ k ↔ ∀ i : Fin m, B ≤ prefixMachineComp p σ k i := by
  refine ⟨fun hB i ↦ hB.trans (prefixMinComp_le_prefixMachineComp p σ k i), fun h ↦ ?_⟩
  obtain ⟨i, hi⟩ := exists_prefixMachineComp_eq_prefixMinComp hm p σ k; exact hi ▸ h i

@[simp]
theorem prefixMinComp_zero {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) :
    prefixMinComp p σ 0 = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [prefixMinComp_def]
  · obtain ⟨i, hi⟩ := exists_prefixMachineComp_eq_prefixMinComp hm p σ 0
    rw [← hi, prefixMachineComp_zero]

theorem prefixMinComp_mono {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : prefixMinComp p σ k₁ ≤ prefixMinComp p σ k₂ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [prefixMinComp_def]
  · rw [le_prefixMinComp_iff hm]
    exact fun i ↦ (prefixMinComp_le_prefixMachineComp p σ k₁ i).trans
      (prefixMachineComp_mono p σ hk i)

/-- A candidate loading slot $t$ is server-feasible against busy slots $B$ and offset $d$ when
neither $t$ nor $t + d$ lies in $B$. -/
def IsServerFeasible (B : Finset ℕ) (d t : ℕ) : Prop := t ∉ B ∧ t + d ∉ B

theorem isServerFeasible_def (B : Finset ℕ) (d t : ℕ) :
    IsServerFeasible B d t = (t ∉ B ∧ t + d ∉ B) := by rfl

@[simp, grind =]
theorem isServerFeasible_iff {B : Finset ℕ} {d t : ℕ} :
    IsServerFeasible B d t ↔ t ∉ B ∧ t + d ∉ B := by rfl

instance instDecidableIsServerFeasible (B : Finset ℕ) (d t : ℕ) :
    Decidable (IsServerFeasible B d t) := by rw [isServerFeasible_def]; infer_instance

theorem exists_isServerFeasible (B : Finset ℕ) (d a : ℕ) :
    ∃ t, a ≤ t ∧ IsServerFeasible B d t := by
  refine ⟨B.sup id + a + 1, by omega, ?_, ?_⟩ <;> intro hmem <;>
    have hle := Finset.le_sup (f := id) hmem <;> simp only [id_eq] at hle <;> omega

/-- Earliest server-feasible loading time $t \ge a$ with respect to occupied server slots $B$ and
offset $d$. -/
def earliestFeasible (B : Finset ℕ) (d a : ℕ) : ℕ := Nat.find (exists_isServerFeasible B d a)

theorem earliestFeasible_def (B : Finset ℕ) (d a : ℕ) :
    earliestFeasible B d a = Nat.find (exists_isServerFeasible B d a) := by rfl

theorem le_earliestFeasible (B : Finset ℕ) (d a : ℕ) : a ≤ earliestFeasible B d a := by
  exact (Nat.find_spec (exists_isServerFeasible B d a)).1

theorem isServerFeasible_earliestFeasible (B : Finset ℕ) (d a : ℕ) :
    IsServerFeasible B d (earliestFeasible B d a) := by
  exact (Nat.find_spec (exists_isServerFeasible B d a)).2

theorem not_isServerFeasible_of_lt_earliestFeasible {B : Finset ℕ} {d a t : ℕ}
    (hat : a ≤ t) (ht : t < earliestFeasible B d a) : ¬ IsServerFeasible B d t := by
  intro hfeas; exact Nat.find_min (exists_isServerFeasible B d a) ht ⟨hat, hfeas⟩

theorem earliestFeasible_le_of_isServerFeasible {B : Finset ℕ} {d a t : ℕ}
    (hat : a ≤ t) (ht : IsServerFeasible B d t) : earliestFeasible B d a ≤ t := by
  exact Nat.find_min' (exists_isServerFeasible B d a) ⟨hat, ht⟩

theorem earliestFeasible_mono {B : Finset ℕ} {d a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    earliestFeasible B d a₁ ≤ earliestFeasible B d a₂ :=
  earliestFeasible_le_of_isServerFeasible (ha.trans (le_earliestFeasible B d a₂))
    (isServerFeasible_earliestFeasible B d a₂)

theorem earliestFeasible_mono_finset {B₁ B₂ : Finset ℕ} {d a : ℕ} (hB : B₁ ⊆ B₂) :
    earliestFeasible B₁ d a ≤ earliestFeasible B₂ d a := by
  have hfeas := isServerFeasible_earliestFeasible B₂ d a
  exact earliestFeasible_le_of_isServerFeasible (le_earliestFeasible B₂ d a)
    ⟨fun h ↦ hfeas.1 (hB h), fun h ↦ hfeas.2 (hB h)⟩

/-- Prefix $k$ of schedule $\sigma$ obeys the list-scheduling (LS) rule if each job $j < k$ is
assigned to a machine of minimum current completion time and starts at the earliest
server-feasible slot at or after that machine's completion time. -/
def IsLSPrefix {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) : Prop :=
  ∀ j : Fin n, j.1 < k →
    (∀ i : Fin m, prefixMachineComp p σ j.1 (σ.machine j) ≤ prefixMachineComp p σ j.1 i) ∧
      σ.loadTime j =
        earliestFeasible (prefixBusySlots p σ j.1) (offset p j)
          (prefixMachineComp p σ j.1 (σ.machine j))

theorem isLSPrefix_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k : ℕ) :
    IsLSPrefix p σ k =
      ∀ j : Fin n, j.1 < k →
        (∀ i : Fin m, prefixMachineComp p σ j.1 (σ.machine j) ≤ prefixMachineComp p σ j.1 i) ∧
          σ.loadTime j =
            earliestFeasible (prefixBusySlots p σ j.1) (offset p j)
              (prefixMachineComp p σ j.1 (σ.machine j)) := by rfl

@[simp]
theorem isLSPrefix_zero {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) : IsLSPrefix p σ 0 := by
  intro j hj; omega

theorem IsLSPrefix.mono {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k₁ k₂ : ℕ}
    (h : IsLSPrefix p σ k₂) (hk : k₁ ≤ k₂) : IsLSPrefix p σ k₁ := by
  exact fun j hj ↦ h j (hj.trans_le hk)

theorem IsLSPrefix.prefixMachineComp_le {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k : ℕ}
    (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k) (i : Fin m) :
    prefixMachineComp p σ j.1 (σ.machine j) ≤ prefixMachineComp p σ j.1 i := by exact (h j hj).1 i

theorem IsLSPrefix.prefixMachineComp_eq_prefixMinComp {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {k : ℕ} (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k) :
    prefixMachineComp p σ j.1 (σ.machine j) = prefixMinComp p σ j.1 := by
  apply le_antisymm
  · rw [le_prefixMinComp_iff (σ.machine j).pos]; exact h.prefixMachineComp_le hj
  · exact prefixMinComp_le_prefixMachineComp p σ j.1 (σ.machine j)

theorem IsLSPrefix.loadTime_eq {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k : ℕ}
    (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k) :
    σ.loadTime j = earliestFeasible (prefixBusySlots p σ j.1) (offset p j)
      (prefixMachineComp p σ j.1 (σ.machine j)) := by exact (h j hj).2

theorem IsLSPrefix.loadTime_eq_of_prefixMinComp {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k) :
    σ.loadTime j =
      earliestFeasible (prefixBusySlots p σ j.1) (offset p j) (prefixMinComp p σ j.1) := by
  rw [h.loadTime_eq hj, h.prefixMachineComp_eq_prefixMinComp hj]

theorem IsLSPrefix.prefixMachineComp_le_loadTime {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k) :
    prefixMachineComp p σ j.1 (σ.machine j) ≤ σ.loadTime j := by
  rw [h.loadTime_eq hj]; exact le_earliestFeasible _ _ _

theorem IsLSPrefix.isServerFeasible_loadTime {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k) :
    IsServerFeasible (prefixBusySlots p σ j.1) (offset p j) (σ.loadTime j) := by
  rw [h.loadTime_eq hj]; exact isServerFeasible_earliestFeasible _ _ _

theorem IsLSPrefix.compTime_le_loadTime_of_lt {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} (h : IsLSPrefix p σ k) {j₁ j₂ : Fin n} (hlt : j₁.1 < j₂.1) (hj₂ : j₂.1 < k)
    (hmach : σ.machine j₁ = σ.machine j₂) : compTime p σ j₁ ≤ σ.loadTime j₂ :=
  (compTime_le_prefixMachineComp p σ hlt hmach).trans (h.prefixMachineComp_le_loadTime hj₂)

theorem IsLSPrefix.disjoint_Ico {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k : ℕ}
    (h : IsLSPrefix p σ k) {j₁ j₂ : Fin n} (hj₁ : j₁.1 < k) (hj₂ : j₂.1 < k)
    (hne : j₁ ≠ j₂) (hmach : σ.machine j₁ = σ.machine j₂) :
    Disjoint (Finset.Ico (σ.loadTime j₁) (compTime p σ j₁))
      (Finset.Ico (σ.loadTime j₂) (compTime p σ j₂)) := by
  rw [disjoint_Ico_loadTime_compTime_iff]
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · exact Or.inl (h.compTime_le_loadTime_of_lt hlt hj₂ hmach)
  · exact False.elim (hne (Fin.ext heq))
  · exact Or.inr (h.compTime_le_loadTime_of_lt hgt hj₁ hmach.symm)

theorem IsLSPrefix.server_slots_disjoint_of_lt {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    {k : ℕ} (h : IsLSPrefix p σ k) {j₁ j₂ : Fin n} (hlt : j₁.1 < j₂.1) (hj₂ : j₂.1 < k) :
    σ.loadTime j₁ ≠ σ.loadTime j₂ ∧ unloadTime p σ j₁ ≠ σ.loadTime j₂ ∧
      σ.loadTime j₁ ≠ unloadTime p σ j₂ ∧ unloadTime p σ j₁ ≠ unloadTime p σ j₂ := by
  have hfeas := h.isServerFeasible_loadTime hj₂
  rw [isServerFeasible_iff, ← unloadTime_def] at hfeas
  have hL₁ := loadTime_mem_prefixBusySlots p σ hlt
  have hU₁ := unloadTime_mem_prefixBusySlots p σ hlt
  exact ⟨fun heq ↦ hfeas.1 (heq ▸ hL₁), fun heq ↦ hfeas.1 (heq ▸ hU₁),
    fun heq ↦ hfeas.2 (heq ▸ hL₁), fun heq ↦ hfeas.2 (heq ▸ hU₁)⟩

/-- A complete schedule $\sigma$ is a list-scheduling (LS) schedule when the entire $n$-job prefix
satisfies `IsLSPrefix`. -/
def IsLSSchedule {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) : Prop := IsLSPrefix p σ n

theorem isLSSchedule_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) :
    IsLSSchedule p σ = IsLSPrefix p σ n := by rfl

@[simp, grind =]
theorem isLSSchedule_iff_isLSPrefix {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} :
    IsLSSchedule p σ ↔ IsLSPrefix p σ n := by rfl

theorem IsLSSchedule.isLSPrefix {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (h : IsLSSchedule p σ) (k : ℕ) : IsLSPrefix p σ k := by exact fun j _ ↦ h j j.2

/-- Every LS schedule is a feasible integral schedule. -/
theorem IsLSSchedule.isFeasible {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (h : IsLSSchedule p σ) : IsFeasible p σ := by
  refine ⟨?_, fun j₁ j₂ hne hmach ↦ h.disjoint_Ico j₁.2 j₂.2 hne hmach⟩
  intro x y hxy
  rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂ <;>
    simp only [Sum.elim_inl, Sum.elim_inr] at hxy <;>
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · exact False.elim ((h.server_slots_disjoint_of_lt hlt j₂.2).1 hxy)
  · exact congrArg Sum.inl (Fin.ext heq)
  · exact False.elim ((h.server_slots_disjoint_of_lt hgt j₁.2).1 hxy.symm)
  · exact False.elim ((h.server_slots_disjoint_of_lt hlt j₂.2).2.2.1 hxy)
  · cases Fin.ext heq; have := loadTime_lt_unloadTime p σ j₁; omega
  · exact False.elim ((h.server_slots_disjoint_of_lt hgt j₁.2).2.1 hxy.symm)
  · exact False.elim ((h.server_slots_disjoint_of_lt hlt j₂.2).2.1 hxy)
  · cases Fin.ext heq; have := loadTime_lt_unloadTime p σ j₁; omega
  · exact False.elim ((h.server_slots_disjoint_of_lt hgt j₁.2).2.2.1 hxy.symm)
  · exact False.elim ((h.server_slots_disjoint_of_lt hlt j₂.2).2.2.2 hxy)
  · exact congrArg Sum.inr (Fin.ext heq)
  · exact False.elim ((h.server_slots_disjoint_of_lt hgt j₁.2).2.2.2 hxy.symm)

/-! ### 4. Canonical Computable Deterministic LS Algorithm -/

private def minMachineAux {m : ℕ} (hm : 0 < m) (c : Fin m → ℕ) : (r : ℕ) → r ≤ m → Fin m
  | 0, _ => ⟨0, hm⟩
  | r + 1, hr =>
    let best := minMachineAux hm c r (Nat.le_of_succ_le hr)
    let cur : Fin m := ⟨r, hr⟩
    if c cur < c best then cur else best

private theorem minMachineAux_spec {m : ℕ} (hm : 0 < m) (c : Fin m → ℕ) :
    ∀ (r : ℕ) (hr : r ≤ m),
      (∀ i : Fin m, i.1 < r → c (minMachineAux hm c r hr) ≤ c i) ∧
        (∀ i : Fin m, i < minMachineAux hm c r hr → c (minMachineAux hm c r hr) < c i)
  | 0, _ => ⟨fun _ hi ↦ by omega, fun _ hi ↦ by simp [minMachineAux, Fin.lt_def] at hi⟩
  | r + 1, hr => by
    obtain ⟨ih_le, ih_lt⟩ := minMachineAux_spec hm c r (Nat.le_of_succ_le hr)
    simp only [minMachineAux]; split_ifs with hlt
    · refine ⟨fun i hi ↦ ?_, fun i hi ↦ hlt.trans_le (ih_le i hi)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | heq
      · exact hlt.le.trans (ih_le i hi')
      · have hi_eq : i = ⟨r, hr⟩ := Fin.ext heq; subst hi_eq; exact le_rfl
    · refine ⟨fun i hi ↦ ?_, ih_lt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | heq
      · exact ih_le i hi'
      · have hi_eq : i = ⟨r, hr⟩ := Fin.ext heq; subst hi_eq; omega

private def minMachine {m : ℕ} (hm : 0 < m) (c : Fin m → ℕ) : Fin m := minMachineAux hm c m le_rfl

private theorem minMachine_le {m : ℕ} (hm : 0 < m) (c : Fin m → ℕ) (i : Fin m) :
    c (minMachine hm c) ≤ c i := (minMachineAux_spec hm c m le_rfl).1 i i.2

private theorem lt_of_lt_minMachine {m : ℕ} (hm : 0 < m) (c : Fin m → ℕ)
    {i : Fin m} (hi : i < minMachine hm c) : c (minMachine hm c) < c i :=
  (minMachineAux_spec hm c m le_rfl).2 i hi

private theorem prefixBusySlots_congr {m n : ℕ} (p : Fin n → ℕ) {σ₁ σ₂ : Schedule m n} {k : ℕ}
    (hL : ∀ j : Fin n, j.1 < k → σ₁.loadTime j = σ₂.loadTime j) :
    prefixBusySlots p σ₁ k = prefixBusySlots p σ₂ k := by
  ext t; simp only [mem_prefixBusySlots]
  exact exists_congr fun j ↦ and_congr_right fun hj ↦ by simp [unloadTime_def, hL j hj]

private theorem prefixMachineComp_congr {m n : ℕ} (p : Fin n → ℕ) {σ₁ σ₂ : Schedule m n} {k : ℕ}
    (hL : ∀ j : Fin n, j.1 < k → σ₁.loadTime j = σ₂.loadTime j)
    (hM : ∀ j : Fin n, j.1 < k → σ₁.machine j = σ₂.machine j) (i : Fin m) :
    prefixMachineComp p σ₁ k i = prefixMachineComp p σ₂ k i := by
  apply le_antisymm <;> rw [prefixMachineComp_le_iff] <;> intro j hj hmach
  · rw [compTime_def, hL j hj, ← compTime_def]
    exact compTime_le_prefixMachineComp p σ₂ hj ((hM j hj).symm.trans hmach)
  · rw [compTime_def, ← hL j hj, ← compTime_def]
    exact compTime_le_prefixMachineComp p σ₁ hj ((hM j hj).trans hmach)

private def lsBuild {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) : (k : ℕ) → k ≤ n → Schedule m n
  | 0, _ => ⟨fun _ ↦ 0, fun _ ↦ ⟨0, hm⟩⟩
  | k + 1, hk =>
    let σ := lsBuild hm p k (Nat.le_of_succ_le hk)
    let j : Fin n := ⟨k, hk⟩
    let i₀ := minMachine hm (prefixMachineComp p σ k)
    let s₀ := earliestFeasible (prefixBusySlots p σ k) (offset p j) (prefixMachineComp p σ k i₀)
    ⟨fun j' ↦ if j' = j then s₀ else σ.loadTime j',
     fun j' ↦ if j' = j then i₀ else σ.machine j'⟩

private theorem isLSPrefix_lsBuild {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      IsLSPrefix p (lsBuild hm p k hk) k ∧
        ∀ j : Fin n, j.1 < k → ∀ i : Fin m, i < (lsBuild hm p k hk).machine j →
          prefixMachineComp p (lsBuild hm p k hk) j.1 ((lsBuild hm p k hk).machine j) <
            prefixMachineComp p (lsBuild hm p k hk) j.1 i
  | 0, _ => ⟨isLSPrefix_zero p _, fun _ hj ↦ by omega⟩
  | k + 1, hk => by
    obtain ⟨ih_ls, ih_tie⟩ := isLSPrefix_lsBuild hm p k (Nat.le_of_succ_le hk)
    let σ := lsBuild hm p k (Nat.le_of_succ_le hk)
    let jk : Fin n := ⟨k, hk⟩
    let σ' := lsBuild hm p (k + 1) hk
    have hL : ∀ j : Fin n, j.1 < k → σ'.loadTime j = σ.loadTime j := fun j hj ↦ by
      simp [σ', σ, jk, lsBuild, show j ≠ jk from fun h ↦ Nat.ne_of_lt hj (congrArg Fin.val h)]
    have hM : ∀ j : Fin n, j.1 < k → σ'.machine j = σ.machine j := fun j hj ↦ by
      simp [σ', σ, jk, lsBuild, show j ≠ jk from fun h ↦ Nat.ne_of_lt hj (congrArg Fin.val h)]
    refine ⟨fun j hj ↦ ?_, fun j hj i hi ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hB := prefixBusySlots_congr p (fun j' hj' ↦ hL j' (hj'.trans hlt))
        have hC := prefixMachineComp_congr p (fun j' hj' ↦ hL j' (hj'.trans hlt))
          (fun j' hj' ↦ hM j' (hj'.trans hlt))
        obtain ⟨h1, h2⟩ := ih_ls j hlt
        exact ⟨fun i ↦ by rw [hC, hC, hM j hlt]; exact h1 i,
          by rw [hL j hlt, hB, hC, hM j hlt]; exact h2⟩
      · have hjk : j = jk := Fin.ext heq; subst hjk
        have hB : prefixBusySlots p σ' k = prefixBusySlots p σ k := prefixBusySlots_congr p hL
        have hC : ∀ i, prefixMachineComp p σ' k i = prefixMachineComp p σ k i :=
          prefixMachineComp_congr p hL hM
        have hmach : σ'.machine jk = minMachine hm (prefixMachineComp p σ k) := by
          simp [σ', σ, jk, lsBuild]
        have hload : σ'.loadTime jk = earliestFeasible (prefixBusySlots p σ k) (offset p jk)
            (prefixMachineComp p σ k (minMachine hm (prefixMachineComp p σ k))) := by
          simp [σ', σ, jk, lsBuild]
        refine ⟨fun i ↦ ?_, ?_⟩
        · change prefixMachineComp p σ' k (σ'.machine jk) ≤ prefixMachineComp p σ' k i
          rw [hC, hC, hmach]; exact minMachine_le hm _ i
        · change σ'.loadTime jk = earliestFeasible (prefixBusySlots p σ' k) (offset p jk)
              (prefixMachineComp p σ' k (σ'.machine jk))
          rw [hload, hB, hC, hmach]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · have hC := prefixMachineComp_congr p (fun j' hj' ↦ hL j' (hj'.trans hlt))
          (fun j' hj' ↦ hM j' (hj'.trans hlt))
        rw [hC, hC, hM j hlt]; rw [hM j hlt] at hi; exact ih_tie j hlt i hi
      · have hjk : j = jk := Fin.ext heq; subst hjk
        have hC : ∀ i', prefixMachineComp p σ' k i' = prefixMachineComp p σ k i' :=
          prefixMachineComp_congr p hL hM
        have hmach : σ'.machine jk = minMachine hm (prefixMachineComp p σ k) := by
          simp [σ', σ, jk, lsBuild]
        change prefixMachineComp p σ' k (σ'.machine jk) < prefixMachineComp p σ' k i
        rw [hC, hC, hmach]; rw [hmach] at hi; exact lt_of_lt_minMachine hm _ hi

/-- Canonical computable deterministic list-scheduling (LS) algorithm, inserting jobs
$0, 1, \ldots, n - 1$ sequentially and breaking machine-completion ties by smallest machine
index. -/
def lsSchedule {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) : Schedule m n := lsBuild hm p n le_rfl

theorem isLSSchedule_lsSchedule {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    IsLSSchedule p (lsSchedule hm p) := by exact (isLSPrefix_lsBuild hm p n le_rfl).1

theorem isFeasible_lsSchedule {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) :
    IsFeasible p (lsSchedule hm p) := (isLSSchedule_lsSchedule hm p).isFeasible

theorem lsSchedule_tie_break {m n : ℕ} (hm : 0 < m) (p : Fin n → ℕ) (j : Fin n)
    {i : Fin m} (hi : i < (lsSchedule hm p).machine j) :
    prefixMachineComp p (lsSchedule hm p) j.1 ((lsSchedule hm p).machine j) <
      prefixMachineComp p (lsSchedule hm p) j.1 i := by
  exact (isLSPrefix_lsBuild hm p n le_rfl).2 j j.2 i hi

/-! ### 5. Server Blocking Cover -/

/-- Direct blocking set $B \subseteq \mathbb{Z}$ induced by occupied server slots $B$. -/
def directSet (B : Finset ℕ) : Finset ℤ := B.image Nat.cast

theorem directSet_def (B : Finset ℕ) : directSet B = B.image Nat.cast := by rfl

@[simp, grind =]
theorem mem_directSet {B : Finset ℕ} {t : ℤ} :
    t ∈ directSet B ↔ ∃ s ∈ B, (s : ℤ) = t := by simp [directSet_def]

/-- Shifted blocking set $B - d = \{s - d \mid s \in B\} \subseteq \mathbb{Z}$ for offset $d$. -/
def shiftedSet (B : Finset ℕ) (d : ℕ) : Finset ℤ := B.image (fun s : ℕ ↦ (s : ℤ) - d)

theorem shiftedSet_def (B : Finset ℕ) (d : ℕ) :
    shiftedSet B d = B.image (fun s : ℕ ↦ (s : ℤ) - d) := by rfl

@[simp, grind =]
theorem mem_shiftedSet {B : Finset ℕ} {d : ℕ} {t : ℤ} :
    t ∈ shiftedSet B d ↔ ∃ s ∈ B, (s : ℤ) - d = t := by simp [shiftedSet_def]

theorem mem_or_add_mem_of_lt_earliestFeasible {B : Finset ℕ} {d a t : ℕ}
    (hat : a ≤ t) (ht : t < earliestFeasible B d a) : t ∈ B ∨ t + d ∈ B := by
  have hnot := not_isServerFeasible_of_lt_earliestFeasible hat ht
  rw [isServerFeasible_iff] at hnot; by_contra h; push Not at h; exact hnot h

/-- Every rejected integer candidate $t \in [a, \mathrm{earliestFeasible}(B, d, a))_{\mathbb{Z}}$
belongs to the blocking cover $B \cup (B - d)$. -/
theorem blocking_cover_earliestFeasible {B : Finset ℕ} {d a : ℕ} {t : ℤ}
    (hat : (a : ℤ) ≤ t) (ht : t < (earliestFeasible B d a : ℤ)) :
    t ∈ directSet B ∪ shiftedSet B d := by
  have ht_nonneg : 0 ≤ t := le_trans (by positivity) hat
  have hat_nat : a ≤ t.toNat := by omega
  have ht_nat : t.toNat < earliestFeasible B d a := by omega
  rw [Finset.mem_union]
  rcases mem_or_add_mem_of_lt_earliestFeasible hat_nat ht_nat with hdir | hsh
  · exact Or.inl (mem_directSet.mpr ⟨t.toNat, hdir, Int.toNat_of_nonneg ht_nonneg⟩)
  · exact Or.inr (mem_shiftedSet.mpr ⟨t.toNat + d, hsh, by omega⟩)

/-- Blocking cover for any LS prefix insertion: every failed candidate in $[c_{M_j}, S_j)$ belongs
to $B_j \cup (B_j - d_j)$. -/
theorem IsLSPrefix.blocking_cover {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k : ℕ}
    (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k) {t : ℤ}
    (hat : (prefixMachineComp p σ j.1 (σ.machine j) : ℤ) ≤ t) (ht : t < (σ.loadTime j : ℤ)) :
    t ∈ directSet (prefixBusySlots p σ j.1) ∪
      shiftedSet (prefixBusySlots p σ j.1) (offset p j) := by
  rw [h.loadTime_eq hj] at ht; exact blocking_cover_earliestFeasible hat ht

/-! ### 6. LS Terminal Property -/

/-- Job $j$ is terminal on its assigned machine in prefix $k$ when $j < k$ and no later prefix job
$j'$ ($j < j' < k$) is assigned to the same machine. -/
def IsTerminalInPrefix {m n : ℕ} (σ : Schedule m n) (k : ℕ) (j : Fin n) : Prop :=
  j.1 < k ∧ ∀ j' : Fin n, j.1 < j'.1 → j'.1 < k → σ.machine j' ≠ σ.machine j

theorem isTerminalInPrefix_def {m n : ℕ} (σ : Schedule m n) (k : ℕ) (j : Fin n) :
    IsTerminalInPrefix σ k j =
      (j.1 < k ∧ ∀ j' : Fin n, j.1 < j'.1 → j'.1 < k → σ.machine j' ≠ σ.machine j) := by rfl

@[simp, grind =]
theorem isTerminalInPrefix_iff {m n : ℕ} {σ : Schedule m n} {k : ℕ} {j : Fin n} :
    IsTerminalInPrefix σ k j ↔
      j.1 < k ∧ ∀ j' : Fin n, j.1 < j'.1 → j'.1 < k → σ.machine j' ≠ σ.machine j := by rfl

theorem IsTerminalInPrefix.eq_of_machine_eq {m n : ℕ} {σ : Schedule m n} {k : ℕ}
    {j₁ j₂ : Fin n} (h₁ : IsTerminalInPrefix σ k j₁) (h₂ : IsTerminalInPrefix σ k j₂)
    (hmach : σ.machine j₁ = σ.machine j₂) : j₁ = j₂ := by
  rw [isTerminalInPrefix_iff] at h₁ h₂
  rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
  · exact False.elim (h₁.2 j₂ hlt h₂.1 hmach.symm)
  · exact Fin.ext heq
  · exact False.elim (h₂.2 j₁ hgt h₁.1 hmach)

/-- In an LS prefix, the machine completion time on the machine of a terminal prefix job $j$
equals $C_j$. -/
theorem IsLSPrefix.compTime_eq_prefixMachineComp_of_isTerminal {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {k : ℕ} (h : IsLSPrefix p σ k) {j : Fin n}
    (hterm : IsTerminalInPrefix σ k j) :
    prefixMachineComp p σ k (σ.machine j) = compTime p σ j := by
  rw [isTerminalInPrefix_iff] at hterm; apply le_antisymm
  · rw [prefixMachineComp_le_iff]; intro j' hj' hmach
    rcases lt_trichotomy j'.1 j.1 with hlt | heq | hgt
    · exact (h.compTime_le_loadTime_of_lt hlt hterm.1 hmach).trans (loadTime_lt_compTime p σ j).le
    · cases Fin.ext heq; exact le_rfl
    · exact False.elim (hterm.2 j' hgt hj' hmach)
  · exact compTime_le_prefixMachineComp p σ hterm.1 rfl

/-- On any machine $i$ that has at least one job in prefix $k$, the largest-index prefix job on
machine $i$ is terminal in prefix $k$, and in an LS prefix its completion time equals
`prefixMachineComp p σ k i`. -/
theorem IsLSPrefix.exists_isTerminalInPrefix_of_exists_lt {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {k : ℕ} (h : IsLSPrefix p σ k) {i : Fin m}
    (hex : ∃ j : Fin n, j.1 < k ∧ σ.machine j = i) :
    ∃ j : Fin n, σ.machine j = i ∧ IsTerminalInPrefix σ k j ∧
      compTime p σ j = prefixMachineComp p σ k i := by
  let S := (prefixJobs n k).filter (fun j ↦ σ.machine j = i)
  have hS : S.Nonempty := by obtain ⟨j₀, hj₀, hm₀⟩ := hex; exact ⟨j₀, by simp [S, hj₀, hm₀]⟩
  let j_max := S.max' hS
  have hj_mem : j_max ∈ S := Finset.max'_mem S hS
  simp only [S, Finset.mem_filter, mem_prefixJobs] at hj_mem
  have hterm : IsTerminalInPrefix σ k j_max := by
    rw [isTerminalInPrefix_iff]; refine ⟨hj_mem.1, fun j' hgt hj' hmach ↦ ?_⟩
    have hle : j' ≤ j_max := Finset.le_max' S j' (by simp [S, hj', hmach.trans hj_mem.2])
    rw [Fin.le_def] at hle; omega
  exact ⟨j_max, hj_mem.2, hterm, by
    rw [← hj_mem.2, h.compTime_eq_prefixMachineComp_of_isTerminal hterm]⟩

/-- A job $j$ has a machine-occupation slot or server operation at some time $t \ge a$ if and only
if $a \le U_j$ (equivalently, $a < C_j$). -/
theorem exists_ge_slot_iff_le_unloadTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (j : Fin n) (a : ℕ) :
    (∃ t, a ≤ t ∧ (t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j) ∨
        t = σ.loadTime j ∨ t = unloadTime p σ j)) ↔ a ≤ unloadTime p σ j := by
  have hLU := loadTime_lt_unloadTime p σ j; have hUC := compTime_eq_unloadTime_add_one p σ j
  refine ⟨?_, fun ha ↦ ⟨unloadTime p σ j, ha, Or.inr (Or.inr rfl)⟩⟩
  rintro ⟨t, hat, ht | rfl | rfl⟩
  · rw [Finset.mem_Ico] at ht; omega
  · omega
  · exact hat

theorem le_unloadTime_iff_lt_compTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (j : Fin n) (a : ℕ) : a ≤ unloadTime p σ j ↔ a < compTime p σ j := by
  rw [compTime_eq_unloadTime_add_one]; omega

theorem IsLSPrefix.isTerminalInPrefix_of_lt_compTime {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {k : ℕ} (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k)
    (hlt : prefixMinComp p σ k < compTime p σ j) : IsTerminalInPrefix σ k j := by
  rw [isTerminalInPrefix_iff]; refine ⟨hj, fun j' hjj' hj' hmach ↦ ?_⟩
  have h₁ := compTime_le_prefixMachineComp p σ hjj' hmach.symm
  have h₂ := h.prefixMachineComp_eq_prefixMinComp hj'
  have h₃ := prefixMinComp_mono p σ hj'.le; omega

/-- Terminal property for LS prefixes: if a prefix job $j < k$ has a machine-occupation slot or a
server operation at some integer time $t \ge \min_i c_i$, then $j$ is terminal on its machine in
prefix $k$. -/
theorem IsLSPrefix.isTerminalInPrefix_of_ge_minComp {m n : ℕ} {p : Fin n → ℕ}
    {σ : Schedule m n} {k : ℕ} (h : IsLSPrefix p σ k) {j : Fin n} (hj : j.1 < k)
    (ht : ∃ t, prefixMinComp p σ k ≤ t ∧
      (t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j) ∨
        t = σ.loadTime j ∨ t = unloadTime p σ j)) : IsTerminalInPrefix σ k j := by
  rw [exists_ge_slot_iff_le_unloadTime, le_unloadTime_iff_lt_compTime] at ht
  exact h.isTerminalInPrefix_of_lt_compTime hj ht

/-! ### 7. Aggregate Resource Profile and Conservation Laws -/

/-- Number $M_k(t)$ of prefix jobs ($j < k$) occupying machines during slot $[t, t + 1)$. -/
def prefixMachineOcc {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k t : ℕ) : ℕ :=
  ((prefixJobs n k).filter (fun j ↦ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j))).card

theorem prefixMachineOcc_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k t : ℕ) :
    prefixMachineOcc p σ k t =
      ((prefixJobs n k).filter (fun j ↦ t ∈ Finset.Ico (σ.loadTime j) (compTime p σ j))).card := by
  rfl

/-- Server indicator $\chi_k(t) \in \{0, 1\}$ for whether the server is busy in slot $t$ among
prefix jobs ($j < k$). -/
def prefixServerBusy {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k t : ℕ) : ℕ :=
  if t ∈ prefixBusySlots p σ k then 1 else 0

theorem prefixServerBusy_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k t : ℕ) :
    prefixServerBusy p σ k t = if t ∈ prefixBusySlots p σ k then 1 else 0 := by rfl

/-- Aggregate prefix resource profile $R_k(t) = M_k(t) + \chi_k(t)$. -/
def prefixResource {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k t : ℕ) : ℕ :=
  prefixMachineOcc p σ k t + prefixServerBusy p σ k t

theorem prefixResource_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (k t : ℕ) :
    prefixResource p σ k t = prefixMachineOcc p σ k t + prefixServerBusy p σ k t := by rfl

/-- Full-schedule machine occupation count $M(t)$ during $[t, t + 1)$. -/
def machineOcc {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (t : ℕ) : ℕ := prefixMachineOcc p σ n t

theorem machineOcc_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (t : ℕ) :
    machineOcc p σ t = prefixMachineOcc p σ n t := by rfl

/-- Full-schedule server-busy indicator $\chi(t) \in \{0, 1\}$ during $[t, t + 1)$. -/
def serverBusy {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (t : ℕ) : ℕ := prefixServerBusy p σ n t

theorem serverBusy_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (t : ℕ) :
    serverBusy p σ t = prefixServerBusy p σ n t := by rfl

/-- Full-schedule aggregate resource profile $R(t) = M(t) + \chi(t)$. -/
def resourceProfile {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (t : ℕ) : ℕ :=
  prefixResource p σ n t

theorem resourceProfile_def {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (t : ℕ) :
    resourceProfile p σ t = prefixResource p σ n t := by rfl

theorem resourceProfile_eq_add {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n) (t : ℕ) :
    resourceProfile p σ t = machineOcc p σ t + serverBusy p σ t := by rfl

theorem prefixMachineOcc_mono {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : ℕ) : prefixMachineOcc p σ k₁ t ≤ prefixMachineOcc p σ k₂ t := by
  exact Finset.card_le_card (Finset.filter_subset_filter _ (prefixJobs_mono hk))

theorem prefixServerBusy_mono {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : ℕ) : prefixServerBusy p σ k₁ t ≤ prefixServerBusy p σ k₂ t := by
  simp only [prefixServerBusy_def]; split_ifs with h₁ h₂
  · exact le_rfl
  · exact False.elim (h₂ (prefixBusySlots_mono p σ hk h₁))
  · exact Nat.zero_le _
  · exact le_rfl

theorem prefixResource_mono {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : ℕ) : prefixResource p σ k₁ t ≤ prefixResource p σ k₂ t :=
  Nat.add_le_add (prefixMachineOcc_mono p σ hk t) (prefixServerBusy_mono p σ hk t)

theorem prefixMachineOcc_succ_eq_of_lt_loadTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (j : Fin n) {t : ℕ} (ht : t < σ.loadTime j) :
    prefixMachineOcc p σ (j.1 + 1) t = prefixMachineOcc p σ j.1 t := by
  simp only [prefixMachineOcc_def, prefixJobs_succ, Finset.filter_insert]
  have hnot : t ∉ Finset.Ico (σ.loadTime j) (compTime p σ j) := by simp only [Finset.mem_Ico]; omega
  simp [hnot]

theorem prefixServerBusy_succ_eq_of_lt_loadTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (j : Fin n) {t : ℕ} (ht : t < σ.loadTime j) :
    prefixServerBusy p σ (j.1 + 1) t = prefixServerBusy p σ j.1 t := by
  have := loadTime_lt_unloadTime p σ j
  simp [prefixServerBusy_def, prefixBusySlots_succ, show t ≠ σ.loadTime j by omega,
    show t ≠ unloadTime p σ j by omega]

/-- Inserting job $j$ does not alter the prefix resource profile strictly before its loading time
$S_j$. -/
theorem prefixResource_succ_eq_of_lt_loadTime {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    (j : Fin n) {t : ℕ} (ht : t < σ.loadTime j) :
    prefixResource p σ (j.1 + 1) t = prefixResource p σ j.1 t := by
  rw [prefixResource_def, prefixResource_def,
    prefixMachineOcc_succ_eq_of_lt_loadTime p σ j ht,
    prefixServerBusy_succ_eq_of_lt_loadTime p σ j ht]

private theorem sum_prefixMachineOcc_eq {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k C : ℕ} (hC : ∀ j : Fin n, j.1 < k → compTime p σ j ≤ C) :
    ∑ t ∈ Finset.range C, prefixMachineOcc p σ k t = ∑ j ∈ prefixJobs n k, execLen p j := by
  simp only [prefixMachineOcc_def, Finset.card_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [mem_prefixJobs] at hj
  have hsub : Finset.Ico (σ.loadTime j) (compTime p σ j) ⊆ Finset.range C := fun t ht ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le (hC j hj))
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub,
    Nat.card_Ico, compTime_def]; omega

private theorem sum_prefixServerBusy_eq_card {m n : ℕ} (p : Fin n → ℕ) (σ : Schedule m n)
    {k C : ℕ} (hC : ∀ j : Fin n, j.1 < k → compTime p σ j ≤ C) :
    ∑ t ∈ Finset.range C, prefixServerBusy p σ k t = (prefixBusySlots p σ k).card := by
  simp only [prefixServerBusy_def, ← Finset.card_filter]
  have hsub : prefixBusySlots p σ k ⊆ Finset.range C := fun t ht ↦ by
    rw [mem_prefixBusySlots] at ht; rw [Finset.mem_range]
    rcases ht with ⟨j, hj, rfl | rfl⟩
    · exact (loadTime_lt_compTime p σ j).trans_le (hC j hj)
    · exact (unloadTime_lt_compTime p σ j).trans_le (hC j hj)
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

theorem IsLSPrefix.card_prefixBusySlots {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k : ℕ}
    (h : IsLSPrefix p σ k) : (prefixBusySlots p σ k).card = 2 * (prefixJobs n k).card := by
  have hinjL : Set.InjOn σ.loadTime (prefixJobs n k) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    simp only [Finset.mem_coe, mem_prefixJobs] at hj₁ hj₂
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | h₀ | hgt
    · exact False.elim ((h.server_slots_disjoint_of_lt hlt hj₂).1 heq)
    · exact Fin.ext h₀
    · exact False.elim ((h.server_slots_disjoint_of_lt hgt hj₁).1 heq.symm)
  have hinjU : Set.InjOn (unloadTime p σ) (prefixJobs n k) := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    simp only [Finset.mem_coe, mem_prefixJobs] at hj₁ hj₂
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | h₀ | hgt
    · exact False.elim ((h.server_slots_disjoint_of_lt hlt hj₂).2.2.2 heq)
    · exact Fin.ext h₀
    · exact False.elim ((h.server_slots_disjoint_of_lt hgt hj₁).2.2.2 heq.symm)
  have hdisj : Disjoint ((prefixJobs n k).image σ.loadTime)
      ((prefixJobs n k).image (unloadTime p σ)) := Finset.disjoint_left.mpr fun t htL htU ↦ by
    obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp htL
    obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp htU
    rw [mem_prefixJobs] at hj₁ hj₂
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | h₀ | hgt
    · exact (h.server_slots_disjoint_of_lt hlt hj₂).2.2.1 heq.symm
    · cases Fin.ext h₀; have := loadTime_lt_unloadTime p σ j₁; omega
    · exact (h.server_slots_disjoint_of_lt hgt hj₁).2.1 heq
  rw [prefixBusySlots_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinjL, Finset.card_image_of_injOn hinjU, two_mul]

/-- Exact aggregate resource conservation for an LS prefix: if every prefix job $j < k$ completes
by time $C$, then $\sum_{t=0}^{C-1} R_k(t) = \sum_{j < k} e_j + 2 |\{j < k\}|$. -/
theorem IsLSPrefix.sum_prefixResource_eq {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {k C : ℕ}
    (h : IsLSPrefix p σ k) (hC : ∀ j : Fin n, j.1 < k → compTime p σ j ≤ C) :
    ∑ t ∈ Finset.range C, prefixResource p σ k t =
      (∑ j ∈ prefixJobs n k, execLen p j) + 2 * (prefixJobs n k).card := by
  simp only [prefixResource_def, Finset.sum_add_distrib]
  rw [sum_prefixMachineOcc_eq p σ hC, sum_prefixServerBusy_eq_card p σ hC, h.card_prefixBusySlots]

/-- Exact aggregate resource conservation for any feasible complete schedule: for any horizon
$C \ge C_{\max}(\sigma)$, $\sum_{t=0}^{C-1} R(t) = E + 2n$. -/
theorem IsFeasible.sum_resourceProfile_eq {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n} {C : ℕ}
    (hσ : IsFeasible p σ) (hC : makespan p σ ≤ C) :
    ∑ t ∈ Finset.range C, resourceProfile p σ t = totalExecLen p + 2 * n := by
  have hcomp : ∀ j : Fin n, j.1 < n → compTime p σ j ≤ C :=
    fun j _ ↦ (compTime_le_makespan p σ j).trans hC
  simp only [resourceProfile_def, prefixResource_def, Finset.sum_add_distrib]
  rw [sum_prefixMachineOcc_eq p σ hcomp, prefixJobs_self, ← totalExecLen_def,
    sum_prefixServerBusy_eq_card p σ hcomp]
  have himg : prefixBusySlots p σ n =
      Finset.univ.image (Sum.elim σ.loadTime (unloadTime p σ)) := by
    ext t; simp only [mem_prefixBusySlots, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, _, h⟩ ↦ h.elim (fun hL ↦ ⟨Sum.inl j, hL⟩) (fun hU ↦ ⟨Sum.inr j, hU⟩), ?_⟩
    rintro ⟨j | j, rfl⟩
    · exact ⟨j, j.2, Or.inl rfl⟩
    · exact ⟨j, j.2, Or.inr rfl⟩
  rw [himg, Finset.card_image_of_injective _ hσ.server_injective,
    Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]

theorem IsFeasible.sum_resourceProfile_makespan {m n : ℕ} {p : Fin n → ℕ} {σ : Schedule m n}
    (hσ : IsFeasible p σ) :
    ∑ t ∈ Finset.range (makespan p σ), resourceProfile p σ t = totalExecLen p + 2 * n :=
  hσ.sum_resourceProfile_eq le_rfl

end Papers.arxiv_2608_12087
