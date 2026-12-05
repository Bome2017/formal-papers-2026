module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danny Hermelin, Dvir Shabtay, "Fast
   Makespan Minimization via Short ILPs", arXiv:2602.06514, https://arxiv.org/abs/2602.06514.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_06514/README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
public import CslibFrontier.GameTheory.LoadBalancing.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for "Fast Makespan Minimization via Short ILPs"

This module defines the scheduling models, short integer linear programming problems, and ILP
formulations (`ILP_0` through `ILP_6`) from Danny Hermelin and Dvir Shabtay, *Fast Makespan
Minimization via Short ILPs* (`arXiv:2602.06514`).

## Main definitions

* `Papers.arxiv_2602_06514.machineLoad`, `makespan`, `optMakespan`: unrelated-machine loads and
  makespan (`Rm || C_max`, Section 1), with bridges to
  `Cslib.GameTheory.UnrelatedLoadBalancingGame`, `Cslib.GameTheory.LoadBalancingGame`, and
  `Cslib.Algorithms.Lean.Scheduling`.
* `Papers.arxiv_2602_06514.relatedLoad`, `relatedFeasible`, `capFeasible`, `rejFeasible`,
  `releaseScheduleFeasible`, `eligibleFeasible`, `makespanR2`, `optMakespanR2`: the scheduling
  variants studied in Sections 1 and 3–6.
* `Papers.arxiv_2602_06514.ILPBoundedFeasible`, `ILPUnboundedFeasible`: bounded and unbounded
  short ILP feasibility (`Section 2`, `main.tex:250-264`).
* `Papers.arxiv_2602_06514.ilpObjective`, `ILP0Feasible`, `ILP0RelatedFeasible`,
  `ILP1Feasible`, `ILP2Feasible`, `ILP3Feasible`, `ILP4LiteralFeasible`, `ILP4ScaledFeasible`,
  `ILP5Feasible`, `ILP6Feasible`: the ILP formulations `ILP_0` through `ILP_6` from Sections 1
  and 3–6.

## Main results

* `Papers.arxiv_2602_06514.ilp0Feasible_iff_exists_schedule`: exact correspondence between
  `ILP_0` and schedules of makespan at most `C` (`main.tex:123-129`).
* `Papers.arxiv_2602_06514.ilp0RelatedFeasible_iff_exists_schedule`: exact correspondence
  between related-machine `ILP_0` and `Qm || C_max` schedules.
* Bridges to `Cslib.Algorithms.Lean.Scheduling.makespan` and
  `Cslib.GameTheory.{Unrelated,}LoadBalancingGame.makespan`.
-/

public section

namespace Papers.arxiv_2602_06514

open Finset

/-! ## Scheduling Models -/

/-- Load of machine `i` under schedule `σ : Fin n → Fin m` with unrelated processing times
`p : Fin m → Fin n → ℕ` (`main.tex:120`). -/
def machineLoad {m n : ℕ} (p : Fin m → Fin n → ℕ) (σ : Fin n → Fin m) (i : Fin m) : ℕ :=
  ∑ j : Fin n with σ j = i, p i j

/-- Makespan of a schedule `σ` on `m` unrelated machines (`main.tex:120`). -/
def makespan {m n : ℕ} [NeZero m] (p : Fin m → Fin n → ℕ) (σ : Fin n → Fin m) : ℕ :=
  univ.sup' univ_nonempty (machineLoad p σ)

/-- Optimal makespan over all schedules of `n` jobs on `m` unrelated machines. -/
noncomputable def optMakespan {m n : ℕ} [NeZero m] (p : Fin m → Fin n → ℕ) : ℕ :=
  (univ : Finset (Fin n → Fin m)).inf' univ_nonempty (makespan p)

/-- Maximum processing time `p_max` across a vector of job sizes `p : Fin n → ℕ`. -/
def pMax {n : ℕ} (p : Fin n → ℕ) : ℕ :=
  univ.sup p

/-- Maximum processing time `p_max` across an unrelated processing-time matrix. -/
def pMaxMatrix {m n : ℕ} (p : Fin m → Fin n → ℕ) : ℕ :=
  univ.sup fun i => univ.sup fun j => p i j

/-- Total processing-size load assigned to machine `i` under schedule `σ` in `Qm || C_max`. -/
def relatedLoad {m n : ℕ} (p : Fin n → ℕ) (σ : Fin n → Fin m) (i : Fin m) : ℕ :=
  ∑ j : Fin n with σ j = i, p j

/-- Feasibility of a schedule `σ` for `Qm || C_max` with target makespan `C`, job sizes `p`, and
machine speeds `q`: machine `i` processes total size at most `q i * C` (`main.tex:120,286`). -/
def relatedFeasible {m n : ℕ} (p : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ)
    (σ : Fin n → Fin m) : Prop :=
  ∀ i : Fin m, relatedLoad p σ i ≤ q i * C

/-- Feasibility of a schedule `σ` for `Qm | cap | C_max` with machine capacities `b`
(`main.tex:140,330`). -/
def capFeasible {m n : ℕ} (p : Fin n → ℕ) (q b : Fin m → ℕ) (C : ℕ)
    (σ : Fin n → Fin m) : Prop :=
  relatedFeasible p q C σ ∧ ∀ i : Fin m, (univ.filter fun j => σ j = i).card ≤ b i

/-- Feasibility of a schedule with rejection for `Qm | rej | C_max`: `σ j = 0` rejects job `j`,
while `σ j = i.succ` assigns job `j` to machine `i`, with rejected weight at most `W`
(`main.tex:140,342`). -/
def rejFeasible {m n : ℕ} (p w : Fin n → ℕ) (q : Fin m → ℕ) (C W : ℕ)
    (σ : Fin n → Fin (m + 1)) : Prop :=
  (∑ j : Fin n with σ j = 0, w j ≤ W) ∧
    ∀ i : Fin m, ∑ j : Fin n with σ j = i.succ, p j ≤ q i * C

/-- A non-preemptive start-time schedule for `Qm | r_j ≥ 0 | C_max`: job `j` is assigned to
machine `σ j`, starts at real time `start j ≥ r j`, finishes by `C`, and distinct jobs on the
same machine do not overlap (`main.tex:140,372`). -/
structure ReleaseSchedule {m n : ℕ} (p r : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ) where
  /-- Machine assignment of each job. -/
  assign : Fin n → Fin m
  /-- Start time of each job. -/
  start : Fin n → ℝ
  /-- Every job starts no earlier than its release date. -/
  ge_release : ∀ j : Fin n, (r j : ℝ) ≤ start j
  /-- Every job completes no later than `C`. -/
  finish_le : ∀ j : Fin n, start j + (p j : ℝ) / (q (assign j) : ℝ) ≤ (C : ℝ)
  /-- Distinct jobs assigned to the same machine do not overlap. -/
  nonoverlap : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → assign j₁ = assign j₂ →
    start j₁ + (p j₁ : ℝ) / (q (assign j₁) : ℝ) ≤ start j₂ ∨
    start j₂ + (p j₂ : ℝ) / (q (assign j₂) : ℝ) ≤ start j₁

/-- Feasibility of a restricted-assignment schedule for `Rm | p_{i,j} ∈ {p_j, ∞} | C_max`
(`main.tex:436`). -/
def eligibleFeasible {m n : ℕ} (p : Fin n → ℕ) (elig : Fin n → Finset (Fin m)) (C : ℕ)
    (σ : Fin n → Fin m) : Prop :=
  (∀ j : Fin n, σ j ∈ elig j) ∧ ∀ i : Fin m, relatedLoad p σ i ≤ C

/-- Makespan of a schedule `σ : Fin n → Fin 2` for `R2 || C_max` with processing times
`p₁, p₂ : Fin n → ℕ` (`main.tex:501`). -/
def makespanR2 {n : ℕ} (p₁ p₂ : Fin n → ℕ) (σ : Fin n → Fin 2) : ℕ :=
  max (∑ j : Fin n with σ j = 0, p₁ j) (∑ j : Fin n with σ j = 1, p₂ j)

/-- Optimal makespan for `R2 || C_max`. -/
noncomputable def optMakespanR2 {n : ℕ} (p₁ p₂ : Fin n → ℕ) : ℕ :=
  (univ : Finset (Fin n → Fin 2)).inf' univ_nonempty (makespanR2 p₁ p₂)

/-- Maximum processing time for an `R2 || C_max` instance. -/
def pMaxR2 {n : ℕ} (p₁ p₂ : Fin n → ℕ) : ℕ :=
  max (pMax p₁) (pMax p₂)

/-! ### Basic Scheduling API and Bridges to CslibFrontier -/

theorem makespan_le_iff {m n : ℕ} [NeZero m] (p : Fin m → Fin n → ℕ) (σ : Fin n → Fin m)
    {C : ℕ} : makespan p σ ≤ C ↔ ∀ i : Fin m, machineLoad p σ i ≤ C := by
  simp [makespan]

theorem machineLoad_le_makespan {m n : ℕ} [NeZero m] (p : Fin m → Fin n → ℕ)
    (σ : Fin n → Fin m) (i : Fin m) : machineLoad p σ i ≤ makespan p σ :=
  le_sup' (machineLoad p σ) (mem_univ i)

theorem optMakespan_le {m n : ℕ} [NeZero m] (p : Fin m → Fin n → ℕ) (σ : Fin n → Fin m) :
    optMakespan p ≤ makespan p σ :=
  inf'_le (makespan p) (mem_univ σ)

theorem exists_makespan_eq_optMakespan {m n : ℕ} [NeZero m] (p : Fin m → Fin n → ℕ) :
    ∃ σ : Fin n → Fin m, makespan p σ = optMakespan p :=
  (exists_mem_eq_inf' (univ_nonempty (α := Fin n → Fin m)) (makespan p)).imp fun _ h => h.2.symm

theorem le_pMax {n : ℕ} (p : Fin n → ℕ) (j : Fin n) : p j ≤ pMax p :=
  le_sup (f := p) (mem_univ j)

theorem le_pMaxMatrix {m n : ℕ} (p : Fin m → Fin n → ℕ) (i : Fin m) (j : Fin n) :
    p i j ≤ pMaxMatrix p :=
  (le_sup (f := fun j => p i j) (mem_univ j)).trans
    (le_sup (f := fun i => univ.sup fun j => p i j) (mem_univ i))

theorem le_pMaxR2_left {n : ℕ} (p₁ p₂ : Fin n → ℕ) (j : Fin n) :
    p₁ j ≤ pMaxR2 p₁ p₂ :=
  (le_pMax p₁ j).trans (le_max_left _ _)

theorem le_pMaxR2_right {n : ℕ} (p₁ p₂ : Fin n → ℕ) (j : Fin n) :
    p₂ j ≤ pMaxR2 p₁ p₂ :=
  (le_pMax p₂ j).trans (le_max_right _ _)

theorem pMaxR2_le_iff {n : ℕ} (p₁ p₂ : Fin n → ℕ) {M : ℕ} :
    pMaxR2 p₁ p₂ ≤ M ↔ (∀ j : Fin n, p₁ j ≤ M) ∧ (∀ j : Fin n, p₂ j ≤ M) := by
  simp [pMaxR2, pMax]

theorem relatedLoad_eq {m n : ℕ} (p : Fin n → ℕ) (σ : Fin n → Fin m) (i : Fin m) :
    relatedLoad p σ i = ∑ j : Fin n with σ j = i, p j := by
  rfl

theorem relatedFeasible_iff {m n : ℕ} (p : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ)
    (σ : Fin n → Fin m) :
    relatedFeasible p q C σ ↔ ∀ i : Fin m, relatedLoad p σ i ≤ q i * C := by
  rfl

theorem rejFeasible_iff {m n : ℕ} (p w : Fin n → ℕ) (q : Fin m → ℕ) (C W : ℕ)
    (σ : Fin n → Fin (m + 1)) :
    rejFeasible p w q C W σ ↔
      (∑ j : Fin n with σ j = 0, w j ≤ W) ∧
        ∀ i : Fin m, ∑ j : Fin n with σ j = i.succ, p j ≤ q i * C := by
  rfl

theorem capFeasible_iff {m n : ℕ} (p : Fin n → ℕ) (q b : Fin m → ℕ) (C : ℕ)
    (σ : Fin n → Fin m) :
    capFeasible p q b C σ ↔
      (∀ i : Fin m, relatedLoad p σ i ≤ q i * C) ∧
        ∀ i : Fin m, (univ.filter fun j => σ j = i).card ≤ b i := by
  rfl

theorem eligibleFeasible_iff {m n : ℕ} (p : Fin n → ℕ) (elig : Fin n → Finset (Fin m)) (C : ℕ)
    (σ : Fin n → Fin m) :
    eligibleFeasible p elig C σ ↔
      (∀ j : Fin n, σ j ∈ elig j) ∧ ∀ i : Fin m, relatedLoad p σ i ≤ C := by
  rfl

theorem makespanR2_le_iff {n : ℕ} (p₁ p₂ : Fin n → ℕ) (σ : Fin n → Fin 2) {C : ℕ} :
    makespanR2 p₁ p₂ σ ≤ C ↔
      (∑ j : Fin n with σ j = 0, p₁ j) ≤ C ∧ (∑ j : Fin n with σ j = 1, p₂ j) ≤ C := by
  simp [makespanR2]

theorem optMakespanR2_le {n : ℕ} (p₁ p₂ : Fin n → ℕ) (σ : Fin n → Fin 2) :
    optMakespanR2 p₁ p₂ ≤ makespanR2 p₁ p₂ σ :=
  inf'_le (makespanR2 p₁ p₂) (mem_univ σ)

theorem exists_makespanR2_eq_optMakespanR2 {n : ℕ} (p₁ p₂ : Fin n → ℕ) :
    ∃ σ : Fin n → Fin 2, makespanR2 p₁ p₂ σ = optMakespanR2 p₁ p₂ :=
  (exists_mem_eq_inf' (univ_nonempty (α := Fin n → Fin 2)) (makespanR2 p₁ p₂)).imp
    fun _ h => h.2.symm

/-- Processing-time matrix for two unrelated machines `p₁, p₂`. -/
def r2Matrix {n : ℕ} (p₁ p₂ : Fin n → ℕ) : Fin 2 → Fin n → ℕ :=
  fun i => if i = 0 then p₁ else p₂

/-- `makespanR2` agrees with the general two-machine unrelated makespan. -/
theorem makespanR2_eq_makespan {n : ℕ} (p₁ p₂ : Fin n → ℕ) (σ : Fin n → Fin 2) :
    makespanR2 p₁ p₂ σ = makespan (r2Matrix p₁ p₂) σ := by
  apply le_antisymm
  · rw [makespanR2_le_iff]
    exact ⟨by simpa [machineLoad, r2Matrix] using machineLoad_le_makespan (r2Matrix p₁ p₂) σ 0,
      by simpa [machineLoad, r2Matrix] using machineLoad_le_makespan (r2Matrix p₁ p₂) σ 1⟩
  · rw [makespan_le_iff]
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [machineLoad, r2Matrix, ↓reduceIte, makespanR2]
      exact le_max_left _ _
    · have hi1 : i = 1 := by omega
      subst hi1
      simp only [machineLoad, r2Matrix, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        makespanR2]
      exact le_max_right _ _

/-- `optMakespanR2` agrees with the general two-machine unrelated `optMakespan`. -/
theorem optMakespanR2_eq_optMakespan {n : ℕ} (p₁ p₂ : Fin n → ℕ) :
    optMakespanR2 p₁ p₂ = optMakespan (r2Matrix p₁ p₂) := by
  simp only [optMakespanR2, optMakespan]
  refine congrArg _ ?_
  funext σ
  exact makespanR2_eq_makespan p₁ p₂ σ

/-- Bridge from `machineLoad` on identical machines to `Cslib.Algorithms.Lean.Scheduling.load`. -/
theorem relatedLoad_eq_cslib_load {m n : ℕ} (p : Fin n → ℕ) (σ : Fin n → Fin m) (i : Fin m) :
    relatedLoad p σ i = Cslib.Algorithms.Lean.Scheduling.load p σ i := by
  rw [Cslib.Algorithms.Lean.Scheduling.load_def]
  rfl

/-- Bridge from `makespan` on identical machines to
`Cslib.Algorithms.Lean.Scheduling.makespan`. -/
theorem makespan_identical_eq_cslib {m n : ℕ} [NeZero m] (p : Fin n → ℕ) (σ : Fin n → Fin m) :
    makespan (fun _ => p) σ = Cslib.Algorithms.Lean.Scheduling.makespan p σ := by
  rw [Cslib.Algorithms.Lean.Scheduling.makespan_def]
  simp only [makespan]
  refine Finset.sup'_congr univ_nonempty rfl fun i _ => ?_
  exact relatedLoad_eq_cslib_load p σ i

/-- Canonical `Cslib.GameTheory.UnrelatedLoadBalancingGame` induced by an integer matrix `p`. -/
def toUnrelatedGame {m n : ℕ} (p : Fin m → Fin n → ℕ) :
    Cslib.GameTheory.UnrelatedLoadBalancingGame (Fin n) (Fin m) where
  procTime j i := (p i j : ℝ)
  procTime_nonneg _ _ := Nat.cast_nonneg _

/-- Exact agreement between integer `makespan` and
`Cslib.GameTheory.UnrelatedLoadBalancingGame.makespan`. -/
theorem makespan_cast_eq_unrelatedGame {m n : ℕ} [NeZero m] (p : Fin m → Fin n → ℕ)
    (σ : Fin n → Fin m) :
    ((makespan p σ : ℕ) : ℝ) = (toUnrelatedGame p).makespan σ := by
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin m)) (machineLoad p σ)
    have hmk : makespan p σ = machineLoad p σ i := hi
    rw [hmk]
    have hload : ((machineLoad p σ i : ℕ) : ℝ) = (toUnrelatedGame p).load σ i := by
      simp [machineLoad, toUnrelatedGame, Cslib.GameTheory.UnrelatedLoadBalancingGame.load]
    rw [hload]
    exact (toUnrelatedGame p).load_le_makespan σ i
  · rw [Cslib.GameTheory.UnrelatedLoadBalancingGame.makespan_le_iff]
    intro i
    have hload : (toUnrelatedGame p).load σ i = ((machineLoad p σ i : ℕ) : ℝ) := by
      simp [machineLoad, toUnrelatedGame, Cslib.GameTheory.UnrelatedLoadBalancingGame.load]
    rw [hload]
    exact Nat.cast_le.mpr (machineLoad_le_makespan p σ i)

/-- Canonical `Cslib.GameTheory.LoadBalancingGame` induced by a related-machine instance. -/
def toRelatedGame {m n : ℕ} (p : Fin n → ℕ) (q : Fin m → ℕ) (hq : ∀ i, 0 < q i) :
    Cslib.GameTheory.LoadBalancingGame (Fin n) (Fin m) where
  weight j := (p j : ℝ)
  speed i := (q i : ℝ)
  weight_nonneg _ := Nat.cast_nonneg _
  speed_pos i := Nat.cast_pos.mpr (hq i)

/-- Exact equivalence between `relatedFeasible` and `Cslib.GameTheory.LoadBalancingGame.makespan`
being at most `C`. -/
theorem relatedFeasible_iff_game_makespan_le {m n : ℕ} [NeZero m]
    (p : Fin n → ℕ) (q : Fin m → ℕ) (hq : ∀ i, 0 < q i) (C : ℕ) (σ : Fin n → Fin m) :
    relatedFeasible p q C σ ↔ (toRelatedGame p q hq).makespan σ ≤ (C : ℝ) := by
  rw [Cslib.GameTheory.LoadBalancingGame.makespan_le_iff]
  constructor
  · intro h i
    rw [Cslib.GameTheory.LoadBalancingGame.load_eq_sum_div]
    dsimp only [toRelatedGame]
    have hqi : (0 : ℝ) < (q i : ℝ) := Nat.cast_pos.mpr (hq i)
    rw [div_le_iff₀ hqi]
    have hsum : ∑ j : Fin n with σ j = i, (p j : ℝ) = ((relatedLoad p σ i : ℕ) : ℝ) := by
      simp [relatedLoad]
    simpa only [hsum, mul_comm, Nat.cast_mul] using Nat.cast_le (α := ℝ).mpr (h i)
  · intro h i
    have hi := h i
    rw [Cslib.GameTheory.LoadBalancingGame.load_eq_sum_div] at hi
    dsimp only [toRelatedGame] at hi
    have hqi : (0 : ℝ) < (q i : ℝ) := Nat.cast_pos.mpr (hq i)
    rw [div_le_iff₀ hqi] at hi
    have hsum : ∑ j : Fin n with σ j = i, (p j : ℝ) = ((relatedLoad p σ i : ℕ) : ℝ) := by
      simp [relatedLoad]
    have hle : ((relatedLoad p σ i : ℕ) : ℝ) ≤ ((q i * C : ℕ) : ℝ) := by
      simpa only [hsum, mul_comm, Nat.cast_mul] using hi
    exact Nat.cast_le.mp hle

/-! ## Short ILP Formulations (`Section 2`, `ILP_0` – `ILP_6`) -/

/-- Feasibility of a bounded short ILP: `x ∈ ℕ^N`, `x ≤ u`, and `A x = b`
(`Section 2`, `main.tex:250-253`). -/
structure ILPBoundedFeasible {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (u : Fin N → ℕ) (x : Fin N → ℕ) : Prop where
  le_upper : ∀ k : Fin N, x k ≤ u k
  eq_rhs : A.mulVec (fun k => (x k : ℤ)) = b

/-- Feasibility of an unbounded short ILP: `x ∈ ℕ^N` and `A x = b`
(`Section 2`, `main.tex:261-264`). -/
def ILPUnboundedFeasible {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (x : Fin N → ℕ) : Prop :=
  A.mulVec (fun k => (x k : ℤ)) = b

/-- The paper's exponential-weight objective `Z(x) = ∑_{j=1}^n n^j ∑_i x_{i,j} - ∑_{j=1}^n n^j`
used in `ILP_1` through `ILP_5` (`main.tex:301,346,409,451`). -/
def ilpObjective {M n : ℕ} (x : Fin M → Fin n → ℕ) : ℤ :=
  (∑ j : Fin n, (n : ℤ) ^ (j.val + 1) * ∑ i : Fin M, (x i j : ℤ)) -
    ∑ j : Fin n, (n : ℤ) ^ (j.val + 1)

/-- Standard binary ILP formulation `ILP_0` for `Rm || C_max` (`main.tex:123-128`). -/
structure ILP0Feasible {m n : ℕ} (p : Fin m → Fin n → ℕ) (C : ℕ)
    (x : Fin m → Fin n → ℕ) : Prop where
  binary : ∀ i j, x i j ≤ 1
  assign : ∀ j, ∑ i : Fin m, x i j = 1
  machineLoad : ∀ i, ∑ j : Fin n, p i j * x i j ≤ C

/-- Standard binary ILP formulation `ILP_0` specialized to `Qm || C_max` (`main.tex:282-287`). -/
structure ILP0RelatedFeasible {m n : ℕ} (p : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ)
    (x : Fin m → Fin n → ℕ) : Prop where
  binary : ∀ i j, x i j ≤ 1
  assign : ∀ j, ∑ i : Fin m, x i j = 1
  machineLoad : ∀ i, ∑ j : Fin n, p j * x i j ≤ q i * C

/-- Short ILP formulation `ILP_1` for `Qm || C_max` (`main.tex:299-306`). -/
structure ILP1Feasible {m n : ℕ} (p : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ)
    (x : Fin m → Fin n → ℕ) (s : Fin m → ℕ) : Prop where
  totalJobs : ∑ i : Fin m, ∑ j : Fin n, x i j = n
  machineLoad : ∀ i, ∑ j : Fin n, p j * x i j + s i = q i * C

/-- Short ILP formulation `ILP_2` for `Qm | cap | C_max` (`main.tex:332-336`). -/
structure ILP2Feasible {m n : ℕ} (p : Fin n → ℕ) (q b : Fin m → ℕ) (C : ℕ)
    (x : Fin m → Fin n → ℕ) (s sCap : Fin m → ℕ) : Prop extends ILP1Feasible p q C x s where
  machineCap : ∀ i, ∑ j : Fin n, x i j + sCap i = b i

/-- Exact binary ILP formulation `ILP_0` with rejection machine `M_0` for `Qm | rej | C_max`
(`main.tex:348-350`). -/
structure ILP0RejFeasible {m n : ℕ} (p w : Fin n → ℕ) (q : Fin m → ℕ) (C W : ℕ)
    (x : Fin (m + 1) → Fin n → ℕ) : Prop where
  binary : ∀ i j, x i j ≤ 1
  assign : ∀ j, ∑ i : Fin (m + 1), x i j = 1
  rejWeight : ∑ j : Fin n, w j * x 0 j ≤ W
  machineLoad : ∀ i : Fin m, ∑ j : Fin n, p j * x i.succ j ≤ q i * C

/-- Short ILP formulation `ILP_3` for `Qm | rej | C_max` (`main.tex:342-346`). -/
structure ILP3Feasible {m n : ℕ} (p w : Fin n → ℕ) (q : Fin m → ℕ) (C W : ℕ)
    (x : Fin (m + 1) → Fin n → ℕ) (s : Fin (m + 1) → ℕ) : Prop where
  binary : ∀ i j, x i j ≤ 1
  totalJobs : ∑ i : Fin (m + 1), ∑ j : Fin n, x i j = n
  rejLoad : ∑ j : Fin n, w j * x 0 j + s 0 = W
  machineLoad : ∀ i : Fin m, ∑ j : Fin n, p j * x i.succ j + s i.succ = q i * C

/-- Literal short ILP formulation `ILP_4` for `Qm | r_j ≥ 0 | C_max` with right-hand side
`q_i C - r^{(k)}` as printed in `main.tex:394,408-413`. -/
structure ILP4LiteralFeasible {m n rNum : ℕ} (p r : Fin n → ℕ) (rVals : Fin rNum → ℕ)
    (q : Fin m → ℕ) (C : ℕ) (x : Fin m → Fin n → ℕ) (s : Fin m → Fin rNum → ℕ) : Prop where
  typeCount : ∀ k : Fin rNum,
    ∑ i : Fin m, ∑ j : Fin n with r j = rVals k, x i j =
      (univ.filter fun j : Fin n => r j = rVals k).card
  releaseLoad : ∀ (i : Fin m) (k : Fin rNum),
    ((∑ k' : Fin rNum with k ≤ k', ∑ j : Fin n with r j = rVals k', p j * x i j + s i k : ℕ) : ℤ)
      = (q i : ℤ) * (C : ℤ) - (rVals k : ℤ)

/-- Speed-scaled short ILP formulation `ILP_4` for `Qm | r_j ≥ 0 | C_max` with right-hand side
`q_i (C - r^{(k)})` matching physical completion time on speed-`q_i` machines. -/
structure ILP4ScaledFeasible {m n rNum : ℕ} (p r : Fin n → ℕ) (rVals : Fin rNum → ℕ)
    (q : Fin m → ℕ) (C : ℕ) (x : Fin m → Fin n → ℕ) (s : Fin m → Fin rNum → ℕ) : Prop where
  typeCount : ∀ k : Fin rNum,
    ∑ i : Fin m, ∑ j : Fin n with r j = rVals k, x i j =
      (univ.filter fun j : Fin n => r j = rVals k).card
  releaseLoad : ∀ (i : Fin m) (k : Fin rNum),
    ((∑ k' : Fin rNum with k ≤ k', ∑ j : Fin n with r j = rVals k', p j * x i j + s i k : ℕ) : ℤ)
      = (q i : ℤ) * ((C : ℤ) - (rVals k : ℤ))

/-- Short ILP formulation `ILP_5` for `Rm | p_{i,j} ∈ {p_j, ∞} | C_max` (`main.tex:449-456`).
Variables `x i j` for ineligible pairs `i ∉ elig j` are constrained to `0`. -/
structure ILP5Feasible {m n tNum : ℕ} (p : Fin n → ℕ) (elig : Fin n → Finset (Fin m))
    (tVals : Fin tNum → Finset (Fin m)) (C : ℕ)
    (x : Fin m → Fin n → ℕ) (s : Fin m → ℕ) : Prop where
  eligibleOnly : ∀ i j, i ∉ elig j → x i j = 0
  typeCount : ∀ k : Fin tNum,
    ∑ j : Fin n with elig j = tVals k, ∑ i ∈ elig j, x i j =
      (univ.filter fun j : Fin n => elig j = tVals k).card
  machineLoad : ∀ i : Fin m, ∑ j : Fin n with i ∈ elig j, p j * x i j + s i = C

/-- Short bounded ILP formulation `ILP_6` for `R2 || C_max` (`main.tex:502-508`). -/
structure ILP6Feasible {n : ℕ} (p₁ p₂ : Fin n → ℕ) (C : ℕ)
    (x : Fin n → ℕ) (s₁ s₂ : ℕ) : Prop where
  binary : ∀ j : Fin n, x j ≤ 1
  machine1 : ∑ j : Fin n, p₁ j * x j + s₁ = C
  machine2 : ∑ j : Fin n, p₂ j * (1 - x j) + s₂ = C

/-! ## Exact Equivalences for `ILP_0` -/

/-- Indicator matrix `x i j = 1` iff `σ j = i`. -/
def scheduleIndicator {m n : ℕ} (σ : Fin n → Fin m) (i : Fin m) (j : Fin n) : ℕ :=
  if σ j = i then 1 else 0

theorem ilpUnboundedFeasible_iff {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℤ) (b : Fin M → ℤ)
    (x : Fin N → ℕ) :
    ILPUnboundedFeasible A b x ↔ A.mulVec (fun k => (x k : ℤ)) = b := by
  rfl

theorem ilpObjective_eq {M n : ℕ} (x : Fin M → Fin n → ℕ) :
    ilpObjective x =
      (∑ j : Fin n, (n : ℤ) ^ (j.val + 1) * ∑ i : Fin M, (x i j : ℤ)) -
        ∑ j : Fin n, (n : ℤ) ^ (j.val + 1) := by
  rfl

theorem ilpObjective_eq_zero_iff_nat {M n : ℕ} (x : Fin M → Fin n → ℕ) :
    ilpObjective x = 0 ↔
      ∑ j : Fin n, n ^ (j.val + 1) * (∑ i : Fin M, x i j) = ∑ j : Fin n, n ^ (j.val + 1) := by
  rw [ilpObjective_eq, sub_eq_zero]
  constructor
  · intro h
    have hcast :
        ((∑ j : Fin n, n ^ (j.val + 1) * ∑ i : Fin M, x i j : ℕ) : ℤ) =
          ((∑ j : Fin n, n ^ (j.val + 1) : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h
    exact Nat.cast_injective hcast
  · intro h
    have hcast :
        ((∑ j : Fin n, n ^ (j.val + 1) * ∑ i : Fin M, x i j : ℕ) : ℤ) =
          ((∑ j : Fin n, n ^ (j.val + 1) : ℕ) : ℤ) := congrArg Nat.cast h
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hcast

theorem ilpObjective_nonneg_iff_nat {M n : ℕ} (x : Fin M → Fin n → ℕ) :
    0 ≤ ilpObjective x ↔
      ∑ j : Fin n, n ^ (j.val + 1) ≤ ∑ j : Fin n, n ^ (j.val + 1) * (∑ i : Fin M, x i j) := by
  rw [ilpObjective_eq, sub_nonneg]
  constructor
  · intro h
    have hcast :
        ((∑ j : Fin n, n ^ (j.val + 1) : ℕ) : ℤ) ≤
          ((∑ j : Fin n, n ^ (j.val + 1) * ∑ i : Fin M, x i j : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using h
    exact Nat.cast_le.mp hcast
  · intro h
    have hcast :
        ((∑ j : Fin n, n ^ (j.val + 1) : ℕ) : ℤ) ≤
          ((∑ j : Fin n, n ^ (j.val + 1) * ∑ i : Fin M, x i j : ℕ) : ℤ) := Nat.cast_le.mpr h
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] using hcast

theorem scheduleIndicator_le_one {m n : ℕ} (σ : Fin n → Fin m) (i : Fin m) (j : Fin n) :
    scheduleIndicator σ i j ≤ 1 := by
  unfold scheduleIndicator
  split_ifs <;> omega

theorem scheduleIndicator_of_eq {m n : ℕ} (σ : Fin n → Fin m) {i : Fin m} {j : Fin n}
    (h : σ j = i) : scheduleIndicator σ i j = 1 := by
  simp [scheduleIndicator, h]

theorem scheduleIndicator_of_ne {m n : ℕ} (σ : Fin n → Fin m) {i : Fin m} {j : Fin n}
    (h : σ j ≠ i) : scheduleIndicator σ i j = 0 := by
  simp [scheduleIndicator, h]

theorem sum_scheduleIndicator_mem {m n : ℕ} (σ : Fin n → Fin m) {s : Finset (Fin m)} {j : Fin n}
    (h : σ j ∈ s) : ∑ i ∈ s, scheduleIndicator σ i j = 1 := by
  simp [scheduleIndicator, h]

theorem sum_scheduleIndicator_eq_card {m n : ℕ} (σ : Fin n → Fin m) (i : Fin m) :
    ∑ j : Fin n, scheduleIndicator σ i j = (univ.filter fun j => σ j = i).card := by
  simp [scheduleIndicator]

theorem sum_mul_scheduleIndicator_eq_relatedLoad {m n : ℕ} (p : Fin n → ℕ)
    (σ : Fin n → Fin m) (i : Fin m) :
    ∑ j : Fin n, p j * scheduleIndicator σ i j = relatedLoad p σ i := by
  simp [scheduleIndicator, relatedLoad, Finset.sum_filter]

theorem sum_mul_scheduleIndicator {m n : ℕ} (f : Fin n → ℕ) (σ : Fin n → Fin m) (i : Fin m) :
    ∑ j : Fin n, f j * scheduleIndicator σ i j = ∑ j : Fin n with σ j = i, f j := by
  simp [scheduleIndicator, Finset.sum_filter]

theorem sum_scheduleIndicator_eq_one {m n : ℕ} (σ : Fin n → Fin m) (j : Fin n) :
    ∑ i : Fin m, scheduleIndicator σ i j = 1 := by
  simp [scheduleIndicator]

/-- Given a binary matrix `x` with unit column sums `∑ i, x i j = 1`, extract the unique
machine assignment `σ` with `x = scheduleIndicator σ`. -/
theorem exists_schedule_of_unit_cols {m n : ℕ} {x : Fin m → Fin n → ℕ}
    (hassign : ∀ j : Fin n, ∑ i : Fin m, x i j = 1) :
    ∃ σ : Fin n → Fin m, ∀ i j, x i j = scheduleIndicator σ i j := by
  have hex : ∀ j : Fin n, ∃ i : Fin m, x i j = 1 := by
    intro j
    by_contra h
    push Not at h
    have hzero : ∀ i : Fin m, x i j = 0 := by
      intro i
      have hle : x i j ≤ ∑ k : Fin m, x k j :=
        Finset.single_le_sum (f := fun k => x k j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [hassign j] at hle
      have hne := h i
      omega
    have hsum : ∑ i : Fin m, x i j = 0 := Finset.sum_eq_zero fun i _ => hzero i
    have := hassign j
    omega
  choose σ hσ using hex
  refine ⟨σ, fun i j => ?_⟩
  by_cases hEq : σ j = i
  · subst hEq
    simp [scheduleIndicator, hσ j]
  · simp only [scheduleIndicator, hEq, ↓reduceIte]
    have hsplit : x (σ j) j + x i j ≤ ∑ k : Fin m, x k j := by
      have hsub : ({σ j, i} : Finset (Fin m)) ⊆ univ := subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun k => x k j) hsub
      rwa [Finset.sum_pair hEq] at hle
    rw [hσ j, hassign j] at hsplit
    omega

/-- Exact correspondence between `ILP_0` and schedules of makespan at most `C` (`main.tex:123-129`).
-/
theorem ilp0Feasible_iff_exists_schedule {m n : ℕ} [NeZero m]
    (p : Fin m → Fin n → ℕ) (C : ℕ) :
    (∃ x, ILP0Feasible p C x) ↔ ∃ σ : Fin n → Fin m, makespan p σ ≤ C := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hσ⟩ := exists_schedule_of_unit_cols hx.assign
    refine ⟨σ, (makespan_le_iff p σ).2 fun i => ?_⟩
    have hload := hx.machineLoad i
    have heq : ∑ j : Fin n, p i j * x i j = machineLoad p σ i := by
      calc ∑ j : Fin n, p i j * x i j
          = ∑ j : Fin n, p i j * scheduleIndicator σ i j :=
            Finset.sum_congr rfl fun j _ => by rw [hσ i j]
        _ = machineLoad p σ i := sum_mul_scheduleIndicator (p i) σ i
    omega
  · rintro ⟨σ, hσ⟩
    refine ⟨scheduleIndicator σ, ⟨fun i j => by unfold scheduleIndicator; split_ifs <;> omega,
      sum_scheduleIndicator_eq_one σ, fun i => ?_⟩⟩
    rw [sum_mul_scheduleIndicator]
    exact (makespan_le_iff p σ).1 hσ i

/-- Exact correspondence between related-machine `ILP_0` and `Qm || C_max` schedules. -/
theorem ilp0RelatedFeasible_iff_exists_schedule {m n : ℕ}
    (p : Fin n → ℕ) (q : Fin m → ℕ) (C : ℕ) :
    (∃ x, ILP0RelatedFeasible p q C x) ↔ ∃ σ : Fin n → Fin m, relatedFeasible p q C σ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hσ⟩ := exists_schedule_of_unit_cols hx.assign
    refine ⟨σ, fun i => ?_⟩
    have hload := hx.machineLoad i
    have heq : ∑ j : Fin n, p j * x i j = relatedLoad p σ i := by
      calc ∑ j : Fin n, p j * x i j
          = ∑ j : Fin n, p j * scheduleIndicator σ i j :=
            Finset.sum_congr rfl fun j _ => by rw [hσ i j]
        _ = relatedLoad p σ i := sum_mul_scheduleIndicator p σ i
    omega
  · rintro ⟨σ, hσ⟩
    refine ⟨scheduleIndicator σ, ⟨fun i j => by unfold scheduleIndicator; split_ifs <;> omega,
      sum_scheduleIndicator_eq_one σ, fun i => ?_⟩⟩
    rw [sum_mul_scheduleIndicator]
    exact hσ i

/-- Exact correspondence between `ILP0RejFeasible` and `rejFeasible` schedules (`main.tex:348-350`).
-/
theorem ilp0RejFeasible_iff_exists_schedule {m n : ℕ}
    (p w : Fin n → ℕ) (q : Fin m → ℕ) (C W : ℕ) :
    (∃ x, ILP0RejFeasible p w q C W x) ↔ ∃ σ : Fin n → Fin (m + 1), rejFeasible p w q C W σ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨σ, hσ⟩ := exists_schedule_of_unit_cols hx.assign
    refine ⟨σ, ?_, fun i => ?_⟩
    · have hrew : ∑ j : Fin n, w j * x 0 j = ∑ j : Fin n with σ j = 0, w j := by
        calc ∑ j : Fin n, w j * x 0 j
            = ∑ j : Fin n, w j * scheduleIndicator σ 0 j :=
              Finset.sum_congr rfl fun j _ => by rw [hσ 0 j]
          _ = ∑ j : Fin n with σ j = 0, w j := sum_mul_scheduleIndicator w σ 0
      have := hx.rejWeight
      omega
    · have hrew : ∑ j : Fin n, p j * x i.succ j = ∑ j : Fin n with σ j = i.succ, p j := by
        calc ∑ j : Fin n, p j * x i.succ j
            = ∑ j : Fin n, p j * scheduleIndicator σ i.succ j :=
              Finset.sum_congr rfl fun j _ => by rw [hσ i.succ j]
          _ = ∑ j : Fin n with σ j = i.succ, p j := sum_mul_scheduleIndicator p σ i.succ
      have := hx.machineLoad i
      omega
  · rintro ⟨σ, hrej, hload⟩
    refine ⟨scheduleIndicator σ, ⟨fun i j => by unfold scheduleIndicator; split_ifs <;> omega,
      sum_scheduleIndicator_eq_one σ, ?_, fun i => ?_⟩⟩
    · rw [sum_mul_scheduleIndicator]
      exact hrej
    · rw [sum_mul_scheduleIndicator]
      exact hload i

end Papers.arxiv_2602_06514
