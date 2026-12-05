module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamya Alif, Raian Tasnim Saoda, Sumaiya
   Afrin, Md. Rawha Siddiqi Riad, Md. Tanzeem Rahat, Md Manzurul Hasan, "Competitive Analysis of
   Online Facility Assignment Algorithms on Discrete Grid Graphs: Performance Bounds and
   Remediation Strategies", arXiv:2602.05953, https://arxiv.org/abs/2602.05953. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_05953.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CS-Voronoi Heuristic and Best-Case Behavior

This module formalizes Section 3 (`CS-Voronoi Algorithm`, `main.tex:165-228`) of
`arXiv:2602.05953`:

- The capacity-sensitive weighted distance score
  `D_t(u, f) = d(u, f) - α · remcap_t(f)` (`eq:cs-voronoi-score`, `main.tex:174`) and the
  resulting deterministic online assignment rule `runCSVoronoi`.
- **Proposition (`prop:cs-best-case`, `main.tex:209-216`) — Best-Case Behavior**:
  when the remaining capacities of all available facilities stay equal along an execution,
  minimizing `D_t(u, f)` is equivalent to minimizing physical Manhattan distance `d(u, f)` with
  identical tie structure, so `CS-Voronoi` makes the exact same per-request choices and incurs
  the same cost as Nearest-Available Greedy (including automatically on every unit-capacity
  instance, with an unconditional non-degenerate witness on a `3 × 3` grid).
- Concrete grid realizations of the two geometric failure modes described in Section 3:
  **Zone-Collapse** (`main.tex:185-193`) and **Boundary-Oscillation** (`main.tex:195-203`).
-/

public section

namespace Papers.arxiv_2602_05953

namespace OFAInstance

variable {r c k : ℕ}

/-! ### Capacity-Sensitive Weighted Distance Score -/

/-- Capacity-sensitive weighted distance score `D_t(u, f) = d(u, f) - α · remcap_t(f)`
(`eq:cs-voronoi-score`, `main.tex:174`). -/
def csVoronoiScore (inst : OFAInstance r c k) (α : ℝ)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) (f : Fin k) : ℝ :=
  (manhattanDist u (inst.loc f) : ℝ) - α * (rem f : ℝ)

/-- Equivalence of `csVoronoiScore` with shortest-path distance on `gridGraph r c`. -/
theorem csVoronoiScore_eq_gridDist (inst : OFAInstance r c k) (α : ℝ)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) (f : Fin k) :
    inst.csVoronoiScore α u rem f =
      ((gridGraph r c).dist u (inst.loc f) : ℝ) - α * (rem f : ℝ) := by
  rw [csVoronoiScore, gridGraph_dist_eq_manhattanDist]

/-- The set of available facilities minimizing `csVoronoiScore α u rem` (`main.tex:171-176`). -/
noncomputable def csVoronoiMinimizers (inst : OFAInstance r c k) (α : ℝ)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) : Finset (Fin k) := by
  classical
  exact (availableFacilities rem).filter fun f =>
    ∀ g ∈ availableFacilities rem, inst.csVoronoiScore α u rem f ≤ inst.csVoronoiScore α u rem g

/-- Membership characterization for `csVoronoiMinimizers`. -/
theorem mem_csVoronoiMinimizers (inst : OFAInstance r c k) (α : ℝ)
    {u : Fin r × Fin c} {rem : Fin k → ℕ} {f : Fin k} :
    f ∈ inst.csVoronoiMinimizers α u rem ↔
      0 < rem f ∧ ∀ g, 0 < rem g →
        inst.csVoronoiScore α u rem f ≤ inst.csVoronoiScore α u rem g := by
  classical
  simp [csVoronoiMinimizers, mem_availableFacilities]

/-- Whenever at least one facility is available, `csVoronoiMinimizers` is nonempty. -/
theorem csVoronoiMinimizers_nonempty (inst : OFAInstance r c k) (α : ℝ)
    (u : Fin r × Fin c) {rem : Fin k → ℕ} (hne : (availableFacilities rem).Nonempty) :
    (inst.csVoronoiMinimizers α u rem).Nonempty := by
  classical
  obtain ⟨f, hf, hmin⟩ :=
    Finset.exists_min_image (availableFacilities rem) (inst.csVoronoiScore α u rem) hne
  exact ⟨f, (inst.mem_csVoronoiMinimizers α).mpr
    ⟨(mem_availableFacilities).mp hf, fun g hg => hmin g ((mem_availableFacilities).mpr hg)⟩⟩

/-- Single-step choice of the CS-Voronoi heuristic with deterministic tie-breaker `tb`
(`main.tex:171-176`). -/
noncomputable def csVoronoiStep (inst : OFAInstance r c k) (α : ℝ) (tb : TieBreaker k)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) (hne : (availableFacilities rem).Nonempty) : Fin k :=
  tb.choose (inst.csVoronoiMinimizers α u rem) (inst.csVoronoiMinimizers_nonempty α u hne)

/-- `csVoronoiStep` always selects an available facility. -/
theorem csVoronoiStep_mem_available (inst : OFAInstance r c k) (α : ℝ) (tb : TieBreaker k)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) (hne : (availableFacilities rem).Nonempty) :
    inst.csVoronoiStep α tb u rem hne ∈ availableFacilities rem := by
  have hmem := tb.choose_mem (inst.csVoronoiMinimizers α u rem)
    (inst.csVoronoiMinimizers_nonempty α u hne)
  exact (mem_availableFacilities).mpr ((inst.mem_csVoronoiMinimizers α).mp hmem).1

/-- Full execution of CS-Voronoi on request sequence `σ` (`main.tex:171-176`). -/
noncomputable def runCSVoronoi (inst : OFAInstance r c k) (α : ℝ) (tb : TieBreaker k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c) :
    (Fin n → Fin k) × (Fin (n + 1) → Fin k → ℕ) :=
  runOnlineRule (inst.csVoronoiStep α tb) (inst.csVoronoiStep_mem_available α tb)
    inst.cap hfeas σ

/-- CS-Voronoi produces a capacity-feasible assignment. -/
theorem runCSVoronoi_feasible (inst : OFAInstance r c k) (α : ℝ) (tb : TieBreaker k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c) :
    inst.IsFeasibleAssignment (inst.runCSVoronoi α tb hfeas σ).1 :=
  (inst.isFeasibleAssignment_iff_isFeasibleForCap).mpr
    (runOnlineRule_feasible _ _ inst.cap hfeas σ)

/-! ### Proposition (`prop:cs-best-case`, `main.tex:209-216`): Best-Case Behavior -/

/-- When all available facilities share the same remaining capacity, the CS-Voronoi score ordering
coincides with the physical Manhattan distance ordering (`main.tex:214-216`). -/
theorem csVoronoiScore_le_iff_of_equal_remcap (inst : OFAInstance r c k) (α : ℝ)
    (u : Fin r × Fin c) {rem : Fin k → ℕ}
    (heq : ∀ f g : Fin k, 0 < rem f → 0 < rem g → rem f = rem g)
    {f g : Fin k} (hf : 0 < rem f) (hg : 0 < rem g) :
    inst.csVoronoiScore α u rem f ≤ inst.csVoronoiScore α u rem g ↔
      (gridGraph r c).dist u (inst.loc f) ≤ (gridGraph r c).dist u (inst.loc g) := by
  rw [csVoronoiScore_eq_gridDist, csVoronoiScore_eq_gridDist, heq f g hf hg]
  constructor
  · intro h
    have hreal : ((gridGraph r c).dist u (inst.loc f) : ℝ) ≤
        ((gridGraph r c).dist u (inst.loc g) : ℝ) := by linarith
    exact Nat.cast_le.mp hreal
  · intro h
    have hreal : ((gridGraph r c).dist u (inst.loc f) : ℝ) ≤
        ((gridGraph r c).dist u (inst.loc g) : ℝ) := Nat.cast_le.mpr h
    linarith

/-- When all available facilities share the same remaining capacity, CS-Voronoi ties coincide
identically with physical Manhattan distance ties (`main.tex:215-216`). -/
theorem csVoronoiScore_eq_iff_of_equal_remcap (inst : OFAInstance r c k) (α : ℝ)
    (u : Fin r × Fin c) {rem : Fin k → ℕ}
    (heq : ∀ f g : Fin k, 0 < rem f → 0 < rem g → rem f = rem g)
    {f g : Fin k} (hf : 0 < rem f) (hg : 0 < rem g) :
    inst.csVoronoiScore α u rem f = inst.csVoronoiScore α u rem g ↔
      (gridGraph r c).dist u (inst.loc f) = (gridGraph r c).dist u (inst.loc g) := by
  constructor
  · intro h
    exact le_antisymm
      ((inst.csVoronoiScore_le_iff_of_equal_remcap α u heq hf hg).mp (le_of_eq h))
      ((inst.csVoronoiScore_le_iff_of_equal_remcap α u heq hg hf).mp (le_of_eq h.symm))
  · intro h
    rw [csVoronoiScore_eq_gridDist, csVoronoiScore_eq_gridDist, heq f g hf hg, h]

/-- Single-step minimizer identity (`prop:cs-best-case`, `main.tex:209-216`): if all available
facilities have equal remaining capacity, the CS-Voronoi minimizer set equals the
nearest-available minimizer set. -/
theorem csVoronoiMinimizers_eq_nearestAvailableMinimizers_of_equal_remcap
    (inst : OFAInstance r c k) (α : ℝ) (u : Fin r × Fin c) {rem : Fin k → ℕ}
    (heq : ∀ f g : Fin k, 0 < rem f → 0 < rem g → rem f = rem g) :
    inst.csVoronoiMinimizers α u rem = inst.nearestAvailableMinimizers u rem := by
  ext f
  rw [inst.mem_csVoronoiMinimizers α, inst.mem_nearestAvailableMinimizers_gridDist]
  constructor
  · rintro ⟨hf, hmin⟩
    exact ⟨hf, fun g hg =>
      (inst.csVoronoiScore_le_iff_of_equal_remcap α u heq hf hg).mp (hmin g hg)⟩
  · rintro ⟨hf, hmin⟩
    exact ⟨hf, fun g hg =>
      (inst.csVoronoiScore_le_iff_of_equal_remcap α u heq hf hg).mpr (hmin g hg)⟩

/-- **Proposition (`prop:cs-best-case`, `main.tex:209-216`) — Best-Case Behavior of CS-Voronoi**:
If throughout the execution the remaining capacities of all available facilities stay equal, then
CS-Voronoi makes the exact same per-request choices (and produces the exact same remaining-capacity
trajectory and total cost) as Nearest-Available Greedy under the same tie-breaking rule `tb`. -/
theorem prop_cs_best_case (inst : OFAInstance r c k) (α : ℝ) (tb : TieBreaker k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c)
    (heq : ∀ (t : Fin n) (f g : Fin k),
      0 < (inst.runNearestAvailable tb hfeas σ).2 t.castSucc f →
      0 < (inst.runNearestAvailable tb hfeas σ).2 t.castSucc g →
      (inst.runNearestAvailable tb hfeas σ).2 t.castSucc f =
        (inst.runNearestAvailable tb hfeas σ).2 t.castSucc g) :
    inst.runCSVoronoi α tb hfeas σ = inst.runNearestAvailable tb hfeas σ ∧
      inst.assignmentCost σ (inst.runCSVoronoi α tb hfeas σ).1 =
        inst.assignmentCost σ (inst.runNearestAvailable tb hfeas σ).1 := by
  have hrun : inst.runCSVoronoi α tb hfeas σ = inst.runNearestAvailable tb hfeas σ := by
    rw [runCSVoronoi, inst.runNearestAvailable_eq]
    refine runOnlineRule_eq_of_step_eq _ _ _ _ inst.cap hfeas σ ?_
    intro t hne
    rw [csVoronoiStep, inst.nearestAvailableStep_eq]
    have hmin_eq :=
      inst.csVoronoiMinimizers_eq_nearestAvailableMinimizers_of_equal_remcap α (σ t)
        (fun f g hf hg => heq t f g hf hg)
    rw [inst.runNearestAvailable_eq] at hmin_eq
    congr 1
  exact ⟨hrun, by rw [hrun]⟩

/-- Optimality corollary of `prop_cs_best_case` (`main.tex:207-212`): when available remaining
capacities stay equal throughout execution and Nearest-Available Greedy achieves `OPT`,
CS-Voronoi is offline optimal and achieves `inst.optCost σ`. -/
theorem prop_cs_best_case_opt (inst : OFAInstance r c k) (α : ℝ) (tb : TieBreaker k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c)
    (heq : ∀ (t : Fin n) (f g : Fin k),
      0 < (inst.runNearestAvailable tb hfeas σ).2 t.castSucc f →
      0 < (inst.runNearestAvailable tb hfeas σ).2 t.castSucc g →
      (inst.runNearestAvailable tb hfeas σ).2 t.castSucc f =
        (inst.runNearestAvailable tb hfeas σ).2 t.castSucc g)
    (hopt : inst.IsOfflineOptimal σ (inst.runNearestAvailable tb hfeas σ).1) :
    inst.IsOfflineOptimal σ (inst.runCSVoronoi α tb hfeas σ).1 ∧
      inst.assignmentCost σ (inst.runCSVoronoi α tb hfeas σ).1 = inst.optCost σ := by
  have hrun := (inst.prop_cs_best_case α tb hfeas σ heq).1
  rw [hrun]
  exact ⟨hopt, inst.assignmentCost_eq_optCost_of_isOfflineOptimal hopt⟩

/-- Unit-capacity specialization of `prop_cs_best_case`: whenever every facility has unit
capacity `inst.cap f = 1`, all available facilities automatically have remaining capacity `1` at
every step, so CS-Voronoi coincides identically with Nearest-Available Greedy on every feasible
request sequence. -/
theorem prop_cs_best_case_unit_cap (inst : OFAInstance r c k) (α : ℝ) (tb : TieBreaker k) {n : ℕ}
    (hunit : ∀ f : Fin k, inst.cap f = 1)
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c) :
    inst.runCSVoronoi α tb hfeas σ = inst.runNearestAvailable tb hfeas σ := by
  refine (inst.prop_cs_best_case α tb hfeas σ ?_).1
  intro t f g hf hg
  have hf1 := inst.runNearestAvailable_rem_le_cap tb hfeas σ t.castSucc f
  have hg1 := inst.runNearestAvailable_rem_le_cap tb hfeas σ t.castSucc g
  rw [hunit f] at hf1
  rw [hunit g] at hg1
  omega

/-- Concrete `3 × 3` unit-capacity grid instance for the `prop_cs_best_case` non-vacuity
witness. -/
def csBestCaseWitnessInstance : OFAInstance 3 3 3 where
  loc := ![(0, 0), (1, 1), (2, 2)]
  cap := ![1, 1, 1]

/-- Concrete 3-request sequence on the `3 × 3` grid for the `prop_cs_best_case` witness. -/
def csBestCaseWitnessSeq : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (1, 0), (2, 1)]

/-- Feasibility bound `3 ≤ ∑ f, cap f` for `csBestCaseWitnessInstance`. -/
theorem csBestCaseWitness_feas : 3 ≤ ∑ f : Fin 3, csBestCaseWitnessInstance.cap f := by
  simp [csBestCaseWitnessInstance, Fin.sum_univ_three]

/-- Unconditional non-degenerate joint-hypothesis witness for `prop_cs_best_case` on a `3 × 3`
grid with three unit-capacity facilities at `(0, 0)`, `(1, 1)`, `(2, 2)`, parameter `α = 1 > 0`,
and three distinct requests `((0, 1), (1, 0), (2, 1))`. -/
theorem prop_cs_best_case_nonvacuity :
    (0 : ℝ) < 1 ∧
    (∀ (t : Fin 3) (f g : Fin 3),
      0 < (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq).2 t.castSucc f →
      0 < (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq).2 t.castSucc g →
      (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq).2 t.castSucc f =
        (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
          csBestCaseWitness_feas csBestCaseWitnessSeq).2 t.castSucc g) ∧
    csBestCaseWitnessInstance.runCSVoronoi (1 : ℝ) (indexTieBreaker 3)
      csBestCaseWitness_feas csBestCaseWitnessSeq =
      csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq ∧
    csBestCaseWitnessInstance.assignmentCost csBestCaseWitnessSeq
      (csBestCaseWitnessInstance.runCSVoronoi (1 : ℝ) (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq).1 = 3 ∧
    csBestCaseWitnessInstance.optCost csBestCaseWitnessSeq = 3 := by
  have hunit : ∀ f : Fin 3, csBestCaseWitnessInstance.cap f = 1 := by
    intro f; fin_cases f <;> rfl
  have heq : ∀ (t : Fin 3) (f g : Fin 3),
      0 < (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq).2 t.castSucc f →
      0 < (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq).2 t.castSucc g →
      (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq).2 t.castSucc f =
        (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
          csBestCaseWitness_feas csBestCaseWitnessSeq).2 t.castSucc g := by
    intro t f g hf hg
    have hf1 := csBestCaseWitnessInstance.runNearestAvailable_rem_le_cap (indexTieBreaker 3)
      csBestCaseWitness_feas csBestCaseWitnessSeq t.castSucc f
    have hg1 := csBestCaseWitnessInstance.runNearestAvailable_rem_le_cap (indexTieBreaker 3)
      csBestCaseWitness_feas csBestCaseWitnessSeq t.castSucc g
    rw [hunit f] at hf1
    rw [hunit g] at hg1
    omega
  have hrun := csBestCaseWitnessInstance.prop_cs_best_case_unit_cap (1 : ℝ) (indexTieBreaker 3)
    hunit csBestCaseWitness_feas csBestCaseWitnessSeq
  have hna_eval :
      (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
        csBestCaseWitness_feas csBestCaseWitnessSeq).1 = ![0, 1, 2] := by
    have hmin0 : csBestCaseWitnessInstance.nearestAvailableMinimizers
        (csBestCaseWitnessSeq 0) csBestCaseWitnessInstance.cap = {0, 1} := by
      ext f
      rw [csBestCaseWitnessInstance.mem_nearestAvailableMinimizers]
      match f with
      | 0 =>
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
        refine ⟨by decide, fun g _ => ?_⟩
        match g with | 0 => decide | 1 => decide | 2 => decide
      | 1 =>
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true, iff_true]
        refine ⟨by decide, fun g _ => ?_⟩
        match g with | 0 => decide | 1 => decide | 2 => decide
      | 2 =>
        have hnot : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
        simp only [hnot, iff_false, not_and, not_forall]
        intro _
        exact ⟨0, by decide, by decide⟩
    have hstep0 : csBestCaseWitnessInstance.nearestAvailableStep (indexTieBreaker 3)
        (csBestCaseWitnessSeq 0) csBestCaseWitnessInstance.cap
        (availableFacilities_nonempty_of_sum_pos (by
          simp [csBestCaseWitnessInstance, Fin.sum_univ_three])) = 0 := by
      rw [csBestCaseWitnessInstance.nearestAvailableStep_eq, indexTieBreaker_choose]
      simp [hmin0]
    have hrem1 : decCap csBestCaseWitnessInstance.cap 0 = ![0, 1, 1] := by
      funext f
      match f with
      | 0 => rw [decCap_self]; rfl
      | 1 => rw [decCap_of_ne (by decide)]; rfl
      | 2 => rw [decCap_of_ne (by decide)]; rfl
    have hmin1 : csBestCaseWitnessInstance.nearestAvailableMinimizers
        (csBestCaseWitnessSeq 1) (decCap csBestCaseWitnessInstance.cap 0) = {1} := by
      ext f
      rw [csBestCaseWitnessInstance.mem_nearestAvailableMinimizers, Finset.mem_singleton, hrem1]
      match f with
      | 0 => simp
      | 1 =>
        refine ⟨fun _ => rfl, fun _ => ⟨by decide, fun g hg => ?_⟩⟩
        match g with
        | 0 => simp at hg
        | 1 => decide
        | 2 => decide
      | 2 =>
        constructor
        · rintro ⟨_, hle⟩
          have h21 := hle 1 (by decide)
          exact absurd h21 (by decide)
        · intro h; cases h
    have hstep1 : csBestCaseWitnessInstance.nearestAvailableStep (indexTieBreaker 3)
        (csBestCaseWitnessSeq 1) (decCap csBestCaseWitnessInstance.cap 0)
        (availableFacilities_nonempty_of_sum_pos
          (by rw [hrem1]; simp [Fin.sum_univ_three])) = 1 := by
      rw [csBestCaseWitnessInstance.nearestAvailableStep_eq, indexTieBreaker_choose]
      simp [hmin1]
    have hrem2 : decCap (decCap csBestCaseWitnessInstance.cap 0) 1 = ![0, 0, 1] := by
      rw [hrem1]
      funext f
      match f with
      | 0 => rw [decCap_of_ne (by decide)]; rfl
      | 1 => rw [decCap_self]; rfl
      | 2 => rw [decCap_of_ne (by decide)]; rfl
    have hmin2 : csBestCaseWitnessInstance.nearestAvailableMinimizers
        (csBestCaseWitnessSeq 2) (decCap (decCap csBestCaseWitnessInstance.cap 0) 1) = {2} := by
      ext f
      rw [csBestCaseWitnessInstance.mem_nearestAvailableMinimizers, Finset.mem_singleton, hrem2]
      match f with
      | 0 => simp
      | 1 => simp
      | 2 =>
        refine ⟨fun _ => rfl, fun _ => ⟨by decide, fun g hg => ?_⟩⟩
        match g with
        | 0 => simp at hg
        | 1 => simp at hg
        | 2 => exact le_rfl
    have hstep2 : csBestCaseWitnessInstance.nearestAvailableStep (indexTieBreaker 3)
        (csBestCaseWitnessSeq 2) (decCap (decCap csBestCaseWitnessInstance.cap 0) 1)
        (availableFacilities_nonempty_of_sum_pos
          (by rw [hrem2]; simp [Fin.sum_univ_three])) = 2 := by
      rw [csBestCaseWitnessInstance.nearestAvailableStep_eq, indexTieBreaker_choose]
      simp [hmin2]
    funext t
    match t with
    | 0 =>
      rw [csBestCaseWitnessInstance.runNearestAvailable_eq, runOnlineRule_fst_zero]
      exact hstep0
    | 1 =>
      rw [csBestCaseWitnessInstance.runNearestAvailable_eq]
      change (runOnlineRule _ _ _ _ _).1 (0 : Fin 2).succ = 1
      rw [runOnlineRule_fst_succ]
      simp only [runOnlineRule_fst_zero, Fin.succ_zero_eq_one]
      simpa only [hstep0] using hstep1
    | 2 =>
      rw [csBestCaseWitnessInstance.runNearestAvailable_eq]
      change (runOnlineRule _ _ _ _ _).1 (1 : Fin 2).succ = 2
      rw [runOnlineRule_fst_succ]
      change (runOnlineRule _ _ _ _ _).1 (0 : Fin 1).succ = 2
      rw [runOnlineRule_fst_succ]
      simp only [runOnlineRule_fst_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      have hsub0 : csBestCaseWitnessInstance.nearestAvailableStep (indexTieBreaker 3)
          (csBestCaseWitnessSeq 0) csBestCaseWitnessInstance.cap _ = 0 := hstep0
      simp only [hsub0]
      have hsub1 : csBestCaseWitnessInstance.nearestAvailableStep (indexTieBreaker 3)
          (csBestCaseWitnessSeq 1) (decCap csBestCaseWitnessInstance.cap 0) _ = 1 := hstep1
      simpa only [hsub1] using hstep2
  have hcost_na :
      csBestCaseWitnessInstance.assignmentCost csBestCaseWitnessSeq
        (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
          csBestCaseWitness_feas csBestCaseWitnessSeq).1 = 3 := by
    rw [hna_eval, assignmentCost_eq_sum, Fin.sum_univ_three]
    decide
  have hcost_cs :
      csBestCaseWitnessInstance.assignmentCost csBestCaseWitnessSeq
        (csBestCaseWitnessInstance.runCSVoronoi (1 : ℝ) (indexTieBreaker 3)
          csBestCaseWitness_feas csBestCaseWitnessSeq).1 = 3 := by
    rw [hrun]
    exact hcost_na
  have hopt_ge : ∀ ψ : Fin 3 → Fin 3,
      csBestCaseWitnessInstance.IsFeasibleAssignment ψ →
      3 ≤ csBestCaseWitnessInstance.assignmentCost csBestCaseWitnessSeq ψ := by
    intro ψ _
    have h1 : 1 ≤ manhattanDist (csBestCaseWitnessSeq 0)
        (csBestCaseWitnessInstance.loc (ψ 0)) := by
      generalize ψ 0 = a; fin_cases a <;> decide
    have h2 : 1 ≤ manhattanDist (csBestCaseWitnessSeq 1)
        (csBestCaseWitnessInstance.loc (ψ 1)) := by
      generalize ψ 1 = a; fin_cases a <;> decide
    have h3 : 1 ≤ manhattanDist (csBestCaseWitnessSeq 2)
        (csBestCaseWitnessInstance.loc (ψ 2)) := by
      generalize ψ 2 = a; fin_cases a <;> decide
    rw [assignmentCost_eq_sum, Fin.sum_univ_three]
    omega
  have hopt : csBestCaseWitnessInstance.optCost csBestCaseWitnessSeq = 3 := by
    have his : csBestCaseWitnessInstance.IsOfflineOptimal csBestCaseWitnessSeq
        (csBestCaseWitnessInstance.runNearestAvailable (indexTieBreaker 3)
          csBestCaseWitness_feas csBestCaseWitnessSeq).1 :=
      (csBestCaseWitnessInstance.isOfflineOptimal_iff).mpr
        ⟨csBestCaseWitnessInstance.runNearestAvailable_feasible (indexTieBreaker 3)
          csBestCaseWitness_feas csBestCaseWitnessSeq,
          fun ψ hψ => by rw [hcost_na]; exact hopt_ge ψ hψ⟩
    rw [← csBestCaseWitnessInstance.assignmentCost_eq_optCost_of_isOfflineOptimal his, hcost_na]
  exact ⟨by norm_num, heq, hrun, hcost_cs, hopt⟩

/-! ### Geometric Failure Modes of CS-Voronoi on Grids (`main.tex:181-203`) -/

/-- Two-facility `1 × (D + 2)` grid instance illustrating Zone-Collapse (`main.tex:185-193`):
a local unit-capacity facility at `(0, 0)` and a far facility at `(0, D + 1)`. -/
def zoneCollapseInstance (D : ℕ) : OFAInstance 1 (D + 2) 2 where
  loc := ![(0, ⟨0, by omega⟩), (0, ⟨D + 1, by omega⟩)]
  cap := ![1, 1]

/-- Two consecutive local requests at `(0, 1)` on the `1 × (D + 2)` grid (`main.tex:185-193`). -/
def zoneCollapseSeq (D : ℕ) : Fin 2 → Fin 1 × Fin (D + 2) :=
  ![(0, ⟨1, by omega⟩), (0, ⟨1, by omega⟩)]

/-- Feasibility bound `2 ≤ ∑ f, cap f` for `zoneCollapseInstance D`. -/
theorem zoneCollapse_feas (D : ℕ) : 2 ≤ ∑ f : Fin 2, (zoneCollapseInstance D).cap f := by
  simp [zoneCollapseInstance, Fin.sum_univ_two]

/-- **Zone-Collapse** (`main.tex:185-193`): on a `1 × (D + 2)` grid (`D ≥ 2`) with a local
unit-capacity facility `f₀ = (0, 0)` and a distant facility `f₁ = (0, D + 1)`, two identical
local requests at `u = (0, 1)` incur cost `1` on the first request (depleting `f₀`) and jump
sharply to distance `D` on the second request under CS-Voronoi (for any `α : ℝ`). -/
theorem csVoronoi_zone_collapse (D : ℕ) (hD : 2 ≤ D) (α : ℝ) :
    manhattanDist (zoneCollapseSeq D 0)
        ((zoneCollapseInstance D).loc
          (((zoneCollapseInstance D).runCSVoronoi α (indexTieBreaker 2)
            (zoneCollapse_feas D) (zoneCollapseSeq D)).1 0)) = 1 ∧
      manhattanDist (zoneCollapseSeq D 1)
        ((zoneCollapseInstance D).loc
          (((zoneCollapseInstance D).runCSVoronoi α (indexTieBreaker 2)
            (zoneCollapse_feas D) (zoneCollapseSeq D)).1 1)) = D := by
  have hunit : ∀ f : Fin 2, (zoneCollapseInstance D).cap f = 1 := by
    intro f; fin_cases f <;> rfl
  have hrun := (zoneCollapseInstance D).prop_cs_best_case_unit_cap α (indexTieBreaker 2) hunit
    (zoneCollapse_feas D) (zoneCollapseSeq D)
  have hd0 : manhattanDist (zoneCollapseSeq D 0) ((zoneCollapseInstance D).loc 0) = 1 := by
    simp [zoneCollapseInstance, zoneCollapseSeq, manhattanDist_eq_natDist_add, Nat.dist]
  have hd1 : manhattanDist (zoneCollapseSeq D 0) ((zoneCollapseInstance D).loc 1) = D := by
    simp [zoneCollapseInstance, zoneCollapseSeq, manhattanDist_eq_natDist_add, Nat.dist]
  have hmin0 : (zoneCollapseInstance D).nearestAvailableMinimizers
      (zoneCollapseSeq D 0) (zoneCollapseInstance D).cap = {0} := by
    ext f
    rw [(zoneCollapseInstance D).mem_nearestAvailableMinimizers, Finset.mem_singleton]
    fin_cases f
    · refine ⟨fun _ => rfl, fun _ => ⟨by simp [zoneCollapseInstance], fun g _ => ?_⟩⟩
      fin_cases g
      · exact le_rfl
      · change manhattanDist (zoneCollapseSeq D 0) ((zoneCollapseInstance D).loc 0) ≤
          manhattanDist (zoneCollapseSeq D 0) ((zoneCollapseInstance D).loc 1)
        rw [hd0, hd1]; omega
    · constructor
      · rintro ⟨_, hle⟩
        have h10 : manhattanDist (zoneCollapseSeq D 0) ((zoneCollapseInstance D).loc 1) ≤
            manhattanDist (zoneCollapseSeq D 0) ((zoneCollapseInstance D).loc 0) :=
          hle 0 (by simp [zoneCollapseInstance])
        rw [hd0, hd1] at h10
        omega
      · intro h; cases h
  have hstep0 : (zoneCollapseInstance D).nearestAvailableStep (indexTieBreaker 2)
      (zoneCollapseSeq D 0) (zoneCollapseInstance D).cap
      (availableFacilities_nonempty_of_sum_pos (by
        simp [zoneCollapseInstance, Fin.sum_univ_two])) = 0 := by
    rw [(zoneCollapseInstance D).nearestAvailableStep_eq, indexTieBreaker_choose]
    simp [hmin0]
  have hrem1 : decCap (zoneCollapseInstance D).cap 0 = ![0, 1] := by
    funext f
    match f with
    | 0 => rw [decCap_self]; rfl
    | 1 => rw [decCap_of_ne (by decide)]; rfl
  have hmin1 : (zoneCollapseInstance D).nearestAvailableMinimizers
      (zoneCollapseSeq D 1) (decCap (zoneCollapseInstance D).cap 0) = {1} := by
    ext f
    rw [(zoneCollapseInstance D).mem_nearestAvailableMinimizers, Finset.mem_singleton, hrem1]
    match f with
    | 0 => simp
    | 1 =>
      refine ⟨fun _ => rfl, fun _ => ⟨by decide, fun g hg => ?_⟩⟩
      match g with
      | 0 => simp at hg
      | 1 => exact le_rfl
  have hstep1 : (zoneCollapseInstance D).nearestAvailableStep (indexTieBreaker 2)
      (zoneCollapseSeq D 1) (decCap (zoneCollapseInstance D).cap 0)
      (availableFacilities_nonempty_of_sum_pos (by rw [hrem1]; simp [Fin.sum_univ_two])) = 1 := by
    rw [(zoneCollapseInstance D).nearestAvailableStep_eq, indexTieBreaker_choose]
    simp [hmin1]
  have hφ0 : ((zoneCollapseInstance D).runCSVoronoi α (indexTieBreaker 2)
      (zoneCollapse_feas D) (zoneCollapseSeq D)).1 0 = 0 := by
    rw [hrun, (zoneCollapseInstance D).runNearestAvailable_eq, runOnlineRule_fst_zero]
    exact hstep0
  have hφ1 : ((zoneCollapseInstance D).runCSVoronoi α (indexTieBreaker 2)
      (zoneCollapse_feas D) (zoneCollapseSeq D)).1 1 = 1 := by
    rw [hrun, (zoneCollapseInstance D).runNearestAvailable_eq]
    change (runOnlineRule _ _ _ _ _).1 (0 : Fin 1).succ = 1
    rw [runOnlineRule_fst_succ]
    simp only [runOnlineRule_fst_zero, Fin.succ_zero_eq_one]
    simpa only [hstep0] using hstep1
  rw [hφ0, hφ1]
  exact ⟨hd0, by simpa [zoneCollapseSeq] using hd1⟩

/-- Two-facility `3 × 3` opposite-corner instance illustrating Boundary-Oscillation
(`main.tex:195-203`). -/
def boundaryOscillationInstance : OFAInstance 3 3 2 where
  loc := ![(0, 0), (2, 2)]
  cap := ![2, 2]

/-- The 3-vertex staircase `L₁` bisector `{(0, 2), (1, 1), (2, 0)}` between `(0, 0)` and
`(2, 2)` on the `3 × 3` grid (`main.tex:195-203`). -/
def boundaryOscillationBisector : Finset (Fin 3 × Fin 3) :=
  {(0, 2), (1, 1), (2, 0)}

/-- **Boundary-Oscillation** (`main.tex:195-203`): on a `3 × 3` grid with facilities at opposite
corners `f₀ = (0, 0)` and `f₁ = (2, 2)` and any `α > 0`, every point `u` on the 3-vertex
staircase `L₁` bisector `{(0, 2), (1, 1), (2, 0)}` is equidistant from `f₀` and `f₁`. Under
equal remaining capacities `(2, 2)`, both facilities tie; decrementing `f₀` by one unit flips
the unique CS-Voronoi minimizer across the entire bisector to `f₁`, while decrementing `f₁`
instead flips it across the entire bisector to `f₀`. -/
theorem csVoronoi_boundary_oscillation (α : ℝ) (hα : 0 < α)
    (u : Fin 3 × Fin 3) (hu : u ∈ boundaryOscillationBisector) :
    boundaryOscillationInstance.csVoronoiMinimizers α u ![2, 2] = {0, 1} ∧
      boundaryOscillationInstance.csVoronoiMinimizers α u ![1, 2] = {1} ∧
      boundaryOscillationInstance.csVoronoiMinimizers α u ![2, 1] = {0} := by
  have hdist :
      manhattanDist u (boundaryOscillationInstance.loc 0) = 2 ∧
        manhattanDist u (boundaryOscillationInstance.loc 1) = 2 := by
    simp only [boundaryOscillationBisector, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  refine ⟨?_, ?_, ?_⟩
  · ext f
    rw [boundaryOscillationInstance.mem_csVoronoiMinimizers α]
    fin_cases f <;> simp [csVoronoiScore, hdist.1, hdist.2]
  · ext f
    rw [boundaryOscillationInstance.mem_csVoronoiMinimizers α, Finset.mem_singleton]
    fin_cases f
    · constructor
      · rintro ⟨_, hmin⟩
        have h01 := hmin 1 (by decide)
        change boundaryOscillationInstance.csVoronoiScore α u ![1, 2] 0 ≤
          boundaryOscillationInstance.csVoronoiScore α u ![1, 2] 1 at h01
        simp only [csVoronoiScore, hdist.1, hdist.2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one] at h01
        linarith
      · intro h; cases h
    · refine ⟨fun _ => rfl, fun _ => ⟨by decide, fun g _ => ?_⟩⟩
      fin_cases g
      · change boundaryOscillationInstance.csVoronoiScore α u ![1, 2] 1 ≤
          boundaryOscillationInstance.csVoronoiScore α u ![1, 2] 0
        simp only [csVoronoiScore, hdist.1, hdist.2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one]
        linarith
      · exact le_rfl
  · ext f
    rw [boundaryOscillationInstance.mem_csVoronoiMinimizers α, Finset.mem_singleton]
    fin_cases f
    · refine ⟨fun _ => rfl, fun _ => ⟨by decide, fun g _ => ?_⟩⟩
      fin_cases g
      · exact le_rfl
      · change boundaryOscillationInstance.csVoronoiScore α u ![2, 1] 0 ≤
          boundaryOscillationInstance.csVoronoiScore α u ![2, 1] 1
        simp only [csVoronoiScore, hdist.1, hdist.2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one]
        linarith
    · constructor
      · rintro ⟨_, hmin⟩
        have h10 := hmin 0 (by decide)
        change boundaryOscillationInstance.csVoronoiScore α u ![2, 1] 1 ≤
          boundaryOscillationInstance.csVoronoiScore α u ![2, 1] 0 at h10
        simp only [csVoronoiScore, hdist.1, hdist.2, Matrix.cons_val_zero,
          Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_one] at h10
        linarith
      · intro h; cases h

end OFAInstance

end Papers.arxiv_2602_05953
