module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuyen Van Kieu, Tan Huu Nguyen, Khanh Van
   To, "An Efficient MaxSAT-DDD Approach for Train Rescheduling via Precedence Propagation and
   Hybrid AMO Encodings", arXiv:2606.16814, https://arxiv.org/abs/2606.16814. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16814.Defs
public import Papers.arxiv_2606_16814.HybridAMO
public import Papers.arxiv_2606_16814.MaxSATDDD
public import Papers.arxiv_2606_16814.PrecedencePropagation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Worked Paper Examples and Joint Non-Vacuity Witnesses

Formalizes the concrete examples from Kieu, Nguyen, and To (`arXiv:2606.16814`) and provides
unconditional, non-degenerate, intended-domain joint-hypothesis witnesses for the full
MaxSAT-DDD framework:

1. **Figure 1 (`fig:trp-example`, `main.tex:241-350`)**: Two fixed-route trains sharing segments
   `c` and `d`. Proves that the initial schedule satisfies release times and path precedence
   but violates resource safety on both `c` and `d`, that delaying Train 2 by 2 minutes yields
   a conflict-free feasible schedule with total delay 2, and certifies global optimality of
   this schedule via `DDDConfig.ddd_optimality_certificate`.
2. **Figure 3 (`fig:prefix-preprocess`, `main.tex:421-543`)**: Four-resource train path with
   local lower bounds `(0, 1, 2, 4)` and durations `(3, 2, 4, 3)`. Verifies initial precedence
   violations at $r_2, r_3, r_4$ and exact propagated earliest times `(0, 3, 5, 9)`.
3. **Six-Train Bottleneck Clique Witness**: A non-degenerate 6-train TRP instance with a valid
   size-6 resource-capacity clique hitting the Sinz sequential-counter branch ($n = 6 \ge \theta
   = 6$), certifying strict hard-clause reduction (`14 < 15`) and unconditional joint
   inhabitation of `TRPInstance.IsFeasible`, `DDDConfig.IsValid`, and
   `strengthenedDDDModel_relaxation_sound`.

## Main definitions

* `Papers.arxiv_2606_16814.Fig1Resource`, `fig1Instance`, `fig1InitialSchedule`,
  `fig1RescheduledSchedule`, `fig1DDDConfig`: Figure 1 TRP instance and MaxSAT-DDD model.
* `Papers.arxiv_2606_16814.fig3Instance`: Figure 3 precedence-propagation instance.
* `Papers.arxiv_2606_16814.SixTrainResource`, `sixTrainInstance`, `sixTrainSchedule`,
  `sixTrainDDDConfig`: 6-train bottleneck witness triggering the sequential counter ($n = 6$).

## Main results

* `Papers.arxiv_2606_16814.fig1InitialSchedule_not_feasible`,
  `fig1RescheduledSchedule_feasible`, `fig1RescheduledSchedule_optimal_via_ddd`:
  verification of Figure 1 and end-to-end optimality certification via MaxSAT-DDD.
* `Papers.arxiv_2606_16814.fig3_initial_not_pathSatisfied`,
  `fig3_effectiveEarliestList_eq`, `fig3_effectiveEarliest_values`: verification of Figure 3.
* `Papers.arxiv_2606_16814.sixTrain_joint_nonvacuity`: unconditional joint non-vacuity and
  strict clause-count reduction ($n = 6 \ge \theta = 6$) for the strengthened MaxSAT-DDD model.
-/

public section

namespace Papers.arxiv_2606_16814

open Cslib.Logic.PL

/-! ### Example 1: Illustrative Conflict-Resolution Example (Figure 1, `main.tex:241-350`) -/

/-- Track segments $a, b, c, d$ of the Figure 1 illustrative TRP example (`main.tex:242-244`). -/
inductive Fig1Resource where
  | a
  | b
  | c
  | d
  deriving DecidableEq

/-- Traversal times $3, 5, 4, 3$ minutes on segments $a, b, c, d$ (`main.tex:244`). -/
def fig1Traversal : Fig1Resource → ℤ
  | .a => 3
  | .b => 5
  | .c => 4
  | .d => 3

/-- The two-train TRP instance of Figure 1 (`main.tex:241-350`):
- Train 1 (`0`) follows $\langle a, c, d \rangle$ with scheduled arrival $a_1 = 7$.
- Train 2 (`1`) follows $\langle b, c, d \rangle$ with scheduled arrival $a_2 = 9$.
- Shared segments $c$ and $d$ have mutual-exclusion separations $4$ and $3$ minutes. -/
def fig1Instance : TRPInstance (Fin 2) Fig1Resource ℤ where
  route
    | ⟨0, _⟩ => [.a, .c, .d]
    | ⟨1, _⟩ => [.b, .c, .d]
  route_ne_nil := by
    intro i
    fin_cases i <;> decide
  route_nodup := by
    intro i
    fin_cases i <;> decide
  earliest _ _ := 0
  traversal _ r := fig1Traversal r
  conflicts i j :=
    if i ≠ j then {(.c, .c), (.d, .d)} else ∅
  separation _ _ r _ := fig1Traversal r
  horizon := 15
  scheduledArrival
    | ⟨0, _⟩ => 7
    | ⟨1, _⟩ => 9

/-- Unit-weight continuous delay cost $c_i(\delta) = \delta$ on Figure 1. -/
def fig1Cost : Fin 2 → ℤ → ℝ :=
  fun _ δ ↦ (δ : ℝ)

/-- Initial planned schedule in Figure 1(a) (`main.tex:259-280`):
Train 1 enters $(a, c, d)$ at $(0, 3, 7)$; Train 2 enters $(b, c, d)$ at $(0, 5, 9)$. -/
def fig1InitialSchedule : Fin 2 → Fig1Resource → ℤ
  | ⟨0, _⟩, .a => 0
  | ⟨0, _⟩, .c => 3
  | ⟨0, _⟩, .d => 7
  | ⟨0, _⟩, .b => 0
  | ⟨1, _⟩, .b => 0
  | ⟨1, _⟩, .c => 5
  | ⟨1, _⟩, .d => 9
  | ⟨1, _⟩, .a => 0

/-- Rescheduled conflict-free timetable in Figure 1(b) (`main.tex:310-332`):
Train 1 keeps $(0, 3, 7)$; Train 2 is delayed by $+2$ minutes on $c, d$ to $(0, 7, 11)$. -/
def fig1RescheduledSchedule : Fin 2 → Fig1Resource → ℤ
  | ⟨0, _⟩, .a => 0
  | ⟨0, _⟩, .c => 3
  | ⟨0, _⟩, .d => 7
  | ⟨0, _⟩, .b => 0
  | ⟨1, _⟩, .b => 0
  | ⟨1, _⟩, .c => 7
  | ⟨1, _⟩, .d => 11
  | ⟨1, _⟩, .a => 0

/-- The initial schedule of Figure 1(a) satisfies release times and path precedence. -/
theorem fig1InitialSchedule_pathSatisfied :
    fig1Instance.PathSatisfied fig1InitialSchedule where
  lb := by
    intro i r hr
    fin_cases i <;> rcases r with _ | _ | _ | _ <;>
      simp [fig1Instance, fig1InitialSchedule] at hr ⊢
  path := by
    intro i k hk
    fin_cases i
    · have hk' : k = 0 ∨ k = 1 := by simp [fig1Instance] at hk; omega
      rcases hk' with rfl | rfl <;>
        simp [fig1Instance, fig1InitialSchedule, fig1Traversal]
    · have hk' : k = 0 ∨ k = 1 := by simp [fig1Instance] at hk; omega
      rcases hk' with rfl | rfl <;>
        simp [fig1Instance, fig1InitialSchedule, fig1Traversal]

/-- The initial schedule of Figure 1(a) violates equation (3) on shared segment `c` (overlap
$[5, 7]$) and on shared segment `d` (overlap $[9, 10]$), hence is infeasible (`main.tex:348`). -/
theorem fig1InitialSchedule_not_feasible :
    ¬fig1Instance.IsFeasible fig1InitialSchedule := by
  intro hfeas
  have hc := hfeas.conflict 0 1 .c .c (by simp [fig1Instance])
  simp [fig1Instance, fig1InitialSchedule, fig1Traversal] at hc

/-- Delaying Train 2 by 2 minutes removes both conflicts and yields a feasible schedule for
Figure 1(b) (`main.tex:349-350`). -/
theorem fig1RescheduledSchedule_feasible :
    fig1Instance.IsFeasible fig1RescheduledSchedule where
  lb := by
    intro i r hr
    fin_cases i <;> rcases r with _ | _ | _ | _ <;>
      simp [fig1Instance, fig1RescheduledSchedule] at hr ⊢
  path := by
    intro i k hk
    fin_cases i
    · have hk' : k = 0 ∨ k = 1 := by simp [fig1Instance] at hk; omega
      rcases hk' with rfl | rfl <;>
        simp [fig1Instance, fig1RescheduledSchedule, fig1Traversal]
    · have hk' : k = 0 ∨ k = 1 := by simp [fig1Instance] at hk; omega
      rcases hk' with rfl | rfl <;>
        simp [fig1Instance, fig1RescheduledSchedule, fig1Traversal]
  horizon_le := by
    intro i r hr
    fin_cases i <;> rcases r with _ | _ | _ | _ <;>
      simp [fig1Instance, fig1RescheduledSchedule] at hr ⊢
  conflict := by
    intro i j r q hconf
    fin_cases i <;> fin_cases j
    · simp [fig1Instance] at hconf
    · have hconf' : (r = .c ∧ q = .c) ∨ (r = .d ∧ q = .d) := by
        simpa [fig1Instance] using hconf
      rcases hconf' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · have hconf' : (r = .c ∧ q = .c) ∨ (r = .d ∧ q = .d) := by
        simpa [fig1Instance] using hconf
      rcases hconf' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · simp [fig1Instance] at hconf

/-- Effective earliest times computed by precedence propagation on Figure 1. -/
theorem fig1_effectiveEarliest_values :
    fig1Instance.effectiveEarliest 0 .a = 0 ∧
    fig1Instance.effectiveEarliest 0 .c = 3 ∧
    fig1Instance.effectiveEarliest 0 .d = 7 ∧
    fig1Instance.effectiveEarliest 1 .b = 0 ∧
    fig1Instance.effectiveEarliest 1 .c = 5 ∧
    fig1Instance.effectiveEarliest 1 .d = 9 := by
  have h0a : fig1Instance.effectiveEarliest 0 .a = 0 :=
    fig1Instance.effectiveEarliest_base 0
  have h0c : fig1Instance.effectiveEarliest 0 .c = 3 := by
    have h : fig1Instance.effectiveEarliest 0 .c =
        max 0 (fig1Instance.effectiveEarliest 0 .a + 3) :=
      fig1Instance.effectiveEarliest_succ 0 0 (by decide)
    rw [h0a] at h
    exact h
  have h0d : fig1Instance.effectiveEarliest 0 .d = 7 := by
    have h : fig1Instance.effectiveEarliest 0 .d =
        max 0 (fig1Instance.effectiveEarliest 0 .c + 4) :=
      fig1Instance.effectiveEarliest_succ 0 1 (by decide)
    rw [h0c] at h
    exact h
  have h1b : fig1Instance.effectiveEarliest 1 .b = 0 :=
    fig1Instance.effectiveEarliest_base 1
  have h1c : fig1Instance.effectiveEarliest 1 .c = 5 := by
    have h : fig1Instance.effectiveEarliest 1 .c =
        max 0 (fig1Instance.effectiveEarliest 1 .b + 5) :=
      fig1Instance.effectiveEarliest_succ 1 0 (by decide)
    rw [h1b] at h
    exact h
  have h1d : fig1Instance.effectiveEarliest 1 .d = 9 := by
    have h : fig1Instance.effectiveEarliest 1 .d =
        max 0 (fig1Instance.effectiveEarliest 1 .c + 4) :=
      fig1Instance.effectiveEarliest_succ 1 1 (by decide)
    rw [h1c] at h
    exact h
  exact ⟨h0a, h0c, h0d, h1b, h1c, h1d⟩

/-- Total continuous delay cost of Figure 1(b)'s rescheduled timetable is `2`. -/
theorem fig1RescheduledSchedule_totalCost :
    fig1Instance.totalCost fig1Cost fig1RescheduledSchedule = 2 := by
  rw [TRPInstance.totalCost_eq_sum, Fin.sum_univ_two]
  have hdest0 : fig1Instance.destination 0 = .d := by
    rw [fig1Instance.destination_eq_getElem]; rfl
  have hdest1 : fig1Instance.destination 1 = .d := by
    rw [fig1Instance.destination_eq_getElem]; rfl
  have hd0 : fig1Instance.delay fig1RescheduledSchedule 0 = 0 := by
    apply fig1Instance.delay_eq_zero_of_le
    rw [hdest0]; decide
  have hd1 : fig1Instance.delay fig1RescheduledSchedule 1 = 2 := by
    rw [fig1Instance.delay_eq_sub_of_le (by rw [hdest1]; decide), hdest1]
    rfl
  rw [hd0, hd1]
  norm_num [fig1Cost]

/-- Concrete restricted MaxSAT-DDD configuration for Figure 1 using tightened precedence grids,
valid path cuts, and the resource-capacity clique on segment `c` at `τ = 6`. -/
def fig1DDDConfig : DDDConfig (Fin 2) Fig1Resource where
  trains := [0, 1]
  trains_nodup := by decide
  trains_complete := by
    intro i
    fin_cases i <;> simp
  grid
    | ⟨0, _⟩, .a => ⟨[0], by decide, by decide⟩
    | ⟨0, _⟩, .c => ⟨[3, 7], by decide, by decide⟩
    | ⟨0, _⟩, .d => ⟨[7, 11], by decide, by decide⟩
    | ⟨0, _⟩, .b => ⟨[0], by decide, by decide⟩
    | ⟨1, _⟩, .b => ⟨[0], by decide, by decide⟩
    | ⟨1, _⟩, .c => ⟨[5, 7], by decide, by decide⟩
    | ⟨1, _⟩, .d => ⟨[9, 11], by decide, by decide⟩
    | ⟨1, _⟩, .a => ⟨[0], by decide, by decide⟩
  delayGrid
    | ⟨0, _⟩ => ⟨[0, 4], by decide, by decide, by decide⟩
    | ⟨1, _⟩ => ⟨[0, 2], by decide, by decide, by decide⟩
  pathCuts :=
    [ { train := 0, step := 1, timeFrom := 3, timeTo := 7 },
      { train := 1, step := 1, timeFrom := 5, timeTo := 7 },
      { train := 0, step := 1, timeFrom := 7, timeTo := 11 },
      { train := 1, step := 1, timeFrom := 7, timeTo := 11 } ]
  cliques :=
    [ { time := 6
        ops := [{ train := 0, entryRes := .c, succRes := .d },
                { train := 1, entryRes := .c, succRes := .d }] } ]

/-- `fig1DDDConfig` is unconditionally valid for `fig1Instance`. -/
theorem fig1DDDConfig_isValid : fig1DDDConfig.IsValid fig1Instance where
  grid_min_le := by
    obtain ⟨h0a, h0c, h0d, h1b, h1c, h1d⟩ := fig1_effectiveEarliest_values
    intro i r hr
    fin_cases i <;> rcases r with _ | _ | _ | _ <;>
      simp only [fig1Instance, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hr
    · change (fig1DDDConfig.grid 0 .a).minPoint ≤ fig1Instance.effectiveEarliest 0 .a
      rw [h0a]; simp [fig1DDDConfig]
    · change (fig1DDDConfig.grid 0 .c).minPoint ≤ fig1Instance.effectiveEarliest 0 .c
      rw [h0c]; simp [fig1DDDConfig]
    · change (fig1DDDConfig.grid 0 .d).minPoint ≤ fig1Instance.effectiveEarliest 0 .d
      rw [h0d]; simp [fig1DDDConfig]
    · change (fig1DDDConfig.grid 1 .b).minPoint ≤ fig1Instance.effectiveEarliest 1 .b
      rw [h1b]; simp [fig1DDDConfig]
    · change (fig1DDDConfig.grid 1 .c).minPoint ≤ fig1Instance.effectiveEarliest 1 .c
      rw [h1c]; simp [fig1DDDConfig]
    · change (fig1DDDConfig.grid 1 .d).minPoint ≤ fig1Instance.effectiveEarliest 1 .d
      rw [h1d]; simp [fig1DDDConfig]
  pathCuts_valid := by
    intro cut hcut
    rw [PathCut.isValid_iff]
    simp only [fig1DDDConfig, List.mem_cons, List.not_mem_nil, or_false] at hcut
    rcases hcut with rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide⟩
  cliques_valid := by
    intro cl hcl
    rw [ResourceClique.isValid_iff]
    intro t ht
    simp only [fig1DDDConfig, List.mem_singleton] at hcl
    subst hcl
    rw [countP_le_one_iff_forall_lt]
    intro a b ha hb hab ⟨h1, h2⟩
    have ha0 : a = 0 := by simp at ha hb; omega
    have hb1 : b = 1 := by simp at ha hb; omega
    subst ha0 hb1
    simp only [List.getElem_cons_zero, List.getElem_cons_succ,
      ResourceClique.occupies_eq_true_iff] at h1 h2
    have h0c : 3 ≤ t 0 .c := by
      have h := fig1Instance.effectiveEarliest_le_of_isFeasible ht 0 (r := .c)
        (by simp [fig1Instance])
      rwa [fig1_effectiveEarliest_values.2.1] at h
    have h1c : 5 ≤ t 1 .c := by
      have h := fig1Instance.effectiveEarliest_le_of_isFeasible ht 1 (r := .c)
        (by simp [fig1Instance])
      rwa [fig1_effectiveEarliest_values.2.2.2.2.1] at h
    have hconf := ht.conflict 0 1 .c .c (by simp [fig1Instance])
    simp only [fig1Instance, fig1Traversal] at hconf
    omega

/-- End-to-end optimality certification of Figure 1(b) via `DDDConfig.ddd_optimality_certificate`:
`fig1RescheduledSchedule` (delay $+2$ on Train 2) is globally optimal among all feasible
schedules for `fig1Instance`, with optimal total delay cost `2`. -/
theorem fig1RescheduledSchedule_optimal_via_ddd :
    fig1Instance.IsOptimalSchedule fig1Cost fig1RescheduledSchedule := by
  have hmono : ∀ i, Monotone (fig1Cost i) := fun _ a b hab ↦ Int.cast_le.mpr hab
  have hzero : ∀ i, fig1Cost i 0 = 0 := fun _ ↦ by simp [fig1Cost]
  have hsound := fig1DDDConfig.baselineDDDModel_relaxation_sound fig1Instance fig1Cost
    fig1DDDConfig_isValid hmono hzero fig1RescheduledSchedule_feasible
  -- Step 1: Prove every hard-satisfying assignment of `baselineDDDModel` has penalty ≥ 2.
  have hlb_base : (fig1DDDConfig.baselineDDDModel fig1Instance fig1Cost).IsLowerBound 2 := by
    rw [WPMaxSAT.isLowerBound_iff]
    intro σ hσ
    obtain ⟨hlad, hcuts, hind, hamo⟩ := DDDConfig.baselineDDDModel_hard_decomp hσ
    have hlad0c : σ (DDDVar.ladder (0 : Fin 2) .c 3) = true := by
      simpa [fig1DDDConfig] using
        ladderClauses_minPoint_true (hlad 0 (by simp [fig1DDDConfig]) .c (by simp [fig1Instance]))
    have hlad1c : σ (DDDVar.ladder (1 : Fin 2) .c 5) = true := by
      simpa [fig1DDDConfig] using
        ladderClauses_minPoint_true (hlad 1 (by simp [fig1DDDConfig]) .c (by simp [fig1Instance]))
    have hcut0 : σ (DDDVar.ladder (0 : Fin 2) .d 7) = true :=
      PathCut.eval_toCNF_imp (by decide)
        (hcuts { train := 0, step := 1, timeFrom := 3, timeTo := 7 } (by simp [fig1DDDConfig]))
        hlad0c
    have hcut1 : σ (DDDVar.ladder (1 : Fin 2) .d 7) = true :=
      PathCut.eval_toCNF_imp (by decide)
        (hcuts { train := 1, step := 1, timeFrom := 5, timeTo := 7 } (by simp [fig1DDDConfig]))
        hlad1c
    have hcut0_11 : σ (DDDVar.ladder (0 : Fin 2) .c 7) = true →
        σ (DDDVar.ladder (0 : Fin 2) .d 11) = true := fun h7 ↦
      PathCut.eval_toCNF_imp (by decide)
        (hcuts { train := 0, step := 1, timeFrom := 7, timeTo := 11 } (by simp [fig1DDDConfig]))
        h7
    have hcut1_11 : σ (DDDVar.ladder (1 : Fin 2) .c 7) = true →
        σ (DDDVar.ladder (1 : Fin 2) .d 11) = true := fun h7 ↦
      PathCut.eval_toCNF_imp (by decide)
        (hcuts { train := 1, step := 1, timeFrom := 7, timeTo := 11 } (by simp [fig1DDDConfig]))
        h7
    have hind0 : σ (DDDVar.ladder (0 : Fin 2) .c 7) = false →
        σ (DDDVar.occInd 0 0) = true := by
      intro h7f
      have h0 := (eval_occIndClause_iff σ _ _ _).mp
        (hind ⟨0, by simp [fig1DDDConfig]⟩ ⟨0, by simp [fig1DDDConfig]⟩)
      exact h0 ⟨h7f, hcut0⟩
    have hind1 : σ (DDDVar.ladder (1 : Fin 2) .c 7) = false →
        σ (DDDVar.occInd 0 1) = true := by
      intro h7f
      have h1 := (eval_occIndClause_iff σ _ _ _).mp
        (hind ⟨0, by simp [fig1DDDConfig]⟩ ⟨1, by simp [fig1DDDConfig]⟩)
      exact h1 ⟨h7f, hcut1⟩
    have hor : σ (DDDVar.ladder (0 : Fin 2) .c 7) = true ∨
        σ (DDDVar.ladder (1 : Fin 2) .c 7) = true := by
      by_contra hneither
      push Not at hneither
      have hx0 := hind0 (by simpa using hneither.1)
      have hx1 := hind1 (by simpa using hneither.2)
      have hc0 := hamo ⟨0, by simp [fig1DDDConfig]⟩
      rw [ResourceClique.indVars_eq] at hc0
      change ([DDDVar.occInd 0 0, DDDVar.occInd 0 1]).countP σ ≤ 1 at hc0
      simp [hx0, hx1] at hc0
    -- Compute the soft-clause penalty: two soft unit clauses with weights 4 and 2.
    have hdest0 : fig1Instance.destination 0 = .d := by
      rw [fig1Instance.destination_eq_getElem]; rfl
    have hdest1 : fig1Instance.destination 1 = .d := by
      rw [fig1Instance.destination_eq_getElem]; rfl
    have hpen_eq : (fig1DDDConfig.baselineDDDModel fig1Instance fig1Cost).penalty σ =
        (if σ (DDDVar.ladder (0 : Fin 2) .d 11) = true then (4 : ℝ) else 0) +
        (if σ (DDDVar.ladder (1 : Fin 2) .d 11) = true then (2 : ℝ) else 0) := by
      rw [fig1DDDConfig.baselineDDDModel_penalty_eq_sum]
      simp only [fig1DDDConfig, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [trainSoftClauses_penalty_two, trainSoftClauses_penalty_two, hdest0, hdest1]
      simp only [fig1Instance, fig1Cost]
      norm_num
    rw [hpen_eq]
    rcases hor with h0 | h1
    · simp only [hcut0_11 h0, ↓reduceIte]
      split_ifs <;> linarith
    · simp only [hcut1_11 h1, ↓reduceIte]
      split_ifs <;> linarith
  -- Step 2: Lift optimality to `strengthenedDDDModel` at default threshold `θ = 6`.
  have hpen_resched : (fig1DDDConfig.baselineDDDModel fig1Instance fig1Cost).penalty
      (fig1DDDConfig.canonicalBaseAssign fig1RescheduledSchedule) = 2 := by
    apply le_antisymm
    · simpa [fig1RescheduledSchedule_totalCost] using hsound.2
    · exact (WPMaxSAT.isLowerBound_iff _ _).mp hlb_base _ hsound.1
  have hopt_base : (fig1DDDConfig.baselineDDDModel fig1Instance fig1Cost).IsOptimal
      (fig1DDDConfig.canonicalBaseAssign fig1RescheduledSchedule) := by
    rw [WPMaxSAT.isOptimal_iff]
    refine ⟨hsound.1, fun σ' hσ' ↦ ?_⟩
    rw [hpen_resched]
    exact (WPMaxSAT.isLowerBound_iff _ _).mp hlb_base σ' hσ'
  obtain ⟨τ, hopt_str, hpen_str⟩ :=
    (fig1DDDConfig.strengthenedDDDModel_optimal_iff_baseline fig1Instance fig1Cost 6).2
      _ hopt_base
  -- Step 3: Verify decoding recovers `fig1RescheduledSchedule` and invoke the DDD certificate.
  have hdec_eq : decodeSchedule ((Sum.elim (fig1DDDConfig.canonicalBaseAssign
      fig1RescheduledSchedule) τ) ∘ Sum.inl) fig1DDDConfig.grid = fig1RescheduledSchedule := by
    funext i r
    have hcomp :
        (Sum.elim (fig1DDDConfig.canonicalBaseAssign fig1RescheduledSchedule) τ ∘ Sum.inl) =
          fig1DDDConfig.canonicalBaseAssign fig1RescheduledSchedule := rfl
    rw [decodeSchedule_apply, hcomp]
    apply fig1DDDConfig.decodeTime_canonicalBaseAssign_eq_of_mem
    fin_cases i <;> rcases r with _ | _ | _ | _ <;>
      simp [fig1DDDConfig, fig1RescheduledSchedule]
  rw [← hdec_eq]
  refine fig1DDDConfig.ddd_optimality_certificate fig1Instance fig1Cost 6
    fig1DDDConfig_isValid hmono hzero hopt_str ?_ ?_
  · rw [hdec_eq]
    exact fig1RescheduledSchedule_feasible
  · rw [hdec_eq, fig1RescheduledSchedule_totalCost, hpen_str, hpen_resched]

/-! ### Example 2: Precedence Propagation Walkthrough (Figure 3, `main.tex:421-543`) -/

/-- The four-resource single-train TRP instance of Figure 3 (`main.tex:438-536`):
route $\langle r_1, r_2, r_3, r_4 \rangle$, local lower bounds $(0, 1, 2, 4)$,
and traversal times $(3, 2, 4, 3)$. -/
def fig3Instance : TRPInstance (Fin 1) (Fin 4) ℤ where
  route _ := [0, 1, 2, 3]
  route_ne_nil _ := by decide
  route_nodup _ := by decide
  earliest _
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 4
  traversal _
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 4
    | ⟨3, _⟩ => 3
  conflicts _ _ := ∅
  separation _ _ _ _ := 0
  horizon := 18
  scheduledArrival _ := 9

/-- Before precedence propagation, the local lower bounds of Figure 3(a) violate path
precedence (at $r_2$: $1 < 0 + 3 = 3$) (`main.tex:469-472`). -/
theorem fig3_initial_not_pathSatisfied :
    ¬fig3Instance.PathSatisfied fig3Instance.earliest := by
  intro hps
  have h := hps.path 0 0 (by decide)
  simp [fig3Instance] at h

/-- The linear-time forward pass `effectiveEarliestList` computes the exact propagated
earliest times `[0, 3, 5, 9]` of Figure 3(b) (`main.tex:531-535`). -/
theorem fig3_effectiveEarliestList_eq :
    effectiveEarliestList (fig3Instance.earliest 0) (fig3Instance.traversal 0)
      (fig3Instance.route 0) = [0, 3, 5, 9] := by
  simp [fig3Instance]

/-- Exact effective earliest times and tightening shifts (`+0, +2, +3, +5`) of Figure 3(b)
(`main.tex:494-535`). -/
theorem fig3_effectiveEarliest_values :
    fig3Instance.effectiveEarliest 0 0 = 0 ∧
    fig3Instance.effectiveEarliest 0 1 = 3 ∧
    fig3Instance.effectiveEarliest 0 2 = 5 ∧
    fig3Instance.effectiveEarliest 0 3 = 9 := by
  have h0 : fig3Instance.effectiveEarliest 0 0 = 0 :=
    fig3Instance.effectiveEarliest_base 0
  have h1 : fig3Instance.effectiveEarliest 0 1 = 3 := by
    have h : fig3Instance.effectiveEarliest 0 1 =
        max 1 (fig3Instance.effectiveEarliest 0 0 + 3) :=
      fig3Instance.effectiveEarliest_succ 0 0 (by decide)
    rw [h0] at h
    exact h
  have h2 : fig3Instance.effectiveEarliest 0 2 = 5 := by
    have h : fig3Instance.effectiveEarliest 0 2 =
        max 2 (fig3Instance.effectiveEarliest 0 1 + 2) :=
      fig3Instance.effectiveEarliest_succ 0 1 (by decide)
    rw [h1] at h
    exact h
  have h3 : fig3Instance.effectiveEarliest 0 3 = 9 := by
    have h : fig3Instance.effectiveEarliest 0 3 =
        max 4 (fig3Instance.effectiveEarliest 0 2 + 4) :=
      fig3Instance.effectiveEarliest_succ 0 2 (by decide)
    rw [h2] at h
    exact h
  exact ⟨h0, h1, h2, h3⟩

/-! ### Example 3: Six-Train Bottleneck Witness (Sequential-Counter Branch, $n = 6$) -/

/-- Resources of the 6-train bottleneck witness: each train `i : Fin 6` has an entry block
`entry i`, traverses a shared bottleneck resource `bottleneck`, and clears into `exit i`. -/
inductive SixTrainResource where
  | entry (i : Fin 6)
  | bottleneck
  | exit (i : Fin 6)
  deriving DecidableEq

/-- A non-degenerate 6-train TRP instance with shared bottleneck resource and safety separation
`4`, hitting the Sinz sequential-counter crossing point ($n = 6 \ge \theta = 6$). -/
def sixTrainInstance : TRPInstance (Fin 6) SixTrainResource ℤ where
  route i := [.entry i, .bottleneck, .exit i]
  route_ne_nil _ := List.cons_ne_nil _ _
  route_nodup _ := by simp
  earliest _
    | .entry _ => 0
    | .bottleneck => 1
    | .exit _ => 2
  traversal _
    | .entry _ => 4
    | .bottleneck => 4
    | .exit _ => 2
  conflicts i j := if i ≠ j then {(.bottleneck, .bottleneck)} else ∅
  separation _ _ _ _ := 4
  horizon := 30
  scheduledArrival _ := 8

/-- Concrete feasible schedule for the 6-train bottleneck instance: train `i` enters the
bottleneck at time `4 + 4 * i` and exits at `8 + 4 * i`. -/
def sixTrainSchedule : Fin 6 → SixTrainResource → ℤ
  | _, .entry _ => 0
  | i, .bottleneck => 4 + 4 * (i.1 : ℤ)
  | i, .exit _ => 8 + 4 * (i.1 : ℤ)

/-- `sixTrainSchedule` is feasible for `sixTrainInstance`. -/
theorem sixTrainSchedule_feasible : sixTrainInstance.IsFeasible sixTrainSchedule where
  lb := by
    intro i r hr
    simp only [sixTrainInstance, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [sixTrainInstance, sixTrainSchedule] <;> omega
  path := by
    intro i k hk
    have hk' : k = 0 ∨ k = 1 := by simp [sixTrainInstance] at hk; omega
    rcases hk' with rfl | rfl
    · simp [sixTrainInstance, sixTrainSchedule]
    · simp [sixTrainInstance, sixTrainSchedule]; omega
  horizon_le := by
    intro i r hr
    simp only [sixTrainInstance, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp [sixTrainInstance, sixTrainSchedule] <;> omega
  conflict := by
    intro i j r q hconf
    simp only [sixTrainInstance] at hconf
    split_ifs at hconf with hne
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hconf
      rcases hconf with ⟨rfl, rfl⟩
      simp only [sixTrainInstance, sixTrainSchedule]
      have hneval : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
      omega
    · simp at hconf

/-- Precedence propagation tightens the bottleneck lower bound from `1` to `4` and exit lower
bound from `2` to `8` for all 6 trains. -/
theorem sixTrain_effectiveEarliest (i : Fin 6) :
    sixTrainInstance.effectiveEarliest i (.entry i) = 0 ∧
    sixTrainInstance.effectiveEarliest i .bottleneck = 4 ∧
    sixTrainInstance.effectiveEarliest i (.exit i) = 8 := by
  have he : sixTrainInstance.effectiveEarliest i (.entry i) = 0 :=
    sixTrainInstance.effectiveEarliest_base i
  have hb : sixTrainInstance.effectiveEarliest i .bottleneck = 4 := by
    have h : sixTrainInstance.effectiveEarliest i .bottleneck =
        max 1 (sixTrainInstance.effectiveEarliest i (.entry i) + 4) :=
      sixTrainInstance.effectiveEarliest_succ i 0 (by simp [sixTrainInstance])
    rw [he] at h
    exact h
  have hx : sixTrainInstance.effectiveEarliest i (.exit i) = 8 := by
    have h : sixTrainInstance.effectiveEarliest i (.exit i) =
        max 2 (sixTrainInstance.effectiveEarliest i .bottleneck + 4) :=
      sixTrainInstance.effectiveEarliest_succ i 1 (by simp [sixTrainInstance])
    rw [hb] at h
    exact h
  exact ⟨he, hb, hx⟩

/-- Concrete MaxSAT-DDD configuration for `sixTrainInstance` containing a size-6 bottleneck
occupation clique at refined time `τ = 6`. -/
def sixTrainDDDConfig : DDDConfig (Fin 6) SixTrainResource where
  trains := List.finRange 6
  trains_nodup := List.nodup_finRange 6
  trains_complete := List.mem_finRange
  grid _
    | .entry _ => ⟨[0], by decide, by decide⟩
    | .bottleneck => ⟨[4, 8, 12, 16, 20, 24], by decide, by decide⟩
    | .exit _ => ⟨[8, 12, 16, 20, 24, 28], by decide, by decide⟩
  delayGrid _ := ⟨[0, 4, 8, 12, 16, 20], by decide, by decide, by decide⟩
  pathCuts :=
    (List.finRange 6).map fun i ↦
      { train := i, step := 1, timeFrom := 4, timeTo := 8 }
  cliques :=
    [ { time := 6
        ops := (List.finRange 6).map fun i ↦
          { train := i, entryRes := .bottleneck, succRes := .exit i } } ]

/-- `sixTrainDDDConfig` is unconditionally valid for `sixTrainInstance`, including the size-6
resource-capacity clique at `τ = 6`. -/
theorem sixTrainDDDConfig_isValid : sixTrainDDDConfig.IsValid sixTrainInstance where
  grid_min_le := by
    intro i r hr
    obtain ⟨he, hb, hx⟩ := sixTrain_effectiveEarliest i
    simp only [sixTrainInstance, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simp [sixTrainDDDConfig, he]
    · simp [sixTrainDDDConfig, hb]
    · simp [sixTrainDDDConfig, hx]
  pathCuts_valid := by
    intro cut hcut
    rw [PathCut.isValid_iff]
    simp only [sixTrainDDDConfig, List.mem_map] at hcut
    obtain ⟨i, _, rfl⟩ := hcut
    exact ⟨by simp [sixTrainInstance], by simp [sixTrainInstance]⟩
  cliques_valid := by
    intro cl hcl
    rw [ResourceClique.isValid_iff]
    intro t ht
    simp only [sixTrainDDDConfig, List.mem_singleton] at hcl
    subst hcl
    rw [countP_le_one_iff_forall_lt]
    intro a b ha hb hab ⟨h1, h2⟩
    have ha6 : a < 6 := by simpa using ha
    have hb6 : b < 6 := by simpa using hb
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk,
      ResourceClique.occupies_eq_true_iff] at h1 h2
    have hta : 4 ≤ t ⟨a, ha6⟩ .bottleneck := by
      have h := sixTrainInstance.effectiveEarliest_le_of_isFeasible ht ⟨a, ha6⟩
        (r := .bottleneck) (by simp [sixTrainInstance])
      rwa [(sixTrain_effectiveEarliest ⟨a, ha6⟩).2.1] at h
    have htb : 4 ≤ t ⟨b, hb6⟩ .bottleneck := by
      have h := sixTrainInstance.effectiveEarliest_le_of_isFeasible ht ⟨b, hb6⟩
        (r := .bottleneck) (by simp [sixTrainInstance])
      rwa [(sixTrain_effectiveEarliest ⟨b, hb6⟩).2.1] at h
    have hne : (⟨a, ha6⟩ : Fin 6) ≠ ⟨b, hb6⟩ := by
      intro heq
      have : a = b := congrArg Fin.val heq
      omega
    have hconf := ht.conflict ⟨a, ha6⟩ ⟨b, hb6⟩ .bottleneck .bottleneck
      (by simp [sixTrainInstance, hne])
    simp only [sixTrainInstance] at hconf
    omega

/-- Unconditional joint non-vacuity of the strengthened MaxSAT-DDD model on a non-degenerate
6-train TRP instance with a size-6 sequential-counter clique (`θ = 6`):
1. `sixTrainSchedule` is feasible for `sixTrainInstance` and `sixTrainDDDConfig` is valid;
2. the strengthened model at `θ = 6` has strictly fewer hard clauses than the pairwise baseline
   (saving $15 - 14 = 1$ clause on the size-6 clique);
3. the strengthened model admits an optimal assignment whose penalty is a valid global lower
   bound bounded above by `sixTrainSchedule`'s total cost. -/
theorem sixTrain_joint_nonvacuity :
    let cost : Fin 6 → ℤ → ℝ := fun _ δ ↦ (δ : ℝ)
    sixTrainInstance.IsFeasible sixTrainSchedule ∧
    sixTrainDDDConfig.IsValid sixTrainInstance ∧
    (sixTrainDDDConfig.strengthenedDDDModel sixTrainInstance cost 6).hard.length <
      (sixTrainDDDConfig.baselineDDDModel sixTrainInstance cost).hard.length ∧
    ∃ α, (sixTrainDDDConfig.strengthenedDDDModel sixTrainInstance cost 6).IsOptimal α ∧
      (sixTrainDDDConfig.strengthenedDDDModel sixTrainInstance cost 6).penalty α ≤
        sixTrainInstance.totalCost cost sixTrainSchedule := by
  intro cost
  have hmono : ∀ i, Monotone (cost i) := fun _ a b hab ↦ Int.cast_le.mpr hab
  have hzero : ∀ i, cost i 0 = 0 := fun _ ↦ by simp [cost]
  have hlt := sixTrainDDDConfig.strengthenedDDDModel_hard_length_lt_baseline sixTrainInstance cost
    ⟨{ time := 6
       ops := (List.finRange 6).map fun i ↦
         { train := i, entryRes := .bottleneck, succRes := .exit i } },
     by simp [sixTrainDDDConfig], by simp⟩
  obtain ⟨α₀, hα₀, hpen₀⟩ := sixTrainDDDConfig.strengthenedDDDModel_relaxation_sound
    sixTrainInstance cost 6 sixTrainDDDConfig_isValid hmono hzero sixTrainSchedule_feasible
  obtain ⟨αstar, hopt⟩ := WPMaxSAT.exists_isOptimal_of_satisfiable _ ⟨α₀, hα₀⟩
  refine ⟨sixTrainSchedule_feasible, sixTrainDDDConfig_isValid, hlt, αstar, hopt, ?_⟩
  exact le_trans (hopt.le_penalty hα₀) hpen₀

end Papers.arxiv_2606_16814
