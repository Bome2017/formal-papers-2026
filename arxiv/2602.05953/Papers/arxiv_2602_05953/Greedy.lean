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

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2602_05953.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Greedy Baselines and the Oscillation Trap on Discrete Grids

This module formalizes Section 4 (`Greedy Baselines on Grids`, `main.tex:230-281`) of
`arXiv:2602.05953`:

- **Nearest-Available Greedy** (`subsec:na-greedy`, `main.tex:235-243`, defined in `Defs.lean`).
- **Randomized Greedy** (`subsec:rg`, `main.tex:245-252`): uniform random tie-breaking among
  the nearest available facilities via `Cslib.Probability.PMF.uniformOfFinset`, together with
  multi-step execution `runRandomizedGreedy` and exact oblivious-adversary expected cost
  `expectedAssignmentCost`.
- **The Oscillation Trap** (`subsec:oscillation`, `main.tex:254-277`): for two unit-capacity
  facilities `fL, fR` at even Manhattan distance `2 * m` (`m ≥ 1`), an equidistant first request
  `r₁` (`d(r₁, fL) = d(r₁, fR) = m`), and a second request `r₂ = fL`:
  - `optCost = m`.
  - Nearest-Available Greedy (tie-breaking toward `fL`) is forced to jump cross-distance `2 * m`
    on `r₂`, paying `3 * m = 3 * optCost`.
  - Randomized Greedy assigns `r₁ ↦ fL` with probability `1/2` (forcing the cross-distance jump
    `2 * m` and total cost `3 * m`) and `r₁ ↦ fR` with probability `1/2` (total cost `m`),
    yielding exact oblivious-adversary expected cost `2 * m = 2 * optCost`.
  - Realization at grid-diameter scale `D = (r - 1) + (c - 1)` (`main.tex:273-276`) and an
    unconditional non-degenerate witness on a `5 × 5` grid.
-/

public section

namespace Papers.arxiv_2602_05953

namespace OFAInstance

variable {r c k : ℕ}

/-! ### Randomized Greedy (`subsec:rg`, `main.tex:245-252`) -/

/-- Single-step distribution of Randomized Greedy: uniform random choice over the nearest
available facilities (`main.tex:250`), using `Cslib.Probability.PMF.uniformOfFinset`. -/
noncomputable def randomizedGreedyStep (inst : OFAInstance r c k)
    (u : Fin r × Fin c) (rem : Fin k → ℕ) (hne : (availableFacilities rem).Nonempty) :
    PMF (Fin k) :=
  Cslib.Probability.PMF.uniformOfFinset (inst.nearestAvailableMinimizers u rem)
    (inst.nearestAvailableMinimizers_nonempty u hne)

/-- Multi-step execution of Randomized Greedy from remaining capacity profile `rem` on a fixed
oblivious request sequence `σ`, returning a `PMF` over assignments `Fin n → Fin k`
(`main.tex:245-252`). -/
noncomputable def runRandomizedGreedyFrom (inst : OFAInstance r c k) :
    ∀ {n : ℕ} (rem : Fin k → ℕ), n ≤ ∑ f : Fin k, rem f →
      (Fin n → Fin r × Fin c) → PMF (Fin n → Fin k)
  | 0, _, _, _ => PMF.pure Fin.elim0
  | n + 1, rem, hfeas, σ =>
    have hpos : 0 < ∑ f : Fin k, rem f := by omega
    let hne := availableFacilities_nonempty_of_sum_pos hpos
    (inst.randomizedGreedyStep (σ 0) rem hne).bind fun f₀ =>
      if hf₀ : 0 < rem f₀ then
        have hfeas' : n ≤ ∑ f : Fin k, decCap rem f₀ f := by
          have hs := sum_decCap hf₀
          omega
        (inst.runRandomizedGreedyFrom (decCap rem f₀) hfeas' (fun t => σ t.succ)).map
          (Fin.cons (α := fun _ => Fin k) f₀)
      else
        -- Unreachable on the support of `randomizedGreedyStep`.
        PMF.pure (fun _ => f₀)

/-- Distribution of assignments produced by Randomized Greedy on OFA instance `inst` and
request sequence `σ` (`main.tex:245-252`). -/
noncomputable def runRandomizedGreedy (inst : OFAInstance r c k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c) :
    PMF (Fin n → Fin k) :=
  inst.runRandomizedGreedyFrom inst.cap hfeas σ

/-- Every assignment in the support of `runRandomizedGreedyFrom` is capacity-feasible. -/
theorem mem_support_runRandomizedGreedyFrom_feasible (inst : OFAInstance r c k) :
    ∀ {n : ℕ} (rem : Fin k → ℕ) (hfeas : n ≤ ∑ f : Fin k, rem f)
      (σ : Fin n → Fin r × Fin c) {φ : Fin n → Fin k},
      φ ∈ (inst.runRandomizedGreedyFrom rem hfeas σ).support →
      IsFeasibleForCap rem φ
  | 0, _, _, _, _, _ =>
    (isFeasibleForCap_iff).mpr fun f => by rw [assignCount_eq_card_filter]; simp
  | n + 1, rem, hfeas, σ, φ, hmem => by
    rw [runRandomizedGreedyFrom, PMF.mem_support_bind_iff] at hmem
    obtain ⟨f₀, hf₀_supp, htail⟩ := hmem
    have hf₀_min : f₀ ∈ inst.nearestAvailableMinimizers (σ 0) rem :=
      (Cslib.Probability.PMF.mem_support_uniformOfFinset_iff _ f₀).mp hf₀_supp
    have hf₀ : 0 < rem f₀ := (inst.mem_nearestAvailableMinimizers.mp hf₀_min).1
    simp only [hf₀, ↓reduceDIte, PMF.mem_support_map_iff] at htail
    obtain ⟨φ', hφ'_supp, rfl⟩ := htail
    have hfeas' : n ≤ ∑ f : Fin k, decCap rem f₀ f := by
      have hs := sum_decCap hf₀
      omega
    have hφ'_feas := inst.mem_support_runRandomizedGreedyFrom_feasible (decCap rem f₀)
      hfeas' (fun t => σ t.succ) hφ'_supp
    rw [isFeasibleForCap_iff] at hφ'_feas ⊢
    intro f
    rw [assignCount_cons_eq]
    have hbd := hφ'_feas f
    by_cases hff : f = f₀
    · subst hff
      rw [decCap_self] at hbd
      simp only [↓reduceIte]
      omega
    · rw [decCap_of_ne hff] at hbd
      simp only [Ne.symm hff, ↓reduceIte, zero_add]
      exact hbd

/-- Every assignment in the support of `runRandomizedGreedy` is feasible for `inst`. -/
theorem mem_support_runRandomizedGreedy_feasible (inst : OFAInstance r c k) {n : ℕ}
    (hfeas : n ≤ ∑ f : Fin k, inst.cap f) (σ : Fin n → Fin r × Fin c) {φ : Fin n → Fin k}
    (hmem : φ ∈ (inst.runRandomizedGreedy hfeas σ).support) :
    inst.IsFeasibleAssignment φ :=
  (inst.isFeasibleAssignment_iff_isFeasibleForCap).mpr
    (inst.mem_support_runRandomizedGreedyFrom_feasible inst.cap hfeas σ hmem)

/-- Exact expected cost `𝔼[ALG(σ)]` of a randomized assignment distribution
`μ : PMF (Fin n → Fin k)` on a finite grid OFA instance (`main.tex:153`). -/
noncomputable def expectedAssignmentCost (inst : OFAInstance r c k) {n : ℕ}
    (σ : Fin n → Fin r × Fin c) (μ : PMF (Fin n → Fin k)) : ℝ :=
  ∑ φ : Fin n → Fin k, (μ φ).toReal * (inst.assignmentCost σ φ : ℝ)

/-! ### The Oscillation Trap (`subsec:oscillation`, `main.tex:254-277`) -/

/-- Two-facility unit-capacity OFA instance with `F(L) = fL` and `F(R) = fR`
(`main.tex:260`). -/
def twoFacilityUnitInstance {r c : ℕ} (fL fR : Fin r × Fin c) : OFAInstance r c 2 where
  loc := ![fL, fR]
  cap := ![1, 1]

/-- Feasibility bound `2 ≤ ∑ f, cap f` for `twoFacilityUnitInstance fL fR`. -/
theorem twoFacilityUnitInstance_feas {r c : ℕ} (fL fR : Fin r × Fin c) :
    2 ≤ ∑ f : Fin 2, (twoFacilityUnitInstance fL fR).cap f := by
  simp [twoFacilityUnitInstance, Fin.sum_univ_two]

/-- **Oscillation Trap — Offline Optimum** (`main.tex:259-277`): for two unit-capacity facilities
`fL, fR` at distance `2 * m` and request sequence `σ = (r₁, fL)` with `r₁` equidistant at
distance `m` from both facilities, the offline optimal cost is `OPT(σ) = m` (achieved by
assigning `r₁ ↦ fR` and `r₂ = fL ↦ fL`). -/
theorem oscillationTrap_optCost {r c m : ℕ} (fL fR r₁ : Fin r × Fin c)
    (hdL : manhattanDist r₁ fL = m) (hdR : manhattanDist r₁ fR = m) :
    (twoFacilityUnitInstance fL fR).optCost ![r₁, fL] = m := by
  let φOpt : Fin 2 → Fin 2 := ![1, 0]
  have hfeas : (twoFacilityUnitInstance fL fR).IsFeasibleAssignment φOpt := by
    rw [isFeasibleAssignment_iff]
    intro f
    rw [assignCount_eq_card_filter]
    match f with
    | 0 => simp only [twoFacilityUnitInstance, Matrix.cons_val_zero]; decide
    | 1 => simp only [twoFacilityUnitInstance, Matrix.cons_val_one, Matrix.cons_val_zero]; decide
  have hcost : (twoFacilityUnitInstance fL fR).assignmentCost ![r₁, fL] φOpt = m := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_two]
    simp [twoFacilityUnitInstance, φOpt, hdR]
  have hmin : ∀ ψ : Fin 2 → Fin 2, (twoFacilityUnitInstance fL fR).IsFeasibleAssignment ψ →
      m ≤ (twoFacilityUnitInstance fL fR).assignmentCost ![r₁, fL] ψ := by
    intro ψ _
    rw [assignmentCost_eq_sum, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, twoFacilityUnitInstance]
    match ψ 0 with
    | 0 =>
      simp only [Matrix.cons_val_zero, hdL]
      omega
    | 1 =>
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hdR]
      omega
  have his : (twoFacilityUnitInstance fL fR).IsOfflineOptimal ![r₁, fL] φOpt :=
    (isOfflineOptimal_iff _).mpr ⟨hfeas, fun ψ hψ => hcost ▸ hmin ψ hψ⟩
  rw [← (twoFacilityUnitInstance fL fR).assignmentCost_eq_optCost_of_isOfflineOptimal his, hcost]

/-- **Oscillation Trap — Nearest-Available Greedy** (`main.tex:259-277`): with deterministic
index tie-breaking (choosing `fL` on the tied first request `r₁`), Nearest-Available Greedy
exhausts `fL` on `r₁` (cost `m`) and is forced to pay the full cross-distance `d(fL, fR) = 2 * m`
on `r₂ = fL`, incurring total cost `3 * m = 3 * OPT(σ)`. -/
theorem oscillationTrap_nearestAvailable {r c m : ℕ} (fL fR r₁ : Fin r × Fin c)
    (hdL : manhattanDist r₁ fL = m) (hdR : manhattanDist r₁ fR = m)
    (hdLR : manhattanDist fL fR = 2 * m) :
    ((twoFacilityUnitInstance fL fR).runNearestAvailable (indexTieBreaker 2)
        (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]).1 = ![0, 1] ∧
      manhattanDist fL
        ((twoFacilityUnitInstance fL fR).loc
          (((twoFacilityUnitInstance fL fR).runNearestAvailable (indexTieBreaker 2)
            (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]).1 1)) = 2 * m ∧
      (twoFacilityUnitInstance fL fR).assignmentCost ![r₁, fL]
        (((twoFacilityUnitInstance fL fR).runNearestAvailable (indexTieBreaker 2)
          (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]).1) = 3 * m ∧
      (twoFacilityUnitInstance fL fR).assignmentCost ![r₁, fL]
        (((twoFacilityUnitInstance fL fR).runNearestAvailable (indexTieBreaker 2)
          (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]).1) =
        3 * (twoFacilityUnitInstance fL fR).optCost ![r₁, fL] := by
  have hmin0 : (twoFacilityUnitInstance fL fR).nearestAvailableMinimizers r₁
      (twoFacilityUnitInstance fL fR).cap = {0, 1} := by
    ext f
    rw [(twoFacilityUnitInstance fL fR).mem_nearestAvailableMinimizers]
    fin_cases f <;> simp [twoFacilityUnitInstance, hdL, hdR]
  have hstep0 :
      (twoFacilityUnitInstance fL fR).nearestAvailableStep (indexTieBreaker 2) r₁
          (twoFacilityUnitInstance fL fR).cap
          (availableFacilities_nonempty_of_sum_pos (by
            simp [twoFacilityUnitInstance, Fin.sum_univ_two])) = 0 := by
    rw [(twoFacilityUnitInstance fL fR).nearestAvailableStep_eq, indexTieBreaker_choose]
    simp [hmin0]
  have hrem1 : decCap (twoFacilityUnitInstance fL fR).cap 0 = ![0, 1] := by
    funext f
    match f with
    | 0 => rw [decCap_self]; rfl
    | 1 => rw [decCap_of_ne (by decide)]; rfl
  have hmin1 : (twoFacilityUnitInstance fL fR).nearestAvailableMinimizers fL
      (decCap (twoFacilityUnitInstance fL fR).cap 0) = {1} := by
    ext f
    rw [(twoFacilityUnitInstance fL fR).mem_nearestAvailableMinimizers, Finset.mem_singleton, hrem1]
    match f with
    | 0 => simp
    | 1 =>
      refine ⟨fun _ => rfl, fun _ => ⟨by decide, fun g hg => ?_⟩⟩
      match g with
      | 0 => simp at hg
      | 1 => exact le_rfl
  have hstep1 :
      (twoFacilityUnitInstance fL fR).nearestAvailableStep (indexTieBreaker 2) fL
          (decCap (twoFacilityUnitInstance fL fR).cap 0)
          (availableFacilities_nonempty_of_sum_pos
            (by rw [hrem1]; simp [Fin.sum_univ_two])) = 1 := by
    rw [(twoFacilityUnitInstance fL fR).nearestAvailableStep_eq, indexTieBreaker_choose]
    simp [hmin1]
  have hφ_eq :
      ((twoFacilityUnitInstance fL fR).runNearestAvailable (indexTieBreaker 2)
        (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]).1 = ![0, 1] := by
    funext t
    match t with
    | 0 =>
      rw [(twoFacilityUnitInstance fL fR).runNearestAvailable_eq, runOnlineRule_fst_zero]
      exact hstep0
    | 1 =>
      rw [(twoFacilityUnitInstance fL fR).runNearestAvailable_eq]
      change (runOnlineRule _ _ _ _ _).1 (0 : Fin 1).succ = 1
      rw [runOnlineRule_fst_succ]
      simp only [runOnlineRule_fst_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      simpa only [hstep0] using hstep1
  have hjump : manhattanDist fL
      ((twoFacilityUnitInstance fL fR).loc
        (((twoFacilityUnitInstance fL fR).runNearestAvailable (indexTieBreaker 2)
          (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]).1 1)) = 2 * m := by
    rw [hφ_eq]
    simpa [twoFacilityUnitInstance] using hdLR
  have hcost : (twoFacilityUnitInstance fL fR).assignmentCost ![r₁, fL]
      (((twoFacilityUnitInstance fL fR).runNearestAvailable (indexTieBreaker 2)
        (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]).1) = 3 * m := by
    rw [hφ_eq, assignmentCost_eq_sum, Fin.sum_univ_two]
    simp only [twoFacilityUnitInstance, Matrix.cons_val_zero, Matrix.cons_val_one, hdL, hdLR]
    omega
  have hopt := oscillationTrap_optCost fL fR r₁ hdL hdR
  exact ⟨hφ_eq, hjump, hcost, by omega⟩

/-- **Oscillation Trap — Randomized Greedy** (`main.tex:259-270`, `fig:rg-oscillation`):
against the fixed oblivious sequence `σ = (r₁, fL)` on two unit-capacity facilities at distance
`2 * m` with `r₁` equidistant at distance `m`:
- Randomized Greedy produces the jump assignment `![0, 1]` (paying the full cross-distance `2 * m`
  on `r₂` and total cost `3 * m`) with exact probability `1 / 2`;
- it produces the optimal assignment `![1, 0]` (total cost `m`) with exact probability `1 / 2`;
- its exact expected cost is `𝔼[RG(σ)] = 2 * m = 2 * OPT(σ)`. -/
theorem oscillationTrap_randomizedGreedy {r c m : ℕ} (fL fR r₁ : Fin r × Fin c)
    (hdL : manhattanDist r₁ fL = m) (hdR : manhattanDist r₁ fR = m)
    (hdLR : manhattanDist fL fR = 2 * m) :
    ((twoFacilityUnitInstance fL fR).runRandomizedGreedy
        (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]) ![0, 1] = (2 : ENNReal)⁻¹ ∧
      ((twoFacilityUnitInstance fL fR).runRandomizedGreedy
        (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]) ![1, 0] = (2 : ENNReal)⁻¹ ∧
      (twoFacilityUnitInstance fL fR).expectedAssignmentCost ![r₁, fL]
        ((twoFacilityUnitInstance fL fR).runRandomizedGreedy
          (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]) = 2 * (m : ℝ) ∧
      (twoFacilityUnitInstance fL fR).expectedAssignmentCost ![r₁, fL]
        ((twoFacilityUnitInstance fL fR).runRandomizedGreedy
          (twoFacilityUnitInstance_feas fL fR) ![r₁, fL]) =
        2 * ((twoFacilityUnitInstance fL fR).optCost ![r₁, fL] : ℝ) := by
  classical
  let inst := twoFacilityUnitInstance fL fR
  let σ : Fin 2 → Fin r × Fin c := ![r₁, fL]
  let hfeas := twoFacilityUnitInstance_feas fL fR
  let μ := inst.runRandomizedGreedy hfeas σ
  have hmin0 : inst.nearestAvailableMinimizers (σ 0) inst.cap = {0, 1} := by
    ext f
    rw [inst.mem_nearestAvailableMinimizers]
    fin_cases f <;> simp [inst, twoFacilityUnitInstance, σ, hdL, hdR]
  have hrem0 : decCap inst.cap 0 = ![0, 1] := by
    funext f
    match f with
    | 0 => rw [decCap_self]; rfl
    | 1 => rw [decCap_of_ne (by decide)]; rfl
  have hrem1 : decCap inst.cap 1 = ![1, 0] := by
    funext f
    match f with
    | 0 => rw [decCap_of_ne (by decide)]; rfl
    | 1 => rw [decCap_self]; rfl
  have hmin_after0 : inst.nearestAvailableMinimizers (σ 1) (decCap inst.cap 0) = {1} := by
    ext f
    rw [inst.mem_nearestAvailableMinimizers, Finset.mem_singleton, hrem0]
    fin_cases f
    · simp
    · refine ⟨fun _ => rfl, fun _ => ⟨by decide, fun g hg => ?_⟩⟩
      fin_cases g
      · simp at hg
      · exact le_rfl
  have hmin_after1 : inst.nearestAvailableMinimizers (σ 1) (decCap inst.cap 1) = {0} := by
    ext f
    rw [inst.mem_nearestAvailableMinimizers, Finset.mem_singleton, hrem1]
    fin_cases f
    · refine ⟨fun _ => rfl, fun _ => ⟨by decide, fun g hg => ?_⟩⟩
      fin_cases g
      · exact le_rfl
      · simp at hg
    · simp
  have hμ_apply : ∀ φ : Fin 2 → Fin 2,
      μ φ = if φ = ![0, 1] ∨ φ = ![1, 0] then (2 : ENNReal)⁻¹ else 0 := by
    intro φ
    change (inst.runRandomizedGreedyFrom inst.cap hfeas σ) φ = _
    rw [runRandomizedGreedyFrom, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    have hstep_val : ∀ a : Fin 2,
        inst.randomizedGreedyStep (σ 0) inst.cap
            (availableFacilities_nonempty_of_sum_pos (by
              simp [inst, twoFacilityUnitInstance, Fin.sum_univ_two])) a = (2 : ENNReal)⁻¹ := by
      intro a
      simp only [randomizedGreedyStep, Cslib.Probability.PMF.uniformOfFinset_apply, hmin0]
      fin_cases a <;> norm_num
    have h0pos : 0 < inst.cap 0 := by simp [inst, twoFacilityUnitInstance]
    have h1pos : 0 < inst.cap 1 := by simp [inst, twoFacilityUnitInstance]
    rw [hstep_val 0, hstep_val 1]
    simp only [h0pos, h1pos, ↓reduceDIte]
    have htail0 :
        ∀ (h' : 1 ≤ ∑ f : Fin 2, decCap inst.cap 0 f),
          ((inst.runRandomizedGreedyFrom (decCap inst.cap 0) h' (fun t => σ t.succ)).map
            (Fin.cons (α := fun _ => Fin 2) 0)) φ = if φ = ![0, 1] then 1 else 0 := by
      intro h'
      rw [PMF.map_apply, tsum_fintype]
      have h1val : ∀ ψ : Fin 1 → Fin 2,
          inst.runRandomizedGreedyFrom (decCap inst.cap 0) h' (fun t => σ t.succ) ψ =
            if ψ 0 = 1 then 1 else 0 := by
        intro ψ
        rw [runRandomizedGreedyFrom, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
        have hne0 : (availableFacilities (decCap inst.cap 0)).Nonempty :=
          availableFacilities_nonempty_of_sum_pos (by omega)
        have hs0 : inst.randomizedGreedyStep (σ 1) (decCap inst.cap 0) hne0 0 = 0 := by
          simp [randomizedGreedyStep, Cslib.Probability.PMF.uniformOfFinset_apply, hmin_after0]
        have hs1 : inst.randomizedGreedyStep (σ 1) (decCap inst.cap 0) hne0 1 = 1 := by
          simp [randomizedGreedyStep, Cslib.Probability.PMF.uniformOfFinset_apply, hmin_after0]
        have hpos1 : 0 < decCap inst.cap 0 1 := by rw [hrem0]; decide
        simp only [Fin.succ_zero_eq_one, hs0, zero_mul, hs1, one_mul, zero_add, hpos1, ↓reduceDIte,
          runRandomizedGreedyFrom, PMF.pure_map, PMF.pure_apply]
        by_cases hψ : ψ 0 = 1
        · have heqψ : ψ = Fin.cons (α := fun _ => Fin 2) 1 Fin.elim0 := by
            funext i; match i with | 0 => exact hψ
          simp [heqψ]
        · have hneψ : ψ ≠ Fin.cons (α := fun _ => Fin 2) 1 Fin.elim0 := by
            intro h; exact hψ (by rw [h]; rfl)
          simp [hneψ, hψ]
      let a₁ : Fin 1 → Fin 2 := ![1]
      rw [Finset.sum_eq_single a₁]
      · have hcons : Fin.cons (α := fun _ => Fin 2) 0 a₁ = ![0, 1] := by
          ext i; fin_cases i <;> rfl
        rw [hcons, h1val a₁]
        simp [a₁]
      · intro b _ hb
        have hb0 : b 0 ≠ 1 := by
          intro h; apply hb; funext i; match i with | 0 => exact h
        rw [h1val b]
        simp [hb0]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    have htail1 :
        ∀ (h' : 1 ≤ ∑ f : Fin 2, decCap inst.cap 1 f),
          ((inst.runRandomizedGreedyFrom (decCap inst.cap 1) h' (fun t => σ t.succ)).map
            (Fin.cons (α := fun _ => Fin 2) 1)) φ = if φ = ![1, 0] then 1 else 0 := by
      intro h'
      rw [PMF.map_apply, tsum_fintype]
      have h1val : ∀ ψ : Fin 1 → Fin 2,
          inst.runRandomizedGreedyFrom (decCap inst.cap 1) h' (fun t => σ t.succ) ψ =
            if ψ 0 = 0 then 1 else 0 := by
        intro ψ
        rw [runRandomizedGreedyFrom, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
        have hne1 : (availableFacilities (decCap inst.cap 1)).Nonempty :=
          availableFacilities_nonempty_of_sum_pos (by omega)
        have hs0 : inst.randomizedGreedyStep (σ 1) (decCap inst.cap 1) hne1 0 = 1 := by
          simp [randomizedGreedyStep, Cslib.Probability.PMF.uniformOfFinset_apply, hmin_after1]
        have hs1 : inst.randomizedGreedyStep (σ 1) (decCap inst.cap 1) hne1 1 = 0 := by
          simp [randomizedGreedyStep, Cslib.Probability.PMF.uniformOfFinset_apply, hmin_after1]
        have hpos0 : 0 < decCap inst.cap 1 0 := by rw [hrem1]; decide
        simp only [Fin.succ_zero_eq_one, hs0, one_mul, hs1, zero_mul, add_zero, hpos0, ↓reduceDIte,
          runRandomizedGreedyFrom, PMF.pure_map, PMF.pure_apply]
        by_cases hψ : ψ 0 = 0
        · have heqψ : ψ = Fin.cons (α := fun _ => Fin 2) 0 Fin.elim0 := by
            funext i; match i with | 0 => exact hψ
          simp [heqψ]
        · have hneψ : ψ ≠ Fin.cons (α := fun _ => Fin 2) 0 Fin.elim0 := by
            intro h; exact hψ (by rw [h]; rfl)
          simp [hneψ, hψ]
      let a₀ : Fin 1 → Fin 2 := ![0]
      rw [Finset.sum_eq_single a₀]
      · have hcons : Fin.cons (α := fun _ => Fin 2) 1 a₀ = ![1, 0] := by
          ext i; fin_cases i <;> rfl
        rw [hcons, h1val a₀]
        simp [a₀]
      · intro b _ hb
        have hb0 : b 0 ≠ 0 := by
          intro h; apply hb; funext i; match i with | 0 => exact h
        rw [h1val b]
        simp [hb0]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [htail0 _, htail1 _]
    have hne01 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := by
      intro h; have := congrFun h 0; simp at this
    by_cases h0 : φ = ![0, 1]
    · subst h0; simp [hne01]
    · by_cases h1 : φ = ![1, 0]
      · subst h1; simp [Ne.symm hne01]
      · simp [h0, h1]
  have hμ01 : μ ![0, 1] = (2 : ENNReal)⁻¹ := by simp [hμ_apply]
  have hμ10 : μ ![1, 0] = (2 : ENNReal)⁻¹ := by simp [hμ_apply]
  have hcost01 : inst.assignmentCost σ ![0, 1] = 3 * m := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_two]
    simp only [σ, inst, twoFacilityUnitInstance, Matrix.cons_val_zero, Matrix.cons_val_one, hdL,
      hdLR]
    omega
  have hcost10 : inst.assignmentCost σ ![1, 0] = m := by
    rw [assignmentCost_eq_sum, Fin.sum_univ_two]
    simp [σ, inst, twoFacilityUnitInstance, hdR]
  have hexp : inst.expectedAssignmentCost σ μ = 2 * (m : ℝ) := by
    rw [expectedAssignmentCost]
    have hne01 : (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 0] := by
      intro h; have := congrFun h 0; simp at this
    have hsub :
        ∑ φ : Fin 2 → Fin 2, (μ φ).toReal * (inst.assignmentCost σ φ : ℝ) =
          ∑ φ ∈ ({![0, 1], ![1, 0]} : Finset (Fin 2 → Fin 2)),
            (μ φ).toReal * (inst.assignmentCost σ φ : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro φ _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : μ φ = 0 := by simp [hμ_apply, hnot.1, hnot.2]
      simp [h0]
    rw [hsub, Finset.sum_pair hne01, hμ01, hμ10, hcost01, hcost10]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hopt : inst.optCost σ = m := oscillationTrap_optCost fL fR r₁ hdL hdR
  exact ⟨hμ01, hμ10, hexp, by rw [hexp, hopt]⟩

/-- Realization of the Oscillation Trap at grid-diameter scale (`main.tex:272-277`): on any
`r × c` grid (`1 ≤ r, c`) whose `L₁` diameter `D = (r - 1) + (c - 1)` is even (`D = 2 * m`),
opposite corners `(0, 0)` and `(r - 1, c - 1)` admit an equidistant midpoint vertex `r₁`
realizing the full grid-diameter jump `D = 2 * m`. -/
theorem oscillationTrap_exists_grid_diameter_midpoint {r c m : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c)
    (heven : (r - 1) + (c - 1) = 2 * m) :
    ∃ r₁ : Fin r × Fin c,
      manhattanDist ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin r × Fin c)
        (⟨r - 1, by omega⟩, ⟨c - 1, by omega⟩) = (gridGraph r c).diam ∧
      manhattanDist ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin r × Fin c)
        (⟨r - 1, by omega⟩, ⟨c - 1, by omega⟩) = 2 * m ∧
      manhattanDist r₁ (⟨0, by omega⟩, ⟨0, by omega⟩) = m ∧
      manhattanDist r₁ (⟨r - 1, by omega⟩, ⟨c - 1, by omega⟩) = m := by
  let x₁ : ℕ := min (r - 1) m
  let y₁ : ℕ := m - x₁
  refine ⟨(⟨x₁, by omega⟩, ⟨y₁, by omega⟩), ?_, ?_, ?_, ?_⟩
  · rw [gridGraph_diam_eq hr hc]
    simp [manhattanDist_eq_natDist_add, Nat.dist]
  · simp [manhattanDist_eq_natDist_add, Nat.dist, heven]
  · simp only [manhattanDist_eq_natDist_add, Nat.dist, x₁, y₁]
    omega
  · simp only [manhattanDist_eq_natDist_add, Nat.dist, x₁, y₁]
    omega

/-- Unconditional non-degenerate witness for the Oscillation Trap on a `5 × 5` grid (diameter
`D = 8`, `m = 4`), verifying both Nearest-Available Greedy (`cost = 12 = 3 * OPT`) and
Randomized Greedy (`𝔼[cost] = 8 = 2 * OPT`). -/
theorem oscillationTrap_nonvacuity :
    (gridGraph 5 5).diam = 8 ∧
      (twoFacilityUnitInstance ((0, 0) : Fin 5 × Fin 5) (4, 4)).optCost ![(2, 2), (0, 0)] = 4 ∧
      (twoFacilityUnitInstance ((0, 0) : Fin 5 × Fin 5) (4, 4)).assignmentCost ![(2, 2), (0, 0)]
        (((twoFacilityUnitInstance ((0, 0) : Fin 5 × Fin 5) (4, 4)).runNearestAvailable
          (indexTieBreaker 2) (twoFacilityUnitInstance_feas (0, 0) (4, 4)) ![(2, 2), (0, 0)]).1) =
        12 ∧
      (twoFacilityUnitInstance ((0, 0) : Fin 5 × Fin 5) (4, 4)).expectedAssignmentCost
        ![(2, 2), (0, 0)]
        ((twoFacilityUnitInstance ((0, 0) : Fin 5 × Fin 5) (4, 4)).runRandomizedGreedy
          (twoFacilityUnitInstance_feas (0, 0) (4, 4)) ![(2, 2), (0, 0)]) = 8 := by
  have hdL : manhattanDist ((2, 2) : Fin 5 × Fin 5) (0, 0) = 4 := by decide
  have hdR : manhattanDist ((2, 2) : Fin 5 × Fin 5) (4, 4) = 4 := by decide
  have hdLR : manhattanDist ((0, 0) : Fin 5 × Fin 5) (4, 4) = 2 * 4 := by decide
  refine ⟨by rw [gridGraph_diam_eq (by omega) (by omega)], ?_, ?_, ?_⟩
  · exact oscillationTrap_optCost (0, 0) (4, 4) (2, 2) hdL hdR
  · exact (oscillationTrap_nearestAvailable (0, 0) (4, 4) (2, 2) hdL hdR hdLR).2.2.1
  · have h := (oscillationTrap_randomizedGreedy (0, 0) (4, 4) (2, 2) hdL hdR hdLR).2.2.1
    rw [h]
    norm_num

end OFAInstance

end Papers.arxiv_2602_05953
