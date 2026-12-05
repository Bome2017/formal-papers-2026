module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Hoang, Zhengyi Wang, Leila Zerrouki,
   Daniel Delahaye, "Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework
   to Counter Regulation Cascading in Pre-tactical Air Traffic Flow Management",
   arXiv:2604.19641v1, https://arxiv.org/abs/2604.19641v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sequential Regulation Planning, FPFS Slot Allocation, and Delay Arbitration

Formalizes the pre-tactical Air Traffic Flow Management mathematical model, First-Planned-First-
Served (FPFS) FIFO slot allocation queue, Most Penalizing Regulation (MPR) versus sequential delay
arbitration, and network capacity-plus-delay objective functions from Hoang, Wang, Zerrouki, and
Delahaye, *Regulation Zero 2: A Flow-Centric Sequential Regulation Planning Framework to Counter
Regulation Cascading in Pre-tactical Air Traffic Flow Management* (`arXiv:2604.19641v1`), under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_19641.binWidth`, `Papers.arxiv_2604_19641.numTimeBins`,
  `Papers.arxiv_2604_19641.timeBinSet`, `Papers.arxiv_2604_19641.discreteInterval`,
  `Papers.arxiv_2604_19641.entryBin`, `Papers.arxiv_2604_19641.withinBinEntriesWithDelay`,
  `Papers.arxiv_2604_19641.rollingDemandWithDelay`, `Papers.arxiv_2604_19641.overload`,
  `Papers.arxiv_2604_19641.Hotspot`, `Papers.arxiv_2604_19641.IsHotspot`: discrete 15-minute
  time bins, rolling-hour entry demand, overload counts, and maximal contiguous hotspot segments.
- `Papers.arxiv_2604_19641.Regulation`, `Papers.arxiv_2604_19641.effectiveWindow`,
  `Papers.arxiv_2604_19641.RegulationPlan`, `Papers.arxiv_2604_19641.regulatedFlightSet`,
  `Papers.arxiv_2604_19641.orderedRegulatedFlights`, `Papers.arxiv_2604_19641.fifoSlotIndices`,
  `Papers.arxiv_2604_19641.fpfsSingleDelay`, `Papers.arxiv_2604_19641.fpfsSingleDelay_nonneg`,
  `Papers.arxiv_2604_19641.fpfs_postEntry_strictMono_on_regulated`,
  `Papers.arxiv_2604_19641.fpfs_rollingDemand_le_rate`: flow regulations, effective active
  windows, deterministic FPFS FIFO slot assignment, nonnegativity of concrete flight delays, order
  preservation, and rolling-hour entry-rate upper bounds.
- `Papers.arxiv_2604_19641.sequentialPlanDelay`, `Papers.arxiv_2604_19641.mprPlanDelay`,
  `Papers.arxiv_2604_19641.exists_figure3_mpr_vs_sequential_arbitration`,
  `Papers.arxiv_2604_19641.capObjective`, `Papers.arxiv_2604_19641.delayObjective`,
  `Papers.arxiv_2604_19641.planObjective`, `Papers.arxiv_2604_19641.weightedPlanObjective`,
  `Papers.arxiv_2604_19641.stepImprovement`,
  `Papers.arxiv_2604_19641.sum_stepImprovement_telescope`:
  sequential versus MPR batch delay arbitration (with explicit multi-regulation divergence witness)
  and network capacity-plus-delay objective functions with telescoping step improvements.

## Source correspondence

- Section 3.1.1: `binWidth`,
  `numTimeBins`, `timeBinSet`, `discreteInterval`, `entryBin`, `withinBinEntriesWithDelay`,
  `rollingDemandWithDelay`, `overload`, `Hotspot`, `IsHotspot`, `Regulation`, `effectiveWindow`,
  `RegulationPlan`.
- Section 3.1.2 and Section 1.2.2: `slotSpacing`, `slotAnchor`, `slotTime`, `regulatedFlightSet`,
  `orderedRegulatedFlights`, `fifoSlotIndices`, `fpfsSingleDelay`, `fpfsSingleDelay_nonneg`,
  `fpfs_postEntry_strictMono_on_regulated`, `fpfs_rollingDemand_le_rate`, `sequentialPlanDelay`,
  `mprPlanDelay`, `exists_figure3_mpr_vs_sequential_arbitration`.
- Section 3.1.3: `postEntryTime`,
  `capObjective`, `delayObjective`, `planObjective`, `weightedPlanObjective`, `stepImprovement`,
  `sum_stepImprovement_telescope`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19641

/-! ### Time Discretization, Entry Counts, Rolling Demand, and Hotspots -/

/-- Duration in minutes of one discrete planning bin ($\Delta = 15$ minutes). -/
noncomputable def binWidth : ℝ := 15

/-- Definitional unfolding of `binWidth`. -/
lemma binWidth_def : binWidth = 15 := by rfl

/-- The planning time-bin width is strictly positive. -/
lemma binWidth_pos : 0 < binWidth := by norm_num [binWidth]

/-- Number of consecutive 15-minute bins in a 24-hour planning day. -/
def numTimeBins : ℕ := 96

/-- Definitional unfolding of `numTimeBins`. -/
lemma numTimeBins_def : numTimeBins = 96 := by rfl

/-- Discrete set $\mathcal{T} = \{0, 1, \ldots, 95\}$ of daily planning time bins. -/
def timeBinSet : Finset ℤ := Finset.Icc 0 95

/-- Definitional unfolding of `timeBinSet`. -/
lemma timeBinSet_def : timeBinSet = Finset.Icc 0 95 := by rfl

/-- Membership characterization for `timeBinSet`. -/
@[simp]
lemma mem_timeBinSet_iff {t : ℤ} : t ∈ timeBinSet ↔ 0 ≤ t ∧ t ≤ 95 := by simp [timeBinSet]

/-- Closed discrete integer interval $[a, b]_{\mathbb{Z}} = \{a, a + 1, \ldots, b\}$. -/
def discreteInterval (a b : ℤ) : Finset ℤ := Finset.Icc a b

/-- Definitional unfolding of `discreteInterval`. -/
lemma discreteInterval_def (a b : ℤ) : discreteInterval a b = Finset.Icc a b := by rfl

/-- Membership characterization for `discreteInterval`. -/
@[simp]
lemma mem_discreteInterval_iff {a b t : ℤ} : t ∈ discreteInterval a b ↔ a ≤ t ∧ t ≤ b := by
  simp [discreteInterval]

/-- Entry-bin map $b(t) = \lfloor t / \Delta \rfloor$ assigning each timestamp in minutes to its
15-minute bin index. -/
noncomputable def entryBin (t : ℝ) : ℤ := ⌊t / binWidth⌋

/-- Definitional unfolding of `entryBin`. -/
lemma entryBin_def (t : ℝ) : entryBin t = ⌊t / binWidth⌋ := by rfl

/-- Characterization of `entryBin x = t` via $[t \Delta, (t + 1) \Delta)$. -/
lemma entryBin_eq_iff {x : ℝ} {t : ℤ} :
    entryBin x = t ↔ (t : ℝ) * binWidth ≤ x ∧ x < ((t + 1 : ℤ) : ℝ) * binWidth := by
  rw [entryBin_def, Int.floor_eq_iff, le_div_iff₀ binWidth_pos, div_lt_iff₀ binWidth_pos]
  push_cast; rfl

/-- The entry-bin map is monotone with respect to arrival time. -/
lemma entryBin_mono : Monotone entryBin := fun _ _ ht ↦
  Int.floor_mono (div_le_div_of_nonneg_right ht binWidth_pos.le)

/-- Any timestamp in $[0, 1440)$ minutes maps into `timeBinSet`. -/
lemma entryBin_mem_timeBinSet {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1440) :
    entryBin t ∈ timeBinSet := by
  rw [mem_timeBinSet_iff, entryBin_def]
  have hlt : ⌊t / binWidth⌋ < (96 : ℤ) := by rw [Int.floor_lt, binWidth_def]; linarith
  exact ⟨Int.floor_nonneg.mpr (div_nonneg ht₀ binWidth_pos.le), by omega⟩

/-- Post-regulation entry time $\hat e_{v,f} = e_{v,f} + d_f$ under uniform trajectory shift `d`. -/
def postEntryTime {V F : Type*} (entryTime : V → F → Option ℝ) (d : F → ℝ)
    (v : V) (f : F) : Option ℝ := (entryTime v f).map (· + d f)

/-- Definitional unfolding of `postEntryTime`. -/
lemma postEntryTime_def {V F : Type*} (entryTime : V → F → Option ℝ) (d : F → ℝ)
    (v : V) (f : F) : postEntryTime entryTime d v f = (entryTime v f).map (· + d f) := by rfl

/-- Zero flight delay leaves all planned entry times unchanged. -/
@[simp]
lemma postEntryTime_zero {V F : Type*} (entryTime : V → F → Option ℝ) (v : V) (f : F) :
    postEntryTime entryTime 0 v f = entryTime v f := by
  cases h : entryTime v f <;> simp [postEntryTime, h]

/-- Within-bin entry count $E_{v,t}^{(s)}$ at volume `v` and bin `t` under delay `d`, vanishing
outside `timeBinSet`. -/
noncomputable def withinBinEntriesWithDelay {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) : ℕ :=
  if t ∈ timeBinSet then
    (Finset.univ.filter fun f : F ↦ ∃ e, entryTime v f = some e ∧ entryBin (e + d f) = t).card
  else 0

/-- Definitional unfolding of `withinBinEntriesWithDelay`. -/
lemma withinBinEntriesWithDelay_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) :
    withinBinEntriesWithDelay entryTime d v t =
      if t ∈ timeBinSet then
        (Finset.univ.filter fun f : F ↦
          ∃ e, entryTime v f = some e ∧ entryBin (e + d f) = t).card
      else 0 := by rfl

/-- Baseline within-bin entry count $E_{v,t}$ prior to regulation ($d = 0$). -/
noncomputable def withinBinEntries {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (v : V) (t : ℤ) : ℕ :=
  withinBinEntriesWithDelay entryTime 0 v t

/-- Definitional unfolding of `withinBinEntries`. -/
lemma withinBinEntries_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (v : V) (t : ℤ) :
    withinBinEntries entryTime v t = withinBinEntriesWithDelay entryTime 0 v t := by rfl

/-- Rolling-hour entry demand $D_{v,t}^{(s)} = \sum_{k=0}^{3} E_{v,t+k}^{(s)}$ under delay `d`. -/
noncomputable def rollingDemandWithDelay {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) : ℕ :=
  ∑ k ∈ Finset.Icc (0 : ℤ) 3, withinBinEntriesWithDelay entryTime d v (t + k)

/-- Definitional unfolding of `rollingDemandWithDelay`. -/
lemma rollingDemandWithDelay_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) (t : ℤ) :
    rollingDemandWithDelay entryTime d v t =
      ∑ k ∈ Finset.Icc (0 : ℤ) 3, withinBinEntriesWithDelay entryTime d v (t + k) := by rfl

/-- Baseline rolling-hour entry demand $D_{v,t}$ prior to regulation ($d = 0$). -/
noncomputable def rollingDemand {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (v : V) (t : ℤ) : ℕ :=
  rollingDemandWithDelay entryTime 0 v t

/-- Definitional unfolding of `rollingDemand`. -/
lemma rollingDemand_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (v : V) (t : ℤ) :
    rollingDemand entryTime v t = rollingDemandWithDelay entryTime 0 v t := by rfl

/-- When bins $t$ through $t + 3$ lie in `timeBinSet`, rolling-hour demand equals the number of
flights entering `v` in the 60-minute half-open window $[t\Delta, (t+4)\Delta)$. -/
theorem rollingDemandWithDelay_eq_card_window {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (v : V) {t : ℤ}
    (ht₀ : 0 ≤ t) (ht₃ : t + 3 ≤ 95) :
    rollingDemandWithDelay entryTime d v t =
      (Finset.univ.filter fun f : F ↦
        ∃ e, entryTime v f = some e ∧
          e + d f ∈ Set.Ico ((t : ℝ) * binWidth) (((t + 4 : ℤ) : ℝ) * binWidth)).card := by
  let S : ℤ → Finset F := fun k ↦
    Finset.univ.filter fun f : F ↦ ∃ e, entryTime v f = some e ∧ entryBin (e + d f) = t + k
  classical
  have hterm : ∀ k ∈ Finset.Icc (0 : ℤ) 3,
      withinBinEntriesWithDelay entryTime d v (t + k) = (S k).card := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hmem : t + k ∈ timeBinSet := by rw [mem_timeBinSet_iff]; omega
    simp [withinBinEntriesWithDelay, hmem, S]
  rw [rollingDemandWithDelay_def, Finset.sum_congr rfl hterm, ← Finset.card_biUnion]
  · congr 1; ext f
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_Ico, S]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, ⟨hk₀, hk₃⟩, e, he, hbin⟩
      rw [entryBin_eq_iff] at hbin
      have h1 : (t : ℝ) ≤ ((t + k : ℤ) : ℝ) := by exact_mod_cast (by omega : t ≤ t + k)
      have h2 : ((t + k + 1 : ℤ) : ℝ) ≤ ((t + 4 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : t + k + 1 ≤ t + 4)
      exact ⟨e, he, le_trans (mul_le_mul_of_nonneg_right h1 binWidth_pos.le) hbin.1,
        lt_of_lt_of_le hbin.2 (mul_le_mul_of_nonneg_right h2 binWidth_pos.le)⟩
    · rintro ⟨e, he, hlo, hhi⟩
      have hle : t ≤ entryBin (e + d f) := by
        rwa [entryBin_def, Int.le_floor, le_div_iff₀ binWidth_pos]
      have hlt : entryBin (e + d f) < t + 4 := by
        rwa [entryBin_def, Int.floor_lt, div_lt_iff₀ binWidth_pos]
      exact ⟨entryBin (e + d f) - t, ⟨by omega, by omega⟩, e, he, by omega⟩
  · intro k₁ _ k₂ _ hk; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hf₁ hf₂
    rcases hf₁ with ⟨e₁, he₁, hb₁⟩; rcases hf₂ with ⟨e₂, he₂, hb₂⟩
    rw [he₁] at he₂; injection he₂ with heq; subst heq; exact hk (by omega)

/-- Positive-part operator $(x)_+ = \max(x, 0)$ on real numbers. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- Definitional unfolding of `posPart`. -/
lemma posPart_def (x : ℝ) : posPart x = max x 0 := by rfl

/-- Excess (overload) $(D - C)_+$ of rolling-hour demand `D` above declared capacity `C`. -/
def overload (D C : ℕ) : ℕ := D - C

/-- Definitional unfolding of `overload`. -/
lemma overload_def (D C : ℕ) : overload D C = D - C := by rfl

/-- Casting natural-number overload to `ℝ` coincides with the real positive part $(D - C)_+$. -/
@[simp]
lemma cast_overload (D C : ℕ) : ((overload D C : ℕ) : ℝ) = posPart ((D : ℝ) - (C : ℝ)) := by
  rw [overload_def, posPart_def]
  by_cases h : C ≤ D
  · rw [Nat.cast_sub h, max_eq_left]; linarith [Nat.cast_le (α := ℝ).mpr h]
  · have hle : D ≤ C := Nat.le_of_not_le h
    rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero, max_eq_right]
    linarith [Nat.cast_le (α := ℝ).mpr hle]

/-- Candidate hotspot $h = (v, t_i, t_f)$ consisting of a volume and start/end time bins. -/
@[ext]
structure Hotspot (V : Type*) where
  /-- Overloaded traffic volume $v$. -/
  vol : V
  /-- Initial bin $t_i$ of the hotspot interval. -/
  tStart : ℤ
  /-- Final bin $t_f$ of the hotspot interval. -/
  tEnd : ℤ

/-- Predicate characterizing a hotspot $h = (v, t_i, t_f)$ as a nonempty maximal contiguous
interval $[t_i, t_f]_{\mathbb{Z}} \subseteq \mathcal{T}$ of strictly overloaded bins. -/
def IsHotspot {V F : Type*} [Fintype F] (entryTime : V → F → Option ℝ)
    (cap : V → ℤ → ℕ) (d : F → ℝ) (h : Hotspot V) : Prop :=
  h.tStart ≤ h.tEnd ∧
  discreteInterval h.tStart h.tEnd ⊆ timeBinSet ∧
  (∀ t ∈ discreteInterval h.tStart h.tEnd,
    0 < overload (rollingDemandWithDelay entryTime d h.vol t) (cap h.vol t)) ∧
  (h.tStart - 1 ∈ timeBinSet →
    overload (rollingDemandWithDelay entryTime d h.vol (h.tStart - 1))
      (cap h.vol (h.tStart - 1)) = 0) ∧
  (h.tEnd + 1 ∈ timeBinSet →
    overload (rollingDemandWithDelay entryTime d h.vol (h.tEnd + 1))
      (cap h.vol (h.tEnd + 1)) = 0)

/-- Definitional unfolding of `IsHotspot`. -/
lemma isHotspot_def {V F : Type*} [Fintype F] (entryTime : V → F → Option ℝ)
    (cap : V → ℤ → ℕ) (d : F → ℝ) (h : Hotspot V) :
    IsHotspot entryTime cap d h =
      (h.tStart ≤ h.tEnd ∧ discreteInterval h.tStart h.tEnd ⊆ timeBinSet ∧
      (∀ t ∈ discreteInterval h.tStart h.tEnd,
        0 < overload (rollingDemandWithDelay entryTime d h.vol t) (cap h.vol t)) ∧
      (h.tStart - 1 ∈ timeBinSet →
        overload (rollingDemandWithDelay entryTime d h.vol (h.tStart - 1))
          (cap h.vol (h.tStart - 1)) = 0) ∧
      (h.tEnd + 1 ∈ timeBinSet →
        overload (rollingDemandWithDelay entryTime d h.vol (h.tEnd + 1))
          (cap h.vol (h.tEnd + 1)) = 0)) := by rfl

/-- Equivalence characterization of `IsHotspot`. -/
lemma isHotspot_iff {V F : Type*} [Fintype F] (entryTime : V → F → Option ℝ)
    (cap : V → ℤ → ℕ) (d : F → ℝ) (h : Hotspot V) :
    IsHotspot entryTime cap d h ↔
      h.tStart ≤ h.tEnd ∧ discreteInterval h.tStart h.tEnd ⊆ timeBinSet ∧
      (∀ t ∈ discreteInterval h.tStart h.tEnd,
        0 < overload (rollingDemandWithDelay entryTime d h.vol t) (cap h.vol t)) ∧
      (h.tStart - 1 ∈ timeBinSet →
        overload (rollingDemandWithDelay entryTime d h.vol (h.tStart - 1))
          (cap h.vol (h.tStart - 1)) = 0) ∧
      (h.tEnd + 1 ∈ timeBinSet →
        overload (rollingDemandWithDelay entryTime d h.vol (h.tEnd + 1))
          (cap h.vol (h.tEnd + 1)) = 0) := by rfl

/-- Concrete positive and negative witnesses for `IsHotspot`: two flights at minute `45` (bin `3`)
against unit capacity yield maximal hotspot `[0, 3]`, while overloaded sub-interval `[0, 2]` fails
maximality at bin `3`. -/
theorem exists_isHotspot_and_non_isHotspot :
    ∃ (entryTime : Unit → Fin 2 → Option ℝ) (cap : Unit → ℤ → ℕ)
      (hPos hNeg : Hotspot Unit),
      IsHotspot entryTime cap 0 hPos ∧
      (∀ t ∈ discreteInterval hNeg.tStart hNeg.tEnd,
        0 < overload (rollingDemandWithDelay entryTime 0 hNeg.vol t) (cap hNeg.vol t)) ∧
      ¬ IsHotspot entryTime cap 0 hNeg := by
  let entryTime : Unit → Fin 2 → Option ℝ := fun _ _ ↦ some 45
  let cap : Unit → ℤ → ℕ := fun _ _ ↦ 1
  have hbin45 : entryBin 45 = 3 := by
    rw [entryBin_eq_iff, binWidth_def]; push_cast; constructor <;> norm_num
  have hE : ∀ t : ℤ, withinBinEntriesWithDelay entryTime 0 () t = if t = 3 then 2 else 0 := by
    intro t
    by_cases ht3 : t = 3
    · subst ht3
      have hmem : (3 : ℤ) ∈ timeBinSet := by simp
      simp [withinBinEntriesWithDelay, hmem, entryTime, hbin45]
    · simp only [ht3, ↓reduceIte]
      by_cases hmem : t ∈ timeBinSet
      · simp [withinBinEntriesWithDelay, hmem, entryTime, hbin45, Ne.symm ht3]
      · simp [withinBinEntriesWithDelay, hmem]
  have hD : ∀ t : ℤ, rollingDemandWithDelay entryTime 0 () t =
      if 0 ≤ t ∧ t ≤ 3 then 2 else 0 := by
    intro t
    have hIcc : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
    rw [rollingDemandWithDelay_def, hIcc]
    simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), Finset.sum_singleton, hE]
    split_ifs <;> omega
  refine ⟨entryTime, cap, ⟨(), 0, 3⟩, ⟨(), 0, 2⟩, ?_, ?_, ?_⟩
  · refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro t ht; simp only [mem_discreteInterval_iff, mem_timeBinSet_iff] at ht ⊢; omega
    · intro t ht; rw [mem_discreteInterval_iff] at ht; dsimp at ht
      simp [overload, hD, ht.1, ht.2, cap]
    · intro hmem; simp at hmem
    · intro _; simp [overload, hD, cap]
  · intro t ht; rw [mem_discreteInterval_iff] at ht; dsimp at ht
    have ht' : 0 ≤ t ∧ t ≤ 3 := ⟨ht.1, by omega⟩
    simp [overload, hD, ht'.1, ht'.2, cap]
  · intro hbad
    have hz := hbad.2.2.2.2 (by simp : (2 : ℤ) + 1 ∈ timeBinSet)
    simp [overload, hD, cap] at hz

/-! ### Regulations, Effective Windows, and FPFS FIFO Slot Allocation -/

/-- Flow-level regulation $\rho = (v_c, t_{i,c}, t_{f,c}, \tau_c, \kappa_c)$ specifying a control
volume, active bin interval, hourly entry-rate cap, and flow selector. -/
@[ext]
structure Regulation (V F : Type*) where
  /-- Control volume $v_c$ at which metering is established. -/
  controlVol : V
  /-- Start bin $t_{i,c}$ of the active window. -/
  tStart : ℤ
  /-- Final bin $t_{f,c}$ of the active window. -/
  tEnd : ℤ
  /-- Hourly entry-rate cap $\tau_c \in \mathbb{N}$ (flights per hour). -/
  rate : ℕ
  /-- Flow selection predicate $\kappa_c : \mathcal{F} \to \{0, 1\}$. -/
  selector : F → Bool

/-- Post-hotspot release margin $\Delta_r = 3$ bins (45 minutes). -/
def releaseMargin : ℤ := 3

/-- Definitional unfolding of `releaseMargin`. -/
lemma releaseMargin_def : releaseMargin = 3 := by rfl

/-- Effective active bin window $I_c^{\mathrm{eff}} = [t_{i,c}, t_{f,c} + \Delta_r]_{\mathbb{Z}}
\cap \mathcal{T}$ of a regulation. -/
def effectiveWindow {V F : Type*} (ρ : Regulation V F) : Finset ℤ :=
  discreteInterval ρ.tStart (ρ.tEnd + releaseMargin) ∩ timeBinSet

/-- Definitional unfolding of `effectiveWindow`. -/
lemma effectiveWindow_def {V F : Type*} (ρ : Regulation V F) :
    effectiveWindow ρ = discreteInterval ρ.tStart (ρ.tEnd + releaseMargin) ∩ timeBinSet := by rfl

/-- Membership characterization for `effectiveWindow`. -/
@[simp]
lemma mem_effectiveWindow_iff {V F : Type*} {ρ : Regulation V F} {t : ℤ} :
    t ∈ effectiveWindow ρ ↔
      (ρ.tStart ≤ t ∧ t ≤ ρ.tEnd + releaseMargin) ∧ (0 ≤ t ∧ t ≤ 95) := by
  simp [effectiveWindow]

/-- Ordered finite sequence $s = (\rho^1, \ldots, \rho^K)$ of regulations. -/
abbrev RegulationPlan (V F : Type*) := List (Regulation V F)

/-- Inter-slot spacing $\sigma_c = 60 / \tau_c$ in minutes for hourly entry rate $\tau_c$. -/
noncomputable def slotSpacing (rate : ℕ) : ℝ := 60 / (rate : ℝ)

/-- Definitional unfolding of `slotSpacing`. -/
lemma slotSpacing_def (rate : ℕ) : slotSpacing rate = 60 / (rate : ℝ) := by rfl

/-- Any positive hourly entry rate `1 ≤ rate` induces strictly positive inter-slot spacing. -/
lemma slotSpacing_pos {rate : ℕ} (hr : 1 ≤ rate) : 0 < slotSpacing rate :=
  div_pos (by norm_num) (Nat.cast_pos.mpr hr)

/-- Initial slot anchor time $s_{c,0} = t_{i,c} \Delta - \Delta_e$ in minutes. -/
noncomputable def slotAnchor (tStart : ℤ) (earlyMargin : ℝ) : ℝ :=
  (tStart : ℝ) * binWidth - earlyMargin

/-- Definitional unfolding of `slotAnchor`. -/
lemma slotAnchor_def (tStart : ℤ) (earlyMargin : ℝ) :
    slotAnchor tStart earlyMargin = (tStart : ℝ) * binWidth - earlyMargin := by rfl

/-- Timestamp $s_{c,m} = s_{c,0} + m \sigma_c$ of the $m$-th metering slot. -/
noncomputable def slotTime (anchor : ℝ) (rate : ℕ) (m : ℤ) : ℝ :=
  anchor + (m : ℝ) * slotSpacing rate

/-- Definitional unfolding of `slotTime`. -/
lemma slotTime_def (anchor : ℝ) (rate : ℕ) (m : ℤ) :
    slotTime anchor rate m = anchor + (m : ℝ) * slotSpacing rate := by rfl

/-- Finite set $\mathcal{F}_c$ of flights traversing `ρ.controlVol` whose current entry bin under
delay `d` falls in `effectiveWindow ρ` and for which `ρ.selector` is `true`. -/
noncomputable def regulatedFlightSet {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) : Finset F :=
  Finset.univ.filter fun f : F ↦
    ∃ e, entryTime ρ.controlVol f = some e ∧
      entryBin (e + d f) ∈ effectiveWindow ρ ∧ ρ.selector f = true

/-- Definitional unfolding of `regulatedFlightSet`. -/
lemma regulatedFlightSet_def {V F : Type*} [Fintype F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) :
    regulatedFlightSet entryTime d ρ =
      Finset.univ.filter fun f : F ↦
        ∃ e, entryTime ρ.controlVol f = some e ∧
          entryBin (e + d f) ∈ effectiveWindow ρ ∧ ρ.selector f = true := by rfl

/-- Membership characterization for `regulatedFlightSet`. -/
@[simp]
lemma mem_regulatedFlightSet_iff {V F : Type*} [Fintype F]
    {entryTime : V → F → Option ℝ} {d : F → ℝ} {ρ : Regulation V F} {f : F} :
    f ∈ regulatedFlightSet entryTime d ρ ↔
      ∃ e, entryTime ρ.controlVol f = some e ∧
        entryBin (e + d f) ∈ effectiveWindow ρ ∧ ρ.selector f = true := by
  simp [regulatedFlightSet]

private noncomputable def entryTieBreakRel {V F : Type*} [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) (f₁ f₂ : F) : Prop :=
  let k₁ := (postEntryTime entryTime d ρ.controlVol f₁).getD 0
  let k₂ := (postEntryTime entryTime d ρ.controlVol f₂).getD 0
  k₁ < k₂ ∨ (k₁ = k₂ ∧ f₁ ≤ f₂)

private noncomputable instance instDecidableRelEntryTieBreakRel {V F : Type*} [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) :
    DecidableRel (entryTieBreakRel entryTime d ρ) :=
  Classical.decRel _

private instance instIsTransEntryTieBreakRel {V F : Type*} [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) :
    IsTrans F (entryTieBreakRel entryTime d ρ) where
  trans _ _ _ h₁₂ h₂₃ := by
    simp only [entryTieBreakRel] at h₁₂ h₂₃ ⊢
    rcases h₁₂ with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases h₂₃ with hlt₂ | ⟨heq₂, hle₂⟩
    · exact Or.inl (lt_trans hlt₁ hlt₂)
    · exact Or.inl (heq₂ ▸ hlt₁)
    · exact Or.inl (heq₁.symm ▸ hlt₂)
    · exact Or.inr ⟨heq₁.trans heq₂, le_trans hle₁ hle₂⟩

private instance instAntisymmEntryTieBreakRel {V F : Type*} [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) :
    Std.Antisymm (entryTieBreakRel entryTime d ρ) where
  antisymm _ _ h₁₂ h₂₁ := by
    simp only [entryTieBreakRel] at h₁₂ h₂₁
    rcases h₁₂ with hlt₁ | ⟨heq₁, hle₁⟩ <;> rcases h₂₁ with hlt₂ | ⟨heq₂, hle₂⟩
    · exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)
    · exact absurd (heq₂ ▸ hlt₁) (lt_irrefl _)
    · exact absurd (heq₁ ▸ hlt₂) (lt_irrefl _)
    · exact le_antisymm hle₁ hle₂

private instance instTotalEntryTieBreakRel {V F : Type*} [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) :
    Std.Total (entryTieBreakRel entryTime d ρ) where
  total f₁ f₂ := by
    simp only [entryTieBreakRel]
    rcases lt_trichotomy
        ((postEntryTime entryTime d ρ.controlVol f₁).getD 0)
        ((postEntryTime entryTime d ρ.controlVol f₂).getD 0) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact (le_total f₁ f₂).imp (fun h ↦ Or.inr ⟨heq, h⟩) (fun h ↦ Or.inr ⟨heq.symm, h⟩)
    · exact Or.inr (Or.inl hgt)

/-- Regulated flights ordered by nondecreasing current entry time at `ρ.controlVol`, with ties
broken deterministically by the linear order on `F`. -/
noncomputable def orderedRegulatedFlights {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) : List F :=
  (regulatedFlightSet entryTime d ρ).sort (entryTieBreakRel entryTime d ρ)

/-- `orderedRegulatedFlights` contains no duplicate flights. -/
lemma orderedRegulatedFlights_nodup {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) :
    (orderedRegulatedFlights entryTime d ρ).Nodup :=
  Finset.sort_nodup _ _

/-- Membership in `orderedRegulatedFlights` agrees with membership in `regulatedFlightSet`. -/
@[simp]
lemma mem_orderedRegulatedFlights_iff {V F : Type*} [Fintype F] [LinearOrder F]
    {entryTime : V → F → Option ℝ} {d : F → ℝ} {ρ : Regulation V F} {f : F} :
    f ∈ orderedRegulatedFlights entryTime d ρ ↔ f ∈ regulatedFlightSet entryTime d ρ :=
  Finset.mem_sort _

/-- Current entry times at `ρ.controlVol` are nondecreasing along `orderedRegulatedFlights`. -/
lemma orderedRegulatedFlights_pairwise_entry_le {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) :
    (orderedRegulatedFlights entryTime d ρ).Pairwise fun f₁ f₂ ↦
      ∀ e₁ e₂, entryTime ρ.controlVol f₁ = some e₁ →
        entryTime ρ.controlVol f₂ = some e₂ → e₁ + d f₁ ≤ e₂ + d f₂ := by
  refine ((regulatedFlightSet entryTime d ρ).pairwise_sort (entryTieBreakRel entryTime d ρ)).imp ?_
  intro f₁ f₂ hrel e₁ e₂ he₁ he₂
  simp only [entryTieBreakRel, postEntryTime, he₁, he₂, Option.map_some, Option.getD_some] at hrel
  exact hrel.elim le_of_lt (fun h ↦ h.1.le)

/-- Auxiliary recursive FIFO slot-index constructor assigning
$m_j = \max(m_{j-1} + 1, \lceil (e_j - s_{c,0}) / \sigma \rceil)$. -/
noncomputable def fifoSlotIndicesAux (anchor σ : ℝ) (prev : ℤ) : List ℝ → List ℤ
  | [] => []
  | e :: es =>
    let m := max (prev + 1) ⌈(e - anchor) / σ⌉
    m :: fifoSlotIndicesAux anchor σ m es

/-- Definitional base case for `fifoSlotIndicesAux`. -/
@[simp]
lemma fifoSlotIndicesAux_nil (anchor σ : ℝ) (prev : ℤ) :
    fifoSlotIndicesAux anchor σ prev [] = [] := by rfl

/-- Definitional step equation for `fifoSlotIndicesAux`. -/
@[simp]
lemma fifoSlotIndicesAux_cons (anchor σ : ℝ) (prev : ℤ) (e : ℝ) (es : List ℝ) :
    fifoSlotIndicesAux anchor σ prev (e :: es) =
      let m := max (prev + 1) ⌈(e - anchor) / σ⌉
      m :: fifoSlotIndicesAux anchor σ m es := by rfl

/-- Recursive FPFS FIFO slot-index sequence initialized with $m_0 = -1$. -/
noncomputable def fifoSlotIndices (anchor σ : ℝ) (es : List ℝ) : List ℤ :=
  fifoSlotIndicesAux anchor σ (-1) es

/-- Definitional unfolding of `fifoSlotIndices`. -/
lemma fifoSlotIndices_def (anchor σ : ℝ) (es : List ℝ) :
    fifoSlotIndices anchor σ es = fifoSlotIndicesAux anchor σ (-1) es := by rfl

private lemma fifoSlotIndicesAux_length (anchor σ : ℝ) (prev : ℤ) (es : List ℝ) :
    (fifoSlotIndicesAux anchor σ prev es).length = es.length := by
  induction es generalizing prev with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `fifoSlotIndices` preserves the length of the arrival-time list. -/
@[simp]
lemma fifoSlotIndices_length (anchor σ : ℝ) (es : List ℝ) :
    (fifoSlotIndices anchor σ es).length = es.length :=
  fifoSlotIndicesAux_length anchor σ (-1) es

private lemma fifoSlotIndicesAux_gt_prev (anchor σ : ℝ) (prev : ℤ) (es : List ℝ) :
    ∀ m ∈ fifoSlotIndicesAux anchor σ prev es, prev + 1 ≤ m := by
  induction es generalizing prev with
  | nil => intro _ hm; simp at hm
  | cons e tail ih =>
    intro m hm; simp only [fifoSlotIndicesAux_cons, List.mem_cons] at hm
    rcases hm with rfl | htail
    · exact le_max_left _ _
    · have h1 : prev + 1 ≤ max (prev + 1) ⌈(e - anchor) / σ⌉ := le_max_left _ _
      have h2 := ih _ m htail; omega

/-- Every assigned FIFO slot index in `fifoSlotIndices` is nonnegative. -/
lemma fifoSlotIndices_nonneg (anchor σ : ℝ) (es : List ℝ) :
    ∀ m ∈ fifoSlotIndices anchor σ es, 0 ≤ m := fun m hm ↦ by
  have h := fifoSlotIndicesAux_gt_prev anchor σ (-1) es m hm; omega

private lemma fifoSlotIndicesAux_strictMono (anchor σ : ℝ) (prev : ℤ) (es : List ℝ) :
    (fifoSlotIndicesAux anchor σ prev es).Pairwise (· < ·) := by
  induction es generalizing prev with
  | nil => simp
  | cons e tail ih =>
    simp only [fifoSlotIndicesAux_cons, List.pairwise_cons]
    refine ⟨fun m' hm' ↦ ?_, ih _⟩
    have h := fifoSlotIndicesAux_gt_prev anchor σ (max (prev + 1) ⌈(e - anchor) / σ⌉) tail m' hm'
    omega

/-- Assigned FIFO slot indices are strictly increasing along the queue. -/
lemma fifoSlotIndices_strictMono (anchor σ : ℝ) (es : List ℝ) :
    (fifoSlotIndices anchor σ es).Pairwise (· < ·) :=
  fifoSlotIndicesAux_strictMono anchor σ (-1) es

private lemma le_slotTime_fifoSlotIndicesAux (anchor : ℝ) {σ : ℝ} (hσ : 0 < σ) (prev : ℤ)
    (es : List ℝ) (j : ℕ) (hj : j < es.length) :
    es[j] ≤ anchor + (((fifoSlotIndicesAux anchor σ prev es)[j]'(by
      rw [fifoSlotIndicesAux_length]; exact hj) : ℤ) : ℝ) * σ := by
  induction es generalizing prev j with
  | nil => nomatch hj
  | cons e tail ih =>
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, fifoSlotIndicesAux_cons]
      have hceil : (⌈(e - anchor) / σ⌉ : ℝ) ≤
          ((max (prev + 1) ⌈(e - anchor) / σ⌉ : ℤ) : ℝ) := by
        exact_mod_cast le_max_right (prev + 1) ⌈(e - anchor) / σ⌉
      have hmul := (div_le_iff₀ hσ).mp (le_trans (Int.le_ceil _) hceil)
      linarith
    | succ j' =>
      simp only [List.getElem_cons_succ, fifoSlotIndicesAux_cons]
      exact ih _ j' (Nat.lt_of_succ_lt_succ hj)

/-- For strictly positive slot spacing `σ`, each assigned slot timestamp is at least the
corresponding input arrival time. -/
lemma le_slotTime_fifoSlotIndices (anchor : ℝ) {σ : ℝ} (hσ : 0 < σ) (es : List ℝ)
    (j : ℕ) (hj : j < es.length) :
    es[j] ≤ anchor + (((fifoSlotIndices anchor σ es)[j]'(by
      rw [fifoSlotIndices_length]; exact hj) : ℤ) : ℝ) * σ :=
  le_slotTime_fifoSlotIndicesAux anchor hσ (-1) es j hj

/-- For any positive hourly entry rate `1 ≤ rate` and any 60-minute half-open window
`[T₀, T₀ + 60)`, at most `rate` FIFO slots fall inside `[T₀, T₀ + 60)`. -/
theorem card_fifoSlotIndices_in_hour_le_rate {rate : ℕ} (hr : 1 ≤ rate)
    (anchor T₀ : ℝ) (es : List ℝ) :
    ((Finset.univ : Finset (Fin es.length)).filter fun j : Fin es.length ↦
      slotTime anchor rate
        ((fifoSlotIndices anchor (slotSpacing rate) es)[j.1]'(by
          rw [fifoSlotIndices_length]; exact j.2)) ∈
        Set.Ico T₀ (T₀ + 60)).card ≤ rate := by
  let ms := fifoSlotIndices anchor (slotSpacing rate) es
  have hlen : ms.length = es.length := fifoSlotIndices_length _ _ _
  let g : Fin es.length → ℤ := fun j ↦ ms[j.1]'(by rw [hlen]; exact j.2)
  have hg_strict : StrictMono g := fun i j hij ↦
    List.pairwise_iff_getElem.mp (fifoSlotIndices_strictMono _ _ _) i.1 j.1
      (by rw [hlen]; exact i.2) (by rw [hlen]; exact j.2) hij
  let S := (Finset.univ : Finset (Fin es.length)).filter fun j : Fin es.length ↦
    slotTime anchor rate (g j) ∈ Set.Ico T₀ (T₀ + 60)
  change S.card ≤ rate
  by_cases hS : S.Nonempty
  · let I : Finset ℤ := S.image g
    have hI : I.Nonempty := hS.image g
    have hcard_eq : I.card = S.card := Finset.card_image_of_injective S hg_strict.injective
    have hIcard : I.card ≤ (Finset.Icc (I.min' hI) (I.max' hI)).card :=
      Finset.card_le_card fun m hm ↦
        Finset.mem_Icc.mpr ⟨Finset.min'_le I m hm, Finset.le_max' I m hm⟩
    rcases Finset.mem_image.mp (Finset.min'_mem I hI) with ⟨jMin, hjMin, hjMin_eq⟩
    rcases Finset.mem_image.mp (Finset.max'_mem I hI) with ⟨jMax, hjMax, hjMax_eq⟩
    have hMinIco := (Finset.mem_filter.mp hjMin).2
    have hMaxIco := (Finset.mem_filter.mp hjMax).2
    rw [Set.mem_Ico, slotTime_def, slotSpacing_def] at hMinIco hMaxIco
    have hrate_pos : (0 : ℝ) < (rate : ℝ) := Nat.cast_pos.mpr hr
    have hdiff : ((g jMax : ℝ) - (g jMin : ℝ)) * (60 / (rate : ℝ)) < 60 := by
      linarith [hMinIco.1, hMaxIco.2]
    have hlt_real : ((g jMax - g jMin : ℤ) : ℝ) < (rate : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hdiff hrate_pos
      have hcancel : (60 : ℝ) / (rate : ℝ) * (rate : ℝ) = 60 := div_mul_cancel₀ 60 hrate_pos.ne'
      have hmul' : ((g jMax : ℝ) - (g jMin : ℝ)) * 60 < 60 * (rate : ℝ) := by
        calc ((g jMax : ℝ) - (g jMin : ℝ)) * 60
            = ((g jMax : ℝ) - (g jMin : ℝ)) * ((60 / (rate : ℝ)) * (rate : ℝ)) := by rw [hcancel]
          _ = ((g jMax : ℝ) - (g jMin : ℝ)) * (60 / (rate : ℝ)) * (rate : ℝ) := by ring
          _ < 60 * (rate : ℝ) := hmul
      push_cast; linarith
    have hlt_int : g jMax - g jMin < (rate : ℤ) := by exact_mod_cast hlt_real
    have hle_min_max : g jMin ≤ g jMax := by
      rw [hjMin_eq, hjMax_eq]; exact Finset.min'_le I _ (Finset.max'_mem I hI)
    rw [← hjMin_eq, ← hjMax_eq, Int.card_Icc] at hIcard
    rw [← hcard_eq]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS]

/-- Single-regulation delay assigned to flight `f` by FPFS FIFO metering under regulation `ρ` from
current delay vector `d`, or `0` if `f ∉ regulatedFlightSet`. -/
noncomputable def fpfsSingleDelay {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (d : F → ℝ)
    (ρ : Regulation V F) (f : F) : ℝ :=
  let flights := orderedRegulatedFlights entryTime d ρ
  if hf : f ∈ flights then
    let j := flights.idxOf f
    let es := flights.map fun g ↦ (postEntryTime entryTime d ρ.controlVol g).getD 0
    let anchor := slotAnchor ρ.tStart earlyMargin
    let ms := fifoSlotIndices anchor (slotSpacing ρ.rate) es
    have hj : j < es.length := by rw [List.length_map]; exact List.idxOf_lt_length_iff.mpr hf
    have hjm : j < ms.length := by rw [fifoSlotIndices_length]; exact hj
    slotTime anchor ρ.rate ms[j] - es[j]
  else 0

/-- Flights outside `regulatedFlightSet` receive zero additional delay from `fpfsSingleDelay`. -/
lemma fpfsSingleDelay_eq_zero_of_not_mem {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (d : F → ℝ)
    (ρ : Regulation V F) {f : F} (hf : f ∉ regulatedFlightSet entryTime d ρ) :
    fpfsSingleDelay entryTime earlyMargin d ρ f = 0 := by
  have hf' : f ∉ orderedRegulatedFlights entryTime d ρ := by rwa [mem_orderedRegulatedFlights_iff]
  simp [fpfsSingleDelay, hf']

/-- Explicit evaluation of `fpfsSingleDelay` at position `j` of `orderedRegulatedFlights`. -/
lemma fpfsSingleDelay_getElem {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (d : F → ℝ)
    (ρ : Regulation V F) (j : ℕ)
    (hj : j < (orderedRegulatedFlights entryTime d ρ).length) {e : ℝ}
    (he : entryTime ρ.controlVol ((orderedRegulatedFlights entryTime d ρ)[j]) = some e) :
    fpfsSingleDelay entryTime earlyMargin d ρ ((orderedRegulatedFlights entryTime d ρ)[j]) =
      slotTime (slotAnchor ρ.tStart earlyMargin) ρ.rate
        ((fifoSlotIndices (slotAnchor ρ.tStart earlyMargin) (slotSpacing ρ.rate)
          ((orderedRegulatedFlights entryTime d ρ).map fun g ↦
            (postEntryTime entryTime d ρ.controlVol g).getD 0))[j]'(by
              rw [fifoSlotIndices_length, List.length_map]; exact hj)) -
        (e + d ((orderedRegulatedFlights entryTime d ρ)[j])) := by
  let flights := orderedRegulatedFlights entryTime d ρ
  have hf : flights[j] ∈ flights := List.getElem_mem hj
  have hidx : flights.idxOf (flights[j]) = j :=
    (orderedRegulatedFlights_nodup entryTime d ρ).idxOf_getElem j hj
  simp only [fpfsSingleDelay, flights, hf, ↓reduceDIte, hidx, List.getElem_map,
    postEntryTime, he, Option.map_some, Option.getD_some]

/-- Single-regulation FPFS delay is always nonnegative when `1 ≤ ρ.rate`. -/
theorem fpfsSingleDelay_nonneg {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (d : F → ℝ)
    (ρ : Regulation V F) (hr : 1 ≤ ρ.rate) (f : F) :
    0 ≤ fpfsSingleDelay entryTime earlyMargin d ρ f := by
  simp only [fpfsSingleDelay]
  split_ifs with hf
  · have hle := le_slotTime_fifoSlotIndices (slotAnchor ρ.tStart earlyMargin) (slotSpacing_pos hr)
      ((orderedRegulatedFlights entryTime d ρ).map fun g ↦
        (postEntryTime entryTime d ρ.controlVol g).getD 0)
      ((orderedRegulatedFlights entryTime d ρ).idxOf f)
      (by rw [List.length_map]; exact List.idxOf_lt_length_iff.mpr hf)
    rw [slotTime_def]; linarith
  · exact le_rfl

/-- FPFS fairness and minimum separation: if flight `i` precedes flight `j` in
`orderedRegulatedFlights` under `1 ≤ ρ.rate`, their post-regulation entry times at `ρ.controlVol`
preserve strict queue order and are separated by at least `slotSpacing ρ.rate`. -/
theorem fpfs_postEntry_strictMono_on_regulated {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (d : F → ℝ)
    (ρ : Regulation V F) (hr : 1 ≤ ρ.rate) {i j : ℕ} (hij : i < j)
    (hj : j < (orderedRegulatedFlights entryTime d ρ).length) :
    ∃ t₁ t₂ : ℝ,
      postEntryTime entryTime
        (fun f ↦ d f + fpfsSingleDelay entryTime earlyMargin d ρ f)
        ρ.controlVol
        ((orderedRegulatedFlights entryTime d ρ)[i]'(Nat.lt_trans hij hj)) = some t₁ ∧
      postEntryTime entryTime
        (fun f ↦ d f + fpfsSingleDelay entryTime earlyMargin d ρ f)
        ρ.controlVol ((orderedRegulatedFlights entryTime d ρ)[j]) = some t₂ ∧
      t₁ + slotSpacing ρ.rate ≤ t₂ ∧ t₁ < t₂ := by
  let flights := orderedRegulatedFlights entryTime d ρ
  have hi : i < flights.length := Nat.lt_trans hij hj
  rcases mem_regulatedFlightSet_iff.mp
      (mem_orderedRegulatedFlights_iff.mp (List.getElem_mem hi)) with ⟨e₁, he₁, _, _⟩
  rcases mem_regulatedFlightSet_iff.mp
      (mem_orderedRegulatedFlights_iff.mp (List.getElem_mem hj)) with ⟨e₂, he₂, _, _⟩
  let es := flights.map fun g ↦ (postEntryTime entryTime d ρ.controlVol g).getD 0
  let anchor := slotAnchor ρ.tStart earlyMargin
  let ms := fifoSlotIndices anchor (slotSpacing ρ.rate) es
  have hmi : i < ms.length := by rw [fifoSlotIndices_length, List.length_map]; exact hi
  have hmj : j < ms.length := by rw [fifoSlotIndices_length, List.length_map]; exact hj
  have hlt_m : ms[i] < ms[j] :=
    List.pairwise_iff_getElem.mp (fifoSlotIndices_strictMono _ _ _) i j hmi hmj hij
  refine ⟨slotTime anchor ρ.rate ms[i], slotTime anchor ρ.rate ms[j], ?_, ?_, ?_, ?_⟩
  · have hdi := fpfsSingleDelay_getElem entryTime earlyMargin d ρ i hi he₁
    rw [postEntryTime_def, he₁, Option.map_some, Option.some.injEq]; linarith
  · have hdj := fpfsSingleDelay_getElem entryTime earlyMargin d ρ j hj he₂
    rw [postEntryTime_def, he₂, Option.map_some, Option.some.injEq]; linarith
  · have hle_m : ((ms[i] : ℝ) + 1) ≤ (ms[j] : ℝ) := by exact_mod_cast (by omega : ms[i] + 1 ≤ ms[j])
    have hmul := mul_le_mul_of_nonneg_right hle_m (slotSpacing_pos hr).le
    simp only [slotTime_def]; linarith
  · have hmul := mul_lt_mul_of_pos_right (Int.cast_lt (R := ℝ).mpr hlt_m) (slotSpacing_pos hr)
    simp only [slotTime_def]; linarith

private lemma fpfs_rollingDemand_le_rate_of_cov {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (d : F → ℝ)
    (ρ : Regulation V F) (hr : 1 ≤ ρ.rate) {t : ℤ} (ht₀ : 0 ≤ t) (ht₃ : t + 3 ≤ 95)
    (hcov : ∀ f : F, ∀ e : ℝ,
      entryTime ρ.controlVol f = some e →
      e + (d f + fpfsSingleDelay entryTime earlyMargin d ρ f) ∈
        Set.Ico ((t : ℝ) * binWidth) (((t + 4 : ℤ) : ℝ) * binWidth) →
      f ∈ regulatedFlightSet entryTime d ρ) :
    rollingDemandWithDelay entryTime
      (fun f ↦ d f + fpfsSingleDelay entryTime earlyMargin d ρ f)
      ρ.controlVol t ≤ ρ.rate := by
  let d' : F → ℝ := fun f ↦ d f + fpfsSingleDelay entryTime earlyMargin d ρ f
  rw [rollingDemandWithDelay_eq_card_window entryTime d' ρ.controlVol ht₀ ht₃]
  let T₀ : ℝ := (t : ℝ) * binWidth
  have hT₆₀ : ((t + 4 : ℤ) : ℝ) * binWidth = T₀ + 60 := by
    simp only [T₀, binWidth_def]; push_cast; ring
  let flights := orderedRegulatedFlights entryTime d ρ
  let es := flights.map fun g ↦ (postEntryTime entryTime d ρ.controlVol g).getD 0
  let anchor := slotAnchor ρ.tStart earlyMargin
  let ms := fifoSlotIndices anchor (slotSpacing ρ.rate) es
  have hes_len : es.length = flights.length := List.length_map _
  let S : Finset (Fin es.length) := Finset.univ.filter fun j : Fin es.length ↦
    slotTime anchor ρ.rate (ms[j.1]'(by rw [fifoSlotIndices_length]; exact j.2)) ∈
      Set.Ico T₀ (T₀ + 60)
  let φ : Fin es.length → F := fun j ↦ flights[j.1]'(by rw [← hes_len]; exact j.2)
  have hφ_inj : Function.Injective φ := fun _ _ hφ ↦ Fin.ext
    ((List.Nodup.getElem_inj_iff (orderedRegulatedFlights_nodup entryTime d ρ)).mp hφ)
  let W : Finset F := Finset.univ.filter fun f : F ↦
    ∃ e, entryTime ρ.controlVol f = some e ∧
      e + d' f ∈ Set.Ico ((t : ℝ) * binWidth) (((t + 4 : ℤ) : ℝ) * binWidth)
  have hW_sub : W ⊆ S.image φ := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨e, he, hIco⟩
    have hreg : f ∈ flights := mem_orderedRegulatedFlights_iff.mpr (hcov f e he hIco)
    let j₀ := flights.idxOf f
    have hj₀ : j₀ < flights.length := List.idxOf_lt_length_iff.mpr hreg
    have hget : flights[j₀] = f := List.getElem_idxOf hj₀
    refine Finset.mem_image.mpr ⟨⟨j₀, by rw [hes_len]; exact hj₀⟩, ?_, hget⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have he' : entryTime ρ.controlVol (flights[j₀]) = some e := by rwa [hget]
    have hd_eq := fpfsSingleDelay_getElem entryTime earlyMargin d ρ j₀ hj₀ he'
    have hslot_eq : slotTime anchor ρ.rate
        (ms[j₀]'(by rw [fifoSlotIndices_length, hes_len]; exact hj₀)) = e + d' f := by
      simp only [d']; rw [← hget]; linarith
    rwa [hslot_eq, ← hT₆₀]
  calc W.card ≤ (S.image φ).card := Finset.card_le_card hW_sub
    _ = S.card := Finset.card_image_of_injective S hφ_inj
    _ ≤ ρ.rate := card_fifoSlotIndices_in_hour_le_rate hr anchor T₀ es

/-- Rolling-hour rate guarantee: for a blanket regulation (`∀ f, ρ.selector f = true`) with
positive hourly rate `1 ≤ ρ.rate` and any time bin `t` whose four-bin rolling-hour window
`discreteInterval t (t + 3)` lies in `effectiveWindow ρ`, post-regulation rolling demand at `t`
is at most `ρ.rate`. -/
theorem fpfs_rollingDemand_le_rate {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (d : F → ℝ)
    (ρ : Regulation V F) (hr : 1 ≤ ρ.rate) (hsel : ∀ f : F, ρ.selector f = true)
    {t : ℤ} (hwin : discreteInterval t (t + 3) ⊆ effectiveWindow ρ) :
    rollingDemandWithDelay entryTime
      (fun f ↦ d f + fpfsSingleDelay entryTime earlyMargin d ρ f)
      ρ.controlVol t ≤ ρ.rate := by
  have ht₀ : 0 ≤ t :=
    ((mem_effectiveWindow_iff.mp (hwin (mem_discreteInterval_iff.mpr ⟨le_rfl, by omega⟩))).2).1
  have ht₃ : t + 3 ≤ 95 :=
    ((mem_effectiveWindow_iff.mp (hwin (mem_discreteInterval_iff.mpr ⟨by omega, le_rfl⟩))).2).2
  refine fpfs_rollingDemand_le_rate_of_cov entryTime earlyMargin d ρ hr ht₀ ht₃
    fun f e he hIco ↦ ?_
  by_cases hf : f ∈ regulatedFlightSet entryTime d ρ
  · exact hf
  · rw [fpfsSingleDelay_eq_zero_of_not_mem entryTime earlyMargin d ρ hf, add_zero] at hIco
    have hlo : t ≤ entryBin (e + d f) := by
      rw [entryBin_def, Int.le_floor, le_div_iff₀ binWidth_pos]; exact hIco.1
    have hhi : entryBin (e + d f) < t + 4 := by
      rw [entryBin_def, Int.floor_lt, div_lt_iff₀ binWidth_pos]; exact hIco.2
    exact mem_regulatedFlightSet_iff.mpr
      ⟨e, he, hwin (mem_discreteInterval_iff.mpr ⟨hlo, by omega⟩), hsel f⟩

/-! ### Sequential versus MPR Arbitration and Network Objective Function -/

/-- Cumulative flight delay vector induced by applying regulations in `s` sequentially. -/
noncomputable def sequentialPlanDelay {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (s : RegulationPlan V F) : F → ℝ :=
  s.foldl (fun d ρ f ↦ d f + fpfsSingleDelay entryTime earlyMargin d ρ f) 0

/-- Definitional unfolding of `sequentialPlanDelay`. -/
lemma sequentialPlanDelay_def {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (s : RegulationPlan V F) :
    sequentialPlanDelay entryTime earlyMargin s =
      s.foldl (fun d ρ f ↦ d f + fpfsSingleDelay entryTime earlyMargin d ρ f) 0 := by rfl

/-- An empty regulation plan induces zero flight delay. -/
@[simp]
lemma sequentialPlanDelay_nil {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) :
    sequentialPlanDelay entryTime earlyMargin ([] : RegulationPlan V F) = 0 := by rfl

/-- Concatenating two regulation plans continues the sequential fold from the first plan's state. -/
lemma sequentialPlanDelay_append {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (s₁ s₂ : RegulationPlan V F) :
    sequentialPlanDelay entryTime earlyMargin (s₁ ++ s₂) =
      s₂.foldl (fun d ρ f ↦ d f + fpfsSingleDelay entryTime earlyMargin d ρ f)
        (sequentialPlanDelay entryTime earlyMargin s₁) := by
  simp [sequentialPlanDelay, List.foldl_append]

/-- Appending one regulation adds its single-regulation FPFS delay on the mutated state. -/
@[simp]
lemma sequentialPlanDelay_append_singleton {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ)
    (s : RegulationPlan V F) (ρ : Regulation V F) :
    sequentialPlanDelay entryTime earlyMargin (s ++ [ρ]) =
      fun f ↦ sequentialPlanDelay entryTime earlyMargin s f +
        fpfsSingleDelay entryTime earlyMargin
          (sequentialPlanDelay entryTime earlyMargin s) ρ f := by
  simp [sequentialPlanDelay_append]

/-- Sequential cumulative flight delay is nonnegative whenever all rates satisfy `1 ≤ ρ.rate`. -/
theorem sequentialPlanDelay_nonneg {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ)
    (s : RegulationPlan V F) (hs : ∀ ρ ∈ s, 1 ≤ ρ.rate) (f : F) :
    0 ≤ sequentialPlanDelay entryTime earlyMargin s f := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton init ρ ih =>
    rw [sequentialPlanDelay_append_singleton]
    have hinit := ih (fun r hr ↦ hs r (List.mem_append_left _ hr))
    have hstep := fpfsSingleDelay_nonneg entryTime earlyMargin
      (sequentialPlanDelay entryTime earlyMargin init) ρ
      (hs ρ (List.mem_append_right _ (List.mem_singleton.mpr rfl))) f
    linarith

/-- Batch Most Penalizing Regulation (MPR) delay assigned to flight `f`, taking the maximum of
initial-state (`d = 0`) single-regulation delays across `s`. -/
noncomputable def mprPlanDelay {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (s : RegulationPlan V F) (f : F) : ℝ :=
  s.foldr (fun ρ acc ↦ max (fpfsSingleDelay entryTime earlyMargin 0 ρ f) acc) 0

/-- Definitional unfolding of `mprPlanDelay`. -/
lemma mprPlanDelay_def {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (s : RegulationPlan V F) (f : F) :
    mprPlanDelay entryTime earlyMargin s f =
      s.foldr (fun ρ acc ↦ max (fpfsSingleDelay entryTime earlyMargin 0 ρ f) acc) 0 := by rfl

/-- An empty plan assigns zero MPR delay. -/
@[simp]
lemma mprPlanDelay_nil {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (f : F) :
    mprPlanDelay entryTime earlyMargin ([] : RegulationPlan V F) f = 0 := by rfl

/-- Prepending a regulation takes the maximum with its initial-state single-regulation delay. -/
@[simp]
lemma mprPlanDelay_cons {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ)
    (ρ : Regulation V F) (s : RegulationPlan V F) (f : F) :
    mprPlanDelay entryTime earlyMargin (ρ :: s) f =
      max (fpfsSingleDelay entryTime earlyMargin 0 ρ f)
        (mprPlanDelay entryTime earlyMargin s f) := by rfl

private lemma eq_of_perm_of_pairwise {α : Type*} {r : α → α → Prop} [Std.Antisymm r]
    {l₁ l₂ : List α} (hp : l₁.Perm l₂) (h₁ : l₁.Pairwise r) (h₂ : l₂.Pairwise r) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a as ih =>
    cases l₂ with
    | nil => cases hp.symm.nil_eq
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with h | ha_bs
        · exact h
        · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with h | hb_as
          · exact h.symm
          · exact Std.Antisymm.antisymm _ _ (h₁.1 b hb_as) (h₂.1 a ha_bs)
      subst hab
      exact congrArg (a :: ·) (ih hp.cons_inv h₁.2 h₂.2)

private lemma orderedRegulatedFlights_eq_of_forall_mem {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (d : F → ℝ) (ρ : Regulation V F) (l : List F)
    (hnodup : l.Nodup) (hpw : l.Pairwise (entryTieBreakRel entryTime d ρ))
    (hmem : ∀ f, f ∈ l ↔ f ∈ regulatedFlightSet entryTime d ρ) :
    orderedRegulatedFlights entryTime d ρ = l := by
  classical
  have hperm : (orderedRegulatedFlights entryTime d ρ).Perm l := by
    rw [List.perm_ext_iff_of_nodup (orderedRegulatedFlights_nodup entryTime d ρ) hnodup]
    intro f; rw [mem_orderedRegulatedFlights_iff, hmem]
  exact eq_of_perm_of_pairwise hperm
    ((regulatedFlightSet entryTime d ρ).pairwise_sort (entryTieBreakRel entryTime d ρ)) hpw

private lemma fpfsSingleDelay_eq_of_ordered {V F : Type*} [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (earlyMargin : ℝ) (d : F → ℝ) (ρ : Regulation V F)
    (l : List F) (hord : orderedRegulatedFlights entryTime d ρ = l)
    (j : ℕ) (hj : j < l.length) (f : F) (hf : l[j] = f) {e : ℝ}
    (he : entryTime ρ.controlVol f = some e) :
    fpfsSingleDelay entryTime earlyMargin d ρ f =
      slotTime (slotAnchor ρ.tStart earlyMargin) ρ.rate
        ((fifoSlotIndices (slotAnchor ρ.tStart earlyMargin) (slotSpacing ρ.rate)
          (l.map fun g ↦ (postEntryTime entryTime d ρ.controlVol g).getD 0))[j]'(by
            rw [fifoSlotIndices_length, List.length_map]; exact hj)) - (e + d f) := by
  have hj' : j < (orderedRegulatedFlights entryTime d ρ).length := by rwa [hord]
  have hget : (orderedRegulatedFlights entryTime d ρ)[j] = f := by simp [hord, hf]
  have h := fpfsSingleDelay_getElem entryTime earlyMargin d ρ j hj' (by rwa [hget])
  rw [hget] at h; rw [h]; simp [hord]

/-- Concrete three-regulation schedule on three volumes and three flights separating batch MPR
delay arbitration (`7` minutes from single-regulation delays `7`, `3`, `4`) from sequential FPFS
arbitration (`8` minutes via cumulative delays `7`, `7`, `8`). -/
theorem exists_figure3_mpr_vs_sequential_arbitration :
    ∃ (entryTime : Fin 3 → Fin 3 → Option ℝ) (earlyMargin : ℝ) (f₀ : Fin 3)
      (ρ₁ ρ₂ ρ₃ : Regulation (Fin 3) (Fin 3)),
      1 ≤ ρ₁.rate ∧ 1 ≤ ρ₂.rate ∧ 1 ≤ ρ₃.rate ∧
      fpfsSingleDelay entryTime earlyMargin 0 ρ₁ f₀ = 7 ∧
      fpfsSingleDelay entryTime earlyMargin 0 ρ₂ f₀ = 3 ∧
      fpfsSingleDelay entryTime earlyMargin 0 ρ₃ f₀ = 4 ∧
      mprPlanDelay entryTime earlyMargin [ρ₁, ρ₂, ρ₃] f₀ = 7 ∧
      sequentialPlanDelay entryTime earlyMargin [ρ₁] f₀ = 7 ∧
      sequentialPlanDelay entryTime earlyMargin [ρ₁, ρ₂] f₀ = 7 ∧
      sequentialPlanDelay entryTime earlyMargin [ρ₁, ρ₂, ρ₃] f₀ = 8 ∧
      mprPlanDelay entryTime earlyMargin [ρ₁, ρ₂, ρ₃] f₀ ≠
        sequentialPlanDelay entryTime earlyMargin [ρ₁, ρ₂, ρ₃] f₀ := by
  let entryTime : Fin 3 → Fin 3 → Option ℝ
    | 0, 0 => some 15 | 0, 2 => some 18 | 1, 2 => some 16
    | 2, 1 => some 15 | 2, 2 => some 15 | _, _ => none
  let ρ₁ : Regulation (Fin 3) (Fin 3) := ⟨0, 1, 2, 6, fun _ ↦ true⟩
  let ρ₂ : Regulation (Fin 3) (Fin 3) := ⟨1, 1, 2, 15, fun _ ↦ true⟩
  let ρ₃ : Regulation (Fin 3) (Fin 3) := ⟨2, 1, 2, 15, fun _ ↦ true⟩
  have hbin1 : ∀ x : ℝ, 15 ≤ x → x < 30 → entryBin x = 1 := fun x hlo hhi ↦ by
    rw [entryBin_eq_iff, binWidth_def]; push_cast; exact ⟨by linarith, by linarith⟩
  have hb15 := hbin1 15 (by norm_num) (by norm_num)
  have hb16 := hbin1 16 (by norm_num) (by norm_num)
  have hb18 := hbin1 18 (by norm_num) (by norm_num)
  have hb22 := hbin1 (15 + 7) (by norm_num) (by norm_num)
  have hb23 := hbin1 (16 + 7) (by norm_num) (by norm_num)
  have hord1 : orderedRegulatedFlights entryTime 0 ρ₁ = [0, 2] := by
    refine orderedRegulatedFlights_eq_of_forall_mem entryTime 0 ρ₁ [0, 2] (by decide) ?_ ?_
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hx]; left; norm_num [postEntryTime, entryTime, ρ₁]
    · intro f; fin_cases f <;> simp [entryTime, ρ₁, releaseMargin, hb15, hb18]
  have hord2_0 : orderedRegulatedFlights entryTime 0 ρ₂ = [2] := by
    refine orderedRegulatedFlights_eq_of_forall_mem entryTime 0 ρ₂ [2] (by decide) (by simp) ?_
    intro f; fin_cases f <;> simp [entryTime, ρ₂, releaseMargin, hb16]
  have hord3_0 : orderedRegulatedFlights entryTime 0 ρ₃ = [1, 2] := by
    refine orderedRegulatedFlights_eq_of_forall_mem entryTime 0 ρ₃ [1, 2] (by decide) ?_ ?_
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hx]; right
      exact ⟨by norm_num [postEntryTime, entryTime, ρ₃], by decide⟩
    · intro f; fin_cases f <;> simp [entryTime, ρ₃, releaseMargin, hb15]
  have hc0_10 : ⌈((15 : ℝ) - 15) / 10⌉ = 0 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc3_10 : ⌈((18 : ℝ) - 15) / 10⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc1_4 : ⌈((16 : ℝ) - 15) / 4⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc0_4 : ⌈((15 : ℝ) - 15) / 4⌉ = 0 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc8_4 : ⌈((23 : ℝ) - 15) / 4⌉ = 2 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc7_4 : ⌈((22 : ℝ) - 15) / 4⌉ = 2 := Int.ceil_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hd1_f0 : fpfsSingleDelay entryTime 0 0 ρ₁ 2 = 7 := by
    rw [fpfsSingleDelay_eq_of_ordered entryTime 0 0 ρ₁ [0, 2] hord1 1 (by decide) 2 rfl rfl]
    norm_num [postEntryTime, entryTime, ρ₁, slotAnchor, binWidth_def, slotSpacing,
      fifoSlotIndices, fifoSlotIndicesAux, slotTime, hc0_10, hc3_10]
  have hd1_f1 : fpfsSingleDelay entryTime 0 0 ρ₁ 1 = 0 :=
    fpfsSingleDelay_eq_zero_of_not_mem entryTime 0 0 ρ₁ (by simp [entryTime, ρ₁])
  have hd2_0 : fpfsSingleDelay entryTime 0 0 ρ₂ 2 = 3 := by
    rw [fpfsSingleDelay_eq_of_ordered entryTime 0 0 ρ₂ [2] hord2_0 0 (by decide) 2 rfl rfl]
    norm_num [postEntryTime, entryTime, ρ₂, slotAnchor, binWidth_def, slotSpacing,
      fifoSlotIndices, fifoSlotIndicesAux, slotTime, hc1_4]
  have hd3_0 : fpfsSingleDelay entryTime 0 0 ρ₃ 2 = 4 := by
    rw [fpfsSingleDelay_eq_of_ordered entryTime 0 0 ρ₃ [1, 2] hord3_0 1 (by decide) 2 rfl rfl]
    norm_num [postEntryTime, entryTime, ρ₃, slotAnchor, binWidth_def, slotSpacing,
      fifoSlotIndices, fifoSlotIndicesAux, slotTime, hc0_4]
  have hmpr : mprPlanDelay entryTime 0 [ρ₁, ρ₂, ρ₃] 2 = 7 := by
    norm_num [mprPlanDelay, hd1_f0, hd2_0, hd3_0]
  let d₁ := sequentialPlanDelay entryTime 0 [ρ₁]
  have hd₁_2 : d₁ 2 = 7 := by simp [d₁, sequentialPlanDelay, hd1_f0]
  have hd₁_1 : d₁ 1 = 0 := by simp [d₁, sequentialPlanDelay, hd1_f1]
  have hord2_seq : orderedRegulatedFlights entryTime d₁ ρ₂ = [2] := by
    refine orderedRegulatedFlights_eq_of_forall_mem entryTime d₁ ρ₂ [2] (by decide) (by simp) ?_
    intro f; fin_cases f <;> simp [entryTime, ρ₂, releaseMargin, hd₁_2, hb23]
  have hstep2_2 : fpfsSingleDelay entryTime 0 d₁ ρ₂ 2 = 0 := by
    rw [fpfsSingleDelay_eq_of_ordered entryTime 0 d₁ ρ₂ [2] hord2_seq 0 (by decide) 2 rfl rfl]
    norm_num [postEntryTime, entryTime, ρ₂, hd₁_2, slotAnchor, binWidth_def, slotSpacing,
      fifoSlotIndices, fifoSlotIndicesAux, slotTime, hc8_4]
  have hstep2_1 : fpfsSingleDelay entryTime 0 d₁ ρ₂ 1 = 0 :=
    fpfsSingleDelay_eq_zero_of_not_mem entryTime 0 d₁ ρ₂ (by simp [entryTime, ρ₂])
  let d₂ := sequentialPlanDelay entryTime 0 [ρ₁, ρ₂]
  have hd₂_2 : d₂ 2 = 7 := by
    change sequentialPlanDelay entryTime 0 ([ρ₁] ++ [ρ₂]) 2 = 7
    rw [sequentialPlanDelay_append_singleton]; dsimp only; linarith [hd₁_2, hstep2_2]
  have hd₂_1 : d₂ 1 = 0 := by
    change sequentialPlanDelay entryTime 0 ([ρ₁] ++ [ρ₂]) 1 = 0
    rw [sequentialPlanDelay_append_singleton]; dsimp only; linarith [hd₁_1, hstep2_1]
  have hord3_seq : orderedRegulatedFlights entryTime d₂ ρ₃ = [1, 2] := by
    refine orderedRegulatedFlights_eq_of_forall_mem entryTime d₂ ρ₃ [1, 2] (by decide) ?_ ?_
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hx]; left
      norm_num [postEntryTime, entryTime, ρ₃, hd₂_1, hd₂_2]
    · intro f; fin_cases f <;> simp [entryTime, ρ₃, releaseMargin, hd₂_1, hd₂_2, hb15, hb22]
  have hstep3_2 : fpfsSingleDelay entryTime 0 d₂ ρ₃ 2 = 1 := by
    rw [fpfsSingleDelay_eq_of_ordered entryTime 0 d₂ ρ₃ [1, 2] hord3_seq 1 (by decide) 2 rfl rfl]
    norm_num [postEntryTime, entryTime, ρ₃, hd₂_1, hd₂_2, slotAnchor, binWidth_def, slotSpacing,
      fifoSlotIndices, fifoSlotIndicesAux, slotTime, hc0_4, hc7_4]
  have hd₃_2 : sequentialPlanDelay entryTime 0 [ρ₁, ρ₂, ρ₃] 2 = 8 := by
    change sequentialPlanDelay entryTime 0 ([ρ₁, ρ₂] ++ [ρ₃]) 2 = 8
    rw [sequentialPlanDelay_append_singleton]; dsimp only; linarith [hd₂_2, hstep3_2]
  exact ⟨entryTime, 0, 2, ρ₁, ρ₂, ρ₃, by decide, by decide, by decide,
    hd1_f0, hd2_0, hd3_0, hmpr, hd₁_2, hd₂_2, hd₃_2, by linarith⟩

/-- Network capacity-overload objective $J_{\mathrm{CAP}} = \sum_{v \in \mathcal{V}}
\sum_{t \in \mathcal{T}} (D_{v,t} - C_{v,t})_+$ under flight delay vector `d`. -/
noncomputable def capObjective {V F : Type*} [Fintype V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ) : ℝ :=
  ∑ v : V, ∑ t ∈ timeBinSet,
    (overload (rollingDemandWithDelay entryTime d v t) (cap v t) : ℝ)

/-- Definitional unfolding of `capObjective`. -/
lemma capObjective_def {V F : Type*} [Fintype V] [Fintype F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ) (d : F → ℝ) :
    capObjective entryTime cap d =
      ∑ v : V, ∑ t ∈ timeBinSet,
        (overload (rollingDemandWithDelay entryTime d v t) (cap v t) : ℝ) := by rfl

/-- Total flight-delay objective $J_{\mathrm{DELAY}} = \sum_{f \in \mathcal{F}} d_f$. -/
noncomputable def delayObjective {F : Type*} [Fintype F] (d : F → ℝ) : ℝ := ∑ f : F, d f

/-- Definitional unfolding of `delayObjective`. -/
lemma delayObjective_def {F : Type*} [Fintype F] (d : F → ℝ) :
    delayObjective d = ∑ f : F, d f := by rfl

/-- Scalar network regulation-plan objective $J(s) = J_{\mathrm{CAP}}(s) + w_{\mathrm{DELAY}}
J_{\mathrm{DELAY}}(s)$ evaluated under sequential FPFS delay arbitration. -/
noncomputable def planObjective {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s : RegulationPlan V F) : ℝ :=
  capObjective entryTime cap (sequentialPlanDelay entryTime earlyMargin s) +
    wDelay * delayObjective (sequentialPlanDelay entryTime earlyMargin s)

/-- Definitional unfolding of `planObjective`. -/
lemma planObjective_def {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s : RegulationPlan V F) :
    planObjective entryTime cap earlyMargin wDelay s =
      capObjective entryTime cap (sequentialPlanDelay entryTime earlyMargin s) +
        wDelay * delayObjective (sequentialPlanDelay entryTime earlyMargin s) := by rfl

/-- Two-weight network regulation-plan objective $w_{\mathrm{CAP}} J_{\mathrm{CAP}}(s) +
w_{\mathrm{DELAY}} J_{\mathrm{DELAY}}(s)$. -/
noncomputable def weightedPlanObjective {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wCap wDelay : ℝ) (s : RegulationPlan V F) : ℝ :=
  wCap * capObjective entryTime cap (sequentialPlanDelay entryTime earlyMargin s) +
    wDelay * delayObjective (sequentialPlanDelay entryTime earlyMargin s)

/-- Definitional unfolding of `weightedPlanObjective`. -/
lemma weightedPlanObjective_def {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wCap wDelay : ℝ) (s : RegulationPlan V F) :
    weightedPlanObjective entryTime cap earlyMargin wCap wDelay s =
      wCap * capObjective entryTime cap (sequentialPlanDelay entryTime earlyMargin s) +
        wDelay * delayObjective (sequentialPlanDelay entryTime earlyMargin s) := by rfl

/-- Setting unit capacity weight $w_{\mathrm{CAP}} = 1$ in `weightedPlanObjective` recovers
`planObjective`. -/
@[simp]
lemma weightedPlanObjective_one_cap {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s : RegulationPlan V F) :
    weightedPlanObjective entryTime cap earlyMargin 1 wDelay s =
      planObjective entryTime cap earlyMargin wDelay s := by
  simp [weightedPlanObjective, planObjective]

/-- Single-step objective reduction $\Delta J(s, \rho) = J(s) - J(s \mathbin{\Vert} [\rho])$
achieved by appending regulation `ρ` to partial plan `s`. -/
noncomputable def stepImprovement {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s : RegulationPlan V F) (ρ : Regulation V F) : ℝ :=
  planObjective entryTime cap earlyMargin wDelay s -
    planObjective entryTime cap earlyMargin wDelay (s ++ [ρ])

/-- Definitional unfolding of `stepImprovement`. -/
lemma stepImprovement_def {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s : RegulationPlan V F) (ρ : Regulation V F) :
    stepImprovement entryTime cap earlyMargin wDelay s ρ =
      planObjective entryTime cap earlyMargin wDelay s -
        planObjective entryTime cap earlyMargin wDelay (s ++ [ρ]) := by rfl

/-- `planObjective` is nonnegative whenever `0 ≤ wDelay` and every regulation in `s` has positive
rate `1 ≤ ρ.rate`. -/
theorem planObjective_nonneg {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin : ℝ) {wDelay : ℝ} (hw : 0 ≤ wDelay)
    (s : RegulationPlan V F) (hs : ∀ ρ ∈ s, 1 ≤ ρ.rate) :
    0 ≤ planObjective entryTime cap earlyMargin wDelay s := by
  rw [planObjective_def]
  have hcap : 0 ≤ capObjective entryTime cap (sequentialPlanDelay entryTime earlyMargin s) := by
    refine Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
    rw [cast_overload, posPart_def]; exact le_max_right _ _
  have hdel : 0 ≤ delayObjective (sequentialPlanDelay entryTime earlyMargin s) :=
    Finset.sum_nonneg fun f _ ↦ sequentialPlanDelay_nonneg entryTime earlyMargin s hs f
  exact add_nonneg hcap (mul_nonneg hw hdel)

private lemma sum_stepImprovement_take {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s : RegulationPlan V F) (n : ℕ) (hn : n ≤ s.length) :
    (∑ k : Fin n,
      stepImprovement entryTime cap earlyMargin wDelay
        (s.take k.1) (s[k.1]'(Nat.lt_of_lt_of_le k.2 hn))) =
      planObjective entryTime cap earlyMargin wDelay [] -
        planObjective entryTime cap earlyMargin wDelay (s.take n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt : n < s.length := hn
    have htake : s.take n ++ [s[n]] = s.take (n + 1) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hn), stepImprovement_def, htake]; ring

/-- Telescoping identity: summing single-step improvements along the prefixes of a regulation plan
`s` recovers the total objective reduction $J([]) - J(s)$ from the unregulated baseline. -/
theorem sum_stepImprovement_telescope {V F : Type*} [Fintype V] [Fintype F] [LinearOrder F]
    (entryTime : V → F → Option ℝ) (cap : V → ℤ → ℕ)
    (earlyMargin wDelay : ℝ) (s : RegulationPlan V F) :
    (∑ k : Fin s.length,
      stepImprovement entryTime cap earlyMargin wDelay (s.take k.1) (s[k.1]'k.2)) =
      planObjective entryTime cap earlyMargin wDelay [] -
        planObjective entryTime cap earlyMargin wDelay s := by
  simpa [List.take_length] using
    sum_stepImprovement_take entryTime cap earlyMargin wDelay s s.length le_rfl

end Papers.arxiv_2604_19641
