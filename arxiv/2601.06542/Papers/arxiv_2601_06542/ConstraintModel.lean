module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Corentin Juvigny, Antonín Novák, Jan Mandík, Zdeněk Hanzálek, "Resource-constrained Project
Scheduling with Time-of-Use Energy Tariffs and Machine States: A Logic-based Benders Decomposition
Approach", arXiv:2601.06542, https://arxiv.org/abs/2601.06542. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2601_06542.SpacesExtraction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4 Monolithic Constraint Programming Model and Soundness

Formalization of the Constraint Programming (CP) model in Section 4 of Corentin Juvigny, Antonín
Novák, Jan Mandík, and Zdeněk Hanzálek (*Resource-constrained Project Scheduling with Time-of-Use
Energy Tariffs and Machine States: A Logic-based Benders Decomposition Approach*,
`arXiv:2601.06542v2`):

1. **Optional transition interval variables**: `Papers.arxiv_2601_06542.cpMaxTransLen`,
   `Papers.arxiv_2601_06542.cpTransCount`, and `Papers.arxiv_2601_06542.OptTransInterval`
   modeling optional interval variables `\zeta_{lk}` of length `l ∈ {1, ..., l_max}` and index
   `k ∈ {1, ..., K(l)}` (`K(l) = ⌊l_max / l⌋`).
2. **CP feasibility & objectives**: `Papers.arxiv_2601_06542.IsMonolithicCPFeasible`,
   `Papers.arxiv_2601_06542.monolithicCPTEC`, and `Papers.arxiv_2601_06542.monolithicCPObj`,
   formalizing constraints `\eqref{eq:freecp-startof}`–`\eqref{eq:freecp-precedence-relations}`
   together with SPACES transition admissibility.
3. **Soundness**: `Papers.arxiv_2601_06542.isFullFeasible_of_isMonolithicCPFeasible`
   reconstructing a `StatePath` with exact TEC preservation
   `p.energyCost I.energyCost = monolithicCPTEC I σ ζ`. (Completeness and the Figure 5 witness
   appear in `Papers.arxiv_2601_06542.ConstraintModelComplete`.)

## Main declarations

- **Transition bounds & optional intervals**: `Papers.arxiv_2601_06542.cpMaxTransLen`,
  `Papers.arxiv_2601_06542.cpTransCount`, `Papers.arxiv_2601_06542.OptTransInterval`.
- **CP model & objectives**: `Papers.arxiv_2601_06542.IsCPNoOverlap`,
  `Papers.arxiv_2601_06542.IsMonolithicCPFeasible`,
  `Papers.arxiv_2601_06542.monolithicCPTEC`, `Papers.arxiv_2601_06542.monolithicCPObj`.
- **Soundness**: `Papers.arxiv_2601_06542.isFullFeasible_of_isMonolithicCPFeasible`.

## Source correspondence

Corresponds to `main_arxiv.tex`, Section 4
(`\label{sec:constraint_programming}`, lines 580–690):
- Optional interval lengths & multiplicities (lines 585–590): `cpMaxTransLen`, `cpTransCount`,
  `OptTransInterval`.
- Objective (lines 639–655): `monolithicCPTEC`, `monolithicCPObj`.
- Constraints `\eqref{eq:freecp-startof}`–`\eqref{eq:freecp-precedence-relations}` (lines
  660–685): `IsMonolithicCPFeasible`.

## Source formalization notes

- Figure 5 (`main_arxiv.tex`,
  line 627) was fixed in `arXiv:2601.06542v2` to label `[0, 3]` as `\zeta_{3,1}`
  (`fig4_and_fig5_v2_verified`).
- Section 4 (`main_arxiv.tex`, line 642) defines `c^{space}_l[i] = c^*(i, i + l)` over
  `i ∈ {1, ..., h - l + 1}`, which omits `i = 0` (used by `\zeta_{3,1}` starting at `0` in Figure 5
  and `\eqref{eq:freecp-startof}`) and evaluates past the horizon `h` at `i = h - l + 1`.
  `monolithicCPTEC` uses 0-based `spacesSegCostReal I s (s + l)` (verified by
  `erratum_cp_cspace_indexing`).
-/

@[expose] public section

namespace Papers.arxiv_2601_06542

/-! ### 1. Transition length bounds and optional interval variables -/

section OptionalIntervals

variable {Task Res : Type*}

/-- Upper bound `l_max = h - ∑_{j ∈ J} p_j` on the duration of optimal SPACES transitions. -/
def cpMaxTransLen [Fintype Task] (I : RCPSPTOUInstance Task Res) : ℕ :=
  I.horizon - ∑ j ∈ energyTasksFinset I, I.procTime j

lemma cpMaxTransLen_def [Fintype Task] (I : RCPSPTOUInstance Task Res) :
    cpMaxTransLen I = I.horizon - ∑ j ∈ energyTasksFinset I, I.procTime j := rfl

/-- Multiplicity `K(l) = ⌊l_max / l⌋` of optional transition variables of length `l`. -/
def cpTransCount (lMax l : ℕ) : ℕ :=
  lMax / l

lemma cpTransCount_def (lMax l : ℕ) : cpTransCount lMax l = lMax / l := rfl

/-- Optional interval variable `\zeta_{lk}` of fixed length `l` when present, starting at
0-indexed time `s : ℕ`, or `absent` when unused (`LengthOf = 0`). -/
inductive OptTransInterval : Type
  /-- Interval variable is not present in the schedule. -/
  | absent
  /-- Interval variable is present and starts at 0-indexed time `start`. -/
  | present (start : ℕ)
  deriving DecidableEq, Repr

namespace OptTransInterval

/-- Presence indicator `\textsc{PresenceOf}(\zeta)` (`1` if present, `0` if absent). -/
def presenceVal : OptTransInterval → ℕ
  | .absent => 0
  | .present _ => 1

@[simp, grind =] lemma presenceVal_absent : absent.presenceVal = 0 := rfl

@[simp, grind =] lemma presenceVal_present (s : ℕ) : (present s).presenceVal = 1 := rfl

/-- Active duration `\textsc{LengthOf}(\zeta)` of an optional interval of nominal length `l`
(`l` when present, `0` when absent). -/
def len (l : ℕ) : OptTransInterval → ℕ
  | .absent => 0
  | .present _ => l

@[simp, grind =] lemma len_absent (l : ℕ) : absent.len l = 0 := rfl

@[simp, grind =] lemma len_present (l s : ℕ) : (present s).len l = l := rfl

/-- Start time of an `OptTransInterval` (`s` when present, `0` when absent). -/
def startOrZero : OptTransInterval → ℕ
  | .absent => 0
  | .present s => s

@[simp, grind =] lemma startOrZero_absent : absent.startOrZero = 0 := rfl

@[simp, grind =] lemma startOrZero_present (s : ℕ) : (present s).startOrZero = s := rfl

end OptTransInterval

end OptionalIntervals

/-! ### 2. Monolithic CP feasibility and objectives -/

section MonolithicCP

variable {Task Res : Type*} [Fintype Task]

/-- Non-overlapping predicate `\textsc{NoOverlap}` on the `R₀` machine intervals: energy-intensive
tasks `{ξ_j : j ∈ J}` and present optional transition intervals `{ζ_{lk} : 1 ≤ l ≤ l_max,
1 ≤ k ≤ K(l)}` are pairwise interior-disjoint. -/
def IsCPNoOverlap (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval) : Prop :=
  (∀ j₁ ∈ energyTasksFinset I, ∀ j₂ ∈ energyTasksFinset I, j₁ ≠ j₂ →
      σ j₁ + I.procTime j₁ ≤ σ j₂ ∨ σ j₂ + I.procTime j₂ ≤ σ j₁) ∧
    (∀ j ∈ energyTasksFinset I,
      ∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
      ∀ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
      ∀ s : ℕ, ζ l k = .present s →
        σ j + I.procTime j ≤ s ∨ s + l ≤ σ j) ∧
    (∀ l₁ ∈ Finset.Icc 1 (cpMaxTransLen I),
      ∀ k₁ ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l₁), ∀ s₁ : ℕ,
      ∀ l₂ ∈ Finset.Icc 1 (cpMaxTransLen I),
      ∀ k₂ ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l₂), ∀ s₂ : ℕ,
        (l₁, k₁) ≠ (l₂, k₂) → ζ l₁ k₁ = .present s₁ → ζ l₂ k₂ = .present s₂ →
          s₁ + l₁ ≤ s₂ ∨ s₂ + l₂ ≤ s₁)

lemma isCPNoOverlap_def (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval) :
    IsCPNoOverlap I σ ζ =
      ((∀ j₁ ∈ energyTasksFinset I, ∀ j₂ ∈ energyTasksFinset I, j₁ ≠ j₂ →
          σ j₁ + I.procTime j₁ ≤ σ j₂ ∨ σ j₂ + I.procTime j₂ ≤ σ j₁) ∧
        (∀ j ∈ energyTasksFinset I,
          ∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
          ∀ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
          ∀ s : ℕ, ζ l k = .present s →
            σ j + I.procTime j ≤ s ∨ s + l ≤ σ j) ∧
        (∀ l₁ ∈ Finset.Icc 1 (cpMaxTransLen I),
          ∀ k₁ ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l₁), ∀ s₁ : ℕ,
          ∀ l₂ ∈ Finset.Icc 1 (cpMaxTransLen I),
          ∀ k₂ ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l₂), ∀ s₂ : ℕ,
            (l₁, k₁) ≠ (l₂, k₂) → ζ l₁ k₁ = .present s₁ → ζ l₂ k₂ = .present s₂ →
              s₁ + l₁ ≤ s₂ ∨ s₂ + l₂ ≤ s₁)) := rfl

/-- Feasibility predicate for the Section 4 Monolithic CP model:
1. every present `ζ l k = .present s` ends within `I.horizon` (`s + l ≤ I.horizon`) and corresponds
   to a finite-cost SPACES segment (`spacesSegCost I s (s + l) ≠ ⊤`);
2. same-length optional intervals respect contiguous symmetry-breaking presence ordering
   (`\eqref{eq:freecp-precence-ordering-1}`) and sequential order
   (`\eqref{eq:freecp-precence-ordering-2}`);
3. energy-intensive tasks satisfy warm-up (`\eqref{eq:freecp-minimum-start}`) and shut-down
   (`\eqref{eq:freecp-maximum-end}`) boundary bounds;
4. all tasks complete within `I.horizon` (`\eqref{eq:freecp-horizon}`);
5. `R₀` tasks and present transitions satisfy `IsCPNoOverlap` (`\eqref{eq:freecp-nooverlap}`) and
   exact complementary length sum `l_max` (`\eqref{eq:freecp-length-lmax}`);
6. all renewable resource capacities (`\eqref{eq:freecp-resource-capacity}`) and precedence
   relations (`\eqref{eq:freecp-precedence-relations}`) hold. -/
def IsMonolithicCPFeasible (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval) : Prop :=
  (∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
    ∀ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
    ∀ s : ℕ, ζ l k = .present s →
      s + l ≤ I.horizon ∧ spacesSegCost I s (s + l) ≠ ⊤) ∧
    (∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
      ∀ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l - 1),
        (ζ l (k + 1)).presenceVal ≤ (ζ l k).presenceVal ∧
          ∀ s₁ s₂ : ℕ, ζ l k = .present s₁ → ζ l (k + 1) = .present s₂ → s₁ + l ≤ s₂) ∧
    (∀ j ∈ energyTasksFinset I,
      (match I.diagram.warmUpTime with | ⊤ => False | (t : ℕ) => 1 + t ≤ σ j) ∧
        (match I.diagram.shutDownTime with
          | ⊤ => False | (t : ℕ) => σ j + I.procTime j + t + 1 ≤ I.horizon)) ∧
    (∀ j : Task, σ j + I.procTime j ≤ I.horizon) ∧
    IsCPNoOverlap I σ ζ ∧
    (∑ l ∈ Finset.Icc 1 (cpMaxTransLen I),
      ∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l), (ζ l k).len l =
        cpMaxTransLen I) ∧
    (∀ k : Res, ∀ i ∈ horizonSet I.horizon,
      ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k) ∧
    ∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v

lemma isMonolithicCPFeasible_def (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval) :
    IsMonolithicCPFeasible I σ ζ =
      ((∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
        ∀ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
        ∀ s : ℕ, ζ l k = .present s →
          s + l ≤ I.horizon ∧ spacesSegCost I s (s + l) ≠ ⊤) ∧
        (∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
          ∀ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l - 1),
            (ζ l (k + 1)).presenceVal ≤ (ζ l k).presenceVal ∧
              ∀ s₁ s₂ : ℕ, ζ l k = .present s₁ → ζ l (k + 1) = .present s₂ → s₁ + l ≤ s₂) ∧
        (∀ j ∈ energyTasksFinset I,
          (match I.diagram.warmUpTime with | ⊤ => False | (t : ℕ) => 1 + t ≤ σ j) ∧
            (match I.diagram.shutDownTime with
              | ⊤ => False | (t : ℕ) => σ j + I.procTime j + t + 1 ≤ I.horizon)) ∧
        (∀ j : Task, σ j + I.procTime j ≤ I.horizon) ∧
        IsCPNoOverlap I σ ζ ∧
        (∑ l ∈ Finset.Icc 1 (cpMaxTransLen I),
          ∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l), (ζ l k).len l =
            cpMaxTransLen I) ∧
        (∀ k : Res, ∀ i ∈ horizonSet I.horizon,
          ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k) ∧
        ∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v) := rfl

@[simp, grind =]
lemma isMonolithicCPFeasible_iff {I : RCPSPTOUInstance Task Res}
    {σ : Task → ℕ} {ζ : ℕ → ℕ → OptTransInterval} :
    IsMonolithicCPFeasible I σ ζ ↔
      (∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
        ∀ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
        ∀ s : ℕ, ζ l k = .present s →
          s + l ≤ I.horizon ∧ spacesSegCost I s (s + l) ≠ ⊤) ∧
        (∀ l ∈ Finset.Icc 1 (cpMaxTransLen I),
          ∀ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l - 1),
            (ζ l (k + 1)).presenceVal ≤ (ζ l k).presenceVal ∧
              ∀ s₁ s₂ : ℕ, ζ l k = .present s₁ → ζ l (k + 1) = .present s₂ → s₁ + l ≤ s₂) ∧
        (∀ j ∈ energyTasksFinset I,
          (match I.diagram.warmUpTime with | ⊤ => False | (t : ℕ) => 1 + t ≤ σ j) ∧
            (match I.diagram.shutDownTime with
              | ⊤ => False | (t : ℕ) => σ j + I.procTime j + t + 1 ≤ I.horizon)) ∧
        (∀ j : Task, σ j + I.procTime j ≤ I.horizon) ∧
        IsCPNoOverlap I σ ζ ∧
        (∑ l ∈ Finset.Icc 1 (cpMaxTransLen I),
          ∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l), (ζ l k).len l =
            cpMaxTransLen I) ∧
        (∀ k : Res, ∀ i ∈ horizonSet I.horizon,
          ∑ j ∈ activeTasksAt I σ i, I.req j k ≤ I.cap k) ∧
        ∀ u v : Task, (u, v) ∈ I.prec → σ u + I.procTime u ≤ σ v := Iff.rfl

/-- Total energy cost (TEC) term of the Section 4 Monolithic CP objective: sum of SPACES segment
costs over all present optional transition intervals `ζ l k` plus `jobEnergyCost` of all
energy-intensive tasks. -/
noncomputable def monolithicCPTEC (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval) : ℝ :=
  (∑ l ∈ Finset.Icc 1 (cpMaxTransLen I),
      ∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
        match ζ l k with
        | .absent => 0
        | .present s => spacesSegCostReal I s (s + l)) +
    ∑ j ∈ energyTasksFinset I, jobEnergyCost I j (σ j)

lemma monolithicCPTEC_def (I : RCPSPTOUInstance Task Res)
    (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval) :
    monolithicCPTEC I σ ζ =
      (∑ l ∈ Finset.Icc 1 (cpMaxTransLen I),
          ∑ k ∈ Finset.Icc 1 (cpTransCount (cpMaxTransLen I) l),
            match ζ l k with
            | .absent => 0
            | .present s => spacesSegCostReal I s (s + l)) +
        ∑ j ∈ energyTasksFinset I, jobEnergyCost I j (σ j) := rfl

/-- Normalized bi-objective value of the Section 4 Monolithic CP model. -/
noncomputable def monolithicCPObj (I : RCPSPTOUInstance Task Res) (α lbTEC lbRCPSP : ℝ)
    (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval) : ℝ :=
  combinedObj α lbTEC lbRCPSP (monolithicCPTEC I σ ζ) (makespan I σ)

lemma monolithicCPObj_def (I : RCPSPTOUInstance Task Res) (α lbTEC lbRCPSP : ℝ)
    (σ : Task → ℕ) (ζ : ℕ → ℕ → OptTransInterval) :
    monolithicCPObj I α lbTEC lbRCPSP σ ζ =
      combinedObj α lbTEC lbRCPSP (monolithicCPTEC I σ ζ) (makespan I σ) := rfl

end MonolithicCP

/-! ### 3. Soundness of the Section 4 Monolithic CP model -/

section Soundness

variable {Task Res : Type*} [Fintype Task]

private def cpTransPairs (lMax : ℕ) (ζ : ℕ → ℕ → OptTransInterval) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 lMax ×ˢ Finset.Icc 1 lMax).filter fun lk ↦
    lk.2 ≤ cpTransCount lMax lk.1 ∧ (ζ lk.1 lk.2).presenceVal = 1

private lemma mem_cpTransPairs {lMax : ℕ} {ζ : ℕ → ℕ → OptTransInterval} {l k : ℕ} :
    (l, k) ∈ cpTransPairs lMax ζ ↔
      l ∈ Finset.Icc 1 lMax ∧ k ∈ Finset.Icc 1 (cpTransCount lMax l) ∧
        ∃ s : ℕ, ζ l k = .present s := by
  simp only [cpTransPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hl1, hl2⟩, ⟨hk1, _⟩⟩, hkcnt, hpres⟩
    refine ⟨⟨hl1, hl2⟩, ⟨hk1, hkcnt⟩, ?_⟩
    cases hζ : ζ l k with
    | absent => simp [hζ] at hpres
    | present s => exact ⟨s, rfl⟩
  · rintro ⟨⟨hl1, hl2⟩, ⟨hk1, hk2⟩, s, hs⟩
    exact ⟨⟨⟨hl1, hl2⟩, ⟨hk1, hk2.trans (Nat.div_le_self lMax l)⟩⟩, hk2, by simp [hs]⟩

private lemma cp_sum_transPairs {M : Type*} [AddCommMonoid M] (lMax : ℕ)
    (ζ : ℕ → ℕ → OptTransInterval) (f : ℕ → ℕ → OptTransInterval → M)
    (habs' : ∀ l k, f l k .absent = 0) :
    ∑ lk ∈ cpTransPairs lMax ζ, f lk.1 lk.2 (ζ lk.1 lk.2) =
      ∑ l ∈ Finset.Icc 1 lMax, ∑ k ∈ Finset.Icc 1 (cpTransCount lMax l), f l k (ζ l k) := by
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 lMax ×ˢ Finset.Icc 1 lMax
  have htp_sub : cpTransPairs lMax ζ ⊆ S := Finset.filter_subset _ _
  have hsum_S : ∑ lk ∈ S, (if lk ∈ cpTransPairs lMax ζ then f lk.1 lk.2 (ζ lk.1 lk.2) else 0) =
      ∑ l ∈ Finset.Icc 1 lMax, ∑ k ∈ Finset.Icc 1 (cpTransCount lMax l), f l k (ζ l k) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hsub : Finset.Icc 1 (cpTransCount lMax l) ⊆ Finset.Icc 1 lMax := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢
      exact ⟨hk.1, hk.2.trans (Nat.div_le_self lMax l)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      by_cases hpres : ∃ s : ℕ, ζ l k = .present s
      · have hmem : (l, k) ∈ cpTransPairs lMax ζ := mem_cpTransPairs.mpr ⟨hl, hk, hpres⟩
        simp [hmem]
      · have hnot : (l, k) ∉ cpTransPairs lMax ζ := fun hm ↦ hpres (mem_cpTransPairs.mp hm).2.2
        cases hζ : ζ l k with
        | absent => simp [hnot, habs']
        | present s => exact absurd ⟨s, hζ⟩ hpres
    · intro k hk hnot
      have hnot_tp : (l, k) ∉ cpTransPairs lMax ζ := fun hm ↦ hnot (mem_cpTransPairs.mp hm).2.1
      simp [hnot_tp]
  rw [← hsum_S, ← Finset.sum_filter]
  have hfilt : S.filter (fun lk ↦ lk ∈ cpTransPairs lMax ζ) = cpTransPairs lMax ζ := by
    ext lk; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h ↦ htp_sub h
  rw [hfilt]

private lemma cp_energyTask_bounds {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    {ζ : ℕ → ℕ → OptTransInterval} (hcp : IsMonolithicCPFeasible I σ ζ)
    {j : Task} (hj : j ∈ energyTasksFinset I) :
    2 ≤ σ j + 1 ∧ σ j + 1 + I.procTime j ≤ I.horizon := by
  obtain ⟨hw, hs⟩ := hcp.2.2.1 j hj
  have hwu : 1 ≤ σ j := by
    cases hw_eq : I.diagram.warmUpTime with
    | top => simp [hw_eq] at hw
    | coe t =>
      simp only [hw_eq] at hw
      have := I.diagram.transTime_pos .off .proc t hw_eq
      omega
  have hsd : σ j + I.procTime j + 1 ≤ I.horizon := by
    cases hs_eq : I.diagram.shutDownTime with
    | top => simp [hs_eq] at hs
    | coe t =>
      simp only [hs_eq] at hs
      have := I.diagram.transTime_pos .proc .off t hs_eq
      omega
  omega

private def cpSegWin (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ)
    (ζ : ℕ → ℕ → OptTransInterval) : Task ⊕ (ℕ × ℕ) → Finset ℕ
  | .inl j => Finset.Icc (σ j + 1) (σ j + I.procTime j)
  | .inr lk => Finset.Icc ((ζ lk.1 lk.2).startOrZero + 1) ((ζ lk.1 lk.2).startOrZero + lk.1)

private lemma cp_segWin_pairwiseDisjoint (I : RCPSPTOUInstance Task Res) (σ : Task → ℕ)
    (ζ : ℕ → ℕ → OptTransInterval) (hcp : IsMonolithicCPFeasible I σ ζ) :
    Set.PairwiseDisjoint
      (((energyTasksFinset I).disjSum (cpTransPairs (cpMaxTransLen I) ζ) : Finset _) : Set _)
      (cpSegWin I σ ζ) := by
  intro a ha b hb hne
  rw [Finset.mem_coe, Finset.mem_disjSum] at ha hb
  rw [Function.onFun, Finset.disjoint_left]
  intro i hia hib
  rcases a with j₁ | lk₁ <;> rcases b with j₂ | lk₂
  · rcases ha with ⟨j₁', hj₁, ha⟩ | ⟨_, _, ha⟩ <;> cases ha
    rcases hb with ⟨j₂', hj₂, hb⟩ | ⟨_, _, hb⟩ <;> cases hb
    have hno := hcp.2.2.2.2.1.1 j₁ hj₁ j₂ hj₂ fun h ↦ hne (congrArg Sum.inl h)
    simp only [cpSegWin, Finset.mem_Icc] at hia hib
    omega
  · rcases ha with ⟨j₁', hj₁, ha⟩ | ⟨_, _, ha⟩ <;> cases ha
    rcases hb with ⟨_, _, hb⟩ | ⟨lk₂', hlk₂, hb⟩ <;> cases hb
    obtain ⟨hl₂, hk₂, s₂, hs₂⟩ := mem_cpTransPairs.mp hlk₂
    have hno := hcp.2.2.2.2.1.2.1 j₁ hj₁ lk₂.1 hl₂ lk₂.2 hk₂ s₂ hs₂
    simp only [cpSegWin, hs₂, OptTransInterval.startOrZero_present, Finset.mem_Icc] at hia hib
    omega
  · rcases ha with ⟨_, _, ha⟩ | ⟨lk₁', hlk₁, ha⟩ <;> cases ha
    rcases hb with ⟨j₂', hj₂, hb⟩ | ⟨_, _, hb⟩ <;> cases hb
    obtain ⟨hl₁, hk₁, s₁, hs₁⟩ := mem_cpTransPairs.mp hlk₁
    have hno := hcp.2.2.2.2.1.2.1 j₂ hj₂ lk₁.1 hl₁ lk₁.2 hk₁ s₁ hs₁
    simp only [cpSegWin, hs₁, OptTransInterval.startOrZero_present, Finset.mem_Icc] at hia hib
    omega
  · rcases ha with ⟨_, _, ha⟩ | ⟨lk₁', hlk₁, ha⟩ <;> cases ha
    rcases hb with ⟨_, _, hb⟩ | ⟨lk₂', hlk₂, hb⟩ <;> cases hb
    obtain ⟨hl₁, hk₁, s₁, hs₁⟩ := mem_cpTransPairs.mp hlk₁
    obtain ⟨hl₂, hk₂, s₂, hs₂⟩ := mem_cpTransPairs.mp hlk₂
    have hno := hcp.2.2.2.2.1.2.2 lk₁.1 hl₁ lk₁.2 hk₁ s₁ lk₂.1 hl₂ lk₂.2 hk₂ s₂
      (fun h ↦ hne (congrArg Sum.inr h)) hs₁ hs₂
    simp only [cpSegWin, hs₁, hs₂, OptTransInterval.startOrZero_present, Finset.mem_Icc] at hia hib
    omega

private lemma cp_trans_inj {I : RCPSPTOUInstance Task Res} {σ : Task → ℕ}
    {ζ : ℕ → ℕ → OptTransInterval} (hcp : IsMonolithicCPFeasible I σ ζ)
    {lk₁ lk₂ : ℕ × ℕ} (h1 : lk₁ ∈ cpTransPairs (cpMaxTransLen I) ζ)
    (h2 : lk₂ ∈ cpTransPairs (cpMaxTransLen I) ζ)
    (hs : (ζ lk₁.1 lk₁.2).startOrZero + 1 = (ζ lk₂.1 lk₂.2).startOrZero + 1)
    (he : (ζ lk₁.1 lk₁.2).startOrZero + lk₁.1 + 1 = (ζ lk₂.1 lk₂.2).startOrZero + lk₂.1 + 1) :
    lk₁ = lk₂ := by
  by_contra hne
  obtain ⟨hl₁, _, s₁, hs₁⟩ := mem_cpTransPairs.mp h1
  obtain ⟨hl₂, _, s₂, hs₂⟩ := mem_cpTransPairs.mp h2
  have hdisj := cp_segWin_pairwiseDisjoint I σ ζ hcp
    (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inr ⟨lk₁, h1, rfl⟩)))
    (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inr ⟨lk₂, h2, rfl⟩)))
    (fun h ↦ hne (Sum.inr.inj h))
  rw [Function.onFun, Finset.disjoint_left] at hdisj
  have hl1_pos := (Finset.mem_Icc.mp hl₁).1
  have hl2_pos := (Finset.mem_Icc.mp hl₂).1
  have hpt1 : (ζ lk₁.1 lk₁.2).startOrZero + 1 ∈ cpSegWin I σ ζ (.inr lk₁) := by
    simp only [cpSegWin, Finset.mem_Icc]; omega
  have hpt2 : (ζ lk₁.1 lk₁.2).startOrZero + 1 ∈ cpSegWin I σ ζ (.inr lk₂) := by
    simp only [cpSegWin, Finset.mem_Icc]; omega
  exact hdisj hpt1 hpt2

/-- **Monolithic CP soundness**: every feasible solution `(σ, ζ)` of the Section 4 Monolithic CP
over a positive horizon `0 < I.horizon` with `T(proc, proc) = 1` synthesizes a SPACES state
trajectory `p : StatePath I.diagram .off 0 .off I.horizon` such that `IsFullFeasible I σ p` holds
and `p.energyCost I.energyCost = monolithicCPTEC I σ ζ`. -/
theorem isFullFeasible_of_isMonolithicCPFeasible (I : RCPSPTOUInstance Task Res)
    (hpos : 0 < I.horizon) (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {σ : Task → ℕ} {ζ : ℕ → ℕ → OptTransInterval}
    (hcp : IsMonolithicCPFeasible I σ ζ) :
    ∃ p : StatePath I.diagram .off 0 .off I.horizon,
      IsFullFeasible I σ p ∧ p.energyCost I.energyCost = monolithicCPTEC I σ ζ := by
  classical
  let lMax : ℕ := cpMaxTransLen I
  let transPairs := cpTransPairs lMax ζ
  let allSegs := (energyTasksFinset I).disjSum transPairs
  have hdisj := cp_segWin_pairwiseDisjoint I σ ζ hcp
  have hsum_tp : ∑ lk ∈ transPairs, lk.1 = lMax := by
    have h1 := cp_sum_transPairs lMax ζ (fun l _ o ↦ o.len l) (fun _ _ ↦ rfl)
    have h2 : ∑ lk ∈ transPairs, (ζ lk.1 lk.2).len lk.1 = ∑ lk ∈ transPairs, lk.1 := by
      refine Finset.sum_congr rfl fun lk hlk ↦ ?_
      obtain ⟨_, _, s, hs⟩ := mem_cpTransPairs.mp hlk
      simp [hs]
    rw [← h2, h1]
    exact hcp.2.2.2.2.2.1
  have hsub_hor : allSegs.biUnion (cpSegWin I σ ζ) ⊆ Finset.Icc 1 I.horizon := by
    intro i hi
    rw [Finset.mem_biUnion] at hi
    rcases hi with ⟨seg, hseg, hi_win⟩
    rw [Finset.mem_disjSum] at hseg
    rcases hseg with ⟨j, hj, rfl⟩ | ⟨lk, hlk, rfl⟩
    · have hb := cp_energyTask_bounds hcp hj
      simp only [cpSegWin, Finset.mem_Icc] at hi_win ⊢
      omega
    · obtain ⟨hl, hk, s, hs⟩ := mem_cpTransPairs.mp hlk
      have hle := (hcp.1 lk.1 hl lk.2 hk s hs).1
      simp only [cpSegWin, hs, OptTransInterval.startOrZero_present, Finset.mem_Icc] at hi_win ⊢
      omega
  have hcard_union : (allSegs.biUnion (cpSegWin I σ ζ)).card =
      (∑ j ∈ energyTasksFinset I, I.procTime j) + lMax := by
    rw [Finset.card_biUnion hdisj]
    simp only [Finset.sum_disjSum]
    have hcj : ∑ j ∈ energyTasksFinset I, (cpSegWin I σ ζ (.inl j)).card =
        ∑ j ∈ energyTasksFinset I, I.procTime j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [cpSegWin, Nat.card_Icc]; omega
    have hclk : ∑ lk ∈ transPairs, (cpSegWin I σ ζ (.inr lk)).card = lMax := by
      rw [← hsum_tp]
      refine Finset.sum_congr rfl fun lk hlk ↦ ?_
      obtain ⟨_, _, s, hs⟩ := mem_cpTransPairs.mp hlk
      simp only [cpSegWin, hs, OptTransInterval.startOrZero_present, Nat.card_Icc]; omega
    rw [hcj, hclk]
  have hsum_le_hor : ∑ j ∈ energyTasksFinset I, I.procTime j ≤ I.horizon := by
    have hle := Finset.card_le_card hsub_hor
    rw [hcard_union, Nat.card_Icc] at hle
    omega
  have heq_hor : allSegs.biUnion (cpSegWin I σ ζ) = Finset.Icc 1 I.horizon := by
    refine Finset.eq_of_subset_of_card_le hsub_hor ?_
    rw [hcard_union, Nat.card_Icc]
    dsimp only [lMax, cpMaxTransLen]; omega
  let x : Task → ℕ → ℝ := fun j i ↦ if i = σ j + 1 then 1 else 0
  let z : ℕ → ℕ → ℝ := fun l m ↦
    if ∃ lk ∈ transPairs,
        (ζ lk.1 lk.2).startOrZero + 1 = l ∧ (ζ lk.1 lk.2).startOrZero + lk.1 + 1 = m
    then 1 else 0
  have htil : IsSpacesTiling I x z := by
    refine ⟨fun _ _ _ _ ↦ Optimization.isBinary_ite _, fun j hj ↦ ?_, fun j hj i _ hx1 ↦ ?_,
      fun _ _ _ _ ↦ Optimization.isBinary_ite _, fun l _ m _ hz1 ↦ ?_, fun i hi ↦ ?_⟩
    · have hmem : σ j + 1 ∈ Finset.Icc 1 I.horizon := by
        have hb := cp_energyTask_bounds hcp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (σ j + 1)]
      · dsimp only [x]; simp
      · intro i _ hne; dsimp only [x]; simp [hne]
      · intro hnot; exact absurd hmem hnot
    · have hieq : i = σ j + 1 := by
        dsimp only [x] at hx1; split_ifs at hx1 with h <;> simp_all
      subst hieq; exact cp_energyTask_bounds hcp hj
    · have hex : ∃ lk ∈ transPairs,
          (ζ lk.1 lk.2).startOrZero + 1 = l ∧ (ζ lk.1 lk.2).startOrZero + lk.1 + 1 = m := by
        dsimp only [z] at hz1; split_ifs at hz1 with h <;> simp_all
      obtain ⟨lk, hlk, rfl, rfl⟩ := hex
      obtain ⟨hl, hk, s, hs⟩ := mem_cpTransPairs.mp hlk
      simpa [hs] using (hcp.1 lk.1 hl lk.2 hk s hs).2
    · have hi_mem : i ∈ allSegs.biUnion (cpSegWin I σ ζ) := heq_hor ▸ hi
      rw [Finset.mem_biUnion] at hi_mem
      obtain ⟨seg₀, hseg₀, hi_win₀⟩ := hi_mem
      have hx_row : ∀ j ∈ energyTasksFinset I,
          ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' =
            if i ∈ cpSegWin I σ ζ (.inl j) then 1 else 0 := fun j _ ↦ by
        have hmem_iff : σ j + 1 ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i ↔
            i ∈ cpSegWin I σ ζ (.inl j) := by
          have hp := I.procTime_pos j
          simp only [cpSegWin, Finset.mem_Icc, max_le_iff]; omega
        split_ifs with hin
        · rw [Finset.sum_eq_single (σ j + 1)]
          · dsimp only [x]; simp
          · intro i' _ hne; dsimp only [x]; simp [hne]
          · intro hnot; exact absurd (hmem_iff.mpr hin) hnot
        · refine Finset.sum_eq_zero fun i' hi' ↦ ?_
          have hne : i' ≠ σ j + 1 := fun heq ↦ hin (hmem_iff.mp (heq ▸ hi'))
          dsimp only [x]; simp [hne]
      rw [Finset.mem_disjSum] at hseg₀
      rcases hseg₀ with ⟨j₀, hj₀, rfl⟩ | ⟨lk₀, hlk₀, rfl⟩
      · have hsum_x : ∑ j ∈ energyTasksFinset I,
            ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' = 1 := by
          rw [Finset.sum_eq_single j₀]
          · rw [hx_row j₀ hj₀]; simp [hi_win₀]
          · intro j hj hne
            rw [hx_row j hj]
            split_ifs with hin
            · have hd := hdisj
                (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inl ⟨j, hj, rfl⟩)))
                (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inl ⟨j₀, hj₀, rfl⟩)))
                (fun h ↦ hne (Sum.inl.inj h))
              exact absurd hi_win₀ (Finset.disjoint_left.mp hd hin)
            · rfl
          · intro hnot; exact absurd hj₀ hnot
        have hsum_z : ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1),
            z l m = 0 := by
          refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun m hm ↦ ?_
          dsimp only [z]
          split_ifs with hex
          · obtain ⟨lk, hlk, rfl, rfl⟩ := hex
            have hlm := Finset.mem_Icc.mp hl
            have hmm := Finset.mem_Icc.mp hm
            have hi_lk : i ∈ cpSegWin I σ ζ (.inr lk) := by
              simp only [cpSegWin, Finset.mem_Icc]; omega
            have hd := hdisj
              (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inl ⟨j₀, hj₀, rfl⟩)))
              (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inr ⟨lk, hlk, rfl⟩)))
              (fun h ↦ by cases h)
            exact absurd hi_lk (Finset.disjoint_left.mp hd hi_win₀)
          · rfl
        rw [hsum_x, hsum_z, add_zero]
      · obtain ⟨hl₀, hk₀, s₀, hs₀⟩ := mem_cpTransPairs.mp hlk₀
        have hbnd₀ := (hcp.1 lk₀.1 hl₀ lk₀.2 hk₀ s₀ hs₀).1
        have hsum_x : ∑ j ∈ energyTasksFinset I,
            ∑ i' ∈ Finset.Icc (max 1 (i + 1 - I.procTime j)) i, x j i' = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [hx_row j hj]
          split_ifs with hin
          · have hd := hdisj
              (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inl ⟨j, hj, rfl⟩)))
              (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inr ⟨lk₀, hlk₀, rfl⟩)))
              (fun h ↦ by cases h)
            exact absurd hi_win₀ (Finset.disjoint_left.mp hd hin)
          · rfl
        have him : s₀ + 1 ≤ i ∧ i ≤ s₀ + lk₀.1 := by
          simpa [cpSegWin, hs₀] using Finset.mem_Icc.mp hi_win₀
        have hl₀_mem : s₀ + 1 ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨by omega, him.1⟩
        have hm₀_mem : s₀ + lk₀.1 + 1 ∈ Finset.Icc (i + 1) (I.horizon + 1) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hsum_z : ∑ l ∈ Finset.Icc 1 i, ∑ m ∈ Finset.Icc (i + 1) (I.horizon + 1),
            z l m = 1 := by
          rw [Finset.sum_eq_single (s₀ + 1)]
          · rw [Finset.sum_eq_single (s₀ + lk₀.1 + 1)]
            · dsimp only [z]
              have hcond : ∃ lk ∈ transPairs,
                  (ζ lk.1 lk.2).startOrZero + 1 = s₀ + 1 ∧
                  (ζ lk.1 lk.2).startOrZero + lk.1 + 1 = s₀ + lk₀.1 + 1 :=
                ⟨lk₀, hlk₀, by simp [hs₀], by simp [hs₀]⟩
              simp only [hcond, ↓reduceIte]
            · intro m hm hne
              dsimp only [z]
              split_ifs with hex
              · obtain ⟨lk, hlk, hleq, hmeq⟩ := hex
                have hmm := Finset.mem_Icc.mp hm
                have hi_lk : i ∈ cpSegWin I σ ζ (.inr lk) := by
                  simp only [cpSegWin, Finset.mem_Icc]; omega
                have hd := hdisj
                  (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inr ⟨lk, hlk, rfl⟩)))
                  (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inr ⟨lk₀, hlk₀, rfl⟩)))
                  (fun h ↦ by
                    have heq := Sum.inr.inj h; subst heq
                    simp only [hs₀, OptTransInterval.startOrZero_present] at hmeq
                    exact hne hmeq.symm)
                exact absurd hi_win₀ (Finset.disjoint_left.mp hd hi_lk)
              · rfl
            · intro hnot; exact absurd hm₀_mem hnot
          · intro l hl hne
            refine Finset.sum_eq_zero fun m hm ↦ ?_
            dsimp only [z]
            split_ifs with hex
            · obtain ⟨lk, hlk, hleq, hmeq⟩ := hex
              have hlm := Finset.mem_Icc.mp hl
              have hmm := Finset.mem_Icc.mp hm
              have hi_lk : i ∈ cpSegWin I σ ζ (.inr lk) := by
                simp only [cpSegWin, Finset.mem_Icc]; omega
              have hd := hdisj
                (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inr ⟨lk, hlk, rfl⟩)))
                (Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inr ⟨lk₀, hlk₀, rfl⟩)))
                (fun h ↦ by
                  have heq := Sum.inr.inj h; subst heq
                  simp only [hs₀, OptTransInterval.startOrZero_present] at hleq
                  exact hne hleq.symm)
              exact absurd hi_win₀ (Finset.disjoint_left.mp hd hi_lk)
            · rfl
          · intro hnot; exact absurd hl₀_mem hnot
        rw [hsum_x, hsum_z, zero_add]
  obtain ⟨s₁, p, hs₁_spec, hp_start, hp_end, hp_proc, hp_cost⟩ :=
    exists_statePath_of_isSpacesTiling I hpos hproc htil
  have hs₁_eq : ∀ j ∈ energyTasksFinset I, s₁ j = σ j + 1 := fun j hj ↦ by
    have h1 := (hs₁_spec j hj).2
    dsimp only [x] at h1; split_ifs at h1 with h <;> simp_all
  have hrcpsp : IsRCPSPFeasible I σ := ⟨hcp.2.2.2.1, hcp.2.2.2.2.2.2.2, hcp.2.2.2.2.2.2.1⟩
  refine ⟨p, ⟨hrcpsp, hp_start, hp_end, fun j hj i hi ↦ ?_⟩, ?_⟩
  · have hjF := (mem_energyTasksFinset I).mpr hj
    have hseq : s₁ j - 1 = σ j := by rw [hs₁_eq j hjF]; omega
    exact hp_proc j hjF i (by rwa [hseq])
  · rw [hp_cost, spacesTilingTEC_def, monolithicCPTEC_def]
    have hsum_j : ∑ j ∈ energyTasksFinset I, ∑ i ∈ Finset.Icc 1 I.horizon,
        jobEnergyCost I j (i - 1) * x j i =
        ∑ j ∈ energyTasksFinset I, jobEnergyCost I j (σ j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hmem : σ j + 1 ∈ Finset.Icc 1 I.horizon := by
        have hb := cp_energyTask_bounds hcp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (σ j + 1)]
      · dsimp only [x]; simp
      · intro i _ hne; dsimp only [x]; simp [hne]
      · intro hnot; exact absurd hmem hnot
    let S : Finset (ℕ × ℕ) :=
      (Finset.Icc 1 I.horizon).biUnion fun l ↦
        (Finset.Icc (l + 1) (I.horizon + 1)).map
          ⟨fun m ↦ (l, m), fun m₁ m₂ h ↦ (Prod.ext_iff.mp h).2⟩
    have hS_eq : ∑ l ∈ Finset.Icc 1 I.horizon, ∑ m ∈ Finset.Icc (l + 1) (I.horizon + 1),
        spacesSegCostReal I (l - 1) (m - 1) * z l m =
        ∑ lm ∈ S, spacesSegCostReal I (lm.1 - 1) (lm.2 - 1) * z lm.1 lm.2 := by
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_map]; rfl
      · intro l₁ _ l₂ _ hne s hs₁ hs₂ q hq
        rcases Finset.mem_map.mp (hs₁ hq) with ⟨m₁, _, h₁⟩
        rcases Finset.mem_map.mp (hs₂ hq) with ⟨m₂, _, h₂⟩
        change (l₁, m₁) = q at h₁; change (l₂, m₂) = q at h₂
        exact absurd (Prod.ext_iff.mp (h₁.trans h₂.symm)).1 hne
    let fMap : ℕ × ℕ → ℕ × ℕ :=
      fun lk ↦ ((ζ lk.1 lk.2).startOrZero + 1, (ζ lk.1 lk.2).startOrZero + lk.1 + 1)
    have hInj : Set.InjOn fMap transPairs := fun lk₁ h1 lk₂ h2 heq ↦
      cp_trans_inj hcp h1 h2 (Prod.ext_iff.mp heq).1 (Prod.ext_iff.mp heq).2
    have hsub : transPairs.image fMap ⊆ S := by
      intro lm hlm
      rcases Finset.mem_image.mp hlm with ⟨lk, hlk, rfl⟩
      obtain ⟨hl, hk, s, hs⟩ := mem_cpTransPairs.mp hlk
      have hb := (hcp.1 lk.1 hl lk.2 hk s hs).1
      rw [Finset.mem_biUnion]
      refine ⟨(ζ lk.1 lk.2).startOrZero + 1, Finset.mem_Icc.mpr ⟨by omega, by
        simp only [hs, OptTransInterval.startOrZero_present]
        have := (Finset.mem_Icc.mp hl).1; omega⟩, ?_⟩
      rw [Finset.mem_map]
      exact ⟨(ζ lk.1 lk.2).startOrZero + lk.1 + 1, Finset.mem_Icc.mpr ⟨by
        have := (Finset.mem_Icc.mp hl).1; omega, by
        simp only [hs, OptTransInterval.startOrZero_present]; omega⟩, rfl⟩
    have hsum_img : ∑ lm ∈ S, spacesSegCostReal I (lm.1 - 1) (lm.2 - 1) * z lm.1 lm.2 =
        ∑ lk ∈ transPairs,
          spacesSegCostReal I ((ζ lk.1 lk.2).startOrZero)
            ((ζ lk.1 lk.2).startOrZero + lk.1) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a ha b hb h ↦ hInj ha hb h)]
        refine Finset.sum_congr rfl fun lk hlk ↦ ?_
        dsimp only [fMap, z]
        have hcond : ∃ lk' ∈ transPairs,
            (ζ lk'.1 lk'.2).startOrZero + 1 = (ζ lk.1 lk.2).startOrZero + 1 ∧
            (ζ lk'.1 lk'.2).startOrZero + lk'.1 + 1 = (ζ lk.1 lk.2).startOrZero + lk.1 + 1 :=
          ⟨lk, hlk, rfl, rfl⟩
        simp only [hcond, ↓reduceIte, mul_one, Nat.add_sub_cancel]
      · intro lm hlm hnot
        dsimp only [z]
        split_ifs with hex
        · obtain ⟨lk, hlk, hleq, hmeq⟩ := hex
          exfalso; apply hnot
          exact Finset.mem_image.mpr ⟨lk, hlk, Prod.ext hleq hmeq⟩
        · rw [mul_zero]
    have hcost_tp : ∑ lk ∈ transPairs,
        spacesSegCostReal I ((ζ lk.1 lk.2).startOrZero)
          ((ζ lk.1 lk.2).startOrZero + lk.1) =
        ∑ lk ∈ transPairs,
          match ζ lk.1 lk.2 with
          | .absent => (0 : ℝ)
          | .present s => spacesSegCostReal I s (s + lk.1) := by
      refine Finset.sum_congr rfl fun lk hlk ↦ ?_
      obtain ⟨_, _, s, hs⟩ := mem_cpTransPairs.mp hlk
      simp [hs]
    have hmatch := cp_sum_transPairs lMax ζ (fun l _ o ↦ match o with
      | .absent => (0 : ℝ) | .present s => spacesSegCostReal I s (s + l))
      (fun _ _ ↦ rfl)
    rw [hsum_j, hS_eq, hsum_img, hcost_tp, hmatch]
    dsimp only [lMax]
    exact add_comm _ _

/-- Any trajectory `p` with the same TEC as `monolithicCPTEC I σ ζ` attains the same normalized
bi-objective value `combinedObj` as `monolithicCPObj`. -/
theorem combinedObj_eq_monolithicCPObj_of_cost (I : RCPSPTOUInstance Task Res)
    (α lbTEC lbRCPSP : ℝ) {σ : Task → ℕ} {ζ : ℕ → ℕ → OptTransInterval}
    {p : StatePath I.diagram .off 0 .off I.horizon}
    (hcost : p.energyCost I.energyCost = monolithicCPTEC I σ ζ) :
    combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) =
      monolithicCPObj I α lbTEC lbRCPSP σ ζ := by
  rw [monolithicCPObj_def, hcost]

/-- **Monolithic CP soundness with bi-objective equality**: every feasible solution `(σ, ζ)` of
the Section 4 Monolithic CP over `0 < I.horizon` with `T(proc, proc) = 1` synthesizes a full
feasible `StatePath` preserving both TEC and the normalized bi-objective value `combinedObj`. -/
theorem isFullFeasible_and_combinedObj_of_isMonolithicCPFeasible
    (I : RCPSPTOUInstance Task Res) (α lbTEC lbRCPSP : ℝ) (hpos : 0 < I.horizon)
    (hproc : I.diagram.transTime .proc .proc = (1 : ℕ))
    {σ : Task → ℕ} {ζ : ℕ → ℕ → OptTransInterval}
    (hcp : IsMonolithicCPFeasible I σ ζ) :
    ∃ p : StatePath I.diagram .off 0 .off I.horizon,
      IsFullFeasible I σ p ∧ p.energyCost I.energyCost = monolithicCPTEC I σ ζ ∧
        combinedObj α lbTEC lbRCPSP (p.energyCost I.energyCost) (makespan I σ) =
          monolithicCPObj I α lbTEC lbRCPSP σ ζ := by
  obtain ⟨p, hfeas, hcost⟩ := isFullFeasible_of_isMonolithicCPFeasible I hpos hproc hcp
  exact ⟨p, hfeas, hcost, combinedObj_eq_monolithicCPObj_of_cost I α lbTEC lbRCPSP hcost⟩

end Soundness

end Papers.arxiv_2601_06542
