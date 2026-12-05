module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Rascoussier, Romain Billot, Lina
   Fahed, and Christine Solnon, "Anytime Solver Evaluation with a Normalized Signed Primal
   Integral and Explicit Reference Policies - Extended Version", arXiv:2608.18288 (v3),
   https://arxiv.org/abs/2608.18288. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or licensors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Timestamped Incumbent Trajectories and Step-Function Integration

Formalizes the timing and external-validation trajectory model, best-so-far step-function
envelopes, exact finite-sum step integration (both uniform and weighted), and the concrete
worked-example traces from Rascoussier, Billot, Fahed, and Solnon, *Anytime Solver Evaluation with
a Normalized Signed Primal Integral and Explicit Reference Policies --- Extended Version*
(`arXiv:2608.18288v3`).

## Main declarations

- `Papers.arxiv_2608_18288.CandidateEvent`: raw solver-emitted candidate event with timestamp,
  recomputed objective value, and external checker validity flag.
- `Papers.arxiv_2608_18288.IncumbentEvent`: validated incumbent improvement event `(time, obj)`.
- `Papers.arxiv_2608_18288.IncumbentTrace`: validated, best-so-far filtered incumbent trace
  over `[0, horizon]` with nondecreasing timestamps and strictly decreasing positive objectives.
- `Papers.arxiv_2608_18288.IncumbentTrace.empty`,
  `Papers.arxiv_2608_18288.IncumbentTrace.const`,
  `Papers.arxiv_2608_18288.IncumbentTrace.delayed`,
  `Papers.arxiv_2608_18288.IncumbentTrace.twoStep`,
  `Papers.arxiv_2608_18288.IncumbentTrace.scale`,
  `Papers.arxiv_2608_18288.IncumbentTrace.truncate`,
  `Papers.arxiv_2608_18288.IncumbentTrace.ofCandidates`:
  canonical constructors, objective rescaling, horizon truncation, and external-validation
  candidate-stream filtering with equal-timestamp coalescing.
- `Papers.arxiv_2608_18288.IncumbentTrace.trajectory`,
  `Papers.arxiv_2608_18288.IncumbentTrace.timeAt`,
  `Papers.arxiv_2608_18288.IncumbentTrace.stateAt`:
  right-continuous best-so-far step envelope in `WithTop ℝ`, extended breakpoint sequence, and
  interval state indexing.
- `Papers.arxiv_2608_18288.IncumbentTrace.integral_comp_trajectory`,
  `Papers.arxiv_2608_18288.IncumbentTrace.integral_mul_comp_trajectory`:
  exact finite-sum step-function integration and weighted integration formulas over `[0, horizon]`
  and `[a, b] ⊆ [0, horizon]`.
- `Papers.arxiv_2608_18288.workedRun1`,
  `Papers.arxiv_2608_18288.workedRun2`,
  `Papers.arxiv_2608_18288.workedRun3`:
  concrete horizon-`30` worked-example traces and their expanded integration identities.

## Source correspondence

- `\subsection{The timing and validation contract}` (`0-core-content.tex`, lines 69--76):
  `CandidateEvent`, `IncumbentTrace.ofCandidates`, `IncumbentTrace.ofCandidates_filter_isValid`,
  `IncumbentTrace.ofCandidates_filter_time_le`,
  `IncumbentTrace.ofCandidates_eq_empty_of_forall_not`,
  `IncumbentTrace.trajectory_ofCandidates_eq_foldr_min`.
- `\label{subsec:metric-defs}` (`0-core-content.tex`, lines 105--108) and `\eqref{eq:ascore}`
  (`0-core-content.tex`, lines 138--143): `IncumbentEvent`, `IncumbentTrace`,
  `IncumbentTrace.trajectory`, `IncumbentTrace.timeAt`, `IncumbentTrace.stateAt`,
  `IncumbentTrace.trajectory_eq_stateAt_of_mem_Ico`, `IncumbentTrace.eventually_const_right`.
- `Appendix A.2` (`1-appendices.tex`, lines 29--43) and `\label{app:logtime}`
  (`1-appendices.tex`, lines 181--234): `IncumbentTrace.intervalIntegrable_comp`,
  `IncumbentTrace.integral_comp_trajectory`, `IncumbentTrace.intervalIntegrable_mul_comp`,
  `IncumbentTrace.integral_mul_comp_trajectory`,
  `IncumbentTrace.eventually_const_near_horizon_of_lt`.
- `\label{subsec:worked-example}` and `Table~\ref{tab:pi-example}` (`0-core-content.tex`, lines
  168--204): `workedRun1`, `workedRun2`, `workedRun3`, `integral_comp_workedRun1`,
  `integral_comp_workedRun2`, `integral_comp_workedRun3`, `integral_mul_comp_workedRun1`,
  `integral_mul_comp_workedRun2`, `integral_mul_comp_workedRun3`.
-/

public section

namespace Papers.arxiv_2608_18288

/-! ### Candidate streams, incumbent events, and validated traces -/

/-- Raw solver-emitted candidate event with recorded timestamp, recomputed objective value,
and external checker validity flag. -/
@[ext]
structure CandidateEvent where
  /-- Recorded candidate timestamp. -/
  time : ℝ
  /-- Recomputed objective value on the original problem. -/
  obj : ℝ
  /-- External checker validity flag (`true` iff feasible for the original problem). -/
  isValid : Bool

/-- Retained incumbent improvement event `(time, obj)` after external validation and best-so-far
filtering. -/
@[ext]
structure IncumbentEvent where
  /-- Timestamp at which the incumbent enters the best-so-far envelope. -/
  time : ℝ
  /-- Strictly positive objective value of the incumbent. -/
  obj : ℝ

/-- Validated, best-so-far filtered incumbent trace over a declared positive time budget
`[0, horizon]`, with nondecreasing timestamps inside `[0, horizon]` and strictly decreasing
strictly positive objective values. -/
@[ext]
structure IncumbentTrace where
  /-- Declared positive time budget $\Gamma > 0$. -/
  horizon : ℝ
  /-- Validated, best-so-far filtered incumbent events $(t_1, z_1), \dots, (t_m, z_m)$. -/
  events : List IncumbentEvent
  /-- Strict positivity of the declared budget $\Gamma > 0$. -/
  horizon_pos : 0 < horizon
  /-- Every retained event occurs at a nonnegative timestamp $0 \le t_i$. -/
  times_nonneg : ∀ e ∈ events, 0 ≤ e.time
  /-- Every retained event occurs within the declared horizon $t_i \le \Gamma$. -/
  times_le_horizon : ∀ e ∈ events, e.time ≤ horizon
  /-- Retained event timestamps are nondecreasing $t_1 \le \dots \le t_m$. -/
  times_mono : events.Pairwise (fun a b ↦ a.time ≤ b.time)
  /-- Every retained incumbent objective is strictly positive $z_i > 0$. -/
  objs_pos : ∀ e ∈ events, 0 < e.obj
  /-- Retained incumbent objectives strictly improve $z_1 > \dots > z_m$. -/
  objs_strictAnti : events.Pairwise (fun a b ↦ b.obj < a.obj)

namespace IncumbentTrace

/-- Retained events in an `IncumbentTrace` are pairwise distinct (`Nodup`) by strict objective
improvement. -/
theorem nodup_events (tr : IncumbentTrace) : tr.events.Nodup :=
  tr.objs_strictAnti.imp (fun h h_eq ↦ by simp [h_eq] at h)

/-! ### Elementary constructors, rescaling, and horizon truncation -/

/-- Empty incumbent trace over `[0, Γ]` for a run that never emits a checker-valid solution. -/
def empty (Γ : ℝ) (hΓ : 0 < Γ) : IncumbentTrace where
  horizon := Γ
  events := []
  horizon_pos := hΓ
  times_nonneg := by simp
  times_le_horizon := by simp
  times_mono := List.Pairwise.nil
  objs_pos := by simp
  objs_strictAnti := List.Pairwise.nil

theorem empty_def (Γ : ℝ) (hΓ : 0 < Γ) :
    (empty Γ hΓ).events = [] ∧ (empty Γ hΓ).horizon = Γ :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem empty_horizon (Γ : ℝ) (hΓ : 0 < Γ) : (empty Γ hΓ).horizon = Γ := by rfl

@[simp, grind =]
theorem empty_events (Γ : ℝ) (hΓ : 0 < Γ) : (empty Γ hΓ).events = [] := by rfl

/-- Constant incumbent trace over `[0, Γ]` initialized at `t = 0` with objective `z₀ > 0`. -/
def const (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) : IncumbentTrace where
  horizon := Γ
  events := [⟨0, z₀⟩]
  horizon_pos := hΓ
  times_nonneg := by simp
  times_le_horizon := by simp [hΓ.le]
  times_mono := List.pairwise_singleton _ _
  objs_pos := by simp [hz₀]
  objs_strictAnti := List.pairwise_singleton _ _

theorem const_def (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) :
    (const Γ hΓ z₀ hz₀).events = [⟨0, z₀⟩] ∧ (const Γ hΓ z₀ hz₀).horizon = Γ :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem const_horizon (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) :
    (const Γ hΓ z₀ hz₀).horizon = Γ := by rfl

@[simp, grind =]
theorem const_events (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) :
    (const Γ hΓ z₀ hz₀).events = [⟨0, z₀⟩] := by rfl

/-- Single-step delayed incumbent trace over `[0, Γ]` becoming feasible at `t₁ ∈ [0, Γ]` with
objective `z₁ > 0`. -/
def delayed (Γ t₁ z₁ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁Γ : t₁ ≤ Γ)
    (hz₁ : 0 < z₁) : IncumbentTrace where
  horizon := Γ
  events := [⟨t₁, z₁⟩]
  horizon_pos := hΓ
  times_nonneg := by simp [ht₁]
  times_le_horizon := by simp [ht₁Γ]
  times_mono := List.pairwise_singleton _ _
  objs_pos := by simp [hz₁]
  objs_strictAnti := List.pairwise_singleton _ _

theorem delayed_def (Γ t₁ z₁ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁Γ : t₁ ≤ Γ) (hz₁ : 0 < z₁) :
    (delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁).events = [⟨t₁, z₁⟩] ∧
      (delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁).horizon = Γ :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem delayed_horizon (Γ t₁ z₁ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁Γ : t₁ ≤ Γ)
    (hz₁ : 0 < z₁) : (delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁).horizon = Γ := by rfl

@[simp, grind =]
theorem delayed_events (Γ t₁ z₁ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁Γ : t₁ ≤ Γ)
    (hz₁ : 0 < z₁) : (delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁).events = [⟨t₁, z₁⟩] := by rfl

/-- Two-step incumbent trace over `[0, Γ]` with events `(t₁, z₁)` and `(t₂, z₂)` satisfying
`0 ≤ t₁ ≤ t₂ ≤ Γ` and `z₁ > z₂ > 0`. -/
def twoStep (Γ t₁ z₁ t₂ z₂ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ Γ) (hz₂ : 0 < z₂) (hz₁₂ : z₂ < z₁) : IncumbentTrace where
  horizon := Γ
  events := [⟨t₁, z₁⟩, ⟨t₂, z₂⟩]
  horizon_pos := hΓ
  times_nonneg := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ht₁
    · exact ht₁.trans ht₁₂
  times_le_horizon := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ht₁₂.trans ht₂
    · exact ht₂
  times_mono := by simp [ht₁₂]
  objs_pos := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hz₂.trans hz₁₂
    · exact hz₂
  objs_strictAnti := by simp [hz₁₂]

theorem twoStep_def (Γ t₁ z₁ t₂ z₂ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ Γ) (hz₂ : 0 < z₂) (hz₁₂ : z₂ < z₁) :
    (twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂).events = [⟨t₁, z₁⟩, ⟨t₂, z₂⟩] ∧
      (twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂).horizon = Γ :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem twoStep_horizon (Γ t₁ z₁ t₂ z₂ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ Γ) (hz₂ : 0 < z₂) (hz₁₂ : z₂ < z₁) :
    (twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂).horizon = Γ := by rfl

@[simp, grind =]
theorem twoStep_events (Γ t₁ z₁ t₂ z₂ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ Γ) (hz₂ : 0 < z₂) (hz₁₂ : z₂ < z₁) :
    (twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂).events = [⟨t₁, z₁⟩, ⟨t₂, z₂⟩] := by rfl

/-- Multiplicative objective rescaling of an `IncumbentTrace` by a strictly positive constant
`c > 0`, leaving timestamps and the declared horizon unchanged. -/
def scale (tr : IncumbentTrace) (c : ℝ) (hc : 0 < c) : IncumbentTrace where
  horizon := tr.horizon
  events := tr.events.map (fun e ↦ ⟨e.time, c * e.obj⟩)
  horizon_pos := tr.horizon_pos
  times_nonneg := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact tr.times_nonneg e₀ he₀
  times_le_horizon := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact tr.times_le_horizon e₀ he₀
  times_mono := List.pairwise_map.mpr tr.times_mono
  objs_pos := by
    intro e he
    rcases List.mem_map.mp he with ⟨e₀, he₀, rfl⟩
    exact mul_pos hc (tr.objs_pos e₀ he₀)
  objs_strictAnti :=
    List.pairwise_map.mpr (tr.objs_strictAnti.imp (fun h ↦ mul_lt_mul_of_pos_left h hc))

theorem scale_def (tr : IncumbentTrace) (c : ℝ) (hc : 0 < c) :
    (tr.scale c hc).events = tr.events.map (fun e ↦ ⟨e.time, c * e.obj⟩) ∧
      (tr.scale c hc).horizon = tr.horizon :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem scale_horizon (tr : IncumbentTrace) (c : ℝ) (hc : 0 < c) :
    (tr.scale c hc).horizon = tr.horizon := by rfl

@[simp, grind =]
theorem scale_events (tr : IncumbentTrace) (c : ℝ) (hc : 0 < c) :
    (tr.scale c hc).events = tr.events.map (fun e ↦ ⟨e.time, c * e.obj⟩) := by rfl

/-- Horizon truncation (or extension) of an `IncumbentTrace` to a new positive budget `Γ' > 0`,
retaining all incumbent events with timestamp `≤ Γ'`. -/
noncomputable def truncate (tr : IncumbentTrace) (Γ' : ℝ) (hΓ' : 0 < Γ') : IncumbentTrace :=
  let _ : DecidablePred (fun x : IncumbentEvent ↦ x.time ≤ Γ') := Classical.decPred _
  { horizon := Γ'
    events := tr.events.filter (fun e ↦ decide (e.time ≤ Γ'))
    horizon_pos := hΓ'
    times_nonneg := fun e he ↦ tr.times_nonneg e (List.mem_of_mem_filter he)
    times_le_horizon := fun _ he ↦ of_decide_eq_true (List.mem_filter.mp he).2
    times_mono := tr.times_mono.filter _
    objs_pos := fun e he ↦ tr.objs_pos e (List.mem_of_mem_filter he)
    objs_strictAnti := tr.objs_strictAnti.filter _ }

@[simp, grind =]
theorem truncate_horizon (tr : IncumbentTrace) (Γ' : ℝ) (hΓ' : 0 < Γ') :
    (tr.truncate Γ' hΓ').horizon = Γ' := by rfl

theorem mem_truncate_events_iff (tr : IncumbentTrace) (Γ' : ℝ) (hΓ' : 0 < Γ')
    (e : IncumbentEvent) :
    e ∈ (tr.truncate Γ' hΓ').events ↔ e ∈ tr.events ∧ e.time ≤ Γ' := by
  classical
  simp [truncate]

theorem truncate_def (tr : IncumbentTrace) (Γ' : ℝ) (hΓ' : 0 < Γ') :
    (tr.truncate Γ' hΓ').horizon = Γ' ∧
      ∀ e, e ∈ (tr.truncate Γ' hΓ').events ↔ e ∈ tr.events ∧ e.time ≤ Γ' :=
  ⟨tr.truncate_horizon Γ' hΓ', tr.mem_truncate_events_iff Γ' hΓ'⟩

/-! ### Candidate validation, equal-timestamp coalescing, and best-so-far filtering -/

/-- Lexicographic order on incumbent events (by timestamp, then by objective) used to sort valid
candidate events and place the smallest objective first at any tied timestamp. -/
private def eventLexLE (a b : IncumbentEvent) : Prop :=
  a.time < b.time ∨ (a.time = b.time ∧ a.obj ≤ b.obj)

private theorem eventLexLE_trans {a b c : IncumbentEvent}
    (hab : eventLexLE a b) (hbc : eventLexLE b c) : eventLexLE a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, h2.trans h4⟩

private theorem eventLexLE_total (a b : IncumbentEvent) :
    eventLexLE a b ∨ eventLexLE b a := by
  rcases lt_trichotomy a.time b.time with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total a.obj b.obj with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

private theorem eventLexLE_time_le {a b : IncumbentEvent} (h : eventLexLE a b) :
    a.time ≤ b.time := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Auxiliary best-so-far filter over a lexicographically sorted list of valid candidate events,
keeping only events that strictly improve the running best objective `bound : WithTop ℝ`. -/
private noncomputable def filterBestAux : WithTop ℝ → List IncumbentEvent → List IncumbentEvent
  | _, [] => []
  | bound, e :: es =>
      let _ := Classical.propDecidable (((e.obj : ℝ) : WithTop ℝ) < bound)
      if ((e.obj : ℝ) : WithTop ℝ) < bound then
        e :: filterBestAux ((e.obj : ℝ) : WithTop ℝ) es
      else
        filterBestAux bound es

private theorem mem_filterBestAux {bound : WithTop ℝ} {l : List IncumbentEvent}
    {x : IncumbentEvent} (hx : x ∈ filterBestAux bound l) :
    x ∈ l ∧ ((x.obj : ℝ) : WithTop ℝ) < bound := by
  classical
  induction l generalizing bound with
  | nil => simp [filterBestAux] at hx
  | cons e es ih =>
    simp only [filterBestAux] at hx
    split_ifs at hx with hlt
    · rcases List.mem_cons.mp hx with rfl | hmem
      · exact ⟨List.mem_cons_self, hlt⟩
      · obtain ⟨hm, hxb⟩ := ih hmem
        exact ⟨List.mem_cons_of_mem _ hm, hxb.trans hlt⟩
    · obtain ⟨hm, hxb⟩ := ih hx
      exact ⟨List.mem_cons_of_mem _ hm, hxb⟩

private theorem pairwise_objs_filterBestAux (bound : WithTop ℝ) (l : List IncumbentEvent) :
    (filterBestAux bound l).Pairwise (fun a b ↦ b.obj < a.obj) := by
  classical
  induction l generalizing bound with
  | nil => simp [filterBestAux]
  | cons e es ih =>
    simp only [filterBestAux]
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih _⟩
      have hb_lt := (mem_filterBestAux hb).2
      exact WithTop.coe_lt_coe.mp hb_lt
    · exact ih bound

private theorem pairwise_times_lt_filterBestAux (bound : WithTop ℝ)
    {l : List IncumbentEvent} (hl : l.Pairwise eventLexLE) :
    (filterBestAux bound l).Pairwise (fun a b ↦ a.time < b.time) := by
  classical
  induction l generalizing bound with
  | nil => simp [filterBestAux]
  | cons e es ih =>
    obtain ⟨he_es, hes⟩ := List.pairwise_cons.mp hl
    simp only [filterBestAux]
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, ih _ hes⟩
      obtain ⟨hb_mem, hb_lt⟩ := mem_filterBestAux hb
      rcases he_es b hb_mem with htime_lt | ⟨htime_eq, hobj_le⟩
      · exact htime_lt
      · exfalso
        exact not_lt_of_ge hobj_le (WithTop.coe_lt_coe.mp hb_lt)
    · exact ih bound hes

/-- Predicate characterizing candidate events that pass external validation and fall within the
positive-objective minimization domain over `[0, Γ]`. -/
def IsAdmissibleCandidate (Γ : ℝ) (c : CandidateEvent) : Prop :=
  c.isValid = true ∧ 0 ≤ c.time ∧ c.time ≤ Γ ∧ 0 < c.obj

theorem isAdmissibleCandidate_def (Γ : ℝ) (c : CandidateEvent) :
    IsAdmissibleCandidate Γ c ↔ c.isValid = true ∧ 0 ≤ c.time ∧ c.time ≤ Γ ∧ 0 < c.obj :=
  Iff.rfl

@[simp, grind =]
theorem isAdmissibleCandidate_iff (Γ : ℝ) (c : CandidateEvent) :
    IsAdmissibleCandidate Γ c ↔ c.isValid = true ∧ 0 ≤ c.time ∧ c.time ≤ Γ ∧ 0 < c.obj :=
  Iff.rfl

/-- Private filtered-and-coalesced event list underlying `ofCandidates`. -/
private noncomputable def ofCandidatesEvents (Γ : ℝ) (raw : List CandidateEvent) :
    List IncumbentEvent :=
  let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
  let _ : DecidableRel eventLexLE := Classical.decRel _
  let validEvents : List IncumbentEvent :=
    (raw.filter (fun c ↦ decide (IsAdmissibleCandidate Γ c))).map (fun c ↦ ⟨c.time, c.obj⟩)
  filterBestAux ⊤ (validEvents.insertionSort eventLexLE)

private theorem ofCandidatesEvents_times_strictMono (Γ : ℝ) (raw : List CandidateEvent) :
    (ofCandidatesEvents Γ raw).Pairwise (fun a b ↦ a.time < b.time) := by
  classical
  have : Std.Total eventLexLE := ⟨eventLexLE_total⟩
  have : IsTrans IncumbentEvent eventLexLE := ⟨fun _ _ _ ↦ eventLexLE_trans⟩
  dsimp [ofCandidatesEvents]
  exact pairwise_times_lt_filterBestAux ⊤ (List.pairwise_insertionSort eventLexLE _)

private theorem ofCandidatesEvents_objs_strictAnti (Γ : ℝ) (raw : List CandidateEvent) :
    (ofCandidatesEvents Γ raw).Pairwise (fun a b ↦ b.obj < a.obj) := by
  dsimp [ofCandidatesEvents]
  exact pairwise_objs_filterBestAux ⊤ _

private theorem mem_ofCandidatesEvents_exists {Γ : ℝ} {raw : List CandidateEvent}
    {e : IncumbentEvent} (he : e ∈ ofCandidatesEvents Γ raw) :
    ∃ c ∈ raw, IsAdmissibleCandidate Γ c ∧ e = ⟨c.time, c.obj⟩ := by
  classical
  dsimp [ofCandidatesEvents] at he
  have he_sort := (mem_filterBestAux he).1
  have he_valid := (List.mem_insertionSort eventLexLE).mp he_sort
  rcases List.mem_map.mp he_valid with ⟨c, hc, rfl⟩
  obtain ⟨hc_mem, hc_adm⟩ := List.mem_filter.mp hc
  exact ⟨c, hc_mem, of_decide_eq_true hc_adm, rfl⟩

/-- Construct a validated, best-so-far filtered `IncumbentTrace` over `[0, Γ]` from a raw stream
of solver-emitted `CandidateEvent`s: retains checker-valid candidates in `[0, Γ]` with `0 < obj`,
sorts lexicographically by `(time, obj)`, coalesces equal timestamps by keeping the minimum
objective, and filters to strictly improving best-so-far incumbents. -/
noncomputable def ofCandidates (Γ : ℝ) (hΓ : 0 < Γ) (raw : List CandidateEvent) :
    IncumbentTrace where
  horizon := Γ
  events := ofCandidatesEvents Γ raw
  horizon_pos := hΓ
  times_nonneg := by
    intro e he
    obtain ⟨c, _, hc, rfl⟩ := mem_ofCandidatesEvents_exists he
    exact hc.2.1
  times_le_horizon := by
    intro e he
    obtain ⟨c, _, hc, rfl⟩ := mem_ofCandidatesEvents_exists he
    exact hc.2.2.1
  times_mono := (ofCandidatesEvents_times_strictMono Γ raw).imp le_of_lt
  objs_pos := by
    intro e he
    obtain ⟨c, _, hc, rfl⟩ := mem_ofCandidatesEvents_exists he
    exact hc.2.2.2
  objs_strictAnti := ofCandidatesEvents_objs_strictAnti Γ raw

@[simp, grind =]
theorem ofCandidates_horizon (Γ : ℝ) (hΓ : 0 < Γ) (raw : List CandidateEvent) :
    (ofCandidates Γ hΓ raw).horizon = Γ := by rfl

/-- Retained events in `ofCandidates` have strictly increasing timestamps because equal timestamps
are coalesced to their minimum objective. -/
theorem ofCandidates_times_strictMono (Γ : ℝ) (hΓ : 0 < Γ) (raw : List CandidateEvent) :
    (ofCandidates Γ hΓ raw).events.Pairwise (fun a b ↦ a.time < b.time) :=
  ofCandidatesEvents_times_strictMono Γ raw

/-- Filtering `raw` in any way that preserves the sublist of admissible candidates leaves
`ofCandidates` unchanged. -/
theorem ofCandidates_congr_filter (Γ : ℝ) (hΓ : 0 < Γ) (raw₁ raw₂ : List CandidateEvent)
    (h :
      (let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
       raw₁.filter (fun c ↦ decide (IsAdmissibleCandidate Γ c))) =
      (let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
       raw₂.filter (fun c ↦ decide (IsAdmissibleCandidate Γ c)))) :
    ofCandidates Γ hΓ raw₁ = ofCandidates Γ hΓ raw₂ := by
  ext1
  · simp
  · dsimp [ofCandidates, ofCandidatesEvents]
    rw [h]

/-- Invalid candidates (`isValid = false`) never enter the envelope: removing them from `raw`
produces the exact same `IncumbentTrace`. -/
@[simp, grind =]
theorem ofCandidates_filter_isValid (Γ : ℝ) (hΓ : 0 < Γ) (raw : List CandidateEvent) :
    ofCandidates Γ hΓ (raw.filter (fun c ↦ c.isValid)) = ofCandidates Γ hΓ raw := by
  refine ofCandidates_congr_filter Γ hΓ _ _ ?_
  let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
  dsimp only
  rw [List.filter_filter]
  refine List.filter_congr fun c _ ↦ ?_
  by_cases ha : IsAdmissibleCandidate Γ c
  · rw [decide_eq_true ha, ha.1]
    rfl
  · rw [decide_eq_false ha, Bool.false_and]

/-- Prepending an invalid candidate (`c.isValid = false`) leaves `ofCandidates` unchanged. -/
@[simp, grind =]
theorem ofCandidates_cons_of_isValid_eq_false (Γ : ℝ) (hΓ : 0 < Γ) (c : CandidateEvent)
    (raw : List CandidateEvent) (hc : c.isValid = false) :
    ofCandidates Γ hΓ (c :: raw) = ofCandidates Γ hΓ raw := by
  refine ofCandidates_congr_filter Γ hΓ _ _ ?_
  let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
  dsimp only
  have hna : ¬ IsAdmissibleCandidate Γ c := fun h ↦ by simp [hc] at h
  rw [List.filter_cons_of_neg (by rw [decide_eq_false hna]; decide)]

/-- Filtering `raw` by any predicate `p` implied by `IsAdmissibleCandidate Γ` (in particular
filtering to `c.time ≤ Γ` to drop post-horizon candidates) leaves `ofCandidates` unchanged. -/
theorem ofCandidates_filter_time_le (Γ : ℝ) (hΓ : 0 < Γ) (raw : List CandidateEvent)
    (p : CandidateEvent → Bool) (hp : ∀ c, IsAdmissibleCandidate Γ c → p c = true) :
    ofCandidates Γ hΓ (raw.filter p) = ofCandidates Γ hΓ raw := by
  refine ofCandidates_congr_filter Γ hΓ _ _ ?_
  let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
  dsimp only
  rw [List.filter_filter]
  refine List.filter_congr fun c _ ↦ ?_
  by_cases ha : IsAdmissibleCandidate Γ c
  · rw [decide_eq_true ha, hp c ha]
    rfl
  · rw [decide_eq_false ha, Bool.false_and]

/-- Prepending a post-horizon candidate (`Γ < c.time`) leaves `ofCandidates` unchanged. -/
@[simp, grind =]
theorem ofCandidates_cons_of_horizon_lt (Γ : ℝ) (hΓ : 0 < Γ) (c : CandidateEvent)
    (raw : List CandidateEvent) (hc : Γ < c.time) :
    ofCandidates Γ hΓ (c :: raw) = ofCandidates Γ hΓ raw := by
  refine ofCandidates_congr_filter Γ hΓ _ _ ?_
  let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
  dsimp only
  have hna : ¬ IsAdmissibleCandidate Γ c := fun h ↦ hc.not_ge h.2.2.1
  rw [List.filter_cons_of_neg (by rw [decide_eq_false hna]; decide)]

/-- When no candidate in `raw` is checker-valid within `[0, Γ]` with strictly positive objective,
`ofCandidates Γ hΓ raw` equals `empty Γ hΓ`. -/
theorem ofCandidates_eq_empty_of_forall_not (Γ : ℝ) (hΓ : 0 < Γ) (raw : List CandidateEvent)
    (h : ∀ c ∈ raw, ¬ IsAdmissibleCandidate Γ c) :
    ofCandidates Γ hΓ raw = empty Γ hΓ := by
  ext1
  · simp
  · let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
    dsimp [ofCandidates, ofCandidatesEvents]
    have hfilt : raw.filter (fun c ↦ decide (IsAdmissibleCandidate Γ c)) = [] :=
      List.filter_eq_nil_iff.mpr fun c hc ↦ by
        rw [decide_eq_false (h c hc)]
        decide
    rw [hfilt]
    simp [filterBestAux]

@[simp, grind =]
theorem ofCandidates_nil (Γ : ℝ) (hΓ : 0 < Γ) :
    ofCandidates Γ hΓ [] = empty Γ hΓ :=
  ofCandidates_eq_empty_of_forall_not Γ hΓ [] (by simp)

/-! ### Right-continuous best-so-far step trajectory and breakpoint indexing -/

/-- Auxiliary fold computing the minimum objective `(e.obj : WithTop ℝ)` among events in `l` with
`e.time ≤ t`, defaulting to `⊤` when no event in `l` has occurred by time `t`. -/
private noncomputable def listTrajectory (l : List IncumbentEvent) (t : ℝ) : WithTop ℝ :=
  l.foldr
    (fun e acc ↦
      let _ := Classical.propDecidable (e.time ≤ t)
      if e.time ≤ t then min (e.obj : WithTop ℝ) acc else acc)
    ⊤

private theorem listTrajectory_cons (e : IncumbentEvent) (es : List IncumbentEvent) (t : ℝ) :
    listTrajectory (e :: es) t =
      (let _ := Classical.propDecidable (e.time ≤ t)
       if e.time ≤ t then min (e.obj : WithTop ℝ) (listTrajectory es t)
       else listTrajectory es t) :=
  rfl

private theorem listTrajectory_le_of_mem {l : List IncumbentEvent} {t : ℝ} {e : IncumbentEvent}
    (he : e ∈ l) (ht : e.time ≤ t) :
    listTrajectory l t ≤ (e.obj : WithTop ℝ) := by
  classical
  induction l with
  | nil => cases he
  | cons x xs ih =>
    simp only [listTrajectory_cons]
    rcases List.mem_cons.mp he with rfl | hmem
    · simp [ht]
    · split_ifs
      · exact min_le_of_right_le (ih hmem)
      · exact ih hmem

private theorem le_listTrajectory_iff {l : List IncumbentEvent} {t : ℝ} {v : WithTop ℝ} :
    v ≤ listTrajectory l t ↔ ∀ e ∈ l, e.time ≤ t → v ≤ (e.obj : WithTop ℝ) := by
  classical
  induction l with
  | nil => simp [listTrajectory]
  | cons x xs ih =>
    simp only [listTrajectory_cons, List.mem_cons, forall_eq_or_imp]
    split_ifs with hxt
    · simp [hxt, le_min_iff, ih]
    · simp [hxt, ih]

private theorem listTrajectory_eq_of_perm {l₁ l₂ : List IncumbentEvent}
    (hp : l₁.Perm l₂) (t : ℝ) :
    listTrajectory l₁ t = listTrajectory l₂ t := by
  refine le_antisymm ?_ ?_
  · rw [le_listTrajectory_iff]
    intro e he ht
    exact listTrajectory_le_of_mem (hp.mem_iff.mpr he) ht
  · rw [le_listTrajectory_iff]
    intro e he ht
    exact listTrajectory_le_of_mem (hp.mem_iff.mp he) ht

private theorem listTrajectory_eq_top_iff {l : List IncumbentEvent} {t : ℝ} :
    listTrajectory l t = ⊤ ↔ ∀ e ∈ l, t < e.time := by
  rw [← top_le_iff, le_listTrajectory_iff]
  refine forall₂_congr fun e _ ↦ ?_
  constructor
  · intro h
    by_contra hge
    have htop := h (not_lt.mp hge)
    exact WithTop.coe_ne_top (top_le_iff.mp htop)
  · intro hlt hle
    exact absurd hle hlt.not_ge

private theorem foldr_min_filterBestAux_eq (bound : WithTop ℝ) (t : ℝ)
    {l : List IncumbentEvent} (hl : l.Pairwise eventLexLE) :
    min bound (listTrajectory (filterBestAux bound l) t) =
      min bound (listTrajectory l t) := by
  classical
  induction l generalizing bound with
  | nil => simp [filterBestAux, listTrajectory]
  | cons e es ih =>
    obtain ⟨he_es, hes⟩ := List.pairwise_cons.mp hl
    simp only [filterBestAux]
    split_ifs with hlt
    · simp only [listTrajectory_cons]
      by_cases het : e.time ≤ t
      · simp only [het, ↓reduceIte, ← min_assoc, min_eq_right hlt.le]
        exact ih (e.obj : WithTop ℝ) hes
      · simp only [het, ↓reduceIte]
        have hall : ∀ x ∈ es, t < x.time := fun x hx ↦
          (lt_of_not_ge het).trans_le (eventLexLE_time_le (he_es x hx))
        have h1 : listTrajectory (filterBestAux (e.obj : WithTop ℝ) es) t = ⊤ :=
          listTrajectory_eq_top_iff.mpr fun x hx ↦ hall x (mem_filterBestAux hx).1
        have h2 : listTrajectory es t = ⊤ := listTrajectory_eq_top_iff.mpr hall
        rw [h1, h2]
    · rw [ih bound hes, listTrajectory_cons]
      by_cases het : e.time ≤ t <;> simp [het, ← min_assoc, min_eq_left (le_of_not_gt hlt)]

private theorem exists_mem_of_listTrajectory_ne_top {l : List IncumbentEvent} {t : ℝ}
    (h : listTrajectory l t ≠ ⊤) :
    ∃ e ∈ l, e.time ≤ t ∧ (e.obj : WithTop ℝ) = listTrajectory l t := by
  classical
  induction l with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    simp only [listTrajectory_cons] at h ⊢
    split_ifs at h ⊢ with hxt
    · rcases le_total (x.obj : WithTop ℝ) (listTrajectory xs t) with hle | hge
      · exact ⟨x, List.mem_cons_self, hxt, (min_eq_left hle).symm⟩
      · have hxs_ne : listTrajectory xs t ≠ ⊤ := by
          intro htop
          rw [htop] at hge
          exact WithTop.coe_ne_top (top_le_iff.mp hge)
        obtain ⟨e, he, het, heobj⟩ := ih hxs_ne
        exact ⟨e, List.mem_cons_of_mem _ he, het, heobj.trans (min_eq_right hge).symm⟩
    · obtain ⟨e, he, het, heobj⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem _ he, het, heobj⟩

/-- Right-continuous best-so-far step trajectory `z(t) : WithTop ℝ` of an `IncumbentTrace` at time
`t`: equals `⊤` (`+∞`) before the first incumbent event and the minimum `(e.obj : WithTop ℝ)` over
all retained events `e ∈ tr.events` with `e.time ≤ t` thereafter. -/
noncomputable def trajectory (tr : IncumbentTrace) (t : ℝ) : WithTop ℝ :=
  tr.events.foldr
    (fun e acc ↦ by classical exact if e.time ≤ t then min (e.obj : WithTop ℝ) acc else acc)
    ⊤

theorem trajectory_def (tr : IncumbentTrace) (t : ℝ) :
    tr.trajectory t =
      tr.events.foldr
        (fun e acc ↦ by classical exact if e.time ≤ t then min (e.obj : WithTop ℝ) acc else acc)
        ⊤ := by
  rfl

private theorem trajectory_eq_listTrajectory (tr : IncumbentTrace) (t : ℝ) :
    tr.trajectory t = listTrajectory tr.events t :=
  rfl

/-- Order characterization of `tr.trajectory t`: a lower bound `v : WithTop ℝ` lies below
`tr.trajectory t` iff `v ≤ (e.obj : WithTop ℝ)` for every retained event `e ∈ tr.events` with
`e.time ≤ t`. -/
theorem le_trajectory_iff (tr : IncumbentTrace) (t : ℝ) (v : WithTop ℝ) :
    v ≤ tr.trajectory t ↔ ∀ e ∈ tr.events, e.time ≤ t → v ≤ (e.obj : WithTop ℝ) :=
  le_listTrajectory_iff

/-- Every retained event `e ∈ tr.events` with `e.time ≤ t` upper-bounds `tr.trajectory t`. -/
theorem trajectory_le_of_mem (tr : IncumbentTrace) {t : ℝ} {e : IncumbentEvent}
    (he : e ∈ tr.events) (ht : e.time ≤ t) :
    tr.trajectory t ≤ (e.obj : WithTop ℝ) :=
  listTrajectory_le_of_mem he ht

@[simp, grind =]
theorem trajectory_empty (Γ : ℝ) (hΓ : 0 < Γ) (t : ℝ) :
    (empty Γ hΓ).trajectory t = ⊤ := by rfl

@[simp, grind =]
theorem trajectory_const (Γ : ℝ) (hΓ : 0 < Γ) (z₀ : ℝ) (hz₀ : 0 < z₀) (t : ℝ) :
    (const Γ hΓ z₀ hz₀).trajectory t =
      by classical exact if 0 ≤ t then (z₀ : WithTop ℝ) else ⊤ := by
  classical
  simp [trajectory_def]

@[simp, grind =]
theorem trajectory_delayed (Γ t₁ z₁ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁Γ : t₁ ≤ Γ)
    (hz₁ : 0 < z₁) (t : ℝ) :
    (delayed Γ t₁ z₁ hΓ ht₁ ht₁Γ hz₁).trajectory t =
      by classical exact if t₁ ≤ t then (z₁ : WithTop ℝ) else ⊤ := by
  classical
  simp [trajectory_def]

@[simp, grind =]
theorem trajectory_twoStep (Γ t₁ z₁ t₂ z₂ : ℝ) (hΓ : 0 < Γ) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ht₂ : t₂ ≤ Γ) (hz₂ : 0 < z₂) (hz₁₂ : z₂ < z₁) (t : ℝ) :
    (twoStep Γ t₁ z₁ t₂ z₂ hΓ ht₁ ht₁₂ ht₂ hz₂ hz₁₂).trajectory t =
      by classical exact
        if t₂ ≤ t then (z₂ : WithTop ℝ) else if t₁ ≤ t then (z₁ : WithTop ℝ) else ⊤ := by
  classical
  simp only [trajectory_def, twoStep_events, List.foldr_cons, List.foldr_nil, min_top_right]
  by_cases ht2 : t₂ ≤ t
  · have ht1 : t₁ ≤ t := ht₁₂.trans ht2
    have hmin : min (z₁ : WithTop ℝ) (z₂ : WithTop ℝ) = (z₂ : WithTop ℝ) :=
      min_eq_right (WithTop.coe_le_coe.mpr hz₁₂.le)
    simp [ht2, ht1, hmin]
  · simp [ht2]

@[simp, grind =]
theorem trajectory_scale (tr : IncumbentTrace) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    (tr.scale c hc).trajectory t = (tr.trajectory t).map (fun z ↦ c * z) := by
  classical
  rw [trajectory_def, scale_events, trajectory_def]
  induction tr.events with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.foldr_cons]
    by_cases het : e.time ≤ t
    · simp only [het, ↓reduceIte, ih]
      cases hval : List.foldr
          (fun x acc ↦ if x.time ≤ t then min (x.obj : WithTop ℝ) acc else acc) ⊤ es with
      | top => simp [WithTop.map_coe]
      | coe r =>
        simp only [WithTop.map_coe, ← WithTop.coe_min]
        congr 1
        exact (mul_min_of_nonneg _ _ hc.le).symm
    · simp [het, ih]

@[simp, grind =]
theorem trajectory_truncate (tr : IncumbentTrace) (Γ' : ℝ) (hΓ' : 0 < Γ') {t : ℝ}
    (ht : t ≤ Γ') :
    (tr.truncate Γ' hΓ').trajectory t = tr.trajectory t := by
  refine le_antisymm ?_ ?_
  · rw [le_trajectory_iff]
    intro e he het
    have he_trunc : e ∈ (tr.truncate Γ' hΓ').events :=
      (tr.mem_truncate_events_iff Γ' hΓ' e).mpr ⟨he, het.trans ht⟩
    exact (tr.truncate Γ' hΓ').trajectory_le_of_mem he_trunc het
  · rw [le_trajectory_iff]
    intro e he het
    have he_tr := (tr.mem_truncate_events_iff Γ' hΓ' e).mp he
    exact tr.trajectory_le_of_mem he_tr.1 het

private theorem listTrajectory_map_filter_admissible (Γ : ℝ) (raw : List CandidateEvent)
    (t : ℝ) :
    listTrajectory
      ((let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
        raw.filter (fun c ↦ decide (IsAdmissibleCandidate Γ c))).map
        (fun c ↦ ⟨c.time, c.obj⟩)) t =
      raw.foldr
        (fun c acc ↦ by
          classical
          exact if c.isValid = true ∧ 0 ≤ c.time ∧ c.time ≤ Γ ∧ 0 < c.obj ∧ c.time ≤ t then
            min (c.obj : WithTop ℝ) acc
          else acc)
        ⊤ := by
  let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
  dsimp only
  induction raw with
  | nil => rfl
  | cons c cs ih =>
    by_cases ha : IsAdmissibleCandidate Γ c
    · have hcons :
          List.filter (fun x ↦ decide (IsAdmissibleCandidate Γ x)) (c :: cs) =
            c :: List.filter (fun x ↦ decide (IsAdmissibleCandidate Γ x)) cs :=
        List.filter_cons_of_pos (decide_eq_true ha)
      rw [hcons, List.map_cons, listTrajectory_cons, ih]
      rcases ha with ⟨hv, h0, hleΓ, hpos⟩
      classical
      by_cases hct : c.time ≤ t <;> simp [hv, h0, hleΓ, hpos, hct]
    · have hcons :
          List.filter (fun x ↦ decide (IsAdmissibleCandidate Γ x)) (c :: cs) =
            List.filter (fun x ↦ decide (IsAdmissibleCandidate Γ x)) cs :=
        List.filter_cons_of_neg (by rw [decide_eq_false ha]; decide)
      rw [hcons, ih]
      have hcond : ¬ (c.isValid = true ∧ 0 ≤ c.time ∧ c.time ≤ Γ ∧ 0 < c.obj ∧ c.time ≤ t) := by
        rintro ⟨hv, h0, hleΓ, hpos, _⟩
        exact ha ⟨hv, h0, hleΓ, hpos⟩
      classical
      simp [hcond]

/-- Exact envelope characterization of `ofCandidates`: at any timestamp `t`, the trajectory of
`ofCandidates Γ hΓ raw` equals the infimum (`foldr min ⊤`) of `(c.obj : WithTop ℝ)` over all
candidates `c ∈ raw` satisfying
`c.isValid = true ∧ 0 ≤ c.time ∧ c.time ≤ Γ ∧ 0 < c.obj ∧ c.time ≤ t`
(which in particular covers every `t ∈ Set.Icc 0 Γ`). -/
theorem trajectory_ofCandidates_eq_foldr_min (Γ : ℝ) (hΓ : 0 < Γ) (raw : List CandidateEvent)
    (t : ℝ) :
    (ofCandidates Γ hΓ raw).trajectory t =
      raw.foldr
        (fun c acc ↦ by
          classical
          exact if c.isValid = true ∧ 0 ≤ c.time ∧ c.time ≤ Γ ∧ 0 < c.obj ∧ c.time ≤ t then
            min (c.obj : WithTop ℝ) acc
          else acc)
        ⊤ := by
  let _ : DecidablePred (IsAdmissibleCandidate Γ) := Classical.decPred _
  let _ : DecidableRel eventLexLE := Classical.decRel _
  let validEvents : List IncumbentEvent :=
    (raw.filter (fun c ↦ decide (IsAdmissibleCandidate Γ c))).map (fun c ↦ ⟨c.time, c.obj⟩)
  let sortedEvents : List IncumbentEvent := validEvents.insertionSort eventLexLE
  have : Std.Total eventLexLE := ⟨eventLexLE_total⟩
  have : IsTrans IncumbentEvent eventLexLE := ⟨fun _ _ _ ↦ eventLexLE_trans⟩
  have hSorted : sortedEvents.Pairwise eventLexLE :=
    List.pairwise_insertionSort eventLexLE validEvents
  have hBest : listTrajectory (filterBestAux ⊤ sortedEvents) t = listTrajectory sortedEvents t := by
    simpa [top_inf_eq] using foldr_min_filterBestAux_eq ⊤ t hSorted
  have hPerm : sortedEvents.Perm validEvents := List.perm_insertionSort eventLexLE validEvents
  calc
    (ofCandidates Γ hΓ raw).trajectory t
      = listTrajectory (filterBestAux ⊤ sortedEvents) t := rfl
    _ = listTrajectory sortedEvents t := hBest
    _ = listTrajectory validEvents t := listTrajectory_eq_of_perm hPerm t
    _ = _ := listTrajectory_map_filter_admissible Γ raw t

/-- Extended breakpoint timestamp `t_i` (`0 ≤ i ≤ m + 1`) of `tr`:
`t_0 = 0`, `t_i = (tr.events[i - 1]).time` for `1 ≤ i ≤ m`, and `t_i = tr.horizon` for `i > m`. -/
def timeAt (tr : IncumbentTrace) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else if h : i - 1 < tr.events.length then tr.events[i - 1].time
  else tr.horizon

theorem timeAt_def (tr : IncumbentTrace) (i : ℕ) :
    tr.timeAt i =
      if i = 0 then 0
      else if h : i - 1 < tr.events.length then tr.events[i - 1].time
      else tr.horizon := by
  rfl

@[simp, grind =]
theorem timeAt_zero (tr : IncumbentTrace) : tr.timeAt 0 = 0 := by rfl

@[simp, grind =]
theorem timeAt_succ_of_lt (tr : IncumbentTrace) {j : ℕ} (hj : j < tr.events.length) :
    tr.timeAt (j + 1) = tr.events[j].time := by
  simp [timeAt, hj]

theorem timeAt_of_length_lt (tr : IncumbentTrace) {i : ℕ} (hi : tr.events.length < i) :
    tr.timeAt i = tr.horizon := by
  have hi0 : i ≠ 0 := by omega
  have hnot : ¬ (i - 1 < tr.events.length) := by omega
  simp [timeAt, hi0, hnot]

@[simp, grind =]
theorem timeAt_length_add_one (tr : IncumbentTrace) :
    tr.timeAt (tr.events.length + 1) = tr.horizon :=
  tr.timeAt_of_length_lt (Nat.lt_succ_self _)

/-- Extended state `z_i : WithTop ℝ` held by `tr.trajectory` on `[t_i, t_{i+1})`:
`z_0 = ⊤`, `z_i = ((tr.events[i - 1]).obj : WithTop ℝ)` for `1 ≤ i ≤ m`, and
`z_i = tr.trajectory tr.horizon` (which equals `⊤` when `m = 0`) for `i > m`. -/
noncomputable def stateAt (tr : IncumbentTrace) (i : ℕ) : WithTop ℝ :=
  if i = 0 then ⊤
  else if h : i - 1 < tr.events.length then (tr.events[i - 1].obj : WithTop ℝ)
  else tr.trajectory tr.horizon

theorem stateAt_def (tr : IncumbentTrace) (i : ℕ) :
    tr.stateAt i =
      if i = 0 then ⊤
      else if h : i - 1 < tr.events.length then (tr.events[i - 1].obj : WithTop ℝ)
      else tr.trajectory tr.horizon := by
  rfl

@[simp, grind =]
theorem stateAt_zero (tr : IncumbentTrace) : tr.stateAt 0 = ⊤ := by rfl

@[simp, grind =]
theorem stateAt_succ_of_lt (tr : IncumbentTrace) {j : ℕ} (hj : j < tr.events.length) :
    tr.stateAt (j + 1) = (tr.events[j].obj : WithTop ℝ) := by
  simp [stateAt, hj]

/-- The extended breakpoint sequence `tr.timeAt` is nondecreasing (`Monotone`). -/
theorem timeAt_mono (tr : IncumbentTrace) : Monotone tr.timeAt := by
  intro i j hij
  by_cases hi0 : i = 0
  · subst hi0
    rw [timeAt_zero]
    by_cases hj0 : j = 0
    · simp [hj0]
    · by_cases hjl : j - 1 < tr.events.length
      · simp only [timeAt, hj0, ↓reduceIte, hjl, ↓reduceDIte]
        exact tr.times_nonneg _ (List.getElem_mem _)
      · simp only [timeAt, hj0, ↓reduceIte, hjl, ↓reduceDIte]
        exact tr.horizon_pos.le
  · have hj0 : j ≠ 0 := by omega
    by_cases hil : i - 1 < tr.events.length
    · by_cases hjl : j - 1 < tr.events.length
      · simp only [timeAt, hi0, hj0, ↓reduceIte, hil, hjl, ↓reduceDIte]
        rcases eq_or_lt_of_le (Nat.sub_le_sub_right hij 1) with heq | hlt
        · simp [heq]
        · exact List.pairwise_iff_getElem.mp tr.times_mono (i - 1) (j - 1) hil hjl hlt
      · simp only [timeAt, hi0, hj0, ↓reduceIte, hil, hjl, ↓reduceDIte]
        exact tr.times_le_horizon _ (List.getElem_mem _)
    · have hjl : ¬ (j - 1 < tr.events.length) := by omega
      simp [timeAt, hi0, hj0, hil, hjl]

/-- Every extended breakpoint timestamp `tr.timeAt i` is nonnegative. -/
theorem timeAt_nonneg (tr : IncumbentTrace) (i : ℕ) : 0 ≤ tr.timeAt i := by
  simpa using tr.timeAt_mono (Nat.zero_le i)

/-- Every extended breakpoint timestamp `tr.timeAt i` is bounded above by `tr.horizon`. -/
theorem timeAt_le_horizon (tr : IncumbentTrace) (i : ℕ) : tr.timeAt i ≤ tr.horizon := by
  by_cases hi0 : i = 0
  · simp [hi0, tr.horizon_pos.le]
  · by_cases hil : i - 1 < tr.events.length
    · simp only [timeAt, hi0, ↓reduceIte, hil, ↓reduceDIte]
      exact tr.times_le_horizon _ (List.getElem_mem _)
    · simp [timeAt, hi0, hil]

/-- The trajectory `tr.trajectory t` is strictly positive (`0 < tr.trajectory t`) at every
`t : ℝ`. -/
theorem trajectory_pos (tr : IncumbentTrace) (t : ℝ) :
    ((0 : ℝ) : WithTop ℝ) < tr.trajectory t := by
  by_cases htop : tr.trajectory t = ⊤
  · rw [htop]
    exact WithTop.coe_lt_top 0
  · obtain ⟨e, he, _, heobj⟩ := exists_mem_of_listTrajectory_ne_top htop
    rw [trajectory_eq_listTrajectory, ← heobj]
    exact WithTop.coe_lt_coe.mpr (tr.objs_pos e he)

/-- Every extended interval state `tr.stateAt i` is strictly positive (`0 < tr.stateAt i`). -/
theorem stateAt_pos (tr : IncumbentTrace) (i : ℕ) :
    ((0 : ℝ) : WithTop ℝ) < tr.stateAt i := by
  by_cases hi0 : i = 0
  · simp [hi0]
  · by_cases hil : i - 1 < tr.events.length
    · simp only [stateAt, hi0, ↓reduceIte, hil, ↓reduceDIte, WithTop.coe_lt_coe]
      exact tr.objs_pos _ (List.getElem_mem _)
    · simp only [stateAt, hi0, ↓reduceIte, hil, ↓reduceDIte]
      exact tr.trajectory_pos tr.horizon

/-- On every non-empty half-open cell `[tr.timeAt i, tr.timeAt (i + 1))` (`i < m + 1`), the
right-continuous step trajectory `tr.trajectory t` equals `tr.stateAt i`. -/
theorem trajectory_eq_stateAt_of_mem_Ico (tr : IncumbentTrace) {i : ℕ}
    (hi : i < tr.events.length + 1) {t : ℝ}
    (ht : t ∈ Set.Ico (tr.timeAt i) (tr.timeAt (i + 1))) :
    tr.trajectory t = tr.stateAt i := by
  rcases ht with ⟨hti, hti1⟩
  cases i with
  | zero =>
    rw [stateAt_zero, trajectory_eq_listTrajectory, listTrajectory_eq_top_iff]
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have h0lt : 0 < tr.events.length := Nat.zero_lt_of_lt hk
    have ht1 : tr.timeAt 1 = tr.events[0].time := tr.timeAt_succ_of_lt h0lt
    have hle : tr.events[0].time ≤ tr.events[k].time := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp tr.times_mono 0 k h0lt hk hkpos
    exact (ht1 ▸ hti1).trans_le hle
  | succ j =>
    have hjl : j < tr.events.length := Nat.lt_of_succ_lt_succ hi
    rw [tr.stateAt_succ_of_lt hjl]
    have htj : tr.events[j].time ≤ t := by
      simpa [tr.timeAt_succ_of_lt hjl] using hti
    refine le_antisymm ?_ ?_
    · exact tr.trajectory_le_of_mem (List.getElem_mem hjl) htj
    · rw [le_trajectory_iff]
      intro e he het
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      have hkj : k ≤ j := by
        by_contra hlt_jk
        have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt_jk)
        have hjk_lt : j + 1 < tr.events.length := Nat.lt_of_le_of_lt hjk hk
        have htime_j1 : tr.timeAt (j + 2) = tr.events[j + 1].time :=
          tr.timeAt_succ_of_lt hjk_lt
        have hle_time : tr.events[j + 1].time ≤ tr.events[k].time := by
          rcases eq_or_lt_of_le hjk with heq | hstrict
          · simp [heq]
          · exact List.pairwise_iff_getElem.mp tr.times_mono (j + 1) k hjk_lt hk hstrict
        have hcontr : t < tr.events[k].time := (htime_j1 ▸ hti1).trans_le hle_time
        exact hcontr.not_ge het
      rcases eq_or_lt_of_le hkj with rfl | hstrict
      · exact le_rfl
      · have hobj_lt : tr.events[j].obj < tr.events[k].obj :=
          List.pairwise_iff_getElem.mp tr.objs_strictAnti k j hk hjl hstrict
        exact WithTop.coe_le_coe.mpr hobj_lt.le

/-- Every `IncumbentTrace` admits a uniform strictly positive lower bound `zMin > 0` across all
timestamps `t : ℝ`. -/
theorem exists_pos_lower_bound (tr : IncumbentTrace) :
    ∃ zMin : ℝ, 0 < zMin ∧ ∀ t : ℝ, ((zMin : ℝ) : WithTop ℝ) ≤ tr.trajectory t := by
  by_cases hne : tr.events = []
  · refine ⟨1, zero_lt_one, fun t ↦ ?_⟩
    simp [trajectory_def, hne]
  · have hlen : 0 < tr.events.length := List.length_pos_iff.mpr hne
    let lastIdx := tr.events.length - 1
    have hlast : lastIdx < tr.events.length := Nat.sub_lt hlen zero_lt_one
    refine ⟨tr.events[lastIdx].obj, tr.objs_pos _ (List.getElem_mem hlast), fun t ↦ ?_⟩
    rw [le_trajectory_iff]
    intro e he _
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hkl : k ≤ lastIdx := Nat.le_sub_one_of_lt hk
    rcases eq_or_lt_of_le hkl with rfl | hstrict
    · exact le_rfl
    · have hobj_lt : tr.events[lastIdx].obj < tr.events[k].obj :=
        List.pairwise_iff_getElem.mp tr.objs_strictAnti k lastIdx hk hlast hstrict
      exact WithTop.coe_le_coe.mpr hobj_lt.le

/-- The best-so-far trajectory `tr.trajectory` is nonincreasing (`Antitone`) in time. -/
theorem trajectory_antitone (tr : IncumbentTrace) : Antitone tr.trajectory := by
  intro t₁ t₂ ht₁₂
  rw [le_trajectory_iff]
  intro e he het₁
  exact tr.trajectory_le_of_mem he (het₁.trans ht₁₂)

/-- The trajectory equals `⊤` (`+∞`) at time `t` if and only if every retained event occurs
strictly after `t`. -/
theorem trajectory_eq_top_iff (tr : IncumbentTrace) (t : ℝ) :
    tr.trajectory t = ⊤ ↔ ∀ e ∈ tr.events, t < e.time :=
  listTrajectory_eq_top_iff

/-- Right-continuity of the step envelope: at every timestamp `t : ℝ`, there exists `δ > 0` such
that `tr.trajectory u = tr.trajectory t` for all `u ∈ Set.Ico t (t + δ)`. -/
theorem eventually_const_right (tr : IncumbentTrace) (t : ℝ) :
    ∃ δ > 0, ∀ u ∈ Set.Ico t (t + δ), tr.trajectory u = tr.trajectory t := by
  have haux :
      ∀ l : List IncumbentEvent,
        ∃ δ > 0, ∀ e ∈ l, t < e.time → t + δ ≤ e.time := by
    intro l
    induction l with
    | nil => exact ⟨1, zero_lt_one, by simp⟩
    | cons x xs ih =>
      obtain ⟨δ₁, hδ₁, hxs⟩ := ih
      by_cases htx : t < x.time
      · refine ⟨min δ₁ (x.time - t), lt_min hδ₁ (sub_pos.mpr htx), ?_⟩
        intro e he hte
        rcases List.mem_cons.mp he with rfl | hmem
        · linarith [min_le_right δ₁ (e.time - t)]
        · have h1 := hxs e hmem hte
          linarith [min_le_left δ₁ (x.time - t)]
      · refine ⟨δ₁, hδ₁, ?_⟩
        intro e he hte
        rcases List.mem_cons.mp he with rfl | hmem
        · exact absurd hte htx
        · exact hxs e hmem hte
  obtain ⟨δ, hδ, hall⟩ := haux tr.events
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  rcases hu with ⟨htu, huδ⟩
  refine le_antisymm (tr.trajectory_antitone htu) ?_
  rw [le_trajectory_iff]
  intro e he heu
  have het : e.time ≤ t := by
    by_contra hgt
    have hle := hall e he (lt_of_not_ge hgt)
    linarith
  exact tr.trajectory_le_of_mem he het

/-- Terminal constancy near the horizon: when every retained incumbent event occurs strictly before
`tr.horizon`, there exists `δ ∈ Set.Ioo 0 tr.horizon` such that `tr.trajectory` is constant on
`Set.Icc (tr.horizon - δ) tr.horizon`. -/
theorem eventually_const_near_horizon_of_lt (tr : IncumbentTrace)
    (h : ∀ e ∈ tr.events, e.time < tr.horizon) :
    ∃ δ ∈ Set.Ioo 0 tr.horizon,
      ∀ t ∈ Set.Icc (tr.horizon - δ) tr.horizon, tr.trajectory t = tr.trajectory tr.horizon := by
  have haux :
      ∀ (l : List IncumbentEvent) (hl : ∀ e ∈ l, e.time < tr.horizon),
        ∃ δ > 0, ∀ e ∈ l, e.time ≤ tr.horizon - δ := by
    intro l hl
    induction l with
    | nil => exact ⟨1, zero_lt_one, by simp⟩
    | cons x xs ih =>
      obtain ⟨δ₁, hδ₁, hxs⟩ := ih (fun e he ↦ hl e (List.mem_cons_of_mem _ he))
      have hx : x.time < tr.horizon := hl x List.mem_cons_self
      refine ⟨min δ₁ (tr.horizon - x.time), lt_min hδ₁ (sub_pos.mpr hx), ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · linarith [min_le_right δ₁ (tr.horizon - e.time)]
      · have h1 := hxs e hmem
        linarith [min_le_left δ₁ (tr.horizon - x.time)]
  obtain ⟨δ₀, hδ₀, hall⟩ := haux tr.events h
  let δ := min δ₀ (tr.horizon / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀ (half_pos tr.horizon_pos)
  have hδ_lt : δ < tr.horizon :=
    (min_le_right δ₀ (tr.horizon / 2)).trans_lt (half_lt_self tr.horizon_pos)
  refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, fun t ht ↦ ?_⟩
  rcases ht with ⟨ht_lo, ht_hi⟩
  refine le_antisymm ?_ (tr.trajectory_antitone ht_hi)
  rw [le_trajectory_iff]
  intro e he _
  have he_le : e.time ≤ t := by
    have h1 : e.time ≤ tr.horizon - δ₀ := hall e he
    have h2 : δ ≤ δ₀ := min_le_left _ _
    linarith
  exact tr.trajectory_le_of_mem he he_le

/-! ### Master step-function integration theorems -/

private lemma clamp_mono {a b : ℝ} (tr : IncumbentTrace) :
    Monotone (fun i ↦ min (max (tr.timeAt i) a) b) :=
  fun _ _ hij ↦ min_le_min_right b (max_le_max_right a (tr.timeAt_mono hij))

private lemma clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) :
    min (max x a) b ∈ Set.Icc a b :=
  ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩

private lemma clamp_uIcc_subset {a b : ℝ} (tr : IncumbentTrace) (hab : a ≤ b) (i : ℕ) :
    Set.uIcc (min (max (tr.timeAt i) a) b) (min (max (tr.timeAt (i + 1)) a) b) ⊆
      Set.uIcc a b := by
  have hle : min (max (tr.timeAt i) a) b ≤ min (max (tr.timeAt (i + 1)) a) b :=
    clamp_mono tr (Nat.le_succ i)
  rw [Set.uIcc_of_le hle, Set.uIcc_of_le hab]
  exact Set.Icc_subset_Icc (clamp_mem_Icc hab _).1 (clamp_mem_Icc hab _).2

private lemma mem_Ico_timeAt_of_mem_clamp_Ioo (tr : IncumbentTrace) {a b : ℝ} {i : ℕ}
    {t : ℝ}
    (ht : t ∈ Set.Ioo (min (max (tr.timeAt i) a) b) (min (max (tr.timeAt (i + 1)) a) b)) :
    t ∈ Set.Ico (tr.timeAt i) (tr.timeAt (i + 1)) := by
  rcases ht with ⟨ht_lo, ht_hi⟩
  have htb : t < b := ht_hi.trans_le (min_le_right _ _)
  have hmax_lo : max (tr.timeAt i) a < b := by
    by_contra hge
    rw [min_eq_right (le_of_not_gt hge)] at ht_lo
    exact (ht_lo.trans htb).false
  rw [min_eq_left hmax_lo.le] at ht_lo
  have hti : tr.timeAt i < t := (le_max_left _ _).trans_lt ht_lo
  have hta : a < t := (le_max_right _ _).trans_lt ht_lo
  have hti1 : t < tr.timeAt (i + 1) := by
    have hlt_max : t < max (tr.timeAt (i + 1)) a :=
      ht_hi.trans_le (min_le_left _ _)
    rcases lt_max_iff.mp hlt_max with h1 | h2
    · exact h1
    · exfalso
      exact (hta.trans h2).false
  exact ⟨hti.le, hti1⟩

private lemma intervalIntegrable_mul_comp_cell (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ)
    {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hw : IntervalIntegrable w MeasureTheory.volume a b) {i : ℕ}
    (hi : i < tr.events.length + 1) :
    IntervalIntegrable (fun t ↦ w t * φ (tr.trajectory t)) MeasureTheory.volume
      (min (max (tr.timeAt i) a) b) (min (max (tr.timeAt (i + 1)) a) b) := by
  have hle := clamp_mono (a := a) (b := b) tr (Nat.le_succ i)
  refine ((hw.mono_set (clamp_uIcc_subset tr hab i)).mul_const (φ (tr.stateAt i))).congr_uIoo ?_
  rw [Set.uIoo_of_le hle]
  intro t ht
  simp [tr.trajectory_eq_stateAt_of_mem_Ico hi (mem_Ico_timeAt_of_mem_clamp_Ioo tr ht)]

/-- Weighted step-function interval integrability: for any kernel `φ : WithTop ℝ → ℝ`, any
subinterval `[a, b] ⊆ [0, tr.horizon]`, and any weight `w : ℝ → ℝ` integrable on `a..b`, the
product `t ↦ w t * φ (tr.trajectory t)` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_mul_comp (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ) {w : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ tr.horizon)
    (hw : IntervalIntegrable w MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ w t * φ (tr.trajectory t)) MeasureTheory.volume a b := by
  let c : ℕ → ℝ := fun i ↦ min (max (tr.timeAt i) a) b
  have hall := IntervalIntegrable.trans_iterate_Ico (a := c) (Nat.zero_le (tr.events.length + 1))
    (fun i hi ↦ intervalIntegrable_mul_comp_cell tr φ hab hw hi.2)
  simpa [c, ha, hab, hb] using hall

/-- Master weighted step-function integration formula: for any `φ : WithTop ℝ → ℝ`, any subinterval
`[a, b] ⊆ [0, tr.horizon]`, and any weight `w : ℝ → ℝ` integrable on `a..b`, the integral of
`w t * φ (tr.trajectory t)` over `a..b` decomposes as the exact finite sum over the `m + 1`
clamped breakpoint cells. -/
theorem integral_mul_comp_trajectory (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ) {w : ℝ → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ tr.horizon)
    (hw : IntervalIntegrable w MeasureTheory.volume a b) :
    (∫ t in a..b, w t * φ (tr.trajectory t)) =
      ∑ i ∈ Finset.range (tr.events.length + 1),
        φ (tr.stateAt i) *
          (∫ t in min (max (tr.timeAt i) a) b..min (max (tr.timeAt (i + 1)) a) b, w t) := by
  let c : ℕ → ℝ := fun i ↦ min (max (tr.timeAt i) a) b
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := c)
    (f := fun t ↦ w t * φ (tr.trajectory t)) (μ := MeasureTheory.volume)
    (fun i hi ↦ intervalIntegrable_mul_comp_cell tr φ hab hw hi)
  have hc0 : c 0 = a := by simp [c, ha, hab]
  have hcm : c (tr.events.length + 1) = b := by simp [c, hb]
  rw [hc0, hcm] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < tr.events.length + 1 := Finset.mem_range.mp hi
  have hcongr :
      (∫ t in c i..c (i + 1), w t * φ (tr.trajectory t)) =
        ∫ t in c i..c (i + 1), φ (tr.stateAt i) * w t :=
    intervalIntegral.integral_congr_Ioo_of_le (clamp_mono tr (Nat.le_succ i)) fun t ht ↦ by
      rw [tr.trajectory_eq_stateAt_of_mem_Ico hi_lt (mem_Ico_timeAt_of_mem_clamp_Ioo tr ht),
        mul_comm]
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Step-function interval integrability: for any `φ : WithTop ℝ → ℝ` and any subinterval
`[a, b] ⊆ [0, tr.horizon]`, `t ↦ φ (tr.trajectory t)` is interval-integrable on `a..b`. -/
theorem intervalIntegrable_comp (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ tr.horizon) :
    IntervalIntegrable (fun t ↦ φ (tr.trajectory t)) MeasureTheory.volume a b := by
  simpa only [one_mul] using
    tr.intervalIntegrable_mul_comp φ (w := fun _ ↦ (1 : ℝ)) ha hab hb intervalIntegrable_const

/-- Full-horizon step-function interval integrability: for any `φ : WithTop ℝ → ℝ`,
`t ↦ φ (tr.trajectory t)` is interval-integrable on `0..tr.horizon`. -/
theorem intervalIntegrable_comp_horizon (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ) :
    IntervalIntegrable (fun t ↦ φ (tr.trajectory t)) MeasureTheory.volume 0 tr.horizon :=
  tr.intervalIntegrable_comp φ le_rfl tr.horizon_pos.le le_rfl

/-- Master uniform step-function integration formula: for any `φ : WithTop ℝ → ℝ`, the integral of
`φ (tr.trajectory t)` over `0..tr.horizon` equals the exact finite left sum over the `m + 1`
breakpoint intervals `[tr.timeAt i, tr.timeAt (i + 1))`. -/
theorem integral_comp_trajectory (tr : IncumbentTrace) (φ : WithTop ℝ → ℝ) :
    (∫ t in (0 : ℝ)..tr.horizon, φ (tr.trajectory t)) =
      ∑ i ∈ Finset.range (tr.events.length + 1),
        φ (tr.stateAt i) * (tr.timeAt (i + 1) - tr.timeAt i) := by
  have h1 := tr.integral_mul_comp_trajectory φ (w := fun _ ↦ (1 : ℝ))
    le_rfl tr.horizon_pos.le le_rfl intervalIntegrable_const
  simpa only [one_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one] using
    h1.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [max_eq_left (tr.timeAt_nonneg i), min_eq_left (tr.timeAt_le_horizon i),
        max_eq_left (tr.timeAt_nonneg (i + 1)), min_eq_left (tr.timeAt_le_horizon (i + 1)),
        intervalIntegral.integral_const, smul_eq_mul, mul_one])

/-- Terminal evaluation of `tr.trajectory` when `tr.events` is nonempty: at `t = tr.horizon`,
`tr.trajectory tr.horizon` equals the objective of the last retained event. -/
theorem trajectory_horizon_eq_getLast (tr : IncumbentTrace) (hne : tr.events ≠ []) :
    tr.trajectory tr.horizon = ((tr.events.getLast hne).obj : WithTop ℝ) := by
  have hlen : 0 < tr.events.length := List.length_pos_iff.mpr hne
  let lastIdx := tr.events.length - 1
  have hlast : lastIdx < tr.events.length := Nat.sub_lt hlen zero_lt_one
  have hget : tr.events.getLast hne = tr.events[lastIdx] := List.getLast_eq_getElem hne
  rw [hget]
  refine le_antisymm ?_ ?_
  · exact tr.trajectory_le_of_mem (List.getElem_mem hlast)
      (tr.times_le_horizon _ (List.getElem_mem hlast))
  · rw [le_trajectory_iff]
    intro e he _
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with rfl | hstrict
    · exact le_rfl
    · exact WithTop.coe_le_coe.mpr
        (List.pairwise_iff_getElem.mp tr.objs_strictAnti k lastIdx hk hlast hstrict).le

end IncumbentTrace

/-! ### Section 3.4 concrete worked-example traces (`horizon = 30`) -/

/-- Worked-example Run 1 (`horizon = 30`): empty valid stream with no checker-valid incumbent. -/
def workedRun1 : IncumbentTrace :=
  IncumbentTrace.empty 30 (by norm_num)

theorem workedRun1_def : workedRun1 = IncumbentTrace.empty 30 (by norm_num) := by rfl

@[simp, grind =]
theorem workedRun1_horizon : workedRun1.horizon = 30 := by rfl

@[simp, grind =]
theorem workedRun1_events : workedRun1.events = [] := by rfl

@[simp, grind =]
theorem workedRun1_trajectory (t : ℝ) : workedRun1.trajectory t = ⊤ := by rfl

/-- Terminal trajectory value of `workedRun1` at the horizon `t = 30`. -/
theorem workedRun1_trajectory_thirty : workedRun1.trajectory 30 = ⊤ := by rfl

/-- Worked-example Run 2 (`horizon = 30`): delayed run becoming feasible at `t = 5` and improving
through `(5, 30), (7, 29), (11, 22), (14, 18), (19, 15), (24, 14), (27, 13)`. -/
def workedRun2 : IncumbentTrace where
  horizon := 30
  events := [⟨5, 30⟩, ⟨7, 29⟩, ⟨11, 22⟩, ⟨14, 18⟩, ⟨19, 15⟩, ⟨24, 14⟩, ⟨27, 13⟩]
  horizon_pos := by norm_num
  times_nonneg := by simp
  times_le_horizon := by simp; norm_num
  times_mono := by simp; norm_num
  objs_pos := by simp
  objs_strictAnti := by simp; norm_num

theorem workedRun2_def :
    workedRun2.horizon = 30 ∧
      workedRun2.events =
        [⟨5, 30⟩, ⟨7, 29⟩, ⟨11, 22⟩, ⟨14, 18⟩, ⟨19, 15⟩, ⟨24, 14⟩, ⟨27, 13⟩] :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem workedRun2_horizon : workedRun2.horizon = 30 := by rfl

@[simp, grind =]
theorem workedRun2_events :
    workedRun2.events =
      [⟨5, 30⟩, ⟨7, 29⟩, ⟨11, 22⟩, ⟨14, 18⟩, ⟨19, 15⟩, ⟨24, 14⟩, ⟨27, 13⟩] := by rfl

@[simp, grind =]
theorem workedRun2_trajectory_thirty :
    workedRun2.trajectory 30 = ((13 : ℝ) : WithTop ℝ) := by
  have h := workedRun2.trajectory_horizon_eq_getLast (by simp [workedRun2_events])
  simpa [workedRun2_horizon, workedRun2_events] using h

/-- Every retained incumbent event in `workedRun2` occurs strictly before `workedRun2.horizon`. -/
theorem workedRun2_events_lt_horizon :
    ∀ e ∈ workedRun2.events, e.time < workedRun2.horizon := by
  rw [workedRun2_events, workedRun2_horizon]
  simp
  norm_num

/-- Worked-example Run 3 (`horizon = 30`): run feasible at `t = 0`, reaching `10` at `t = 5` and
improving to `5` through
`(0, 14), (2, 12), (3, 11), (5, 10), (8, 9), (15, 8), (18, 7), (23, 6), (26, 5)`. -/
def workedRun3 : IncumbentTrace where
  horizon := 30
  events := [⟨0, 14⟩, ⟨2, 12⟩, ⟨3, 11⟩, ⟨5, 10⟩, ⟨8, 9⟩, ⟨15, 8⟩, ⟨18, 7⟩, ⟨23, 6⟩, ⟨26, 5⟩]
  horizon_pos := by norm_num
  times_nonneg := by simp
  times_le_horizon := by simp; norm_num
  times_mono := by simp; norm_num
  objs_pos := by simp
  objs_strictAnti := by simp; norm_num

theorem workedRun3_def :
    workedRun3.horizon = 30 ∧
      workedRun3.events =
        [⟨0, 14⟩, ⟨2, 12⟩, ⟨3, 11⟩, ⟨5, 10⟩, ⟨8, 9⟩, ⟨15, 8⟩, ⟨18, 7⟩, ⟨23, 6⟩, ⟨26, 5⟩] :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem workedRun3_horizon : workedRun3.horizon = 30 := by rfl

@[simp, grind =]
theorem workedRun3_events :
    workedRun3.events =
      [⟨0, 14⟩, ⟨2, 12⟩, ⟨3, 11⟩, ⟨5, 10⟩, ⟨8, 9⟩, ⟨15, 8⟩, ⟨18, 7⟩, ⟨23, 6⟩, ⟨26, 5⟩] := by rfl

@[simp, grind =]
theorem workedRun3_trajectory_thirty :
    workedRun3.trajectory 30 = ((5 : ℝ) : WithTop ℝ) := by
  have h := workedRun3.trajectory_horizon_eq_getLast (by simp [workedRun3_events])
  simpa [workedRun3_horizon, workedRun3_events] using h

/-- Every retained incumbent event in `workedRun3` occurs strictly before `workedRun3.horizon`. -/
theorem workedRun3_events_lt_horizon :
    ∀ e ∈ workedRun3.events, e.time < workedRun3.horizon := by
  rw [workedRun3_events, workedRun3_horizon]
  simp
  norm_num

/-- Exact expanded uniform integral of any kernel `φ : WithTop ℝ → ℝ` along `workedRun1`. -/
theorem integral_comp_workedRun1 (φ : WithTop ℝ → ℝ) :
    (∫ t in (0 : ℝ)..workedRun1.horizon, φ (workedRun1.trajectory t)) = 30 * φ ⊤ := by
  rw [workedRun1.integral_comp_trajectory φ]
  simp only [workedRun1_events, List.length_nil, zero_add, Finset.sum_range_one,
    IncumbentTrace.stateAt_zero, IncumbentTrace.timeAt_zero, sub_zero]
  have ht1 : workedRun1.timeAt 1 = 30 := by
    simpa [workedRun1_events, workedRun1_horizon] using workedRun1.timeAt_length_add_one
  rw [ht1, mul_comm]

/-- Exact expanded uniform integral of any kernel `φ : WithTop ℝ → ℝ` along `workedRun2`. -/
theorem integral_comp_workedRun2 (φ : WithTop ℝ → ℝ) :
    (∫ t in (0 : ℝ)..workedRun2.horizon, φ (workedRun2.trajectory t)) =
      5 * φ ⊤ + 2 * φ ((30 : ℝ) : WithTop ℝ) + 4 * φ ((29 : ℝ) : WithTop ℝ) +
        3 * φ ((22 : ℝ) : WithTop ℝ) + 5 * φ ((18 : ℝ) : WithTop ℝ) +
        5 * φ ((15 : ℝ) : WithTop ℝ) + 3 * φ ((14 : ℝ) : WithTop ℝ) +
        3 * φ ((13 : ℝ) : WithTop ℝ) := by
  rw [workedRun2.integral_comp_trajectory φ]
  simp only [workedRun2_events, List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [IncumbentTrace.stateAt_def, IncumbentTrace.timeAt_def, workedRun2_events,
    workedRun2_horizon]
  norm_num
  ring

/-- Exact expanded uniform integral of any kernel `φ : WithTop ℝ → ℝ` along `workedRun3` (note that
the `t_0 = 0` to `t_1 = 0` pre-incumbent cell has zero width). -/
theorem integral_comp_workedRun3 (φ : WithTop ℝ → ℝ) :
    (∫ t in (0 : ℝ)..workedRun3.horizon, φ (workedRun3.trajectory t)) =
      2 * φ ((14 : ℝ) : WithTop ℝ) + 1 * φ ((12 : ℝ) : WithTop ℝ) +
        2 * φ ((11 : ℝ) : WithTop ℝ) + 3 * φ ((10 : ℝ) : WithTop ℝ) +
        7 * φ ((9 : ℝ) : WithTop ℝ) + 3 * φ ((8 : ℝ) : WithTop ℝ) +
        5 * φ ((7 : ℝ) : WithTop ℝ) + 3 * φ ((6 : ℝ) : WithTop ℝ) +
        4 * φ ((5 : ℝ) : WithTop ℝ) := by
  rw [workedRun3.integral_comp_trajectory φ]
  simp only [workedRun3_events, List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [IncumbentTrace.stateAt_def, IncumbentTrace.timeAt_def, workedRun3_events,
    workedRun3_horizon]
  norm_num
  ring

/-- Exact expanded weighted integral of `w t * φ (workedRun1.trajectory t)` on
`[a, b] ⊆ [0, 30]`. -/
theorem integral_mul_comp_workedRun1 (φ : WithTop ℝ → ℝ) {w : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 30)
    (hw : IntervalIntegrable w MeasureTheory.volume a b) :
    (∫ t in a..b, w t * φ (workedRun1.trajectory t)) = φ ⊤ * (∫ t in a..b, w t) := by
  have hb' : b ≤ workedRun1.horizon := by simpa [workedRun1_horizon] using hb
  rw [workedRun1.integral_mul_comp_trajectory φ ha hab hb' hw]
  simp only [workedRun1_events, List.length_nil, zero_add, Finset.sum_range_one,
    IncumbentTrace.stateAt_zero, IncumbentTrace.timeAt_zero]
  have ht1 : workedRun1.timeAt 1 = 30 := by
    simpa [workedRun1_events, workedRun1_horizon] using workedRun1.timeAt_length_add_one
  rw [ht1, max_eq_right ha, min_eq_left hab, max_eq_left (hab.trans hb), min_eq_right hb]

/-- Exact expanded weighted integral of `w t * φ (workedRun2.trajectory t)` on
`[a, b] ⊆ [0, 30]`. -/
theorem integral_mul_comp_workedRun2 (φ : WithTop ℝ → ℝ) {w : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 30)
    (hw : IntervalIntegrable w MeasureTheory.volume a b) :
    (∫ t in a..b, w t * φ (workedRun2.trajectory t)) =
      φ ⊤ * (∫ t in a..min (max 5 a) b, w t) +
        φ ((30 : ℝ) : WithTop ℝ) * (∫ t in min (max 5 a) b..min (max 7 a) b, w t) +
        φ ((29 : ℝ) : WithTop ℝ) * (∫ t in min (max 7 a) b..min (max 11 a) b, w t) +
        φ ((22 : ℝ) : WithTop ℝ) * (∫ t in min (max 11 a) b..min (max 14 a) b, w t) +
        φ ((18 : ℝ) : WithTop ℝ) * (∫ t in min (max 14 a) b..min (max 19 a) b, w t) +
        φ ((15 : ℝ) : WithTop ℝ) * (∫ t in min (max 19 a) b..min (max 24 a) b, w t) +
        φ ((14 : ℝ) : WithTop ℝ) * (∫ t in min (max 24 a) b..min (max 27 a) b, w t) +
        φ ((13 : ℝ) : WithTop ℝ) * (∫ t in min (max 27 a) b..b, w t) := by
  have hb' : b ≤ workedRun2.horizon := by simpa [workedRun2_horizon] using hb
  rw [workedRun2.integral_mul_comp_trajectory φ ha hab hb' hw]
  simp only [workedRun2_events, List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : min (max (0 : ℝ) a) b = a := by
    rw [max_eq_right ha, min_eq_left hab]
  have h30 : min (max (30 : ℝ) a) b = b := by
    rw [max_eq_left (hab.trans hb), min_eq_right hb]
  simp only [IncumbentTrace.stateAt_def, IncumbentTrace.timeAt_def, workedRun2_events,
    workedRun2_horizon]
  norm_num [h0, h30]

/-- Exact expanded weighted integral of `w t * φ (workedRun3.trajectory t)` on
`[a, b] ⊆ [0, 30]`. -/
theorem integral_mul_comp_workedRun3 (φ : WithTop ℝ → ℝ) {w : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 30)
    (hw : IntervalIntegrable w MeasureTheory.volume a b) :
    (∫ t in a..b, w t * φ (workedRun3.trajectory t)) =
      φ ((14 : ℝ) : WithTop ℝ) * (∫ t in a..min (max 2 a) b, w t) +
        φ ((12 : ℝ) : WithTop ℝ) * (∫ t in min (max 2 a) b..min (max 3 a) b, w t) +
        φ ((11 : ℝ) : WithTop ℝ) * (∫ t in min (max 3 a) b..min (max 5 a) b, w t) +
        φ ((10 : ℝ) : WithTop ℝ) * (∫ t in min (max 5 a) b..min (max 8 a) b, w t) +
        φ ((9 : ℝ) : WithTop ℝ) * (∫ t in min (max 8 a) b..min (max 15 a) b, w t) +
        φ ((8 : ℝ) : WithTop ℝ) * (∫ t in min (max 15 a) b..min (max 18 a) b, w t) +
        φ ((7 : ℝ) : WithTop ℝ) * (∫ t in min (max 18 a) b..min (max 23 a) b, w t) +
        φ ((6 : ℝ) : WithTop ℝ) * (∫ t in min (max 23 a) b..min (max 26 a) b, w t) +
        φ ((5 : ℝ) : WithTop ℝ) * (∫ t in min (max 26 a) b..b, w t) := by
  have hb' : b ≤ workedRun3.horizon := by simpa [workedRun3_horizon] using hb
  rw [workedRun3.integral_mul_comp_trajectory φ ha hab hb' hw]
  simp only [workedRun3_events, List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : min (max (0 : ℝ) a) b = a := by
    rw [max_eq_right ha, min_eq_left hab]
  have h30 : min (max (30 : ℝ) a) b = b := by
    rw [max_eq_left (hab.trans hb), min_eq_right hb]
  simp only [IncumbentTrace.stateAt_def, IncumbentTrace.timeAt_def, workedRun3_events,
    workedRun3_horizon]
  norm_num [h0, h30, intervalIntegral.integral_same]

end Papers.arxiv_2608_18288

end
