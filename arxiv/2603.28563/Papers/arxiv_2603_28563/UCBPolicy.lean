module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Process.Filtration

/-!
# Windowed UCB Decision Rule and Periodically Restarted Control Policy

This module formalizes the windowed Upper Confidence Bound (UCB) action-selection rule,
history-based trajectory recursion, deterministic initial exploration guarantees, shift
invariance, and filtration measurability used in UCB-CuSum and PA-UCB-CuSum.

## Main declarations

* `Papers.arxiv_2603_28563.pullCount`, `Papers.arxiv_2603_28563.empMean`,
  `Papers.arxiv_2603_28563.ucbIndex`, `Papers.arxiv_2603_28563.ucbArgmax`: windowed arm pull
  counts, empirical means, UCB indices in `WithTop ℝ`, and deterministic tie-breaking argmax.
* `Papers.arxiv_2603_28563.histPullCount`, `Papers.arxiv_2603_28563.histEmpMean`,
  `Papers.arxiv_2603_28563.histUCB`, `Papers.arxiv_2603_28563.ucbStep`,
  `Papers.arxiv_2603_28563.windowHist`, `Papers.arxiv_2603_28563.ucbWindowAction`:
  history-based UCB decision rule and its correspondence with windowed empirical statistics.
* `Papers.arxiv_2603_28563.ucbTrajectory`, `Papers.arxiv_2603_28563.restartedUCB`,
  `Papers.arxiv_2603_28563.measurable_ucbTrajectory`,
  `Papers.arxiv_2603_28563.measurable_restartedUCB`: online UCB trajectory, periodically
  restarted UCB control policy, shift invariance, and filtration measurability.
* `Papers.arxiv_2603_28563.pullCount_ge_one_of_le`,
  `Papers.arxiv_2603_28563.pullCount_le_one_of_le`: deterministic initial exploration bounds.

## Source correspondence

From `arxiv.tex`:

* Section 3.1, Equations `(7)`–`(10)` and Algorithm 1: windowed pull
  counts `pullCount`, empirical means `empMean`, UCB indices `ucbIndex`, deterministic argmax
  `ucbArgmax`, and periodically restarted UCB control policy `restartedUCB`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_28563

/-! ### Windowed Empirical Means, UCB Indices, and Deterministic Argmax -/

section WindowedUCBDefs

/-- Number of times arm `a : Fin K` is selected by action sequence `act` during `[m₀, n)`. -/
def pullCount {K : ℕ} (act : ℕ → Fin K) (m₀ n : ℕ) (a : Fin K) : ℕ :=
  ((Finset.Ico m₀ n).filter (fun i ↦ act i = a)).card

/-- Definitional formula for `pullCount`. -/
lemma pullCount_def {K : ℕ} (act : ℕ → Fin K) (m₀ n : ℕ) (a : Fin K) :
    pullCount act m₀ n a = ((Finset.Ico m₀ n).filter (fun i ↦ act i = a)).card :=
  rfl

/-- When `n ≤ m₀`, the half-open window `[m₀, n)` is empty so `pullCount` is `0`. -/
@[simp]
lemma pullCount_of_le {K : ℕ} (act : ℕ → Fin K) {m₀ n : ℕ} (h : n ≤ m₀) (a : Fin K) :
    pullCount act m₀ n a = 0 := by
  simp [pullCount, Finset.Ico_eq_empty_of_le h]

/-- At an empty window `[m, m)`, `pullCount` is `0`. -/
lemma pullCount_self {K : ℕ} (act : ℕ → Fin K) (m : ℕ) (a : Fin K) :
    pullCount act m m a = 0 :=
  pullCount_of_le act le_rfl a

/-- One-step recurrence for `pullCount` when `m₀ ≤ n`. -/
@[simp]
lemma pullCount_succ_of_le {K : ℕ} (act : ℕ → Fin K) {m₀ n : ℕ} (h : m₀ ≤ n) (a : Fin K) :
    pullCount act m₀ (n + 1) a = pullCount act m₀ n a + if act n = a then 1 else 0 := by
  simp only [pullCount, Nat.Ico_succ_right_eq_insert_Ico h, Finset.filter_insert]
  split_ifs with ha
  · rw [Finset.card_insert_of_notMem]; simp [Finset.mem_filter]
  · rfl

/-- Expression of `pullCount` as a sum of `0`/`1` indicators over `Finset.Ico m₀ n`. -/
lemma pullCount_eq_sum {K : ℕ} (act : ℕ → Fin K) (m₀ n : ℕ) (a : Fin K) :
    pullCount act m₀ n a = ∑ i ∈ Finset.Ico m₀ n, if act i = a then 1 else 0 := by
  rw [pullCount_def, Finset.card_filter]

/-- Monotonicity of `pullCount` in the right endpoint. -/
lemma pullCount_mono {K : ℕ} (act : ℕ → Fin K) (m₀ : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (a : Fin K) :
    pullCount act m₀ n₁ a ≤ pullCount act m₀ n₂ a :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right h))

/-- Upper bound `pullCount act m₀ n a ≤ n - m₀`. -/
lemma pullCount_le_sub {K : ℕ} (act : ℕ → Fin K) (m₀ n : ℕ) (a : Fin K) :
    pullCount act m₀ n a ≤ n - m₀ :=
  (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico m₀ n)

/-- Total pulls across all arms in `[m₀, n)` equal `n - m₀` whenever `m₀ ≤ n`. -/
lemma sum_pullCount {K : ℕ} (act : ℕ → Fin K) {m₀ n : ℕ} (_h : m₀ ≤ n) :
    ∑ a : Fin K, pullCount act m₀ n a = n - m₀ := by
  simp_rw [pullCount_eq_sum]; rw [Finset.sum_comm]; simp [Nat.card_Ico m₀ n]

/-- Empirical mean reward of arm `a : Fin K` over pulls in `[m₀, n)`, defaulting to `0` when
unpulled. -/
noncomputable def empMean {K : ℕ} (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ) (m₀ n : ℕ)
    (a : Fin K) : ℝ :=
  if pullCount act m₀ n a = 0 then 0
  else (∑ i ∈ Finset.Ico m₀ n, if act i = a then rew a i else 0) / (pullCount act m₀ n a : ℝ)

/-- Definitional formula for `empMean`. -/
lemma empMean_def {K : ℕ} (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ) (m₀ n : ℕ) (a : Fin K) :
    empMean act rew m₀ n a =
      if pullCount act m₀ n a = 0 then 0
      else (∑ i ∈ Finset.Ico m₀ n, if act i = a then rew a i else 0) /
        (pullCount act m₀ n a : ℝ) :=
  rfl

/-- When arm `a` has zero pulls in `[m₀, n)`, `empMean` defaults to `0`. -/
@[simp]
lemma empMean_of_pullCount_eq_zero {K : ℕ} (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ) (m₀ n : ℕ)
    (a : Fin K) (h : pullCount act m₀ n a = 0) :
    empMean act rew m₀ n a = 0 := by
  simp [empMean, h]

/-- When `n ≤ m₀`, `empMean` is `0`. -/
lemma empMean_of_le {K : ℕ} (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ) {m₀ n : ℕ} (h : n ≤ m₀)
    (a : Fin K) :
    empMean act rew m₀ n a = 0 :=
  empMean_of_pullCount_eq_zero act rew m₀ n a (pullCount_of_le act h a)

/-- Explicit ratio formula for `empMean` when arm `a` has nonzero pull count. -/
lemma empMean_of_pullCount_ne_zero {K : ℕ} (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ) (m₀ n : ℕ)
    (a : Fin K) (h : pullCount act m₀ n a ≠ 0) :
    empMean act rew m₀ n a =
      (∑ i ∈ Finset.Ico m₀ n, if act i = a then rew a i else 0) / (pullCount act m₀ n a : ℝ) := by
  simp [empMean, h]

/-- Upper confidence bound index of arm `a : Fin K` over `[m₀, n)` with variance proxy `v` and
window length `W` (`⊤` when unpulled). -/
noncomputable def ucbIndex {K : ℕ} (v : ℝ) (W : ℕ) (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ)
    (m₀ n : ℕ) (a : Fin K) : WithTop ℝ :=
  if pullCount act m₀ n a = 0 then ⊤
  else ↑(empMean act rew m₀ n a +
    Real.sqrt (4 * v * Real.log (W : ℝ) / (pullCount act m₀ n a : ℝ)))

/-- Definitional formula for `ucbIndex`. -/
lemma ucbIndex_def {K : ℕ} (v : ℝ) (W : ℕ) (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ) (m₀ n : ℕ)
    (a : Fin K) :
    ucbIndex v W act rew m₀ n a =
      if pullCount act m₀ n a = 0 then ⊤
      else ↑(empMean act rew m₀ n a +
        Real.sqrt (4 * v * Real.log (W : ℝ) / (pullCount act m₀ n a : ℝ))) :=
  rfl

/-- An unpulled arm has `ucbIndex` equal to `⊤`. -/
@[simp]
lemma ucbIndex_of_pullCount_eq_zero {K : ℕ} (v : ℝ) (W : ℕ) (act : ℕ → Fin K)
    (rew : Fin K → ℕ → ℝ) (m₀ n : ℕ) (a : Fin K) (h : pullCount act m₀ n a = 0) :
    ucbIndex v W act rew m₀ n a = ⊤ := by
  simp [ucbIndex, h]

/-- When `n ≤ m₀`, every arm has `ucbIndex` equal to `⊤`. -/
lemma ucbIndex_of_le {K : ℕ} (v : ℝ) (W : ℕ) (act : ℕ → Fin K) (rew : Fin K → ℕ → ℝ) {m₀ n : ℕ}
    (h : n ≤ m₀) (a : Fin K) :
    ucbIndex v W act rew m₀ n a = ⊤ :=
  ucbIndex_of_pullCount_eq_zero v W act rew m₀ n a (pullCount_of_le act h a)

/-- Explicit finite formula for `ucbIndex` when arm `a` has nonzero pull count. -/
lemma ucbIndex_of_pullCount_ne_zero {K : ℕ} (v : ℝ) (W : ℕ) (act : ℕ → Fin K)
    (rew : Fin K → ℕ → ℝ) (m₀ n : ℕ) (a : Fin K) (h : pullCount act m₀ n a ≠ 0) :
    ucbIndex v W act rew m₀ n a =
      ↑(empMean act rew m₀ n a +
        Real.sqrt (4 * v * Real.log (W : ℝ) / (pullCount act m₀ n a : ℝ))) := by
  simp [ucbIndex, h]

/-- Deterministic argmax on `Fin K → WithTop ℝ`, selecting the smallest index attaining the
maximum. -/
noncomputable def ucbArgmax {K : ℕ} [NeZero K] (f : Fin K → WithTop ℝ) : Fin K :=
  let M : WithTop ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hne : (Finset.univ.filter (fun a ↦ f a = M)).Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.symm⟩⟩
  (Finset.univ.filter (fun a ↦ f a = M)).min' hne

/-- Definitional formula for `ucbArgmax`. -/
lemma ucbArgmax_def {K : ℕ} [NeZero K] (f : Fin K → WithTop ℝ) :
    ucbArgmax f =
      let M : WithTop ℝ := Finset.univ.sup' Finset.univ_nonempty f
      have hne : (Finset.univ.filter (fun a ↦ f a = M)).Nonempty := by
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
        exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.symm⟩⟩
      (Finset.univ.filter (fun a ↦ f a = M)).min' hne :=
  rfl

/-- `ucbArgmax f` attains the global maximum `Finset.univ.sup' Finset.univ_nonempty f`. -/
lemma ucbArgmax_spec {K : ℕ} [NeZero K] (f : Fin K → WithTop ℝ) :
    f (ucbArgmax f) = Finset.univ.sup' Finset.univ_nonempty f := by
  classical
  let M : WithTop ℝ := Finset.univ.sup' Finset.univ_nonempty f
  have hne : (Finset.univ.filter (fun a ↦ f a = M)).Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha.symm⟩⟩
  change f ((Finset.univ.filter (fun a ↦ f a = M)).min' hne) = M
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

/-- Every arm's value is bounded above by the value at `ucbArgmax f`. -/
lemma le_ucbArgmax {K : ℕ} [NeZero K] (f : Fin K → WithTop ℝ) (b : Fin K) :
    f b ≤ f (ucbArgmax f) :=
  (Finset.le_sup' f (Finset.mem_univ b)).trans_eq (ucbArgmax_spec f).symm

/-- Any arm attaining the global maximum has index at least `ucbArgmax f`. -/
lemma ucbArgmax_le_of_eq {K : ℕ} [NeZero K] {f : Fin K → WithTop ℝ} {b : Fin K}
    (hb : f b = Finset.univ.sup' Finset.univ_nonempty f) :
    ucbArgmax f ≤ b := by
  classical
  dsimp only [ucbArgmax]
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩)

/-- Any arm strictly preceding `ucbArgmax f` has strictly smaller value. -/
lemma lt_ucbArgmax_of_lt {K : ℕ} [NeZero K] {f : Fin K → WithTop ℝ} {b : Fin K}
    (hb : b < ucbArgmax f) :
    f b < f (ucbArgmax f) :=
  lt_of_le_of_ne (le_ucbArgmax f b) fun heq ↦
    hb.not_ge (ucbArgmax_le_of_eq (heq.trans (ucbArgmax_spec f)))

/-- Exact characterization of `ucbArgmax f = a` via global optimality and smallest-index
tie-breaking. -/
lemma ucbArgmax_eq_iff {K : ℕ} [NeZero K] {f : Fin K → WithTop ℝ} {a : Fin K} :
    ucbArgmax f = a ↔ (∀ b : Fin K, f b ≤ f a) ∧ (∀ b : Fin K, b < a → f b < f a) := by
  refine ⟨fun h ↦ h ▸ ⟨le_ucbArgmax f, fun _ hb ↦ lt_ucbArgmax_of_lt hb⟩, fun ⟨hmax, htie⟩ ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · refine ucbArgmax_le_of_eq (le_antisymm (Finset.le_sup' f (Finset.mem_univ a)) ?_)
    exact Finset.sup'_le _ _ fun b _ ↦ hmax b
  · by_contra hlt
    exact (htie (ucbArgmax f) (not_le.mp hlt)).not_ge (le_ucbArgmax f a)

/-- On a constant objective, `ucbArgmax` selects arm `0`. -/
@[simp]
lemma ucbArgmax_const {K : ℕ} [NeZero K] (c : WithTop ℝ) :
    ucbArgmax (fun _ : Fin K ↦ c) = 0 := by
  rw [ucbArgmax_eq_iff]
  exact ⟨fun _ ↦ le_rfl, fun b hb ↦ False.elim (Fin.not_lt_zero b hb)⟩

/-- Whenever arm `0` attains `⊤`, `ucbArgmax` selects arm `0`. -/
lemma ucbArgmax_eq_zero_of_top {K : ℕ} [NeZero K] {f : Fin K → WithTop ℝ} (h0 : f 0 = ⊤) :
    ucbArgmax f = 0 := by
  have hsup : f 0 = Finset.univ.sup' Finset.univ_nonempty f :=
    le_antisymm (Finset.le_sup' f (Finset.mem_univ 0)) (h0 ▸ le_top)
  exact le_antisymm (ucbArgmax_le_of_eq hsup) (Fin.zero_le _)

end WindowedUCBDefs

/-! ### History-Based UCB Step, Online Trajectory, and Measurability -/

section HistoryUCB

/-- Number of times arm `a : Fin K` appears in an observation history `hist : List (Fin K × ℝ)`.
-/
def histPullCount {K : ℕ} (hist : List (Fin K × ℝ)) (a : Fin K) : ℕ :=
  (hist.filter (fun p ↦ p.1 = a)).length

/-- Definitional formula for `histPullCount`. -/
lemma histPullCount_def {K : ℕ} (hist : List (Fin K × ℝ)) (a : Fin K) :
    histPullCount hist a = (hist.filter (fun p ↦ p.1 = a)).length :=
  rfl

/-- On an empty history, `histPullCount` is `0`. -/
@[simp]
lemma histPullCount_nil {K : ℕ} (a : Fin K) :
    histPullCount ([] : List (Fin K × ℝ)) a = 0 :=
  rfl

/-- Cons step for `histPullCount`. -/
@[simp]
lemma histPullCount_cons {K : ℕ} (p : Fin K × ℝ) (hist : List (Fin K × ℝ)) (a : Fin K) :
    histPullCount (p :: hist) a = histPullCount hist a + if p.1 = a then 1 else 0 := by
  by_cases hp : p.1 = a <;> simp [histPullCount, hp, Nat.add_comm]

/-- `histPullCount` never exceeds the history length. -/
lemma histPullCount_le_length {K : ℕ} (hist : List (Fin K × ℝ)) (a : Fin K) :
    histPullCount hist a ≤ hist.length :=
  List.length_filter_le _ _

/-- Empirical mean reward of arm `a : Fin K` from history `hist : List (Fin K × ℝ)`, defaulting to
`0` when unpulled. -/
noncomputable def histEmpMean {K : ℕ} (hist : List (Fin K × ℝ)) (a : Fin K) : ℝ :=
  if histPullCount hist a = 0 then 0
  else ((hist.filter (fun p ↦ p.1 = a)).map Prod.snd).sum / (histPullCount hist a : ℝ)

/-- Definitional formula for `histEmpMean`. -/
lemma histEmpMean_def {K : ℕ} (hist : List (Fin K × ℝ)) (a : Fin K) :
    histEmpMean hist a =
      if histPullCount hist a = 0 then 0
      else ((hist.filter (fun p ↦ p.1 = a)).map Prod.snd).sum / (histPullCount hist a : ℝ) :=
  rfl

/-- On an empty history, `histEmpMean` is `0`. -/
@[simp]
lemma histEmpMean_nil {K : ℕ} (a : Fin K) :
    histEmpMean ([] : List (Fin K × ℝ)) a = 0 := by
  simp [histEmpMean]

/-- When `histPullCount hist a = 0`, `histEmpMean hist a` defaults to `0`. -/
@[simp]
lemma histEmpMean_of_pullCount_eq_zero {K : ℕ} (hist : List (Fin K × ℝ)) (a : Fin K)
    (h : histPullCount hist a = 0) :
    histEmpMean hist a = 0 := by
  simp [histEmpMean, h]

/-- Explicit ratio formula for `histEmpMean` when `histPullCount hist a ≠ 0`. -/
lemma histEmpMean_of_pullCount_ne_zero {K : ℕ} (hist : List (Fin K × ℝ)) (a : Fin K)
    (h : histPullCount hist a ≠ 0) :
    histEmpMean hist a =
      ((hist.filter (fun p ↦ p.1 = a)).map Prod.snd).sum / (histPullCount hist a : ℝ) := by
  simp [histEmpMean, h]

/-- History-based UCB index for arm `a : Fin K` with variance proxy `v` and window length `W`. -/
noncomputable def histUCB {K : ℕ} (v : ℝ) (W : ℕ) (hist : List (Fin K × ℝ)) (a : Fin K) :
    WithTop ℝ :=
  if histPullCount hist a = 0 then ⊤
  else ↑(histEmpMean hist a +
    Real.sqrt (4 * v * Real.log (W : ℝ) / (histPullCount hist a : ℝ)))

/-- Definitional formula for `histUCB`. -/
lemma histUCB_def {K : ℕ} (v : ℝ) (W : ℕ) (hist : List (Fin K × ℝ)) (a : Fin K) :
    histUCB v W hist a =
      if histPullCount hist a = 0 then ⊤
      else ↑(histEmpMean hist a +
        Real.sqrt (4 * v * Real.log (W : ℝ) / (histPullCount hist a : ℝ))) :=
  rfl

/-- On an empty history, `histUCB` is `⊤`. -/
@[simp]
lemma histUCB_nil {K : ℕ} (v : ℝ) (W : ℕ) (a : Fin K) :
    histUCB v W ([] : List (Fin K × ℝ)) a = ⊤ := by
  simp [histUCB]

/-- When `histPullCount hist a = 0`, `histUCB` is `⊤`. -/
@[simp]
lemma histUCB_of_pullCount_eq_zero {K : ℕ} (v : ℝ) (W : ℕ) (hist : List (Fin K × ℝ)) (a : Fin K)
    (h : histPullCount hist a = 0) :
    histUCB v W hist a = ⊤ := by
  simp [histUCB, h]

/-- Explicit finite formula for `histUCB` when `histPullCount hist a ≠ 0`. -/
lemma histUCB_of_pullCount_ne_zero {K : ℕ} (v : ℝ) (W : ℕ) (hist : List (Fin K × ℝ)) (a : Fin K)
    (h : histPullCount hist a ≠ 0) :
    histUCB v W hist a =
      ↑(histEmpMean hist a +
        Real.sqrt (4 * v * Real.log (W : ℝ) / (histPullCount hist a : ℝ))) := by
  simp [histUCB, h]

/-- Deterministic history-based UCB action selection rule `ucbStep v W hist`. -/
noncomputable def ucbStep {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) (hist : List (Fin K × ℝ)) : Fin K :=
  ucbArgmax (histUCB v W hist)

/-- Definitional formula for `ucbStep`. -/
lemma ucbStep_def {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) (hist : List (Fin K × ℝ)) :
    ucbStep v W hist = ucbArgmax (histUCB v W hist) :=
  rfl

/-- On an empty history, `ucbStep` selects arm `0`. -/
@[simp]
lemma ucbStep_nil {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) :
    ucbStep v W ([] : List (Fin K × ℝ)) = 0 := by
  rw [ucbStep_def, show histUCB v W ([] : List (Fin K × ℝ)) = fun _ ↦ ⊤ from
    funext (histUCB_nil v W), ucbArgmax_const]

/-- History list of `(action, reward)` pairs observed during `[m₀, m₀ + t)`. -/
def windowHist {K : ℕ} (act : ℕ → Fin K) (rew : ℕ → ℝ) (m₀ t : ℕ) : List (Fin K × ℝ) :=
  (List.range t).map (fun k ↦ (act (m₀ + k), rew (m₀ + k)))

/-- Definitional formula for `windowHist`. -/
lemma windowHist_def {K : ℕ} (act : ℕ → Fin K) (rew : ℕ → ℝ) (m₀ t : ℕ) :
    windowHist act rew m₀ t = (List.range t).map (fun k ↦ (act (m₀ + k), rew (m₀ + k))) :=
  rfl

/-- At `t = 0`, `windowHist` is empty. -/
@[simp]
lemma windowHist_zero {K : ℕ} (act : ℕ → Fin K) (rew : ℕ → ℝ) (m₀ : ℕ) :
    windowHist act rew m₀ 0 = [] :=
  rfl

/-- Step recurrence for `windowHist`. -/
@[simp]
lemma windowHist_succ {K : ℕ} (act : ℕ → Fin K) (rew : ℕ → ℝ) (m₀ t : ℕ) :
    windowHist act rew m₀ (t + 1) = windowHist act rew m₀ t ++ [(act (m₀ + t), rew (m₀ + t))] := by
  simp [windowHist, List.range_succ]

/-- Shift invariance of `windowHist`. -/
lemma windowHist_shift {K : ℕ} (act : ℕ → Fin K) (rew : ℕ → ℝ) (m₀ t : ℕ) :
    windowHist act rew m₀ t = windowHist (fun k ↦ act (m₀ + k)) (fun k ↦ rew (m₀ + k)) 0 t := by
  simp [windowHist]

/-- Windowed UCB action at offset `t` from window start `m₀`. -/
noncomputable def ucbWindowAction {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) (act : ℕ → Fin K)
    (rew : ℕ → ℝ) (m₀ t : ℕ) : Fin K :=
  ucbStep v W (windowHist act rew m₀ t)

/-- Definitional formula for `ucbWindowAction`. -/
lemma ucbWindowAction_def {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) (act : ℕ → Fin K) (rew : ℕ → ℝ)
    (m₀ t : ℕ) :
    ucbWindowAction v W act rew m₀ t = ucbStep v W (windowHist act rew m₀ t) :=
  rfl

/-- At `t = 0`, `ucbWindowAction` selects arm `0`. -/
@[simp]
lemma ucbWindowAction_zero {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) (act : ℕ → Fin K) (rew : ℕ → ℝ)
    (m₀ : ℕ) :
    ucbWindowAction v W act rew m₀ 0 = 0 := by
  simp [ucbWindowAction]

/-- Shift invariance of `ucbWindowAction`. -/
lemma ucbWindowAction_shift {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) (act : ℕ → Fin K) (rew : ℕ → ℝ)
    (m₀ t : ℕ) :
    ucbWindowAction v W act rew m₀ t =
      ucbWindowAction v W (fun k ↦ act (m₀ + k)) (fun k ↦ rew (m₀ + k)) 0 t := by
  simp [ucbWindowAction, windowHist_shift]

/-- `histPullCount` on `windowHist act rew m₀ t` equals `pullCount act m₀ (m₀ + t)`. -/
lemma histPullCount_windowHist {K : ℕ} (act : ℕ → Fin K) (rew : ℕ → ℝ) (m₀ t : ℕ) (a : Fin K) :
    histPullCount (windowHist act rew m₀ t) a = pullCount act m₀ (m₀ + t) a := by
  induction t with
  | zero => simp [windowHist]
  | succ t ih =>
    rw [windowHist_succ, histPullCount_def, List.filter_append, List.length_append,
      ← histPullCount_def, ih, ← Nat.add_assoc, pullCount_succ_of_le act (Nat.le_add_right m₀ t)]
    by_cases ha : act (m₀ + t) = a <;> simp [ha, Nat.add_comm]

private lemma histRewardSum_windowHist {K : ℕ} (act : ℕ → Fin K) (rew_seq : ℕ → ℝ)
    (rew : Fin K → ℕ → ℝ) (m₀ t : ℕ) (a : Fin K)
    (hrew : ∀ i, m₀ ≤ i → i < m₀ + t → act i = a → rew_seq i = rew a i) :
    (((windowHist act rew_seq m₀ t).filter (fun p ↦ p.1 = a)).map Prod.snd).sum =
      ∑ i ∈ Finset.Ico m₀ (m₀ + t), if act i = a then rew a i else 0 := by
  induction t with
  | zero => simp [windowHist]
  | succ t ih =>
    have hrew' : ∀ i, m₀ ≤ i → i < m₀ + t → act i = a → rew_seq i = rew a i :=
      fun i hm hi ha ↦ hrew i hm (hi.trans (Nat.lt_succ_self _)) ha
    rw [windowHist_succ, List.filter_append, List.map_append, List.sum_append, ih hrew',
      ← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right m₀ t)]
    congr 1; simp only [List.filter_cons, List.filter_nil]
    by_cases ha : act (m₀ + t) = a
    · simp [ha, hrew (m₀ + t) (Nat.le_add_right m₀ t) (Nat.lt_succ_self _) ha]
    · simp [ha]

/-- `histEmpMean` on `windowHist` matches `empMean` whenever `rew_seq` agrees with `rew a` on pulls
of arm `a`. -/
lemma histEmpMean_windowHist {K : ℕ} (act : ℕ → Fin K) (rew_seq : ℕ → ℝ) (rew : Fin K → ℕ → ℝ)
    (m₀ t : ℕ) (a : Fin K)
    (hrew : ∀ i, m₀ ≤ i → i < m₀ + t → act i = a → rew_seq i = rew a i) :
    histEmpMean (windowHist act rew_seq m₀ t) a = empMean act rew m₀ (m₀ + t) a := by
  simp only [histEmpMean, empMean, histPullCount_windowHist]
  split_ifs with h0
  · rfl
  · rw [histRewardSum_windowHist act rew_seq rew m₀ t a hrew]

/-- `histUCB` on `windowHist` matches `ucbIndex` whenever `rew_seq` agrees with `rew a` on pulls
of arm `a`. -/
lemma histUCB_windowHist {K : ℕ} (v : ℝ) (W : ℕ) (act : ℕ → Fin K) (rew_seq : ℕ → ℝ)
    (rew : Fin K → ℕ → ℝ) (m₀ t : ℕ) (a : Fin K)
    (hrew : ∀ i, m₀ ≤ i → i < m₀ + t → act i = a → rew_seq i = rew a i) :
    histUCB v W (windowHist act rew_seq m₀ t) a = ucbIndex v W act rew m₀ (m₀ + t) a := by
  simp only [histUCB, ucbIndex, histPullCount_windowHist]
  split_ifs with h0
  · rfl
  · rw [histEmpMean_windowHist act rew_seq rew m₀ t a hrew]

/-- `ucbWindowAction` with realized rewards `fun i ↦ rew (act i) i` equals
`ucbArgmax (ucbIndex v W act rew m₀ (m₀ + t))`. -/
lemma ucbWindowAction_eq_ucbArgmax {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) (act : ℕ → Fin K)
    (rew : Fin K → ℕ → ℝ) (m₀ t : ℕ) :
    ucbWindowAction v W act (fun i ↦ rew (act i) i) m₀ t =
      ucbArgmax (ucbIndex v W act rew m₀ (m₀ + t)) := by
  simp only [ucbWindowAction, ucbStep]
  congr 1 with a
  exact histUCB_windowHist v W act (fun i ↦ rew (act i) i) rew m₀ t a (fun _ _ _ ha ↦ by rw [ha])

/-- At window start `0`, `ucbStep v W (windowHist act (fun i ↦ rew (act i) i) 0 t)` equals
`ucbArgmax (ucbIndex v W act rew 0 t)`. -/
lemma ucbStep_windowHist_eq_ucbArgmax_zero {K : ℕ} [NeZero K] (v : ℝ) (W : ℕ) (act : ℕ → Fin K)
    (rew : Fin K → ℕ → ℝ) (t : ℕ) :
    ucbStep v W (windowHist act (fun i ↦ rew (act i) i) 0 t) =
      ucbArgmax (ucbIndex v W act rew 0 t) := by
  simpa only [ucbWindowAction, zero_add] using ucbWindowAction_eq_ucbArgmax v W act rew 0 t

private lemma list_range_eq_finRange_map (t : ℕ) :
    List.range t = (List.finRange t).map Fin.val := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp

/-- Online UCB action trajectory starting from window start `m₀` under reward table `R`. -/
noncomputable def ucbTrajectory {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (m₀ : ℕ) (t : ℕ) (ω : Ω) : Fin K :=
  ucbStep v W ((List.finRange t).map fun k : Fin t ↦
    (ucbTrajectory v W R m₀ k ω, R (ucbTrajectory v W R m₀ k ω) (m₀ + k) ω))
termination_by t

/-- Definitional recursion for `ucbTrajectory`. -/
lemma ucbTrajectory_def {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (m₀ : ℕ) (t : ℕ) (ω : Ω) :
    ucbTrajectory v W R m₀ t ω =
      ucbStep v W ((List.finRange t).map fun k : Fin t ↦
        (ucbTrajectory v W R m₀ k ω, R (ucbTrajectory v W R m₀ k ω) (m₀ + k) ω)) := by
  rw [ucbTrajectory]

/-- At `t = 0`, `ucbTrajectory v W R m₀ 0 ω` selects arm `0`. -/
@[simp]
lemma ucbTrajectory_zero {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (m₀ : ℕ) (ω : Ω) :
    ucbTrajectory v W R m₀ 0 ω = 0 := by
  rw [ucbTrajectory_def]; simp

/-- `ucbTrajectory v W R m₀ t ω` coincides with `ucbWindowAction` on its own past trajectory. -/
lemma ucbTrajectory_eq_ucbWindowAction {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (m₀ t : ℕ) (ω : Ω) :
    ucbTrajectory v W R m₀ t ω =
      ucbWindowAction v W (fun i ↦ ucbTrajectory v W R m₀ (i - m₀) ω)
        (fun i ↦ R (ucbTrajectory v W R m₀ (i - m₀) ω) i ω) m₀ t := by
  rw [ucbTrajectory_def, ucbWindowAction_def, windowHist_def, list_range_eq_finRange_map,
    List.map_map]
  congr 1; refine List.map_congr_left fun k _ ↦ ?_; simp

/-- `ucbTrajectory v W R m₀ t ω` maximizes `ucbIndex` over `[m₀, m₀ + t)`. -/
lemma ucbTrajectory_eq_ucbArgmax {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (m₀ t : ℕ) (ω : Ω) :
    ucbTrajectory v W R m₀ t ω =
      ucbArgmax (ucbIndex v W (fun i ↦ ucbTrajectory v W R m₀ (i - m₀) ω)
        (fun a i ↦ R a i ω) m₀ (m₀ + t)) := by
  rw [ucbTrajectory_eq_ucbWindowAction]
  exact ucbWindowAction_eq_ucbArgmax v W (fun i ↦ ucbTrajectory v W R m₀ (i - m₀) ω)
    (fun a i ↦ R a i ω) m₀ t

/-- Shift invariance of `ucbTrajectory`: starting at `m₀` equals starting at `0` on the
time-shifted reward table. -/
lemma ucbTrajectory_shift {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (m₀ t : ℕ) (ω : Ω) :
    ucbTrajectory v W R m₀ t ω = ucbTrajectory v W (fun a i ω' ↦ R a (m₀ + i) ω') 0 t ω := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [ucbTrajectory_def, ucbTrajectory_def]
    congr 1; refine List.map_congr_left fun k _ ↦ ?_; rw [ih k k.2, zero_add]

/-- Periodically restarted UCB control policy resetting every `W` time steps. -/
noncomputable def restartedUCB {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin K :=
  ucbTrajectory v W R ((n / W) * W) (n % W) ω

/-- Definitional formula for `restartedUCB`. -/
lemma restartedUCB_def {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    restartedUCB v W R n ω = ucbTrajectory v W R ((n / W) * W) (n % W) ω :=
  rfl

/-- Within the first window `n < W`, `restartedUCB` agrees with `ucbTrajectory v W R 0 n`. -/
lemma restartedUCB_eq_ucbTrajectory_of_lt {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) (W : ℕ)
    (R : Fin K → ℕ → Ω → ℝ) {n : ℕ} (hn : n < W) (ω : Ω) :
    restartedUCB v W R n ω = ucbTrajectory v W R 0 n ω := by
  simp [restartedUCB, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]

/-- At block `q` and offset `r < W` (`0 < W`), `restartedUCB` agrees with `ucbTrajectory` starting
at `q * W`. -/
lemma restartedUCB_mul_add {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) {W : ℕ} (hW : 0 < W)
    (R : Fin K → ℕ → Ω → ℝ) (q : ℕ) {r : ℕ} (hr : r < W) (ω : Ω) :
    restartedUCB v W R (q * W + r) ω = ucbTrajectory v W R (q * W) r ω := by
  have hdiv : (q * W + r) / W = q := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (q * W + r) % W = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  simp [restartedUCB, hdiv, hmod]

/-- Block-shift invariance of `restartedUCB`: shifting time by `q * W` corresponds to shifting the
reward table by `q * W`. -/
lemma restartedUCB_shift {K : ℕ} [NeZero K] {Ω : Type*} (v : ℝ) {W : ℕ} (hW : 0 < W)
    (R : Fin K → ℕ → Ω → ℝ) (q n : ℕ) (ω : Ω) :
    restartedUCB v W R (q * W + n) ω =
      restartedUCB v W (fun a i ω' ↦ R a (q * W + i) ω') n ω := by
  have hdiv : (q * W + n) / W = q + n / W := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.add_comm]
  have hmod : (q * W + n) % W = n % W := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  rw [restartedUCB_def, restartedUCB_def, hdiv, hmod,
    ucbTrajectory_shift v W R ((q + n / W) * W),
    ucbTrajectory_shift v W (fun a i ω' ↦ R a (q * W + i) ω') ((n / W) * W)]
  congr 1; funext a i ω'; congr 1; ring

private def finPullCount {K t : ℕ} (act_vec : Fin t → Fin K) (a : Fin K) : ℕ :=
  ((Finset.univ : Finset (Fin t)).filter (fun k ↦ act_vec k = a)).card

private noncomputable def finUCBVal {K t : ℕ} (v : ℝ) (W : ℕ) (act_vec : Fin t → Fin K)
    (y : Fin t → ℝ) (a : Fin K) : WithTop ℝ :=
  if finPullCount act_vec a = 0 then ⊤
  else ↑((∑ k : Fin t, if act_vec k = a then y k else 0) / (finPullCount act_vec a : ℝ) +
    Real.sqrt (4 * v * Real.log (W : ℝ) / (finPullCount act_vec a : ℝ)))

private lemma histPullCount_map_finRange {K t : ℕ} (vec : Fin t → Fin K × ℝ) (a : Fin K) :
    histPullCount ((List.finRange t).map vec) a = finPullCount (fun k ↦ (vec k).1) a := by
  classical
  have haux : ∀ l : List (Fin t),
      ((l.map vec).filter (fun p ↦ p.1 = a)).length =
        (l.map (fun k ↦ if (vec k).1 = a then 1 else 0)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons k ks ih =>
      by_cases hk : (vec k).1 = a <;> simp [List.map_cons, hk, ih, Nat.add_comm]
  rw [histPullCount_def, haux, ← Fin.sum_univ_def, finPullCount, Finset.card_filter]

private lemma histRewardSum_map_finRange {K t : ℕ} (vec : Fin t → Fin K × ℝ) (a : Fin K) :
    (((List.finRange t).map vec).filter (fun p ↦ p.1 = a) |>.map Prod.snd).sum =
      ∑ k : Fin t, if (vec k).1 = a then (vec k).2 else 0 := by
  classical
  have haux : ∀ l : List (Fin t),
      (((l.map vec).filter (fun p ↦ p.1 = a)).map Prod.snd).sum =
        (l.map (fun k ↦ if (vec k).1 = a then (vec k).2 else 0)).sum := by
    intro l; induction l with
    | nil => rfl
    | cons k ks ih =>
      by_cases hk : (vec k).1 = a <;> simp [List.map_cons, hk, ih]
  rw [haux, ← Fin.sum_univ_def]

private lemma histUCB_map_finRange {K t : ℕ} (v : ℝ) (W : ℕ) (vec : Fin t → Fin K × ℝ) :
    histUCB v W ((List.finRange t).map vec) =
      finUCBVal v W (fun k ↦ (vec k).1) (fun k ↦ (vec k).2) := by
  ext a
  simp only [histUCB, finUCBVal, histPullCount_map_finRange]
  split_ifs with h0
  · rfl
  · rw [histEmpMean_of_pullCount_ne_zero _ _ (by rwa [histPullCount_map_finRange]),
      histPullCount_map_finRange, histRewardSum_map_finRange]

private lemma measurable_finUCBArm {K t : ℕ} (v : ℝ) (W : ℕ) (act_vec : Fin t → Fin K)
    (a : Fin K) :
    Measurable (fun y : Fin t → ℝ ↦
      (∑ k : Fin t, if act_vec k = a then y k else 0) / (finPullCount act_vec a : ℝ) +
        Real.sqrt (4 * v * Real.log (W : ℝ) / (finPullCount act_vec a : ℝ))) := by
  fun_prop

private lemma measurableSet_finUCBVal_rel {K t : ℕ} (v : ℝ) (W : ℕ) (act_vec : Fin t → Fin K)
    (b a : Fin K) (R_wt : WithTop ℝ → WithTop ℝ → Prop) (R_real : ℝ → ℝ → Prop)
    (h_coe : ∀ x y : ℝ, R_wt ↑x ↑y ↔ R_real x y)
    (h_tt : ∃ c : Bool, R_wt ⊤ ⊤ ↔ c = true) (h_tc : ∃ c : Bool, ∀ y : ℝ, R_wt ⊤ ↑y ↔ c = true)
    (h_ct : ∃ c : Bool, ∀ x : ℝ, R_wt ↑x ⊤ ↔ c = true)
    (h_meas : ∀ f g : (Fin t → ℝ) → ℝ, Measurable f → Measurable g →
      MeasurableSet {y | R_real (f y) (g y)}) :
    MeasurableSet
      {y : Fin t → ℝ | R_wt (finUCBVal v W act_vec y b) (finUCBVal v W act_vec y a)} := by
  by_cases hb : finPullCount act_vec b = 0 <;> by_cases ha : finPullCount act_vec a = 0
  · obtain ⟨c, hc⟩ := h_tt
    have heq : {y | R_wt (finUCBVal v W act_vec y b) (finUCBVal v W act_vec y a)} =
        if c = true then Set.univ else ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, finUCBVal, hb, ha, ↓reduceIte, hc]
      by_cases hct : c = true <;> simp [hct]
    rw [heq]; split_ifs <;> simp
  · obtain ⟨c, hc⟩ := h_tc
    have heq : {y | R_wt (finUCBVal v W act_vec y b) (finUCBVal v W act_vec y a)} =
        if c = true then Set.univ else ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, finUCBVal, hb, ha, ↓reduceIte, hc]
      by_cases hct : c = true <;> simp [hct]
    rw [heq]; split_ifs <;> simp
  · obtain ⟨c, hc⟩ := h_ct
    have heq : {y | R_wt (finUCBVal v W act_vec y b) (finUCBVal v W act_vec y a)} =
        if c = true then Set.univ else ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, finUCBVal, hb, ha, ↓reduceIte, hc]
      by_cases hct : c = true <;> simp [hct]
    rw [heq]; split_ifs <;> simp
  · have heq : {y | R_wt (finUCBVal v W act_vec y b) (finUCBVal v W act_vec y a)} =
        {y | R_real
          ((∑ k : Fin t, if act_vec k = b then y k else 0) / (finPullCount act_vec b : ℝ) +
            Real.sqrt (4 * v * Real.log (W : ℝ) / (finPullCount act_vec b : ℝ)))
          ((∑ k : Fin t, if act_vec k = a then y k else 0) / (finPullCount act_vec a : ℝ) +
            Real.sqrt (4 * v * Real.log (W : ℝ) / (finPullCount act_vec a : ℝ)))} := by
      ext y; simp only [Set.mem_ofPred_eq, finUCBVal, hb, ha, ↓reduceIte]; exact h_coe _ _
    rw [heq]
    exact h_meas _ _ (measurable_finUCBArm v W act_vec b) (measurable_finUCBArm v W act_vec a)

/-- `ucbStep v W` applied to a length-`t` tuple of `(action, reward)` pairs is Borel measurable. -/
theorem measurable_ucbStep_finRange {K : ℕ} [NeZero K] (v : ℝ) (W t : ℕ) :
    Measurable (fun vec : Fin t → Fin K × ℝ ↦ ucbStep v W ((List.finRange t).map vec)) := by
  intro s hs
  have hpre : (fun vec : Fin t → Fin K × ℝ ↦ ucbStep v W ((List.finRange t).map vec)) ⁻¹' s =
      ⋃ a ∈ s, (fun vec : Fin t → Fin K × ℝ ↦ ucbStep v W ((List.finRange t).map vec)) ⁻¹' {a} := by
    ext vec; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun a _ ↦ ?_
  have hfib : (fun vec : Fin t → Fin K × ℝ ↦ ucbStep v W ((List.finRange t).map vec)) ⁻¹' {a} =
      ⋃ act_vec : Fin t → Fin K,
        {vec : Fin t → Fin K × ℝ | (fun k ↦ (vec k).1) = act_vec} ∩
          {vec : Fin t → Fin K × ℝ |
            ucbArgmax (finUCBVal v W act_vec (fun k ↦ (vec k).2)) = a} := by
    ext vec
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ucbStep_def, histUCB_map_finRange,
      Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun k ↦ (vec k).1, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ heq ▸ h⟩
  rw [hfib]
  refine MeasurableSet.iUnion fun act_vec ↦ MeasurableSet.inter ?_ ?_
  · have hact : {vec : Fin t → Fin K × ℝ | (fun k ↦ (vec k).1) = act_vec} =
        ⋂ k : Fin t, {vec : Fin t → Fin K × ℝ | (vec k).1 = act_vec k} := by
      ext vec; simp [funext_iff]
    rw [hact]
    exact MeasurableSet.iInter fun k ↦
      (measurable_fst.comp (measurable_pi_apply k)) (measurableSet_singleton _)
  · have hy_meas : Measurable (fun vec : Fin t → Fin K × ℝ ↦ fun k : Fin t ↦ (vec k).2) :=
      Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)
    have hset : {y : Fin t → ℝ | ucbArgmax (finUCBVal v W act_vec y) = a} =
        (⋂ b : Fin K, {y | finUCBVal v W act_vec y b ≤ finUCBVal v W act_vec y a}) ∩
          (⋂ b : Fin K, ⋂ (_ : b < a),
            {y | finUCBVal v W act_vec y b < finUCBVal v W act_vec y a}) := by
      ext y; simp only [Set.mem_ofPred_eq, ucbArgmax_eq_iff, Set.mem_inter_iff, Set.mem_iInter]
    refine hy_meas (hset ▸ MeasurableSet.inter (MeasurableSet.iInter fun b ↦ ?_)
      (MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦ ?_))
    · exact measurableSet_finUCBVal_rel v W act_vec b a (· ≤ ·) (· ≤ ·)
        (fun _ _ ↦ WithTop.coe_le_coe) ⟨true, by simp⟩ ⟨false, fun _ ↦ by simp⟩
        ⟨true, fun _ ↦ by simp⟩ (fun _ _ hf hg ↦ measurableSet_le hf hg)
    · exact measurableSet_finUCBVal_rel v W act_vec b a (· < ·) (· < ·)
        (fun _ _ ↦ WithTop.coe_lt_coe) ⟨false, by simp⟩ ⟨false, fun _ ↦ by simp⟩
        ⟨true, fun _ ↦ by simp [WithTop.coe_lt_top]⟩ (fun _ _ hf hg ↦ measurableSet_lt hf hg)

/-- `ucbWindowAction` is `𝒢`-measurable whenever the actions and rewards in `[m₀, m₀ + t)` are
`𝒢`-measurable. -/
theorem measurable_ucbWindowAction {K : ℕ} [NeZero K] {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    (v : ℝ) (W m₀ t : ℕ) {act : ℕ → Ω → Fin K} {rew : ℕ → Ω → ℝ}
    (h : ∀ k < t, Measurable[𝒢] (act (m₀ + k)) ∧ Measurable[𝒢] (rew (m₀ + k))) :
    Measurable[𝒢] (fun ω ↦ ucbWindowAction v W (fun i ↦ act i ω) (fun i ↦ rew i ω) m₀ t) := by
  have hvec : Measurable[𝒢] (fun ω (k : Fin t) ↦ (act (m₀ + k) ω, rew (m₀ + k) ω)) :=
    Measurable.of_eval fun k ↦ (h k k.2).1.prodMk (h k k.2).2
  have heq : (fun ω ↦ ucbWindowAction v W (fun i ↦ act i ω) (fun i ↦ rew i ω) m₀ t) =
      (fun vec : Fin t → Fin K × ℝ ↦ ucbStep v W ((List.finRange t).map vec)) ∘
        (fun ω (k : Fin t) ↦ (act (m₀ + k) ω, rew (m₀ + k) ω)) := by
    ext ω
    rw [ucbWindowAction_def, windowHist_def, list_range_eq_finRange_map, List.map_map]
    rfl
  rw [heq]
  exact (measurable_ucbStep_finRange v W t).comp hvec

private lemma measurable_apply_fin {K : ℕ} {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {A : Ω → Fin K} (hA : Measurable[𝒢] A) {X : Fin K → Ω → ℝ} (hX : ∀ a, Measurable[𝒢] (X a)) :
    Measurable[𝒢] (fun ω ↦ X (A ω) ω) := by
  intro s hs
  have heq : (fun ω ↦ X (A ω) ω) ⁻¹' s = ⋃ a : Fin K, (A ⁻¹' {a} ∩ X a ⁻¹' s) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨A ω, rfl, by simpa using h⟩, fun ⟨a, ha, h⟩ ↦ by simpa [ha] using h⟩
  rw [heq]; exact MeasurableSet.iUnion fun a ↦ (hA (measurableSet_singleton a)).inter (hX a hs)

/-- `ucbTrajectory v W R m₀ t` is `ℱ (m₀ + t)`-measurable whenever each `R a k` is
`ℱ (k + 1)`-measurable. -/
theorem measurable_ucbTrajectory {K : ℕ} [NeZero K] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (v : ℝ) (W m₀ : ℕ) {R : Fin K → ℕ → Ω → ℝ}
    (hR : ∀ a k, Measurable[ℱ (k + 1)] (R a k)) (t : ℕ) :
    Measurable[ℱ (m₀ + t)] (ucbTrajectory v W R m₀ t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have heq : ucbTrajectory v W R m₀ t =
        fun ω ↦ ucbWindowAction v W (fun i ↦ ucbTrajectory v W R m₀ (i - m₀) ω)
          (fun i ↦ R (ucbTrajectory v W R m₀ (i - m₀) ω) i ω) m₀ t := by
      funext ω; exact ucbTrajectory_eq_ucbWindowAction v W R m₀ t ω
    rw [heq]
    refine measurable_ucbWindowAction v W m₀ t fun k hk ↦ ?_
    have hsub : m₀ + k - m₀ = k := Nat.add_sub_cancel_left m₀ k
    have hact_k : Measurable[ℱ (m₀ + t)] (fun ω ↦ ucbTrajectory v W R m₀ (m₀ + k - m₀) ω) := by
      simpa only [hsub] using (ih k hk).mono (ℱ.mono (Nat.add_le_add_left hk.le m₀)) le_rfl
    have hrew_k : Measurable[ℱ (m₀ + t)]
        (fun ω ↦ R (ucbTrajectory v W R m₀ (m₀ + k - m₀) ω) (m₀ + k) ω) :=
      measurable_apply_fin hact_k fun a ↦ (hR a (m₀ + k)).mono (ℱ.mono (by omega)) le_rfl
    exact ⟨hact_k, hrew_k⟩

/-- `restartedUCB v W R n` is `ℱ n`-measurable whenever each `R a k` is `ℱ (k + 1)`-measurable. -/
theorem measurable_restartedUCB {K : ℕ} [NeZero K] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} (v : ℝ) (W : ℕ) {R : Fin K → ℕ → Ω → ℝ}
    (hR : ∀ a k, Measurable[ℱ (k + 1)] (R a k)) (n : ℕ) :
    Measurable[ℱ n] (restartedUCB v W R n) := by
  have hm := measurable_ucbTrajectory v W ((n / W) * W) hR (n % W)
  have heq : (n / W) * W + n % W = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n W
  rwa [heq] at hm

end HistoryUCB

/-! ### Deterministic Initial Exploration -/

section InitialExploration

private lemma pullCount_eq_zero_of_lt_K {K W t : ℕ} [NeZero K] {v : ℝ} {act : ℕ → Fin K}
    {rew : ℕ → ℝ} (htK : t < K) (htW : t < W)
    (hucb : ∀ s < W, act s = ucbStep v W (windowHist act rew 0 s)) :
    pullCount act 0 t (act t) = 0 := by
  have hex : ∃ b : Fin K, pullCount act 0 t b = 0 := by
    by_contra hall; push Not at hall
    have hsum : ∑ b : Fin K, 1 ≤ ∑ b : Fin K, pullCount act 0 t b :=
      Finset.sum_le_sum fun b _ ↦ Nat.one_le_iff_ne_zero.mpr (hall b)
    rw [sum_pullCount act (Nat.zero_le t), Nat.sub_zero] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨b, hb⟩ := hex
  have htop_b : histUCB v W (windowHist act rew 0 t) b = ⊤ :=
    histUCB_of_pullCount_eq_zero v W _ b (by simpa [histPullCount_windowHist] using hb)
  have hle : histUCB v W (windowHist act rew 0 t) b ≤
      histUCB v W (windowHist act rew 0 t) (act t) := by
    rw [hucb t htW, ucbStep_def]; exact le_ucbArgmax _ b
  rw [htop_b, top_le_iff] at hle
  by_contra hne
  have hne' : histPullCount (windowHist act rew 0 t) (act t) ≠ 0 := by
    simpa [histPullCount_windowHist] using hne
  rw [histUCB_of_pullCount_ne_zero v W _ _ hne'] at hle
  exact WithTop.coe_ne_top hle

private lemma ne_of_lt_of_lt_min {K W t₁ t₂ : ℕ} [NeZero K] {v : ℝ} {act : ℕ → Fin K}
    {rew : ℕ → ℝ} (hucb : ∀ t < W, act t = ucbStep v W (windowHist act rew 0 t))
    (hlt : t₁ < t₂) (ht₂ : t₂ < min K W) :
    act t₁ ≠ act t₂ := by
  intro heq; rw [lt_min_iff] at ht₂
  have h0 := pullCount_eq_zero_of_lt_K ht₂.1 ht₂.2 hucb
  have h1 : 1 ≤ pullCount act 0 (t₁ + 1) (act t₁) := by
    rw [pullCount_succ_of_le act (Nat.zero_le t₁)]; simp
  have h2 : pullCount act 0 (t₁ + 1) (act t₁) ≤ pullCount act 0 t₂ (act t₂) := by
    rw [heq]; exact pullCount_mono act 0 hlt (act t₂)
  omega

private lemma injOn_act_range_min {K W : ℕ} [NeZero K] {v : ℝ} {act : ℕ → Fin K} {rew : ℕ → ℝ}
    (hucb : ∀ t < W, act t = ucbStep v W (windowHist act rew 0 t)) :
    Set.InjOn act (Finset.range (min K W)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact False.elim (ne_of_lt_of_lt_min hucb hlt ht₂ heq)
  · rfl
  · exact False.elim (ne_of_lt_of_lt_min hucb hgt ht₁ heq.symm)

/-- **Deterministic initial exploration (`K ≤ W`)**: during the first `K` steps of a `W`-step UCB
window with `K ≤ W`, every arm is selected at least once. -/
theorem pullCount_ge_one_of_le {K W : ℕ} [NeZero K] {v : ℝ} {act : ℕ → Fin K} {rew : ℕ → ℝ}
    (hKW : K ≤ W) (hucb : ∀ t < W, act t = ucbStep v W (windowHist act rew 0 t)) (a : Fin K) :
    1 ≤ pullCount act 0 W a := by
  have hinj : Set.InjOn act (Finset.range K) := by
    simpa [min_eq_left hKW] using injOn_act_range_min hucb
  have himg : (Finset.range K).image act = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_fin]
  obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ a)
  rw [Finset.mem_range] at ht
  have h1 : 1 ≤ pullCount act 0 (t + 1) a := by
    rw [pullCount_succ_of_le act (Nat.zero_le t), hta]; simp
  exact h1.trans (pullCount_mono act 0 (Nat.succ_le_of_lt (ht.trans_le hKW)) a)

/-- **Deterministic initial exploration (`W ≤ K`)**: when `W ≤ K`, all `W` actions in `[0, W)` are
distinct, so every arm is pulled at most once. -/
theorem pullCount_le_one_of_le {K W : ℕ} [NeZero K] {v : ℝ} {act : ℕ → Fin K} {rew : ℕ → ℝ}
    (hWK : W ≤ K) (hucb : ∀ t < W, act t = ucbStep v W (windowHist act rew 0 t)) (a : Fin K) :
    pullCount act 0 W a ≤ 1 := by
  have hinj : Set.InjOn act (Finset.range W) := by
    simpa [min_eq_right hWK] using injOn_act_range_min hucb
  rw [pullCount_def, Nat.Ico_zero_eq_range]
  refine Finset.card_le_one.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [Finset.mem_filter] at ht₁ ht₂
  exact hinj ht₁.1 ht₂.1 (ht₁.2.trans ht₂.2.symm)

end InitialExploration

end Papers.arxiv_2603_28563
