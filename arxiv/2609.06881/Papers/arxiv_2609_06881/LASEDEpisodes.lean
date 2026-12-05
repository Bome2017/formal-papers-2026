module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanne van Kempen, Jaron Sanders, Fiona
   Sloothaak, Maarten G. Wolf, "Learning Adaptive SED for heterogeneous load balancing",
   arXiv:2609.06881 (v1), https://arxiv.org/abs/2609.06881v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06881.LASEDModel
public import Papers.arxiv_2609_06881.SEDProcess

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Episode LASED Execution, Observables, and Exploration Guarantee

Constructs the multi-episode execution of the Learning Adaptive Shortest Expected Delay
($\mathrm{LASED}$) algorithm across episodes $k \ge 1$ on `(SystemSample, systemMeasure lam μ₁ μ₂)`
from `arXiv:2609.06881v1`, proves the bridge from `exploitChain` to `sedEpochChain`, defines
episode start epochs, start times, pre-episode estimator summaries, episode arrival/departure/busy
observables, and establishes the deterministic exploration sample guarantee
`\eqref{eq:dep_geq_alpha}`, verified under standard Lean axioms.

## Main declarations

`exploitChain_eq_sedEpochChain`, `episodeStepPair`, `lasedEpisodePair`,
`lasedEpisodePair_succ_of_pos`, `episodeStartEpoch`, `lasedSummaryAt`, `episodeStartTime`,
`lasedEpDepartures`, `lasedEpBusyTime`, `lasedEpServiceDuration`, `lasedCumDepartures`,
`lasedCumService`, `lasedMuHat`, `lasedRHat`, `lasedRBar`, `singleEpisodeArrivals`,
`episodeArrivals`, `episodeArrivals_eq_of_ne_top`, `sum_lasedEpServiceDuration_eq_lasedEpBusyTime`,
`lasedSummaryAt_succ_of_ne_top`, `lasedRBar_mem_Icc`, `lasedRBar_pos`, `min_lasedCumDepartures_ge`.

## Source correspondence

* `\label{alg:LASED}`, `\label{eq:dep_geq_alpha}` (`RegretBound.tex`):
  `episodeStepPair`, `lasedEpisodePair`, `episodeStartEpoch`, `lasedSummaryAt`, `episodeStartTime`,
  `lasedEpDepartures`, `lasedEpBusyTime`, `lasedEpServiceDuration`, `lasedCumDepartures`,
  `lasedCumService`, `lasedMuHat`, `lasedRHat`, `lasedRBar`, `episodeArrivals`,
  `min_lasedCumDepartures_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_06881

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Exploit/SED Chain Bridge -/

/-- The single-episode exploitation chain `exploitChain` coincides pathwise with `sedEpochChain`
at every epoch `n`. -/
theorem exploitChain_eq_sedEpochChain (r : ℝ) (q₀ : ℕ × ℕ) (n : ℕ) (ω : SystemSample) :
    exploitChain r q₀ n ω = sedEpochChain r q₀ n ω := by
  induction n with
  | zero => rw [exploitChain_zero, sedEpochChain_zero]
  | succ n ih =>
    rw [exploitChain_succ, sedEpochChain_succ, ih, exploitStep_apply]
    cases epochMark n ω
    · simp only [applyMarkWithDecision_arrival, sedMarkStep_arrival]
      cases h : sedDecision r (sedEpochChain r q₀ n ω) <;> simp
    · simp only [applyMarkWithDecision_serviceOne, sedMarkStep_serviceOne]
    · simp only [applyMarkWithDecision_serviceTwo, sedMarkStep_serviceTwo]

/-! ### 2. Multi-episode LASED execution and observables -/

/-- One-episode state-pair transition updating `(episodeStartEpoch, lasedSummaryAt)` from `k` to
`k + 1` along `ω`. -/
noncomputable def episodeStepPair (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ)
    (p : WithTop ℕ × LasedSummary) (ω : SystemSample) : WithTop ℕ × LasedSummary :=
  if p.1 = ⊤ then (⊤, p.2)
  else
    let n_k := p.1.untopD 0
    let st_k := p.2
    let ω_k := shiftSample n_k ω
    if singleEpisodeEndEpoch st_k (α k) ω_k = ⊤ then (⊤, st_k)
    else
      let d_k := (singleEpisodeEndEpoch st_k (α k) ω_k).untopD 0
      (((n_k + d_k : ℕ) : WithTop ℕ),
        updateLasedSummary μMin μMax st_k (episodeDepartures st_k (α k) .one ω_k)
          (episodeDepartures st_k (α k) .two ω_k) (episodeBusyTime st_k (α k) .one ω_k)
          (episodeBusyTime st_k (α k) .two ω_k))

lemma episodeStepPair_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ)
    (p : WithTop ℕ × LasedSummary) (ω : SystemSample) :
    episodeStepPair μMin μMax α k p ω =
      if p.1 = ⊤ then (⊤, p.2)
      else
        let n_k := p.1.untopD 0
        let st_k := p.2
        let ω_k := shiftSample n_k ω
        if singleEpisodeEndEpoch st_k (α k) ω_k = ⊤ then (⊤, st_k)
        else
          let d_k := (singleEpisodeEndEpoch st_k (α k) ω_k).untopD 0
          (((n_k + d_k : ℕ) : WithTop ℕ),
            updateLasedSummary μMin μMax st_k (episodeDepartures st_k (α k) .one ω_k)
              (episodeDepartures st_k (α k) .two ω_k) (episodeBusyTime st_k (α k) .one ω_k)
              (episodeBusyTime st_k (α k) .two ω_k)) := by rfl

/-- Joint multi-episode `(episodeStartEpoch, lasedSummaryAt)` state sequence at the start of
episode `k` (normalized at `0` and `1` to `(0, initLasedSummary μMin μMax)`). -/
noncomputable def lasedEpisodePair (μMin μMax : ℝ) (α : ℕ → ℕ) :
    ℕ → SystemSample → WithTop ℕ × LasedSummary
  | 0, _ => (0, initLasedSummary μMin μMax)
  | 1, _ => (0, initLasedSummary μMin μMax)
  | m + 2, ω => episodeStepPair μMin μMax α (m + 1) (lasedEpisodePair μMin μMax α (m + 1) ω) ω

@[simp, grind =] lemma lasedEpisodePair_zero (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    lasedEpisodePair μMin μMax α 0 ω = (0, initLasedSummary μMin μMax) := by rfl

@[simp, grind =] lemma lasedEpisodePair_one (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    lasedEpisodePair μMin μMax α 1 ω = (0, initLasedSummary μMin μMax) := by rfl

lemma lasedEpisodePair_succ_of_pos (μMin μMax : ℝ) (α : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (ω : SystemSample) :
    lasedEpisodePair μMin μMax α (k + 1) ω =
      episodeStepPair μMin μMax α k (lasedEpisodePair μMin μMax α k ω) ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Starting discrete epoch $H_k^{\mathrm{ep}}$ of episode $k \ge 1$ under $\mathrm{LASED}$
(normalized to $0$ at $k = 0, 1$, and $\top$ once any earlier episode fails to terminate). -/
noncomputable def episodeStartEpoch (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    WithTop ℕ :=
  (lasedEpisodePair μMin μMax α k ω).1

lemma episodeStartEpoch_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    episodeStartEpoch μMin μMax α k ω = (lasedEpisodePair μMin μMax α k ω).1 := by rfl

/-- Pre-episode estimator summary $(N_1^{(k)}, N_2^{(k)}, S_1^{(k)}, S_2^{(k)}, \hat{\mu}_1^{(k)},
\hat{\mu}_2^{(k)}, \hat{r}_k, \bar{r}_k)$ at the start of episode $k \ge 1$. -/
noncomputable def lasedSummaryAt (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    LasedSummary :=
  (lasedEpisodePair μMin μMax α k ω).2

lemma lasedSummaryAt_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    lasedSummaryAt μMin μMax α k ω = (lasedEpisodePair μMin μMax α k ω).2 := by rfl

@[simp, grind =] lemma episodeStartEpoch_zero (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    episodeStartEpoch μMin μMax α 0 ω = 0 := by rfl

@[simp, grind =] lemma episodeStartEpoch_one (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    episodeStartEpoch μMin μMax α 1 ω = 0 := by rfl

@[simp, grind =] lemma lasedSummaryAt_zero (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    lasedSummaryAt μMin μMax α 0 ω = initLasedSummary μMin μMax := by rfl

@[simp, grind =] lemma lasedSummaryAt_one (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    lasedSummaryAt μMin μMax α 1 ω = initLasedSummary μMin μMax := by rfl

lemma episodeStartEpoch_succ_of_pos (μMin μMax : ℝ) (α : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (ω : SystemSample) :
    episodeStartEpoch μMin μMax α (k + 1) ω =
      match episodeStartEpoch μMin μMax α k ω with
      | ⊤ => ⊤
      | (n_k : ℕ) =>
        match singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
            (shiftSample n_k ω) with
        | ⊤ => ⊤
        | (d_k : ℕ) => ((n_k + d_k : ℕ) : WithTop ℕ) := by
  rw [episodeStartEpoch_def, lasedEpisodePair_succ_of_pos μMin μMax α hk]
  dsimp only [episodeStepPair]
  rw [← episodeStartEpoch_def, ← lasedSummaryAt_def]
  split_ifs with h1 h2
  · simp [h1]
  · obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp h1
    have hu : (episodeStartEpoch μMin μMax α k ω).untopD 0 = n_k := by
      rw [← hn_k, WithTop.untopD_coe]
    rw [hu] at h2
    rw [← hn_k]; dsimp only; rw [h2]
  · obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp h1
    have hu : (episodeStartEpoch μMin μMax α k ω).untopD 0 = n_k := by
      rw [← hn_k, WithTop.untopD_coe]
    rw [hu] at h2 ⊢
    obtain ⟨d_k, hd_k⟩ := WithTop.ne_top_iff_exists.mp h2
    have hu2 : (singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
        (shiftSample n_k ω)).untopD 0 = d_k := by rw [← hd_k, WithTop.untopD_coe]
    rw [hu2, ← hn_k]; dsimp only; rw [← hd_k]

lemma lasedSummaryAt_succ_of_pos (μMin μMax : ℝ) (α : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k)
    (ω : SystemSample) :
    lasedSummaryAt μMin μMax α (k + 1) ω =
      match episodeStartEpoch μMin μMax α k ω with
      | ⊤ => lasedSummaryAt μMin μMax α k ω
      | (n_k : ℕ) =>
        match singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
            (shiftSample n_k ω) with
        | ⊤ => lasedSummaryAt μMin μMax α k ω
        | (_ : ℕ) =>
          let st_k := lasedSummaryAt μMin μMax α k ω
          let ω_k := shiftSample n_k ω
          updateLasedSummary μMin μMax st_k (episodeDepartures st_k (α k) .one ω_k)
            (episodeDepartures st_k (α k) .two ω_k) (episodeBusyTime st_k (α k) .one ω_k)
            (episodeBusyTime st_k (α k) .two ω_k) := by
  rw [lasedSummaryAt_def, lasedEpisodePair_succ_of_pos μMin μMax α hk]
  dsimp only [episodeStepPair]
  rw [← episodeStartEpoch_def, ← lasedSummaryAt_def]
  split_ifs with h1 h2
  · simp [h1]
  · obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp h1
    have hu : (episodeStartEpoch μMin μMax α k ω).untopD 0 = n_k := by
      rw [← hn_k, WithTop.untopD_coe]
    rw [hu] at h2
    rw [← hn_k]; dsimp only; rw [h2]
  · obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp h1
    have hu : (episodeStartEpoch μMin μMax α k ω).untopD 0 = n_k := by
      rw [← hn_k, WithTop.untopD_coe]
    rw [hu] at h2 ⊢
    obtain ⟨d_k, hd_k⟩ := WithTop.ne_top_iff_exists.mp h2
    rw [← hn_k]; dsimp only; rw [← hd_k]

lemma episodeStartEpoch_succ_eq_add {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {ω : SystemSample} :
    episodeStartEpoch μMin μMax α (k + 1) ω =
      match episodeStartEpoch μMin μMax α k ω with
      | ⊤ => ⊤
      | (n_k : ℕ) =>
        (n_k : WithTop ℕ) +
          singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k) (shiftSample n_k ω) := by
  rw [episodeStartEpoch_succ_of_pos μMin μMax α hk]
  by_cases h1 : episodeStartEpoch μMin μMax α k ω = ⊤
  · simp [h1]
  · obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp h1
    rw [← hn_k]
    dsimp only
    by_cases h2 : singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
        (shiftSample n_k ω) = ⊤
    · simp [h2]
    · obtain ⟨d_k, hd_k⟩ := WithTop.ne_top_iff_exists.mp h2
      rw [← hd_k]; dsimp only; simp [Nat.cast_add]

lemma episodeStartEpoch_mono (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    episodeStartEpoch μMin μMax α k ω ≤ episodeStartEpoch μMin μMax α (k + 1) ω := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · rw [episodeStartEpoch_succ_eq_add hk]
    by_cases h1 : episodeStartEpoch μMin μMax α k ω = ⊤
    · simp [h1]
    · obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp h1
      rw [← hn_k]; dsimp only; exact le_add_right le_rfl

lemma episodeStartEpoch_mono' (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    Monotone (fun k ↦ episodeStartEpoch μMin μMax α k ω) :=
  monotone_nat_of_le_succ fun k ↦ episodeStartEpoch_mono μMin μMax α k ω

lemma episodeStartEpoch_add_one_ne_top_iff {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {ω : SystemSample} :
    episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤ ↔
      episodeStartEpoch μMin μMax α k ω ≠ ⊤ ∧
        singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
          (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) ≠ ⊤ := by
  rw [episodeStartEpoch_succ_eq_add hk]
  by_cases h1 : episodeStartEpoch μMin μMax α k ω = ⊤
  · simp [h1]
  · obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp h1
    rw [← hn_k]; dsimp only
    rw [WithTop.untopD_coe]
    simp [WithTop.add_eq_top]

/-- Continuous-time starting time $H_k$ of episode $k \ge 1$ under $\mathrm{LASED}$. -/
noncomputable def episodeStartTime (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    WithTop ℝ≥0 :=
  match episodeStartEpoch μMin μMax α k ω with
  | ⊤ => ⊤
  | (n_k : ℕ) => (epochTime n_k ω : WithTop ℝ≥0)

lemma episodeStartTime_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    episodeStartTime μMin μMax α k ω =
      match episodeStartEpoch μMin μMax α k ω with
      | ⊤ => ⊤
      | (n_k : ℕ) => (epochTime n_k ω : WithTop ℝ≥0) := by rfl

@[simp, grind =] lemma episodeStartTime_one (μMin μMax : ℝ) (α : ℕ → ℕ) (ω : SystemSample) :
    episodeStartTime μMin μMax α 1 ω = (0 : ℝ≥0) := by
  simp [episodeStartTime_def]

/-- Departures $Z_i^{(k)}$ observed at server `i` during episode $k \ge 1$ (defaulting to $0$ if
episode $k + 1$ has infinite start epoch). -/
noncomputable def lasedEpDepartures (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server)
    (ω : SystemSample) : ℕ :=
  if episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ then 0
  else episodeDepartures (lasedSummaryAt μMin μMax α k ω) (α k) i
    (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)

lemma lasedEpDepartures_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server) (ω : SystemSample) :
    lasedEpDepartures μMin μMax α k i ω =
      if episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ then 0
      else episodeDepartures (lasedSummaryAt μMin μMax α k ω) (α k) i
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) := by rfl

/-- Server-`i` busy time accumulated during episode $k \ge 1$ (defaulting to $0$ if episode
$k + 1$ has infinite start epoch). -/
noncomputable def lasedEpBusyTime (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server)
    (ω : SystemSample) : ℝ :=
  if episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ then 0
  else episodeBusyTime (lasedSummaryAt μMin μMax α k ω) (α k) i
    (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)

lemma lasedEpBusyTime_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server) (ω : SystemSample) :
    lasedEpBusyTime μMin μMax α k i ω =
      if episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ then 0
      else episodeBusyTime (lasedSummaryAt μMin μMax α k ω) (α k) i
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) := by rfl

/-- Duration $Y_{i, j}^{(k)}$ of the $(j + 1)$-th completed service at server `i` during episode
$k \ge 1$ (defaulting to $0$ out of range or when episode $k + 1$ has infinite start epoch). -/
noncomputable def lasedEpServiceDuration (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server) (j : ℕ)
    (ω : SystemSample) : ℝ :=
  if episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ then 0
  else episodeServiceDuration (lasedSummaryAt μMin μMax α k ω) (α k) i j
    (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)

lemma lasedEpServiceDuration_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server) (j : ℕ)
    (ω : SystemSample) :
    lasedEpServiceDuration μMin μMax α k i j ω =
      if episodeStartEpoch μMin μMax α (k + 1) ω = ⊤ then 0
      else episodeServiceDuration (lasedSummaryAt μMin μMax α k ω) (α k) i j
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) := by rfl

/-- Cumulative departures $N_i^{(k)}$ at server `i` prior to episode $k \ge 1$. -/
noncomputable def lasedCumDepartures (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server)
    (ω : SystemSample) : ℕ :=
  match i with
  | .one => (lasedSummaryAt μMin μMax α k ω).N₁
  | .two => (lasedSummaryAt μMin μMax α k ω).N₂

lemma lasedCumDepartures_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server) (ω : SystemSample) :
    lasedCumDepartures μMin μMax α k i ω =
      match i with
      | .one => (lasedSummaryAt μMin μMax α k ω).N₁
      | .two => (lasedSummaryAt μMin μMax α k ω).N₂ := by rfl

@[simp, grind =] lemma lasedCumDepartures_one (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ)
    (ω : SystemSample) :
    lasedCumDepartures μMin μMax α k .one ω = (lasedSummaryAt μMin μMax α k ω).N₁ := by rfl

@[simp, grind =] lemma lasedCumDepartures_two (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ)
    (ω : SystemSample) :
    lasedCumDepartures μMin μMax α k .two ω = (lasedSummaryAt μMin μMax α k ω).N₂ := by rfl

/-- Cumulative service duration $S_i^{(k)}$ at server `i` prior to episode $k \ge 1$. -/
noncomputable def lasedCumService (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server)
    (ω : SystemSample) : ℝ :=
  match i with
  | .one => (lasedSummaryAt μMin μMax α k ω).S₁
  | .two => (lasedSummaryAt μMin μMax α k ω).S₂

lemma lasedCumService_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server) (ω : SystemSample) :
    lasedCumService μMin μMax α k i ω =
      match i with
      | .one => (lasedSummaryAt μMin μMax α k ω).S₁
      | .two => (lasedSummaryAt μMin μMax α k ω).S₂ := by rfl

@[simp, grind =] lemma lasedCumService_one (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    lasedCumService μMin μMax α k .one ω = (lasedSummaryAt μMin μMax α k ω).S₁ := by rfl

@[simp, grind =] lemma lasedCumService_two (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    lasedCumService μMin μMax α k .two ω = (lasedSummaryAt μMin μMax α k ω).S₂ := by rfl

/-- Empirical service-rate estimator $\hat{\mu}_i^{(k)}$ at server `i` prior to episode
$k \ge 1$. -/
noncomputable def lasedMuHat (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server) (ω : SystemSample) :
    ℝ :=
  match i with
  | .one => (lasedSummaryAt μMin μMax α k ω).μHat₁
  | .two => (lasedSummaryAt μMin μMax α k ω).μHat₂

lemma lasedMuHat_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (i : Server) (ω : SystemSample) :
    lasedMuHat μMin μMax α k i ω =
      match i with
      | .one => (lasedSummaryAt μMin μMax α k ω).μHat₁
      | .two => (lasedSummaryAt μMin μMax α k ω).μHat₂ := by rfl

@[simp, grind =] lemma lasedMuHat_one (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    lasedMuHat μMin μMax α k .one ω = (lasedSummaryAt μMin μMax α k ω).μHat₁ := by rfl

@[simp, grind =] lemma lasedMuHat_two (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    lasedMuHat μMin μMax α k .two ω = (lasedSummaryAt μMin μMax α k ω).μHat₂ := by rfl

/-- Unclipped empirical service-rate ratio estimator $\hat{r}_k = \hat{\mu}_2^{(k)} /
\hat{\mu}_1^{(k)}$ prior to episode $k \ge 1$. -/
noncomputable def lasedRHat (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) : ℝ :=
  (lasedSummaryAt μMin μMax α k ω).rHat

lemma lasedRHat_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    lasedRHat μMin μMax α k ω = (lasedSummaryAt μMin μMax α k ω).rHat := by rfl

/-- Clipped service-rate ratio estimator $\bar{r}_k$ used for $\mathrm{SED}(\bar{r}_k)$
exploitation routing during episode $k \ge 1$. -/
noncomputable def lasedRBar (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) : ℝ :=
  (lasedSummaryAt μMin μMax α k ω).rBar

lemma lasedRBar_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    lasedRBar μMin μMax α k ω = (lasedSummaryAt μMin μMax α k ω).rBar := by rfl

/-- Single-episode arrival count `(st, ω) ↦ A_ep(st, ω)` returning `epochArrivals d ω` when
`singleEpisodeEndEpoch st α_k ω = d` and `0` when the episode fails to terminate. -/
noncomputable def singleEpisodeArrivals (st : LasedSummary) (α_k : ℕ) (ω : SystemSample) : ℕ :=
  if singleEpisodeEndEpoch st α_k ω = ⊤ then 0
  else epochArrivals ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω

lemma singleEpisodeArrivals_def (st : LasedSummary) (α_k : ℕ) (ω : SystemSample) :
    singleEpisodeArrivals st α_k ω =
      if singleEpisodeEndEpoch st α_k ω = ⊤ then 0
      else epochArrivals ((singleEpisodeEndEpoch st α_k ω).untopD 0) ω := by rfl

/-- Customer arrival count $\mathcal{A}^{(k)}$ during episode $k \ge 1$. -/
noncomputable def episodeArrivals (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) : ℕ :=
  if episodeStartEpoch μMin μMax α k ω = ⊤ then 0
  else singleEpisodeArrivals (lasedSummaryAt μMin μMax α k ω) (α k)
    (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)

lemma episodeArrivals_def (μMin μMax : ℝ) (α : ℕ → ℕ) (k : ℕ) (ω : SystemSample) :
    episodeArrivals μMin μMax α k ω =
      if episodeStartEpoch μMin μMax α k ω = ⊤ then 0
      else singleEpisodeArrivals (lasedSummaryAt μMin μMax α k ω) (α k)
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) := by rfl

lemma episodeArrivals_eq_of_ne_top {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {ω : SystemSample} (hfin : episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤) :
    episodeArrivals μMin μMax α k ω =
      epochArrivals ((singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω)).untopD 0)
        (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) := by
  rcases (episodeStartEpoch_add_one_ne_top_iff hk).mp hfin with ⟨hk_fin, hend_fin⟩
  rw [episodeArrivals_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk_fin,
    singleEpisodeArrivals_def, ite_eq_right_iff.mpr fun h ↦ absurd h hend_fin]

lemma sum_lasedEpServiceDuration_eq_lasedEpBusyTime {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ}
    (hk : 1 ≤ k) (i : Server) {ω : SystemSample}
    (hfin : episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤) :
    ∑ j ∈ Finset.range (lasedEpDepartures μMin μMax α k i ω),
      lasedEpServiceDuration μMin μMax α k i j ω =
        lasedEpBusyTime μMin μMax α k i ω := by
  have hend : singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α k ω) (α k)
      (shiftSample ((episodeStartEpoch μMin μMax α k ω).untopD 0) ω) ≠ ⊤ :=
    ((episodeStartEpoch_add_one_ne_top_iff hk).mp hfin).2
  simp only [lasedEpDepartures_def, lasedEpServiceDuration_def, lasedEpBusyTime_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hfin]
  exact sum_episodeServiceDuration_eq_episodeBusyTime i hend

lemma lasedSummaryAt_succ_of_ne_top {μMin μMax : ℝ} {α : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    {ω : SystemSample} (hfin : episodeStartEpoch μMin μMax α (k + 1) ω ≠ ⊤) :
    lasedSummaryAt μMin μMax α (k + 1) ω =
      updateLasedSummary μMin μMax (lasedSummaryAt μMin μMax α k ω)
        (lasedEpDepartures μMin μMax α k .one ω)
        (lasedEpDepartures μMin μMax α k .two ω)
        (lasedEpBusyTime μMin μMax α k .one ω)
        (lasedEpBusyTime μMin μMax α k .two ω) := by
  rcases (episodeStartEpoch_add_one_ne_top_iff hk).mp hfin with ⟨hk_fin, hend_fin⟩
  obtain ⟨n_k, hn_k⟩ := WithTop.ne_top_iff_exists.mp hk_fin
  obtain ⟨d_k, hd_k⟩ := WithTop.ne_top_iff_exists.mp hend_fin
  rw [← hn_k, WithTop.untopD_coe] at hd_k
  rw [lasedSummaryAt_succ_of_pos μMin μMax α hk, ← hn_k]
  dsimp only
  rw [← hd_k]
  simp only [lasedEpDepartures_def, lasedEpBusyTime_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hfin, ← hn_k, WithTop.untopD_coe]

/-- For every episode $k \ge 2$ with finite start epoch, the clipped ratio estimator $\bar{r}_k$
lies in $[r_{\min}, r_{\max}]$. -/
lemma lasedRBar_mem_Icc {μMin μMax : ℝ} (hMin : 0 < μMin) (hMinMax : μMin < μMax)
    (α : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k) {ω : SystemSample}
    (hfin : episodeStartEpoch μMin μMax α k ω ≠ ⊤) :
    lasedRBar μMin μMax α k ω ∈ Set.Icc (rMinParam μMin μMax) (rMaxParam μMin μMax) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm1 : 1 ≤ m + 1 := by omega
  rw [lasedRBar_def, lasedSummaryAt_succ_of_ne_top hm1 hfin]
  exact updateLasedSummary_rBar_mem_Icc hMin hMinMax _ _ _ _ _

/-- For every index $k \in \mathbb{N}$, the clipped ratio estimator $\bar{r}_k$ is strictly
positive whenever $0 < \mu_{\min} < \mu_{\max}$. -/
lemma lasedRBar_pos {μMin μMax : ℝ} (hMin : 0 < μMin) (hMinMax : μMin < μMax) (α : ℕ → ℕ)
    (k : ℕ) (ω : SystemSample) : 0 < lasedRBar μMin μMax α k ω := by
  induction k with
  | zero =>
    rw [lasedRBar_def, lasedSummaryAt_zero]
    exact initLasedSummary_rBar_pos hMin hMinMax
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · rw [lasedRBar_def, lasedSummaryAt_one]
      exact initLasedSummary_rBar_pos hMin hMinMax
    · by_cases hfin : episodeStartEpoch μMin μMax α (m + 1) ω = ⊤
      · rw [lasedRBar_def, lasedSummaryAt_succ_of_pos μMin μMax α hm']
        by_cases hk_top : episodeStartEpoch μMin μMax α m ω = ⊤
        · rw [hk_top]; dsimp only; exact ih
        · obtain ⟨n_m, hn_m⟩ := WithTop.ne_top_iff_exists.mp hk_top
          have hinf : singleEpisodeEndEpoch (lasedSummaryAt μMin μMax α m ω) (α m)
              (shiftSample n_m ω) = ⊤ := by
            by_contra hne_end
            exact absurd hfin ((episodeStartEpoch_add_one_ne_top_iff hm').mpr ⟨hk_top, by
              rwa [← hn_m, WithTop.untopD_coe]⟩)
          rw [← hn_m]; dsimp only; rw [hinf]; exact ih
      · exact lt_of_lt_of_le (rMinParam_pos hMin (hMin.trans hMinMax))
          (lasedRBar_mem_Icc hMin hMinMax α (by omega) hfin).1

/-- **Deterministic Sample Guarantee `\eqref{eq:dep_geq_alpha}`**: for every $k \ge 2$ and every
sample path with finite `episodeStartEpoch ... k`, both servers have accumulated at least
$\alpha(k - 1)$ observed departures by the start of episode $k$. -/
theorem min_lasedCumDepartures_ge {μMin μMax : ℝ} (α : ℕ → ℕ) {k : ℕ} (hk : 2 ≤ k)
    {ω : SystemSample} (hfin : episodeStartEpoch μMin μMax α k ω ≠ ⊤) :
    α (k - 1) ≤ min (lasedCumDepartures μMin μMax α k .one ω)
      (lasedCumDepartures μMin μMax α k .two ω) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm1 : 1 ≤ m + 1 := by omega
  have hsub : m + 1 + 1 - 1 = m + 1 := by omega
  rw [hsub]
  rcases (episodeStartEpoch_add_one_ne_top_iff hm1).mp hfin with ⟨_, hend_fin⟩
  rw [lasedCumDepartures_one, lasedCumDepartures_two, lasedSummaryAt_succ_of_ne_top hm1 hfin,
    updateLasedSummary_N₁, updateLasedSummary_N₂]
  set st := lasedSummaryAt μMin μMax α (m + 1) ω
  simp only [lasedEpDepartures_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfin]
  by_cases hfor : min st.N₁ st.N₂ < α (m + 1)
  · have hdep := forcedExploration_departures_ge hfor hend_fin
    exact le_min hdep.2.2.2.2.1 hdep.2.2.2.2.2
  · have hle := not_lt.mp hfor
    exact le_min ((min_le_left st.N₁ st.N₂).trans' hle |>.trans (Nat.le_add_right _ _))
      ((min_le_right st.N₁ st.N₂).trans' hle |>.trans (Nat.le_add_right _ _))

end Papers.arxiv_2609_06881
end
