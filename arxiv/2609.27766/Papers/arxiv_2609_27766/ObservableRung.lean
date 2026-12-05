module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Forré, "Type-II Error Bounds for
   Test Supermartingales from Lower-Tail Hypotheses", arXiv:2609.27766 (v1),
   https://arxiv.org/abs/2609.27766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LargeDeviations.SequentialDeviation
public import Papers.arxiv_2609_27766.Defs

import PaperLib.Statistics.Sequential.Ville
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Function.ConditionalLExpectation

/-!
# An Observable Rung: Empirical-Bernstein Floor and Stopping Time

This module formalizes Section 5 (`sec:observable`) and Appendix A.12 (`app:observable`) of Patrick
Forré, *Type-II Error Bounds for Test Supermartingales from Lower-Tail Hypotheses*
(`arXiv:2609.27766v1`):

1. **Ceiling hypothesis on the deficit** (`hyp:ceiling`, `eq:h6`): constant `rBar > 0` with
   `L_n ≤ c_n + rBar` `P₁`-a.s. for every `n`, its equivalent multiplicative and real-deficit
   characterizations, automatic `P₁`-a.s. finiteness `E_n < ⊤`, and specialization from bounded
   log-increments with `rBar ≥ lHi_n - c_n`.
2. **Realized quadratic variation and predictable Fan supermartingale** (`thm:empbern`,
   `rem:eb-lil`, `app:observable`): the `ℱ_t`-measurable observable
   `V̂_t = ∑_{k < t} (c_k - L_k)²`, automatic `P₁`-integrability of the normalized deficit
   `ξ_n = (c_n - L_n) / rBar` under `IsDriftCertificate` + `IsCeilingHyp`, and the `P₁`-test
   supermartingale property of `ebSupermartingale` for any predictable `[0, 1)`-valued sequence
   `(λ_n)` via Fan's one-sided exponential inequality
   (`ProbabilityTheory.exp_mul_sub_fanCumulant_le`).
3. **Empirical-Bernstein log-wealth floor and observable stopping time** (`thm:empbern`,
   `eq:eb-floor`, `eq:eb-stop`): stopping-time measurability of `ebStoppingTime` (`T̂`), the
   simultaneous time-uniform log-wealth floors with probability at least `1 - δ`, and the online
   rejection-time bound `P₁(τ_α ≤ T̂) ≥ 1 - δ`.
4. **Target-variance tuning identity** (`rem:eb`, `eq:eb-tuned`, `app:observable`): closed-form
   minimizer `λ*` and exact global minimum `√(2 V̄ Λ_δ) + rBar Λ_δ` (with strict inequality away
   from `λ*`) of the Bernstein deficit on `(0, 1)`.
5. **Predictable plug-in time-uniform floor** (`rem:eb-lil`, `eq:eb-pred`): time-uniform
   `λ_n`-weighted log-increment floor for any predictable `[0, 1)`-valued sequence `(λ_n)`.

## Main declarations

* `Papers.«arxiv-2609.27766».IsCeilingHyp`, `Papers.«arxiv-2609.27766».IsCeilingHyp.ae_lt_top`,
  `Papers.«arxiv-2609.27766».IsCeilingHyp.ae_le_ofReal_exp`,
  `Papers.«arxiv-2609.27766».IsCeilingHyp.ae_deficit_ge_neg`,
  `Papers.«arxiv-2609.27766».isCeilingHyp_of_le_ofReal_exp`,
  `Papers.«arxiv-2609.27766».isCeilingHyp_of_upper_bound`.
* `Papers.«arxiv-2609.27766».realizedQuadVar`,
  `Papers.«arxiv-2609.27766».measurable_realizedQuadVar`,
  `Papers.«arxiv-2609.27766».ebSupermartingale`,
  `Papers.«arxiv-2609.27766».measurable_ebSupermartingale`,
  `Papers.«arxiv-2609.27766».integrable_deficit_of_ceiling`,
  `Papers.«arxiv-2609.27766».isTestSupermartingale_ebSupermartingale`.
* `Papers.«arxiv-2609.27766».ebStoppingTime`,
  `Papers.«arxiv-2609.27766».ebStoppingTime_le_coe_iff`,
  `Papers.«arxiv-2609.27766».isStoppingTime_ebStoppingTime`,
  `Papers.«arxiv-2609.27766».empiricalBernstein_floor`,
  `Papers.«arxiv-2609.27766».empiricalBernstein_stopping_bound`.
* `Papers.«arxiv-2609.27766».ebDeficit`, `Papers.«arxiv-2609.27766».ebOptimalLam`,
  `Papers.«arxiv-2609.27766».ebOptimalLam_mem_Ioo`,
  `Papers.«arxiv-2609.27766».ebDeficit_eval_ebOptimalLam`,
  `Papers.«arxiv-2609.27766».ebDeficit_min`,
  `Papers.«arxiv-2609.27766».ebDeficit_strict_min`.
* `Papers.«arxiv-2609.27766».empiricalBernstein_predictable_floor`.

## Source correspondence

* `t2tsmg-ladder-arxiv-v1.tex` (`arXiv:2609.27766v1`):
  `\label{sec:observable}`, `\label{hyp:ceiling}`, `\label{eq:h6}`, `\label{thm:empbern}`,
  `\label{eq:eb-floor}`, `\label{eq:eb-stop}`, `\label{rem:eb}`, `\label{eq:eb-tuned}`,
  `\label{rem:eb-lil}`, `\label{eq:eb-pred}`, `\label{app:observable}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2609_27766

/-! ### 1. Ceiling hypothesis on the deficit (`hyp:ceiling`, `eq:h6`) -/

section CeilingHypothesis

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **A ceiling on the deficit** (`hyp:ceiling`, `eq:h6`): there is a constant `rBar > 0` such that
`L_n ≤ c_n + rBar` `P₁`-a.s. for every `n : ℕ`. -/
def IsCeilingHyp (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (rBar : ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) : Prop :=
  (∀ n : ℕ, Measurable[ℱ n] (c n)) ∧ 0 < rBar ∧
    ∀ n : ℕ, ∀ᵐ ω ∂P₁, logIncrement E n ω ≤ ((c n ω + rBar : ℝ) : EReal)

/-- Definitional unfolding of `IsCeilingHyp`. -/
theorem isCeilingHyp_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (rBar : ℝ) (ℱ : Filtration ℕ mΩ)
    (P₁ : Measure Ω) :
    IsCeilingHyp E c rBar ℱ P₁ =
      ((∀ n : ℕ, Measurable[ℱ n] (c n)) ∧ 0 < rBar ∧
        ∀ n : ℕ, ∀ᵐ ω ∂P₁, logIncrement E n ω ≤ ((c n ω + rBar : ℝ) : EReal)) := by
  rfl

/-- Characterization of `IsCeilingHyp`. -/
@[simp]
theorem isCeilingHyp_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} :
    IsCeilingHyp E c rBar ℱ P₁ ↔
      (∀ n : ℕ, Measurable[ℱ n] (c n)) ∧ 0 < rBar ∧
        ∀ n : ℕ, ∀ᵐ ω ∂P₁, logIncrement E n ω ≤ ((c n ω + rBar : ℝ) : EReal) := by
  rfl

/-- Predictability of `c` extracted from `IsCeilingHyp`. -/
theorem IsCeilingHyp.measurable_pred {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hceil : IsCeilingHyp E c rBar ℱ P₁) (n : ℕ) :
    Measurable[ℱ n] (c n) :=
  hceil.1 n

/-- Positivity of `rBar` extracted from `IsCeilingHyp`. -/
theorem IsCeilingHyp.rBar_pos {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hceil : IsCeilingHyp E c rBar ℱ P₁) :
    0 < rBar :=
  hceil.2.1

/-- Pointwise a.s. log-increment ceiling extracted from `IsCeilingHyp`. -/
theorem IsCeilingHyp.ae_logIncrement_le {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hceil : IsCeilingHyp E c rBar ℱ P₁) (n : ℕ) :
    ∀ᵐ ω ∂P₁, logIncrement E n ω ≤ ((c n ω + rBar : ℝ) : EReal) :=
  hceil.2.2 n

/-- Under `IsCeilingHyp`, each bet satisfies `E n ≤ exp(c n + rBar)` `P₁`-a.s. -/
theorem IsCeilingHyp.ae_le_ofReal_exp {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hceil : IsCeilingHyp E c rBar ℱ P₁) (n : ℕ) :
    ∀ᵐ ω ∂P₁, E n ω ≤ ENNReal.ofReal (Real.exp (c n ω + rBar)) := by
  filter_upwards [hceil.ae_logIncrement_le n] with ω hω
  rw [logIncrement_def] at hω
  have hexp := EReal.expOrderIso.monotone hω
  rw [EReal.expOrderIso_apply, EReal.expOrderIso_apply, ENNReal.exp_log, EReal.exp_coe] at hexp
  exact hexp

/-- `IsCeilingHyp` automatically forces `E n < ⊤` `P₁`-a.s. for every `n`. -/
theorem IsCeilingHyp.ae_lt_top {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hceil : IsCeilingHyp E c rBar ℱ P₁) (n : ℕ) :
    ∀ᵐ ω ∂P₁, E n ω < ⊤ := by
  filter_upwards [hceil.ae_le_ofReal_exp n] with ω hω
  exact lt_of_le_of_lt hω ENNReal.ofReal_lt_top

/-- Constructing `IsCeilingHyp` from the multiplicative ceiling `E n ≤ exp(c n + rBar)`. -/
theorem isCeilingHyp_of_le_ofReal_exp {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hc : ∀ n : ℕ, Measurable[ℱ n] (c n))
    (hr : 0 < rBar)
    (hle : ∀ n : ℕ, ∀ᵐ ω ∂P₁, E n ω ≤ ENNReal.ofReal (Real.exp (c n ω + rBar))) :
    IsCeilingHyp E c rBar ℱ P₁ := by
  refine ⟨hc, hr, fun n ↦ ?_⟩
  filter_upwards [hle n] with ω hω
  rw [logIncrement_def]
  have hlog := ENNReal.logOrderIso.monotone hω
  simpa [ENNReal.logOrderIso_apply, ENNReal.log_ofReal_of_pos (Real.exp_pos _)] using hlog

/-- Under `IsCeilingHyp` and `0 < E n` `P₁`-a.s., the real deficit satisfies
`-rBar ≤ c n - logIncrementReal E n` `P₁`-a.s. -/
theorem IsCeilingHyp.ae_deficit_ge_neg {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hceil : IsCeilingHyp E c rBar ℱ P₁) {n : ℕ}
    (hpos : ∀ᵐ ω ∂P₁, 0 < E n ω) :
    ∀ᵐ ω ∂P₁, -rBar ≤ c n ω - logIncrementReal E n ω := by
  filter_upwards [hceil.ae_logIncrement_le n, hceil.ae_lt_top n, hpos] with ω hle hlt hp
  rw [logIncrement_eq_coe_logIncrementReal hp hlt, EReal.coe_le_coe_iff] at hle
  linarith

/-- Specialization from bounded log-increments (`hyp:bounded`, discussion after `hyp:ceiling`):
if `L_n ≤ lHi_n` `P₁`-a.s. and `lHi_n - c_n ≤ rBar` `P₁`-a.s. for some `rBar > 0`, then
`IsCeilingHyp E c rBar ℱ P₁` holds. -/
theorem isCeilingHyp_of_upper_bound {E : ℕ → Ω → ℝ≥0∞} {c lHi : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} (hc : ∀ n : ℕ, Measurable[ℱ n] (c n))
    (hr : 0 < rBar)
    (hL : ∀ n : ℕ, ∀ᵐ ω ∂P₁, logIncrement E n ω ≤ (lHi n ω : EReal))
    (hgap : ∀ n : ℕ, ∀ᵐ ω ∂P₁, lHi n ω - c n ω ≤ rBar) :
    IsCeilingHyp E c rBar ℱ P₁ := by
  refine ⟨hc, hr, fun n ↦ ?_⟩
  filter_upwards [hL n, hgap n] with ω h1 h2
  exact h1.trans (EReal.coe_le_coe_iff.mpr (by linarith))

end CeilingHypothesis

/-! ### 2. Realized quadratic variation and predictable Fan supermartingale
(`thm:empbern`, `rem:eb-lil`, `app:observable`) -/

section Supermartingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Realized quadratic variation of the deficit `V̂_t = ∑_{k < t} (c_k - L_k)²` (`thm:empbern`). -/
noncomputable def realizedQuadVar (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range t, (c k ω - logIncrementReal E k ω) ^ 2

/-- Definitional unfolding of `realizedQuadVar`. -/
theorem realizedQuadVar_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    realizedQuadVar E c t ω = ∑ k ∈ Finset.range t, (c k ω - logIncrementReal E k ω) ^ 2 := by
  rfl

/-- Initial realized quadratic variation `V̂_0 = 0`. -/
@[simp, grind =]
theorem realizedQuadVar_zero (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (ω : Ω) :
    realizedQuadVar E c 0 ω = 0 := by
  simp [realizedQuadVar_def]

/-- Additive recursion `V̂_{t+1} = V̂_t + (c_t - L_t)²`. -/
@[simp, grind =]
theorem realizedQuadVar_succ (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    realizedQuadVar E c (t + 1) ω =
      realizedQuadVar E c t ω + (c t ω - logIncrementReal E t ω) ^ 2 := by
  simp [realizedQuadVar_def, Finset.sum_range_succ]

/-- Nonnegativity of `realizedQuadVar`. -/
theorem realizedQuadVar_nonneg (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 ≤ realizedQuadVar E c t ω :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Adaptedness (`ℱ_t`-measurability) of `realizedQuadVar E c t` (`thm:empbern`). -/
theorem measurable_realizedQuadVar {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) (hc : ∀ n : ℕ, Measurable[ℱ n] (c n)) (t : ℕ) :
    Measurable[ℱ t] (realizedQuadVar E c t) := by
  have hEq : realizedQuadVar E c t =
      fun ω ↦ ∑ k ∈ Finset.range t, (c k ω - logIncrementReal E k ω) ^ 2 :=
    funext fun ω ↦ realizedQuadVar_def E c t ω
  rw [hEq]
  refine Finset.measurable_sum (Finset.range t) fun k hk ↦ ?_
  have hkt : k + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  have hck : Measurable[ℱ t] (c k) := (hc k).mono (ℱ.mono (Nat.le_of_succ_le hkt)) le_rfl
  have hLk : Measurable[ℱ t] (logIncrementReal E k) :=
    (measurable_logIncrementReal hE k).mono (ℱ.mono hkt) le_rfl
  exact (hck.sub hLk).pow_const 2

/-- Predictable empirical-Bernstein Fan process (`thm:empbern`, `rem:eb-lil`):
`N_t = ∏_{k < t} exp(λ_k * ((c_k - L_k) / rBar) - ψ_E(λ_k) * ((c_k - L_k) / rBar)²)`. -/
noncomputable def ebSupermartingale (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (rBar : ℝ)
    (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range t,
    Real.exp (lam k ω * ((c k ω - logIncrementReal E k ω) / rBar) -
      fanCumulant (lam k ω) * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2)

/-- Definitional unfolding of `ebSupermartingale`. -/
theorem ebSupermartingale_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (rBar : ℝ)
    (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ebSupermartingale E c rBar lam t ω =
      ∏ k ∈ Finset.range t,
        Real.exp (lam k ω * ((c k ω - logIncrementReal E k ω) / rBar) -
          fanCumulant (lam k ω) * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2) := by
  rfl

/-- Initial value `ebSupermartingale E c rBar lam 0 ω = 1`. -/
@[simp, grind =]
theorem ebSupermartingale_zero (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (rBar : ℝ)
    (lam : ℕ → Ω → ℝ) (ω : Ω) :
    ebSupermartingale E c rBar lam 0 ω = 1 := by
  simp [ebSupermartingale_def]

/-- Multiplicative recursion for `ebSupermartingale`. -/
@[simp, grind =]
theorem ebSupermartingale_succ (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (rBar : ℝ)
    (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ebSupermartingale E c rBar lam (t + 1) ω =
      ebSupermartingale E c rBar lam t ω *
        Real.exp (lam t ω * ((c t ω - logIncrementReal E t ω) / rBar) -
          fanCumulant (lam t ω) * ((c t ω - logIncrementReal E t ω) / rBar) ^ 2) := by
  simp [ebSupermartingale_def, Finset.prod_range_succ]

/-- Strict positivity of `ebSupermartingale`. -/
theorem ebSupermartingale_pos (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (rBar : ℝ)
    (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    0 < ebSupermartingale E c rBar lam t ω := by
  rw [ebSupermartingale_def]
  exact Finset.prod_pos fun _ _ ↦ Real.exp_pos _

/-- Exponential-of-sum representation of `ebSupermartingale`. -/
theorem ebSupermartingale_eq_exp_sum (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (rBar : ℝ)
    (lam : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    ebSupermartingale E c rBar lam t ω =
      Real.exp (∑ k ∈ Finset.range t,
        (lam k ω * ((c k ω - logIncrementReal E k ω) / rBar) -
          fanCumulant (lam k ω) * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2)) := by
  rw [ebSupermartingale_def, Real.exp_sum]

private lemma measurable_fanCumulant : Measurable fanCumulant := by
  have hEq : fanCumulant = fun x : ℝ ↦ -Real.log (1 - x) - x :=
    funext fanCumulant_def
  rw [hEq]
  exact ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg).sub measurable_id

private lemma measurable_fanStep {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {lam : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n))
    (hc : ∀ n : ℕ, Measurable[ℱ n] (c n))
    (hlam : ∀ n : ℕ, Measurable[ℱ n] (lam n)) {k t : ℕ} (hkt : k + 1 ≤ t) :
    Measurable[ℱ t] (fun ω ↦
      Real.exp (lam k ω * ((c k ω - logIncrementReal E k ω) / rBar) -
        fanCumulant (lam k ω) * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2)) := by
  have hle_k : k ≤ t := Nat.le_of_succ_le hkt
  have hck : Measurable[ℱ t] (c k) := (hc k).mono (ℱ.mono hle_k) le_rfl
  have hlamk : Measurable[ℱ t] (lam k) := (hlam k).mono (ℱ.mono hle_k) le_rfl
  have hLk : Measurable[ℱ t] (logIncrementReal E k) :=
    (measurable_logIncrementReal hE k).mono (ℱ.mono hkt) le_rfl
  have hξ : Measurable[ℱ t] (fun ω ↦ (c k ω - logIncrementReal E k ω) / rBar) :=
    (hck.sub hLk).div_const rBar
  exact Real.measurable_exp.comp
    ((hlamk.mul hξ).sub ((measurable_fanCumulant.comp hlamk).mul (hξ.pow_const 2)))

/-- Adaptedness (`ℱ_t`-measurability) of `ebSupermartingale E c rBar lam t` for predictable `c` and
`lam`. -/
theorem measurable_ebSupermartingale {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {lam : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n))
    (hc : ∀ n : ℕ, Measurable[ℱ n] (c n))
    (hlam : ∀ n : ℕ, Measurable[ℱ n] (lam n)) (t : ℕ) :
    Measurable[ℱ t] (ebSupermartingale E c rBar lam t) := by
  have hEq : ebSupermartingale E c rBar lam t = fun ω ↦
      ∏ k ∈ Finset.range t,
        Real.exp (lam k ω * ((c k ω - logIncrementReal E k ω) / rBar) -
          fanCumulant (lam k ω) * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2) :=
    funext fun ω ↦ ebSupermartingale_def E c rBar lam t ω
  rw [hEq]
  exact Finset.measurable_prod (Finset.range t) fun k hk ↦
    measurable_fanStep hE hc hlam (Nat.succ_le_of_lt (Finset.mem_range.mp hk))

/-- **Automatic integrability of the deficit under a ceiling** (`app:observable`): under
`IsDriftCertificate` and `IsCeilingHyp`, the positive part `(L_n - c_n)_+` is bounded above by
`rBar` `P₁`-a.s., so its conditional expectation is at most `rBar`; the drift certificate then
bounds the conditional expectation of `(c_n - L_n)_+` by `rBar` as well, forcing `c_n - L_n` to be
`P₁`-integrable with zero extra moment assumptions. -/
theorem integrable_deficit_of_ceiling {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hceil : IsCeilingHyp E c rBar ℱ P₁) (n : ℕ) :
    Integrable (fun ω ↦ c n ω - logIncrementReal E n ω) P₁ := by
  have hEmeas : ∀ k, Measurable (E k) := fun k ↦ (hE k).mono (ℱ.le (k + 1)) le_rfl
  have hpos := hc.ae_pos hEmeas n
  have hlt := hceil.ae_lt_top n
  have hdef_ge := hceil.ae_deficit_ge_neg hpos
  have hpos_le : logExcessPos E c n ≤ᵐ[P₁] fun _ ↦ ENNReal.ofReal rBar := by
    filter_upwards [hpos, hlt, hdef_ge] with ω hp hl hd
    rw [logExcessPos_of_pos_lt_top hp hl]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hce_pos : P₁⁻[logExcessPos E c n | ℱ n] ≤ᵐ[P₁] fun _ ↦ ENNReal.ofReal rBar := by
    filter_upwards [condLExp_mono (mΩ := ℱ n) hpos_le] with ω hω
    simpa [condLExp_const (hm := ℱ.le n) P₁ (ENNReal.ofReal rBar)] using hω
  have hce_neg : P₁⁻[logExcessNeg E c n | ℱ n] ≤ᵐ[P₁] fun _ ↦ ENNReal.ofReal rBar :=
    ((isDriftCertificate_iff.mp hc).2.2 n).trans hce_pos
  have hneg_ae : (fun ω ↦ ENNReal.ofReal (max (c n ω - logIncrementReal E n ω) 0)) =ᵐ[P₁]
      logExcessNeg E c n := by
    filter_upwards [hpos, hlt] with ω hp hl
    rw [logExcessNeg_of_pos_lt_top hp hl]
    simp [ENNReal.ofReal_max]
  have hlint_neg : ∫⁻ ω, ENNReal.ofReal (max (c n ω - logIncrementReal E n ω) 0) ∂P₁ < ⊤ := by
    calc
      ∫⁻ ω, ENNReal.ofReal (max (c n ω - logIncrementReal E n ω) 0) ∂P₁
          = ∫⁻ ω, logExcessNeg E c n ω ∂P₁ := lintegral_congr_ae hneg_ae
      _ = ∫⁻ ω, P₁⁻[logExcessNeg E c n | ℱ n] ω ∂P₁ :=
          (lintegral_condLExp (hm := ℱ.le n) P₁ _).symm
      _ ≤ ∫⁻ _ω, ENNReal.ofReal rBar ∂P₁ := lintegral_mono_ae hce_neg
      _ = ENNReal.ofReal rBar := by simp
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hmeas_diff : Measurable (fun ω ↦ c n ω - logIncrementReal E n ω) :=
    ((hc.measurable_pred n).mono (ℱ.le n) le_rfl).sub
      ((measurable_logIncrementReal hE n).mono (ℱ.le (n + 1)) le_rfl)
  refine ⟨hmeas_diff.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hbound_ae : (fun ω ↦ ENNReal.ofReal ‖c n ω - logIncrementReal E n ω‖) ≤ᵐ[P₁]
      fun ω ↦ ENNReal.ofReal rBar + ENNReal.ofReal (max (c n ω - logIncrementReal E n ω) 0) := by
    filter_upwards [hdef_ge] with ω hd
    rw [Real.norm_eq_abs, ← ENNReal.ofReal_add hceil.rBar_pos.le (le_max_right _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total 0 (c n ω - logIncrementReal E n ω) with h0 | h0
    · rw [abs_of_nonneg h0, max_eq_left h0]; linarith [hceil.rBar_pos]
    · rw [abs_of_nonpos h0, max_eq_right h0]; linarith
  refine lt_of_le_of_lt (lintegral_mono_ae hbound_ae) ?_
  rw [lintegral_add_left measurable_const]
  exact ENNReal.add_lt_top.mpr ⟨by simp [ENNReal.ofReal_lt_top], hlint_neg⟩

private lemma integrable_fanStep_and_condExp_le_one {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {lam : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hceil : IsCeilingHyp E c rBar ℱ P₁)
    (hlam_meas : ∀ n : ℕ, Measurable[ℱ n] (lam n))
    (hlam_mem : ∀ n : ℕ, ∀ ω : Ω, 0 ≤ lam n ω ∧ lam n ω < 1) (n : ℕ) :
    Integrable (fun ω ↦ Real.exp (lam n ω * ((c n ω - logIncrementReal E n ω) / rBar) -
        fanCumulant (lam n ω) * ((c n ω - logIncrementReal E n ω) / rBar) ^ 2)) P₁ ∧
      P₁[fun ω ↦ Real.exp (lam n ω * ((c n ω - logIncrementReal E n ω) / rBar) -
        fanCumulant (lam n ω) * ((c n ω - logIncrementReal E n ω) / rBar) ^ 2) | ℱ n] ≤ᵐ[P₁] 1 := by
  have hr : 0 < rBar := hceil.rBar_pos
  have hEmeas : ∀ k, Measurable (E k) := fun k ↦ (hE k).mono (ℱ.le (k + 1)) le_rfl
  have hdef_int := integrable_deficit_of_ceiling hE hc hceil n
  let ξ : Ω → ℝ := fun ω ↦ (c n ω - logIncrementReal E n ω) / rBar
  let F : Ω → ℝ := fun ω ↦ Real.exp (lam n ω * ξ ω - fanCumulant (lam n ω) * ξ ω ^ 2)
  have hξ_int : Integrable ξ P₁ := hdef_int.div_const rBar
  have hpt : F ≤ᵐ[P₁] fun ω ↦ 1 + lam n ω * ξ ω := by
    filter_upwards [hceil.ae_deficit_ge_neg (hc.ae_pos hEmeas n)] with ω hd
    exact exp_mul_sub_fanCumulant_le (hlam_mem n ω).1 (hlam_mem n ω).2
      ((le_div_iff₀ hr).mpr (by linarith))
  have hlam_sm : StronglyMeasurable[ℱ n] (lam n) := (hlam_meas n).stronglyMeasurable
  have hlamξ_int : Integrable (fun ω ↦ lam n ω * ξ ω) P₁ :=
    hξ_int.norm.mono' ((hlam_sm.mono (ℱ.le n)).aestronglyMeasurable.mul hξ_int.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam_mem n ω).1, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (hlam_mem n ω).2.le)
  have hrhs_int : Integrable (fun ω ↦ 1 + lam n ω * ξ ω) P₁ := (integrable_const 1).add hlamξ_int
  have hF_meas : Measurable F :=
    (measurable_fanStep hE hc.measurable_pred hlam_meas (le_refl (n + 1))).mono (ℱ.le (n + 1))
      le_rfl
  have hF_int : Integrable F P₁ :=
    hrhs_int.mono' hF_meas.stronglyMeasurable.aestronglyMeasurable (hpt.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hω)
  refine ⟨hF_int, ?_⟩
  have hce_le := condExp_mono (m := ℱ n) hF_int hrhs_int hpt
  have hce_add := condExp_add (integrable_const (1 : ℝ)) hlamξ_int (ℱ n)
  have hce_one : P₁[fun _ : Ω ↦ (1 : ℝ) | ℱ n] = 1 := condExp_const (ℱ.le n) (1 : ℝ)
  have hce_pull : P₁[fun ω ↦ lam n ω * ξ ω | ℱ n] =ᵐ[P₁]
      fun ω ↦ lam n ω * P₁[ξ | ℱ n] ω :=
    condExp_mul_of_stronglyMeasurable_left hlam_sm hlamξ_int hξ_int
  have hce_ξ : P₁[ξ | ℱ n] ≤ᵐ[P₁] 0 := by
    have h1 := hc.condExp_deficit_nonpos hEmeas (hceil.ae_lt_top n) hdef_int
    have hdiv : P₁[ξ | ℱ n] =ᵐ[P₁]
        fun ω ↦ (1 / rBar) * P₁[fun ω' ↦ c n ω' - logIncrementReal E n ω' | ℱ n] ω := by
      rw [show ξ = fun ω ↦ (1 / rBar) * (c n ω - logIncrementReal E n ω) by ext ω; dsimp [ξ]; ring]
      exact condExp_smul (1 / rBar) (fun ω ↦ c n ω - logIncrementReal E n ω) (ℱ n)
    filter_upwards [h1, hdiv] with ω hω hd
    exact hd.trans_le (mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hr.le) hω)
  filter_upwards [hce_le, hce_add, hce_pull, hce_ξ] with ω h1 h2 h3 h4
  have h2' : P₁[(fun _ ↦ (1 : ℝ)) + (fun ω' ↦ lam n ω' * ξ ω') | ℱ n] ω =
      P₁[fun _ ↦ (1 : ℝ) | ℱ n] ω + P₁[fun ω' ↦ lam n ω' * ξ ω' | ℱ n] ω := h2
  calc
    P₁[F | ℱ n] ω ≤ P₁[(fun _ ↦ (1 : ℝ)) + (fun ω' ↦ lam n ω' * ξ ω') | ℱ n] ω := h1
    _ = 1 + lam n ω * P₁[ξ | ℱ n] ω := by rw [h2', hce_one, Pi.one_apply, h3]
    _ ≤ 1 + 0 := add_le_add_right (mul_nonpos_of_nonneg_of_nonpos (hlam_mem n ω).1 h4) 1
    _ = 1 := add_zero 1

/-- **Empirical-Bernstein test supermartingale** (`thm:empbern`, `rem:eb-lil`, `app:observable`):
under `IsDriftCertificate` and `IsCeilingHyp`, for any predictable sequence `lam` valued in
`[0, 1)`, `ebSupermartingale E c rBar lam` is a `P₁`-test supermartingale. -/
theorem isTestSupermartingale_ebSupermartingale {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {lam : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hceil : IsCeilingHyp E c rBar ℱ P₁)
    (hlam_meas : ∀ n : ℕ, Measurable[ℱ n] (lam n))
    (hlam_mem : ∀ n : ℕ, ∀ ω : Ω, 0 ≤ lam n ω ∧ lam n ω < 1) :
    IsTestSupermartingale (ebSupermartingale E c rBar lam) ℱ P₁ := by
  rw [isTestSupermartingale_iff]
  let N := ebSupermartingale E c rBar lam
  have hadp : StronglyAdapted ℱ N := fun t ↦
    (measurable_ebSupermartingale hE hc.measurable_pred hlam_meas t).stronglyMeasurable
  let step : ℕ → Ω → ℝ := fun t ω ↦
    Real.exp (lam t ω * ((c t ω - logIncrementReal E t ω) / rBar) -
      fanCumulant (lam t ω) * ((c t ω - logIncrementReal E t ω) / rBar) ^ 2)
  have hstep_meas : ∀ t, Measurable (step t) := fun t ↦
    (measurable_fanStep hE hc.measurable_pred hlam_meas (le_refl (t + 1))).mono (ℱ.le (t + 1))
      le_rfl
  have hlint_step : ∀ t (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫⁻ ω in A, ENNReal.ofReal (N (t + 1) ω) ∂P₁ ≤ ∫⁻ ω in A, ENNReal.ofReal (N t ω) ∂P₁ := by
    intro t A hA
    obtain ⟨hstep_int, hce⟩ :=
      integrable_fanStep_and_condExp_le_one hE hc hceil hlam_meas hlam_mem t
    have hstep_nn : 0 ≤ᵐ[P₁] step t := ae_of_all _ fun _ ↦ (Real.exp_pos _).le
    have hcondL : P₁⁻[fun ω ↦ ENNReal.ofReal (step t ω) | ℱ t] =ᵐ[P₁]
        fun ω ↦ ENNReal.ofReal (P₁[step t | ℱ t] ω) := by
      refine (ae_eq_condLExp (ℱ.le t) P₁ _ (ENNReal.measurable_ofReal.comp
        stronglyMeasurable_condExp.measurable) fun s hs ↦ ?_).symm
      change ∫⁻ ω in s, ENNReal.ofReal (P₁[step t | ℱ t] ω) ∂P₁ =
        ∫⁻ ω in s, ENNReal.ofReal (step t ω) ∂P₁
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
          (ae_restrict_of_ae (condExp_nonneg hstep_nn)),
        setIntegral_condExp (ℱ.le t) hstep_int hs,
        ofReal_integral_eq_lintegral_ofReal hstep_int.integrableOn (ae_restrict_of_ae hstep_nn)]
    have hNt_meas : Measurable[ℱ t] (fun ω ↦ ENNReal.ofReal (N t ω)) :=
      ENNReal.measurable_ofReal.comp (hadp t).measurable
    have hpull := TauCeti.MeasureTheory.condLExp_mul_of_measurable_left (P := P₁)
      (X := fun ω ↦ ENNReal.ofReal (step t ω)) (ℱ.le t) hNt_meas
      (hstep_meas t).ennreal_ofReal.aemeasurable
    have hprod_eq : (fun ω ↦ ENNReal.ofReal (N (t + 1) ω)) =
        (fun ω ↦ ENNReal.ofReal (N t ω)) * (fun ω ↦ ENNReal.ofReal (step t ω)) := by
      ext ω; dsimp [N, step]
      rw [ebSupermartingale_succ, ENNReal.ofReal_mul (ebSupermartingale_pos E c rBar lam t ω).le]
    rw [← setLIntegral_condLExp (hm := ℱ.le t) P₁ _ hA, hprod_eq]
    refine setLIntegral_mono_ae' (ℱ.le t A hA) ?_
    filter_upwards [hpull, hcondL, hce] with ω hp hcL h1 _
    rw [hp, Pi.mul_apply, hcL]
    simpa using mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) (ENNReal.ofReal (N t ω))
  have hlint_le_one : ∀ t, ∫⁻ ω, ENNReal.ofReal (N t ω) ∂P₁ ≤ 1 := fun t ↦ by
    induction t with
    | zero => simp [N]
    | succ t ih =>
      have h := hlint_step t Set.univ MeasurableSet.univ
      simp only [Measure.restrict_univ] at h
      exact h.trans ih
  have hint : ∀ t, Integrable (N t) P₁ := fun t ↦ by
    have hm : Measurable (N t) := (hadp t).measurable.mono (ℱ.le t) le_rfl
    have hnn : 0 ≤ᵐ[P₁] N t := ae_of_all _ fun ω ↦ (ebSupermartingale_pos E c rBar lam t ω).le
    exact ⟨hm.stronglyMeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr ((hlint_le_one t).trans_lt ENNReal.one_lt_top)⟩
  have hsuper : Supermartingale N ℱ P₁ :=
    supermartingale_of_setIntegral_succ_le hadp hint fun t A hA ↦ by
      have hle := hlint_step t A hA
      rw [← ofReal_integral_eq_lintegral_ofReal (hint (t + 1)).integrableOn
          (ae_of_all _ fun ω ↦ (ebSupermartingale_pos E c rBar lam (t + 1) ω).le),
        ← ofReal_integral_eq_lintegral_ofReal (hint t).integrableOn
          (ae_of_all _ fun ω ↦ (ebSupermartingale_pos E c rBar lam t ω).le)] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg (ℱ.le t A hA)
        fun ω _ ↦ (ebSupermartingale_pos E c rBar lam t ω).le)).mp hle
  refine ⟨hsuper, fun t ↦ ae_of_all _ fun ω ↦ (ebSupermartingale_pos E c rBar lam t ω).le, ?_⟩
  simp

end Supermartingale

/-! ### 3. Empirical-Bernstein floor and observable stopping time (`thm:empbern`) -/

section EmpiricalBernsteinTheorem

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Observable empirical-Bernstein stopping time** (`thm:empbern`, `eq:eb-stop`):
`T̂ = inf {t ∈ ℕ | t ≥ 1 ∧ log(1/δ) + (ψ_E(λ) / rBar²) V̂_t ≤ λ (C_t - log(1/α)) / rBar}`
in `WithTop ℕ`. -/
noncomputable def ebStoppingTime (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (C : ℕ → ℝ)
    (rBar α lam δ : ℝ) (ω : Ω) : WithTop ℕ :=
  ⨅ (t : ℕ) (_ : 1 ≤ t ∧
    Real.log (1 / δ) + fanCumulant lam / rBar ^ 2 * realizedQuadVar E c t ω ≤
      lam * (C t - Real.log (1 / α)) / rBar), (t : WithTop ℕ)

/-- Definitional unfolding of `ebStoppingTime`. -/
theorem ebStoppingTime_def (E : ℕ → Ω → ℝ≥0∞) (c : ℕ → Ω → ℝ) (C : ℕ → ℝ)
    (rBar α lam δ : ℝ) (ω : Ω) :
    ebStoppingTime E c C rBar α lam δ ω =
      ⨅ (t : ℕ) (_ : 1 ≤ t ∧
        Real.log (1 / δ) + fanCumulant lam / rBar ^ 2 * realizedQuadVar E c t ω ≤
          lam * (C t - Real.log (1 / α)) / rBar), (t : WithTop ℕ) := by
  rfl

/-- Characterization of `ebStoppingTime E c C rBar α lam δ ω ≤ t` for finite `t : ℕ`. -/
theorem ebStoppingTime_le_coe_iff {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {C : ℕ → ℝ}
    {rBar α lam δ : ℝ} {ω : Ω} {t : ℕ} :
    ebStoppingTime E c C rBar α lam δ ω ≤ (t : WithTop ℕ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ t ∧
        Real.log (1 / δ) + fanCumulant lam / rBar ^ 2 * realizedQuadVar E c k ω ≤
          lam * (C k - Real.log (1 / α)) / rBar := by
  rw [ebStoppingTime_def]
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    have hsucc : ((t + 1 : ℕ) : WithTop ℕ) ≤
        ⨅ (k : ℕ) (_ : 1 ≤ k ∧
          Real.log (1 / δ) + fanCumulant lam / rBar ^ 2 * realizedQuadVar E c k ω ≤
            lam * (C k - Real.log (1 / α)) / rBar), (k : WithTop ℕ) := by
      refine le_iInf₂ fun k ⟨hk1, hkcond⟩ ↦ ?_
      have hkt : t < k := by
        by_contra hle
        exact (not_le_of_gt (hnone k hk1 (not_lt.mp hle))) hkcond
      exact WithTop.coe_le_coe.mpr hkt
    exact (not_le_of_gt (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self t)) hsucc)) h
  · rintro ⟨k, hk1, hkt, hkcond⟩
    exact (iInf₂_le k ⟨hk1, hkcond⟩).trans (WithTop.coe_le_coe.mpr hkt)

/-- **`T̂` is a stopping time** (`thm:empbern`, `eq:eb-stop`): `ebStoppingTime` is an observable
`ℱ`-stopping time evaluable online from the data. -/
theorem isStoppingTime_ebStoppingTime {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ}
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n)) (hc : ∀ n : ℕ, Measurable[ℱ n] (c n))
    (C : ℕ → ℝ) (rBar α lam δ : ℝ) :
    IsStoppingTime ℱ (ebStoppingTime E c C rBar α lam δ) := by
  intro t
  have hset : {ω | ebStoppingTime E c C rBar α lam δ ω ≤ (t : WithTop ℕ)} =
      ⋃ k ∈ Finset.Icc 1 t,
        {ω | Real.log (1 / δ) + fanCumulant lam / rBar ^ 2 * realizedQuadVar E c k ω ≤
          lam * (C k - Real.log (1 / α)) / rBar} := by
    ext ω
    simp only [mem_ofPred_eq, ebStoppingTime_le_coe_iff, mem_iUnion, Finset.mem_Icc, exists_prop]
    exact ⟨fun ⟨k, hk1, hkt, hV⟩ ↦ ⟨k, ⟨hk1, hkt⟩, hV⟩,
      fun ⟨k, ⟨hk1, hkt⟩, hV⟩ ↦ ⟨k, hk1, hkt, hV⟩⟩
  change MeasurableSet[ℱ t] {ω | ebStoppingTime E c C rBar α lam δ ω ≤ (t : WithTop ℕ)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun k hk ↦ ?_
  have hkt : k ≤ t := (Finset.mem_Icc.mp hk).2
  have hV : Measurable[ℱ t] (realizedQuadVar E c k) :=
    (measurable_realizedQuadVar hE hc k).mono (ℱ.mono hkt) le_rfl
  exact measurableSet_le
    (measurable_const.add (measurable_const.mul hV))
    measurable_const

private lemma probReal_compl_ge_one_sub {P : Measure Ω} [IsProbabilityMeasure P] {Bad : Set Ω}
    {δ : ℝ} (hBad_meas : MeasurableSet Bad) (hville : P.real Bad ≤ δ) :
    1 - δ ≤ P.real Badᶜ := by
  rw [probReal_compl_eq_one_sub hBad_meas]
  linarith

/-- **Empirical-Bernstein time-uniform log-wealth floor** (`thm:empbern`, `eq:eb-floor`):
under `IsDriftCertificate` and `IsCeilingHyp`, for any `lam ∈ (0, 1)`, `δ > 0`, and
deterministic sequence `C` satisfying `C t ≤ ∑_{k < t} c k` `P₁`-a.s., with `P₁`-probability at
least `1 - δ`, simultaneously for all `t : ℕ`,
`log W_t > C_t - (rBar / lam) log(1/δ) - (ψ_E(lam) / (lam * rBar)) V̂_t`
`≥ C_t - (rBar / lam) log(1/δ) - (lam * V̂_t) / (2 * (1 - lam) * rBar)`. -/
theorem empiricalBernstein_floor {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {C : ℕ → ℝ} {rBar : ℝ}
    {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hceil : IsCeilingHyp E c rBar ℱ P₁)
    (hC : ∀ t : ℕ, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω)
    {lam δ : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | ∀ t : ℕ,
      C t - rBar / lam * Real.log (1 / δ) -
          fanCumulant lam / (lam * rBar) * realizedQuadVar E c t ω <
        (ENNReal.log (wealth E t ω)).toReal ∧
      C t - rBar / lam * Real.log (1 / δ) -
          lam * realizedQuadVar E c t ω / (2 * (1 - lam) * rBar) ≤
        C t - rBar / lam * Real.log (1 / δ) -
          fanCumulant lam / (lam * rBar) * realizedQuadVar E c t ω} := by
  have hr : 0 < rBar := hceil.rBar_pos
  have hEmeas : ∀ n, Measurable (E n) := fun n ↦ (hE n).mono (ℱ.le (n + 1)) le_rfl
  let lamSeq : ℕ → Ω → ℝ := fun _ _ ↦ lam
  have htsm := isTestSupermartingale_ebSupermartingale hE hc hceil
    (fun _ ↦ measurable_const) (fun _ _ ↦ ⟨hlam0.le, hlam1⟩)
  set Bad : Set Ω := {ω | ∃ t : ℕ, 1 / δ ≤ ebSupermartingale E c rBar lamSeq t ω}
  have hville : P₁.real Bad ≤ δ :=
    htsm.supermartingale.measureReal_exists_one_div_le_le htsm.ae_nonneg htsm.integral_zero_le_one
      hδ0
  have hBad_meas : MeasurableSet Bad := by
    have hEq : Bad = ⋃ t : ℕ, {ω | 1 / δ ≤ ebSupermartingale E c rBar lamSeq t ω} := by
      ext ω; simp [Bad]
    rw [hEq]
    refine MeasurableSet.iUnion fun t ↦ measurableSet_le measurable_const ?_
    exact (measurable_ebSupermartingale hE hc.measurable_pred (fun _ ↦ measurable_const) t).mono
      (ℱ.le t) le_rfl
  have hpos_all : ∀ᵐ ω ∂P₁, ∀ k : ℕ, 0 < E k ω := ae_all_iff.mpr fun k ↦ hc.ae_pos hEmeas k
  have hlt_all : ∀ᵐ ω ∂P₁, ∀ k : ℕ, E k ω < ⊤ := ae_all_iff.mpr fun k ↦ hceil.ae_lt_top k
  have hC_all : ∀ᵐ ω ∂P₁, ∀ t : ℕ, C t ≤ ∑ k ∈ Finset.range t, c k ω := ae_all_iff.mpr hC
  have hfan_le : fanCumulant lam ≤ lam ^ 2 / (2 * (1 - lam)) := fanCumulant_le hlam0.le hlam1
  set Good : Set Ω := {ω | ∀ t : ℕ,
    C t - rBar / lam * Real.log (1 / δ) -
        fanCumulant lam / (lam * rBar) * realizedQuadVar E c t ω <
      (ENNReal.log (wealth E t ω)).toReal ∧
    C t - rBar / lam * Real.log (1 / δ) -
        lam * realizedQuadVar E c t ω / (2 * (1 - lam) * rBar) ≤
      C t - rBar / lam * Real.log (1 / δ) -
        fanCumulant lam / (lam * rBar) * realizedQuadVar E c t ω}
  have hgood_ae : ∀ᵐ ω ∂P₁, ω ∉ Bad → ω ∈ Good := by
    filter_upwards [hpos_all, hlt_all, hC_all] with ω hpos hlt hCω hnotBad t
    have hlt_exp : ebSupermartingale E c rBar lamSeq t ω < 1 / δ := by
      by_contra hge
      exact hnotBad ⟨t, not_lt.mp hge⟩
    rw [ebSupermartingale_eq_exp_sum] at hlt_exp
    have hlog_lt : ∑ k ∈ Finset.range t,
        (lam * ((c k ω - logIncrementReal E k ω) / rBar) -
          fanCumulant lam * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2) <
        Real.log (1 / δ) := by
      simpa only [lamSeq, Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt_exp
    have hsum_id : ∑ k ∈ Finset.range t,
        (lam * ((c k ω - logIncrementReal E k ω) / rBar) -
          fanCumulant lam * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2) =
        lam / rBar * ((∑ k ∈ Finset.range t, c k ω) -
            ∑ k ∈ Finset.range t, logIncrementReal E k ω) -
          fanCumulant lam / rBar ^ 2 * realizedQuadVar E c t ω := by
      rw [realizedQuadVar_def, Finset.sum_sub_distrib]
      have h1 : ∑ k ∈ Finset.range t, lam * ((c k ω - logIncrementReal E k ω) / rBar) =
          lam / rBar * ((∑ k ∈ Finset.range t, c k ω) -
            ∑ k ∈ Finset.range t, logIncrementReal E k ω) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have h2 : ∑ k ∈ Finset.range t,
          fanCumulant lam * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2 =
          fanCumulant lam / rBar ^ 2 *
            ∑ k ∈ Finset.range t, (c k ω - logIncrementReal E k ω) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [h1, h2]
    rw [hsum_id, ← log_wealth_toReal_eq_sum (fun k _ ↦ hpos k) (fun k _ ↦ hlt k)] at hlog_lt
    refine ⟨?_, ?_⟩
    · have hmul : lam / rBar * (C t - (ENNReal.log (wealth E t ω)).toReal) <
          Real.log (1 / δ) + fanCumulant lam / rBar ^ 2 * realizedQuadVar E c t ω := by
        have hle_C : lam / rBar * (C t - (ENNReal.log (wealth E t ω)).toReal) ≤
            lam / rBar * ((∑ k ∈ Finset.range t, c k ω) -
              (ENNReal.log (wealth E t ω)).toReal) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (hCω t) _) (div_pos hlam0 hr).le
        linarith
      have hscale := mul_lt_mul_of_pos_left hmul (div_pos hr hlam0)
      have hlhs : rBar / lam * (lam / rBar * (C t - (ENNReal.log (wealth E t ω)).toReal)) =
          C t - (ENNReal.log (wealth E t ω)).toReal := by
        field_simp [hr.ne', hlam0.ne']
      have hrhs : rBar / lam *
          (Real.log (1 / δ) + fanCumulant lam / rBar ^ 2 * realizedQuadVar E c t ω) =
          rBar / lam * Real.log (1 / δ) +
            fanCumulant lam / (lam * rBar) * realizedQuadVar E c t ω := by
        field_simp [hr.ne', hlam0.ne']
      linarith
    · have hVnn : 0 ≤ realizedQuadVar E c t ω := realizedQuadVar_nonneg E c t ω
      have hcoeff : fanCumulant lam / (lam * rBar) ≤ lam / (2 * (1 - lam) * rBar) := by
        have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
        have hlamr : 0 < lam * rBar := mul_pos hlam0 hr
        calc
          fanCumulant lam / (lam * rBar)
              ≤ (lam ^ 2 / (2 * (1 - lam))) / (lam * rBar) :=
                div_le_div_of_nonneg_right hfan_le hlamr.le
          _ = lam / (2 * (1 - lam) * rBar) := by
                field_simp [hlam0.ne', hr.ne', h1m.ne']
      have hprod : fanCumulant lam / (lam * rBar) * realizedQuadVar E c t ω ≤
          lam * realizedQuadVar E c t ω / (2 * (1 - lam) * rBar) := by
        calc
          fanCumulant lam / (lam * rBar) * realizedQuadVar E c t ω
              ≤ lam / (2 * (1 - lam) * rBar) * realizedQuadVar E c t ω :=
                mul_le_mul_of_nonneg_right hcoeff hVnn
          _ = lam * realizedQuadVar E c t ω / (2 * (1 - lam) * rBar) := by ring
      linarith
  have hcompl_le : P₁ Badᶜ ≤ P₁ Good := by
    refine measure_mono_ae ?_
    filter_upwards [hgood_ae] with ω hω hnot
    exact hω hnot
  exact (probReal_compl_ge_one_sub hBad_meas hville).trans
    (ENNReal.toReal_mono (measure_ne_top P₁ Good) hcompl_le)

/-- **Empirical-Bernstein observable stopping-time bound** (`thm:empbern`, `eq:eb-stop`):
under `IsDriftCertificate` and `IsCeilingHyp`, for any `α > 0`, `lam ∈ (0, 1)`, `δ > 0`, and
deterministic `C` satisfying `C t ≤ ∑_{k < t} c k` `P₁`-a.s.,
`P₁(τ_α ≤ T̂) ≥ 1 - δ`. -/
theorem empiricalBernstein_stopping_bound {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {C : ℕ → ℝ}
    {rBar : ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hceil : IsCeilingHyp E c rBar ℱ P₁)
    (hC : ∀ t : ℕ, ∀ᵐ ω ∂P₁, C t ≤ ∑ k ∈ Finset.range t, c k ω)
    {α lam δ : ℝ} (hα0 : 0 < α) (hlam0 : 0 < lam) (hlam1 : lam < 1) (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | rejectionTime E α ω ≤ ebStoppingTime E c C rBar α lam δ ω} := by
  have hr : 0 < rBar := hceil.rBar_pos
  have hEmeas : ∀ n, Measurable (E n) := fun n ↦ (hE n).mono (ℱ.le (n + 1)) le_rfl
  have hfloor := empiricalBernstein_floor hE hc hceil hC hlam0 hlam1 hδ0
  have hpos_all : ∀ᵐ ω ∂P₁, ∀ k : ℕ, 0 < E k ω := ae_all_iff.mpr fun k ↦ hc.ae_pos hEmeas k
  have hlt_all : ∀ᵐ ω ∂P₁, ∀ k : ℕ, E k ω < ⊤ := ae_all_iff.mpr fun k ↦ hceil.ae_lt_top k
  refine hfloor.trans (ENNReal.toReal_mono (measure_ne_top P₁ _) (measure_mono_ae ?_))
  filter_upwards [hpos_all, hlt_all] with ω hpos hlt hω
  cases hT : ebStoppingTime E c C rBar α lam δ ω with
  | top => simp
  | coe T =>
    obtain ⟨k, hk1, hkT, hkcond⟩ := ebStoppingTime_le_coe_iff.mp (le_of_eq hT)
    have hfl_k := (hω k).1
    have hge_ell : Real.log (1 / α) ≤
        C k - rBar / lam * Real.log (1 / δ) -
          fanCumulant lam / (lam * rBar) * realizedQuadVar E c k ω := by
      have hscale := mul_le_mul_of_nonneg_left hkcond (div_pos hr hlam0).le
      have hlhs : rBar / lam *
          (Real.log (1 / δ) + fanCumulant lam / rBar ^ 2 * realizedQuadVar E c k ω) =
          rBar / lam * Real.log (1 / δ) +
            fanCumulant lam / (lam * rBar) * realizedQuadVar E c k ω := by
        field_simp [hr.ne', hlam0.ne']
      have hrhs : rBar / lam * (lam * (C k - Real.log (1 / α)) / rBar) =
          C k - Real.log (1 / α) := by
        field_simp [hr.ne', hlam0.ne']
      linarith
    have hlog_gt : Real.log (1 / α) < (ENNReal.log (wealth E k ω)).toReal :=
      lt_of_le_of_lt hge_ell hfl_k
    have hWk_pos : 0 < wealth E k ω := by
      rw [wealth_def, pos_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos j).ne'
    have hWk_lt : wealth E k ω < ⊤ := by
      rw [wealth_def]
      exact ENNReal.prod_lt_top fun j _ ↦ hlt j
    have hWlog : ENNReal.log (wealth E k ω) = ((ENNReal.log (wealth E k ω)).toReal : EReal) :=
      (EReal.coe_toReal (ENNReal.log_eq_top_iff.not.mpr hWk_lt.ne)
        (ENNReal.log_eq_bot_iff.not.mpr hWk_pos.ne')).symm
    have hE_gt : ((Real.log (1 / α) : ℝ) : EReal) < ENNReal.log (wealth E k ω) := by
      rw [hWlog, EReal.coe_lt_coe_iff]; exact hlog_gt
    have hWk_gt : ENNReal.ofReal (1 / α) < wealth E k ω := by
      have hexp := EReal.expOrderIso.strictMono hE_gt
      have hposα : 0 < 1 / α := one_div_pos.mpr hα0
      rw [EReal.expOrderIso_apply, EReal.expOrderIso_apply, EReal.exp_coe, Real.exp_log hposα,
        ENNReal.exp_log] at hexp
      exact hexp
    exact rejectionTime_le_coe_iff.mpr ⟨k, hk1, hkT, hWk_gt⟩

end EmpiricalBernsteinTheorem

/-! ### 4. Target-variance tuning identity (`rem:eb`, `eq:eb-tuned`) -/

section TuningIdentity

/-- Rational Bernstein deficit `D(λ) = rBar * lamDelta / λ + λ * VBar / (2 * (1 - λ) * rBar)`
(`rem:eb`, `eq:eb-tuned`). -/
noncomputable def ebDeficit (rBar lamDelta VBar lam : ℝ) : ℝ :=
  rBar * lamDelta / lam + lam * VBar / (2 * (1 - lam) * rBar)

/-- Definitional unfolding of `ebDeficit`. -/
theorem ebDeficit_def (rBar lamDelta VBar lam : ℝ) :
    ebDeficit rBar lamDelta VBar lam =
      rBar * lamDelta / lam + lam * VBar / (2 * (1 - lam) * rBar) := by
  rfl

/-- Optimal pre-tuned parameter
`λ* = rBar * √(2 * lamDelta) / (√VBar + rBar * √(2 * lamDelta))` (`rem:eb`, `eq:eb-tuned`). -/
noncomputable def ebOptimalLam (rBar lamDelta VBar : ℝ) : ℝ :=
  rBar * Real.sqrt (2 * lamDelta) / (Real.sqrt VBar + rBar * Real.sqrt (2 * lamDelta))

/-- Definitional unfolding of `ebOptimalLam`. -/
theorem ebOptimalLam_def (rBar lamDelta VBar : ℝ) :
    ebOptimalLam rBar lamDelta VBar =
      rBar * Real.sqrt (2 * lamDelta) / (Real.sqrt VBar + rBar * Real.sqrt (2 * lamDelta)) := by
  rfl

/-- For `rBar > 0`, `lamDelta > 0`, and `VBar > 0`, `ebOptimalLam` lies strictly in `(0, 1)`. -/
theorem ebOptimalLam_mem_Ioo {rBar lamDelta VBar : ℝ} (hr : 0 < rBar) (hL : 0 < lamDelta)
    (hV : 0 < VBar) :
    ebOptimalLam rBar lamDelta VBar ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [ebOptimalLam_def, Set.mem_Ioo]
  have hnum : 0 < rBar * Real.sqrt (2 * lamDelta) := mul_pos hr (Real.sqrt_pos.mpr (by positivity))
  have hsqrtV : 0 < Real.sqrt VBar := Real.sqrt_pos.mpr hV
  have hden : 0 < Real.sqrt VBar + rBar * Real.sqrt (2 * lamDelta) := add_pos hsqrtV hnum
  exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith)⟩

/-- **Exact evaluation at `λ*`** (`rem:eb`, `eq:eb-tuned`, `app:observable`): for `rBar > 0`,
`lamDelta > 0`, and `VBar > 0`,
`ebDeficit rBar lamDelta VBar (ebOptimalLam rBar lamDelta VBar)` equals
`√(2 * VBar * lamDelta) + rBar * lamDelta`. -/
theorem ebDeficit_eval_ebOptimalLam {rBar lamDelta VBar : ℝ} (hr : 0 < rBar) (hL : 0 < lamDelta)
    (hV : 0 < VBar) :
    ebDeficit rBar lamDelta VBar (ebOptimalLam rBar lamDelta VBar) =
      Real.sqrt (2 * VBar * lamDelta) + rBar * lamDelta := by
  rw [ebDeficit_def, ebOptimalLam_def]
  set sV : ℝ := Real.sqrt VBar
  set s2L : ℝ := Real.sqrt (2 * lamDelta)
  have hsV : 0 < sV := Real.sqrt_pos.mpr hV
  have hs2L : 0 < s2L := Real.sqrt_pos.mpr (by positivity)
  have hden : 0 < sV + rBar * s2L := by positivity
  have hsV_sq : sV ^ 2 = VBar := Real.sq_sqrt hV.le
  have hs2L_sq : s2L ^ 2 = 2 * lamDelta := Real.sq_sqrt (by positivity)
  have hprod_sqrt : Real.sqrt (2 * VBar * lamDelta) = sV * s2L := by
    rw [show 2 * VBar * lamDelta = VBar * (2 * lamDelta) by ring, Real.sqrt_mul hV.le]
  rw [hprod_sqrt]
  have h1m : 1 - rBar * s2L / (sV + rBar * s2L) = sV / (sV + rBar * s2L) := by
    field_simp [hden.ne']; ring
  rw [h1m]
  have hterm1 : rBar * lamDelta / (rBar * s2L / (sV + rBar * s2L)) =
      rBar * lamDelta + sV * s2L / 2 := by
    have hnum_ne : (rBar * s2L) ≠ 0 := (mul_pos hr hs2L).ne'
    field_simp [hr.ne', hs2L.ne', hden.ne', hnum_ne]
    nlinarith [hs2L_sq]
  have hterm2 : (rBar * s2L / (sV + rBar * s2L)) * VBar /
      (2 * (sV / (sV + rBar * s2L)) * rBar) = sV * s2L / 2 := by
    field_simp [hr.ne', hsV.ne', hden.ne']
    nlinarith [hsV_sq]
  rw [hterm1, hterm2]
  ring

private lemma ebDeficit_sub_min_eq_sq {rBar lamDelta VBar lam : ℝ} (hr : 0 < rBar)
    (hL : 0 < lamDelta) (hV : 0 < VBar) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ebDeficit rBar lamDelta VBar lam - (Real.sqrt (2 * VBar * lamDelta) + rBar * lamDelta) =
      ((1 - lam) * rBar * Real.sqrt (2 * lamDelta) - lam * Real.sqrt VBar) ^ 2 /
        (2 * lam * (1 - lam) * rBar) := by
  rw [ebDeficit_def]
  set sV : ℝ := Real.sqrt VBar
  set s2L : ℝ := Real.sqrt (2 * lamDelta)
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have hsV_sq : sV ^ 2 = VBar := Real.sq_sqrt hV.le
  have hs2L_sq : s2L ^ 2 = 2 * lamDelta := Real.sq_sqrt (by positivity)
  have hprod_sqrt : Real.sqrt (2 * VBar * lamDelta) = sV * s2L := by
    rw [show 2 * VBar * lamDelta = VBar * (2 * lamDelta) by ring, Real.sqrt_mul hV.le]
  rw [hprod_sqrt]
  have hden : 2 * lam * (1 - lam) * rBar ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hlam0.ne') h1m.ne') hr.ne'
  have hlamDelta_eq : lamDelta = s2L ^ 2 / 2 := by linarith [hs2L_sq]
  field_simp [hr.ne', hlam0.ne', h1m.ne', hden]
  rw [← hsV_sq, hlamDelta_eq]
  ring

/-- **Global minimality of `ebOptimalLam`** (`rem:eb`, `eq:eb-tuned`): for `rBar > 0`,
`lamDelta > 0`, `VBar > 0`, and every `lam ∈ (0, 1)`,
`√(2 * VBar * lamDelta) + rBar * lamDelta ≤ ebDeficit rBar lamDelta VBar lam`. -/
theorem ebDeficit_min {rBar lamDelta VBar lam : ℝ} (hr : 0 < rBar) (hL : 0 < lamDelta)
    (hV : 0 < VBar) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (2 * VBar * lamDelta) + rBar * lamDelta ≤ ebDeficit rBar lamDelta VBar lam := by
  have hlam0 : 0 < lam := hlam.1
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hdiff := ebDeficit_sub_min_eq_sq hr hL hV hlam0 hlam.2
  have hden : 0 < 2 * lam * (1 - lam) * rBar :=
    mul_pos (mul_pos (mul_pos zero_lt_two hlam0) h1m) hr
  have hnn : 0 ≤ ((1 - lam) * rBar * Real.sqrt (2 * lamDelta) - lam * Real.sqrt VBar) ^ 2 /
      (2 * lam * (1 - lam) * rBar) := div_nonneg (sq_nonneg _) hden.le
  linarith

/-- **Strict uniqueness of the minimizer `ebOptimalLam`** (`rem:eb`, `eq:eb-tuned`,
`app:observable`): for `lam ∈ (0, 1)` with `lam ≠ ebOptimalLam rBar lamDelta VBar`,
`√(2 * VBar * lamDelta) + rBar * lamDelta < ebDeficit rBar lamDelta VBar lam`. -/
theorem ebDeficit_strict_min {rBar lamDelta VBar lam : ℝ} (hr : 0 < rBar) (hL : 0 < lamDelta)
    (hV : 0 < VBar) (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hne : lam ≠ ebOptimalLam rBar lamDelta VBar) :
    Real.sqrt (2 * VBar * lamDelta) + rBar * lamDelta < ebDeficit rBar lamDelta VBar lam := by
  have hlam0 : 0 < lam := hlam.1
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam.2
  have hdiff := ebDeficit_sub_min_eq_sq hr hL hV hlam0 hlam.2
  have hden : 0 < 2 * lam * (1 - lam) * rBar :=
    mul_pos (mul_pos (mul_pos zero_lt_two hlam0) h1m) hr
  have hnum_ne : (1 - lam) * rBar * Real.sqrt (2 * lamDelta) - lam * Real.sqrt VBar ≠ 0 := by
    intro hzero
    apply hne
    rw [ebOptimalLam_def]
    have hsV : 0 < Real.sqrt VBar := Real.sqrt_pos.mpr hV
    have hs2L : 0 < Real.sqrt (2 * lamDelta) := Real.sqrt_pos.mpr (by positivity)
    have hd : 0 < Real.sqrt VBar + rBar * Real.sqrt (2 * lamDelta) := by positivity
    rw [eq_div_iff hd.ne']
    linarith
  have hpos : 0 < ((1 - lam) * rBar * Real.sqrt (2 * lamDelta) - lam * Real.sqrt VBar) ^ 2 /
      (2 * lam * (1 - lam) * rBar) := div_pos (sq_pos_of_ne_zero hnum_ne) hden
  linarith

end TuningIdentity

/-! ### 5. Predictable plug-in time-uniform floor (`rem:eb-lil`, `eq:eb-pred`) -/

section PredictablePlugIn

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Predictable plug-in empirical-Bernstein floor** (`rem:eb-lil`, `eq:eb-pred`):
under `IsDriftCertificate` and `IsCeilingHyp`, for any predictable sequence `lam : ℕ → Ω → ℝ`
satisfying `0 ≤ lam n ω < 1` everywhere and any `δ > 0`, with `P₁`-probability at least
`1 - δ`, simultaneously for all `t : ℕ`,
`∑_{k < t} lam_k L_k > ∑_{k < t} lam_k c_k - rBar * log(1/δ)`
`- (1 / rBar) ∑_{k < t} ψ_E(lam_k) (c_k - L_k)²`. -/
theorem empiricalBernstein_predictable_floor {E : ℕ → Ω → ℝ≥0∞} {c : ℕ → Ω → ℝ} {rBar : ℝ}
    {lam : ℕ → Ω → ℝ} {ℱ : Filtration ℕ mΩ} {P₁ : Measure Ω} [IsProbabilityMeasure P₁]
    (hE : ∀ n : ℕ, Measurable[ℱ (n + 1)] (E n))
    (hc : IsDriftCertificate E c ℱ P₁) (hceil : IsCeilingHyp E c rBar ℱ P₁)
    (hlam_meas : ∀ n : ℕ, Measurable[ℱ n] (lam n))
    (hlam_mem : ∀ n : ℕ, ∀ ω : Ω, 0 ≤ lam n ω ∧ lam n ω < 1)
    {δ : ℝ} (hδ0 : 0 < δ) :
    1 - δ ≤ P₁.real {ω | ∀ t : ℕ,
      (∑ k ∈ Finset.range t, lam k ω * c k ω) - rBar * Real.log (1 / δ) -
          (1 / rBar) * ∑ k ∈ Finset.range t,
            fanCumulant (lam k ω) * (c k ω - logIncrementReal E k ω) ^ 2 <
        ∑ k ∈ Finset.range t, lam k ω * logIncrementReal E k ω} := by
  have hr : 0 < rBar := hceil.rBar_pos
  have htsm := isTestSupermartingale_ebSupermartingale hE hc hceil hlam_meas hlam_mem
  set Bad : Set Ω := {ω | ∃ t : ℕ, 1 / δ ≤ ebSupermartingale E c rBar lam t ω}
  have hville : P₁.real Bad ≤ δ :=
    htsm.supermartingale.measureReal_exists_one_div_le_le htsm.ae_nonneg htsm.integral_zero_le_one
      hδ0
  have hBad_meas : MeasurableSet Bad := by
    have hEq : Bad = ⋃ t : ℕ, {ω | 1 / δ ≤ ebSupermartingale E c rBar lam t ω} := by
      ext ω; simp [Bad]
    rw [hEq]
    refine MeasurableSet.iUnion fun t ↦ measurableSet_le measurable_const ?_
    exact (measurable_ebSupermartingale hE hc.measurable_pred hlam_meas t).mono (ℱ.le t) le_rfl
  set Good : Set Ω := {ω | ∀ t : ℕ,
    (∑ k ∈ Finset.range t, lam k ω * c k ω) - rBar * Real.log (1 / δ) -
        (1 / rBar) * ∑ k ∈ Finset.range t,
          fanCumulant (lam k ω) * (c k ω - logIncrementReal E k ω) ^ 2 <
      ∑ k ∈ Finset.range t, lam k ω * logIncrementReal E k ω}
  have hsub : Badᶜ ⊆ Good := by
    intro ω hnotBad t
    have hlt_exp : ebSupermartingale E c rBar lam t ω < 1 / δ := by
      by_contra hge
      exact hnotBad ⟨t, not_lt.mp hge⟩
    rw [ebSupermartingale_eq_exp_sum] at hlt_exp
    have hlog_lt : ∑ k ∈ Finset.range t,
        (lam k ω * ((c k ω - logIncrementReal E k ω) / rBar) -
          fanCumulant (lam k ω) * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2) <
        Real.log (1 / δ) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hlt_exp
    have hmul_lt := mul_lt_mul_of_pos_left hlog_lt hr
    have hlhs : rBar * ∑ k ∈ Finset.range t,
        (lam k ω * ((c k ω - logIncrementReal E k ω) / rBar) -
          fanCumulant (lam k ω) * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2) =
        (∑ k ∈ Finset.range t, lam k ω * c k ω) -
          (∑ k ∈ Finset.range t, lam k ω * logIncrementReal E k ω) -
          (1 / rBar) * ∑ k ∈ Finset.range t,
            fanCumulant (lam k ω) * (c k ω - logIncrementReal E k ω) ^ 2 := by
      rw [Finset.sum_sub_distrib, mul_sub]
      have h1 : rBar * ∑ k ∈ Finset.range t,
          lam k ω * ((c k ω - logIncrementReal E k ω) / rBar) =
          (∑ k ∈ Finset.range t, lam k ω * c k ω) -
            ∑ k ∈ Finset.range t, lam k ω * logIncrementReal E k ω := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hr.ne']
      have h2 : rBar * ∑ k ∈ Finset.range t,
          fanCumulant (lam k ω) * ((c k ω - logIncrementReal E k ω) / rBar) ^ 2 =
          (1 / rBar) * ∑ k ∈ Finset.range t,
            fanCumulant (lam k ω) * (c k ω - logIncrementReal E k ω) ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hr.ne']
      rw [h1, h2]
    linarith
  exact (probReal_compl_ge_one_sub hBad_meas hville).trans
    (ENNReal.toReal_mono (measure_ne_top P₁ Good) (measure_mono hsub))

end PredictablePlugIn

end Papers.arxiv_2609_27766
