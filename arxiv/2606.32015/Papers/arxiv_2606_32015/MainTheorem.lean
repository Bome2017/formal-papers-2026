module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Dylan King, Clayton Mizgerd,
   "The online monotone array completion problem", arXiv:2606.32015 (v1),
   https://arxiv.org/abs/2606.32015. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_32015.LowerBound
public import Papers.arxiv_2606_32015.UpperBound
public import Papers.arxiv_2606_32015.WithReplacement

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Online Monotone Array Completion: Main Asymptotic Theorem and Model Separation

Synthesis of the lower-bound, without-replacement upper-bound, coupon-collector, and
with-replacement upper-bound modules into the main first-order asymptotic theorem for the
without-replacement optimal expected completion time $v_n = (1 / 2 + o(1)) n \log n$, uniform
bounds over arbitrary adaptive randomized strategy sequences, explicit deterministic attaining
strategy sequences, high-probability polynomial concentration, and asymptotic separation
$v_n^{\mathrm{rep}} = o(v_n)$ between the with-replacement and without-replacement models under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_32015.eventually_optimalValue_sandwich`,
  `Papers.arxiv_2606_32015.eventually_toReal_optimalValue_sandwich`,
  `Papers.arxiv_2606_32015.tendsto_optimalValue_div`,
  `Papers.arxiv_2606_32015.optimalValue_sub_isLittleO`: first-order asymptotic limit
  $v_n / (n \log n) \to 1 / 2$ and additive little-$o$ expansion
  $v_n - \frac{1}{2} n \log n = o(n \log n)$.
- `Papers.arxiv_2606_32015.tendsto_expectedTime_upperStrategy_div`,
  `Papers.arxiv_2606_32015.expectedTime_upperStrategy_sub_isLittleO`: exact first-order
  optimality of the explicit deterministic strategy sequence $\widehat{S}^{(n)} = S^{(n)}$.
- `Papers.arxiv_2606_32015.main_theorem_strategy_lower`,
  `Papers.arxiv_2606_32015.main_theorem_strategy_upper`,
  `Papers.arxiv_2606_32015.main_theorem`: complete formalization of the main theorem of the
  paper.
- `Papers.arxiv_2606_32015.main_polynomial_tail_bounds`: combined polynomial lower and upper
  tail bounds corresponding to the remark following .
- `Papers.arxiv_2606_32015.optimalRepValue_lt_top`,
  `Papers.arxiv_2606_32015.natCast_le_toReal_optimalRepValue`,
  `Papers.arxiv_2606_32015.tendsto_optimalRepValue_div_optimalValue`,
  `Papers.arxiv_2606_32015.optimalRepValue_isLittleO_optimalValue`,
  `Papers.arxiv_2606_32015.eventually_optimalRepValue_lt_optimalValue`: finiteness, elementary
  bounds, and asymptotic separation $v_n^{\mathrm{rep}} = o(v_n)$ between the with-replacement
  and without-replacement games.
- `Papers.arxiv_2606_32015.nonvacuity_game_instances`: concrete non-degenerate joint
  satisfiability and intended-domain verification across finite and asymptotic regimes.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.32015v1`, Section 1 and
Section 1.1, lines 206–262):

- Main Theorem: `tendsto_optimalValue_div`, `optimalValue_sub_isLittleO`,
  `main_theorem_strategy_lower`, `main_theorem_strategy_upper`, `main_theorem`.
- Polynomial tail-bound remark (lines 223–226): `main_polynomial_tail_bounds`.
- Separation of with-replacement and without-replacement models (,
  lines 238–262): `optimalRepValue_lt_top`, `natCast_le_toReal_optimalRepValue`,
  `tendsto_optimalRepValue_div_optimalValue`, `optimalRepValue_isLittleO_optimalValue`,
  `eventually_optimalRepValue_lt_optimalValue`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2606_32015

/-! ### Optimal Without-Replacement Value Asymptotics -/

/-- Eventual sandwich bounds for the optimal expected completion time $v_n$ in
$\mathbb{R}_{\ge 0}^\infty$: for every $\varepsilon > 0$ and all sufficiently large $n$,
$(1 / 2 - \varepsilon) n \log n \le v_n \le (1 / 2 + \varepsilon) n \log n$. -/
theorem eventually_optimalValue_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((1 / 2 - ε) * (n : ℝ) * Real.log (n : ℝ)) ≤ optimalValue n ∧
        optimalValue n ≤ ENNReal.ofReal ((1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ)) := by
  filter_upwards [lower_bound_asymptotic.1 ε hε, upper_bound_asymptotic.1 ε hε] with n hlo hup
  exact ⟨le_iInf hlo, (optimalValue_le (upperStrategy n).toStrategy).trans hup⟩

/-- Real-valued eventual sandwich bounds for $v_n$: for every $\varepsilon > 0$ and all
sufficiently large $n$,
$(1 / 2 - \varepsilon) n \log n \le v_n \le (1 / 2 + \varepsilon) n \log n$. -/
theorem eventually_toReal_optimalValue_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 2 - ε) * (n : ℝ) * Real.log (n : ℝ) ≤ (optimalValue n).toReal ∧
        (optimalValue n).toReal ≤ (1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ) := by
  filter_upwards [eventually_optimalValue_sandwich hε, eventually_ge_atTop (1 : ℕ)] with
    n ⟨hlo, hup⟩ hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hfin : optimalValue n ≠ ⊤ := (optimalValue_lt_top n).ne
  refine ⟨?_, ?_⟩
  · by_cases hpos : 0 ≤ (1 / 2 - ε) * (n : ℝ) * Real.log (n : ℝ)
    · have h := ENNReal.toReal_mono hfin hlo
      rwa [ENNReal.toReal_ofReal hpos] at h
    · exact (le_of_lt (not_le.mp hpos)).trans ENNReal.toReal_nonneg
  · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rwa [ENNReal.toReal_ofReal (by positivity)] at h

/-- First-order asymptotic limit for the optimal without-replacement completion time:
$\lim_{n \to \infty} \frac{v_n}{n \log n} = \frac{1}{2}$. -/
theorem tendsto_optimalValue_div :
    Tendsto (fun n : ℕ ↦ (optimalValue n).toReal / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_toReal_optimalValue_sandwich (half_pos hε),
    eventually_ge_atTop (2 : ℕ)] with n ⟨hlo, hup⟩ hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
  have hdiv_lo : 1 / 2 - ε / 2 ≤ (optimalValue n).toReal / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hden_pos]; linarith
  have hdiv_hi : (optimalValue n).toReal / ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 / 2 + ε / 2 := by
    rw [div_le_iff₀ hden_pos]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Little-$o$ asymptotic expansion for the optimal without-replacement completion time:
$v_n - \frac{1}{2} n \log n = o(n \log n)$ as $n \to \infty$. -/
theorem optimalValue_sub_isLittleO :
    (fun n : ℕ ↦ (optimalValue n).toReal - (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub : Tendsto
        (fun n : ℕ ↦ (optimalValue n).toReal / ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2)
        atTop (𝓝 0) := by
      simpa using tendsto_optimalValue_div.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    refine hsub.congr' (eventually_ge_atTop (2 : ℕ) |>.mono fun n hn2 ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    dsimp only
    field_simp [hn_pos.ne', hlog_pos.ne']
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2 hzero
    exact absurd hzero
      (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn2))).ne'

/-! ### Asymptotics of Strategy Sequences and Main Theorem -/

/-- Uniform asymptotic lower bound for every sequence $S^{(n)}$ of possibly randomized adaptive
without-replacement strategies: for every $\varepsilon > 0$, eventually
$T_{S^{(n)}}(n) \ge (1 / 2 - \varepsilon) n \log n$, and there exists a strategy-independent
sequence $e_n = o(n \log n)$ such that $T_{S^{(n)}}(n) \ge \frac{1}{2} n \log n + e_n$ for all
$n \ge 1$. -/
theorem main_theorem_strategy_lower :
    (∀ (S : ∀ n : ℕ, Strategy n) {ε : ℝ}, 0 < ε →
      ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((1 / 2 - ε) * (n : ℝ) * Real.log (n : ℝ)) ≤ expectedTime (S n)) ∧
    (∃ err : ℕ → ℝ,
      (err =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ (S : ∀ n : ℕ, Strategy n) (n : ℕ), 1 ≤ n →
        ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + err n) ≤
          expectedTime (S n)) := by
  obtain ⟨heps, err, herr_o, herr_le⟩ := lower_bound_asymptotic
  exact ⟨fun S {ε} hε ↦ (heps ε hε).mono fun n hn ↦ hn (S n),
    ⟨err, herr_o, fun S n hn ↦ herr_le n hn (S n)⟩⟩

/-- First-order asymptotic limit for the explicit deterministic without-replacement strategy
sequence $\widehat{S}^{(n)} = \mathrm{upperStrategy}\ n$:
$\lim_{n \to \infty} \frac{T_{\widehat{S}^{(n)}}(n)}{n \log n} = \frac{1}{2}$. -/
theorem tendsto_expectedTime_upperStrategy_div :
    Tendsto
      (fun n : ℕ ↦
        (expectedTime (upperStrategy n).toStrategy).toReal / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [lower_bound_asymptotic.1 (ε / 2) (half_pos hε),
    upper_bound_asymptotic.1 (ε / 2) (half_pos hε), eventually_ge_atTop (2 : ℕ)] with
    n hlo hup hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
  have hfin : expectedTime (upperStrategy n).toStrategy ≠ ⊤ :=
    (expectedTime_upperStrategy_lt_top n).ne
  have hreal_lo :
      (1 / 2 - ε / 2) * (n : ℝ) * Real.log (n : ℝ) ≤
        (expectedTime (upperStrategy n).toStrategy).toReal := by
    by_cases hpos : 0 ≤ (1 / 2 - ε / 2) * (n : ℝ) * Real.log (n : ℝ)
    · have h := ENNReal.toReal_mono hfin (hlo (upperStrategy n).toStrategy)
      rwa [ENNReal.toReal_ofReal hpos] at h
    · exact (le_of_lt (not_le.mp hpos)).trans ENNReal.toReal_nonneg
  have hreal_hi :
      (expectedTime (upperStrategy n).toStrategy).toReal ≤
        (1 / 2 + ε / 2) * (n : ℝ) * Real.log (n : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hdiv_lo :
      1 / 2 - ε / 2 ≤
        (expectedTime (upperStrategy n).toStrategy).toReal / ((n : ℝ) * Real.log (n : ℝ)) := by
    rw [le_div_iff₀ hden_pos]; linarith
  have hdiv_hi :
      (expectedTime (upperStrategy n).toStrategy).toReal / ((n : ℝ) * Real.log (n : ℝ)) ≤
        1 / 2 + ε / 2 := by
    rw [div_le_iff₀ hden_pos]; linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Little-$o$ asymptotic expansion for the explicit deterministic strategy sequence
$\widehat{S}^{(n)} = \mathrm{upperStrategy}\ n$:
$T_{\widehat{S}^{(n)}}(n) - \frac{1}{2} n \log n = o(n \log n)$ as $n \to \infty$. -/
theorem expectedTime_upperStrategy_sub_isLittleO :
    (fun n : ℕ ↦
      (expectedTime (upperStrategy n).toStrategy).toReal -
        (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hsub : Tendsto
        (fun n : ℕ ↦
          (expectedTime (upperStrategy n).toStrategy).toReal /
            ((n : ℝ) * Real.log (n : ℝ)) - 1 / 2)
        atTop (𝓝 0) := by
      simpa using tendsto_expectedTime_upperStrategy_div.sub (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    refine hsub.congr' (eventually_ge_atTop (2 : ℕ) |>.mono fun n hn2 ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    dsimp only
    field_simp [hn_pos.ne', hlog_pos.ne']
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2 hzero
    exact absurd hzero
      (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hn2))).ne'

/-- Explicit deterministic strategy sequence $\widehat{S}^{(n)} = \mathrm{upperStrategy}\ n$
attaining the $(1 / 2 + o(1)) n \log n$ upper bound in expectation while executing legal moves on
every sample sequence. -/
theorem main_theorem_strategy_upper :
    (∀ n t : ℕ, ∀ seq : ℕ → ℝ,
      (stateSeq (upperStrategy n).toStrategy t () seq).IsLegalMove (seq t)
        ((upperStrategy n).decide t (prefixHist t seq) (seq t))) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop,
      expectedTime (upperStrategy n).toStrategy ≤
        ENNReal.ofReal ((1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ))) ∧
    (∃ err : ℕ → ℝ,
      (err =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ n : ℕ,
        expectedTime (upperStrategy n).toStrategy ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + err n)) :=
  ⟨upperStrategy_isLegalMove, fun {ε} hε ↦ upper_bound_asymptotic.1 ε hε,
    upper_bound_asymptotic.2⟩

/-- Main asymptotic theorem for the without-replacement online monotone array completion problem:
1. $v_n = (\frac{1}{2} + o(1)) n \log n$, equivalently
   $(v_n - \frac{1}{2} n \log n) = o(n \log n)$ and $\frac{v_n}{n \log n} \to \frac{1}{2}$.
2. Every sequence $S^{(n)}$ of possibly randomized adaptive strategies satisfies
   $T_{S^{(n)}}(n) \ge (\frac{1}{2} - o(1)) n \log n$.
3. The explicit deterministic strategy sequence $\widehat{S}^{(n)} = \mathrm{upperStrategy}\ n$
   satisfies $T_{\widehat{S}^{(n)}}(n) \le (\frac{1}{2} + o(1)) n \log n$. -/
theorem main_theorem :
    ((fun n : ℕ ↦ (optimalValue n).toReal - (1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (optimalValue n).toReal / ((n : ℝ) * Real.log (n : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) ∧
    (∃ errLo : ℕ → ℝ,
      (errLo =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ (S : ∀ n : ℕ, Strategy n) (n : ℕ), 1 ≤ n →
        ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + errLo n) ≤
          expectedTime (S n)) ∧
    (∃ errHi : ℕ → ℝ,
      (errHi =o[atTop] fun n : ℕ ↦ (n : ℝ) * Real.log (n : ℝ)) ∧
      ∀ n : ℕ,
        expectedTime (upperStrategy n).toStrategy ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + errHi n)) :=
  ⟨optimalValue_sub_isLittleO, tendsto_optimalValue_div, main_theorem_strategy_lower.2,
    upper_bound_asymptotic.2⟩

/-- Polynomial lower and upper tail bounds around $\frac{1}{2} n \log n$:
- For every $\varepsilon \in (0, 1 / 2)$, eventually for all adaptive randomized strategies $S$,
  $\mathbb{P}(\tau_S \le (1 / 2 - \varepsilon) n \log n) \le n^{-2 \varepsilon^2}$.
- For every $\varepsilon > 0$, eventually for the explicit deterministic strategy
  $\widehat{S}^{(n)} = \mathrm{upperStrategy}\ n$,
  $\mathbb{P}(\tau_{\widehat{S}^{(n)}} > (1 / 2 + \varepsilon) n \log n) \le n^{-\varepsilon}$. -/
theorem main_polynomial_tail_bounds :
    (∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S : Strategy n,
        (S.ν.prod sampleLaw).real
            {z | (completionTime S z : ℝ≥0∞) ≤
              ENNReal.ofReal ((1 / 2 - ε) * (n : ℝ) * Real.log (n : ℝ))} ≤
          (n : ℝ) ^ (-2 * ε ^ 2)) ∧
    (∀ {ε : ℝ}, 0 < ε →
      ∃ n₀ : ℕ, ∀ n ≥ n₀,
        let S := (upperStrategy n).toStrategy
        (S.ν.prod sampleLaw).real
            {z : S.Υ × (ℕ → ℝ) |
              ENNReal.ofReal ((1 / 2 + ε) * (n : ℝ) * Real.log (n : ℝ)) <
                (completionTime S z : ℝ≥0∞)} ≤
          (n : ℝ) ^ (-ε)) :=
  ⟨hp_lower_bound, hp_upper_bound_prod⟩

/-! ### With-Replacement Finiteness, Elementary Bounds, and Model Separation -/

/-- Every without-replacement deterministic coupon-collector strategy is also a valid
with-replacement strategy with the same expected completion time, hence
$v_n^{\mathrm{rep}} < \infty$ for every $n \in \mathbb{N}$. -/
theorem optimalRepValue_lt_top (n : ℕ) : optimalRepValue n < ⊤ := by
  let D : DetRepStrategy n :=
    { decide := (couponCollectorStrategy n).decide
      measurable_decide := (couponCollectorStrategy n).measurable_decide }
  have hstate : ∀ t seq,
      repStateSeq D.toStrategy t () seq =
        stateSeq (couponCollectorStrategy n).toStrategy t () seq := by
    intro t seq
    induction t with
    | zero =>
      rw [repStateSeq_zero D.toStrategy () seq,
        stateSeq_zero (couponCollectorStrategy n).toStrategy () seq]
    | succ t ih =>
      rw [repStateSeq_succ D.toStrategy t () seq,
        stateSeq_succ (couponCollectorStrategy n).toStrategy t () seq]
      have hleg := isLegalMove_couponCollectorStrategy n t seq
      change (repStateSeq D.toStrategy t () seq).applyRepMove (seq t)
          ((couponCollectorStrategy n).decide t (prefixHist t seq) (seq t)) =
        (stateSeq (couponCollectorStrategy n).toStrategy t () seq).applyMove (seq t)
          ((couponCollectorStrategy n).decide t (prefixHist t seq) (seq t))
      rw [ih]
      cases hm : (couponCollectorStrategy n).decide t (prefixHist t seq) (seq t) with
      | discard => rw [PartialArray.applyRepMove_discard, PartialArray.applyMove_discard]
      | place pos =>
        rw [hm, PartialArray.isLegalMove_place] at hleg
        rw [PartialArray.applyRepMove_of_legal hleg.2,
          PartialArray.applyMove_of_legal hleg.1 hleg.2]
  have hcomp : ∀ seq,
      repCompletionTime D.toStrategy ((), seq) =
        completionTime (couponCollectorStrategy n).toStrategy ((), seq) := fun seq ↦ by
    simp only [repCompletionTime_def, completionTime_def, hstate]
  have hexp : repExpectedTime D.toStrategy =
      expectedTime (couponCollectorStrategy n).toStrategy := by
    rw [repExpectedTime_toStrategy, expectedTime_toStrategy]
    simp_rw [hcomp]
  exact (optimalRepValue_le D.toStrategy).trans_lt
    (hexp.trans_lt ((expectedTime_couponCollectorStrategy n).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top ENNReal.ofReal_lt_top)))

/-- Real-valued elementary lower bound $n \le v_n^{\mathrm{rep}}$ for all $n \in \mathbb{N}$. -/
theorem natCast_le_toReal_optimalRepValue (n : ℕ) :
    (n : ℝ) ≤ (optimalRepValue n).toReal := by
  have h := ENNReal.toReal_mono (optimalRepValue_lt_top n).ne (natCast_le_optimalRepValue n)
  simpa only [ENNReal.toReal_natCast] using h

/-- Asymptotic ratio limit $\lim_{n \to \infty} \frac{v_n^{\mathrm{rep}}}{v_n} = 0$, proving
that the with-replacement game is strictly faster in order of magnitude than the
without-replacement game. -/
theorem tendsto_optimalRepValue_div_optimalValue :
    Tendsto (fun n : ℕ ↦ (optimalRepValue n).toReal / (optimalValue n).toReal)
      atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hev_rep⟩ := eventually_optimalRepValue_le
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    (tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop ((max 0 B) ^ 2)).mono fun _ hx ↦
      (le_max_right 0 B).trans
        ((Real.sqrt_sq (le_max_left 0 B)).symm.trans_le (Real.sqrt_le_sqrt hx))).comp hlog
  have hbound_zero : Tendsto (fun n : ℕ ↦ (4 * C) / Real.sqrt (Real.log (n : ℝ)))
      atTop (𝓝 0) := (tendsto_const_nhds (x := 4 * C)).div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
    (Filter.Eventually.of_forall fun _ ↦ div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
  filter_upwards [hev_rep, eventually_toReal_optimalValue_sandwich (ε := (1 / 4 : ℝ)) (by norm_num),
    eventually_ge_atTop (2 : ℕ)] with n hrep ⟨hlo, _⟩ hn2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hsqrt_pos : 0 < Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_pos.mpr hlog_pos
  have hlo' : (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (optimalValue n).toReal := by linarith
  have hv_pos : 0 < (optimalValue n).toReal :=
    lt_of_lt_of_le (by positivity) hlo'
  have hrep_real : (optimalRepValue n).toReal ≤ C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrep
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hsq : (Real.sqrt (Real.log (n : ℝ))) ^ 2 = Real.log (n : ℝ) := Real.sq_sqrt hlog_pos.le
  calc (optimalRepValue n).toReal / (optimalValue n).toReal
      ≤ (C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) /
          ((1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) :=
        div_le_div₀ (by positivity) hrep_real (by positivity) hlo'
    _ = (C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ))) /
          ((1 / 4 : ℝ) * (n : ℝ) * (Real.sqrt (Real.log (n : ℝ))) ^ 2) := by rw [hsq]
    _ = (4 * C) / Real.sqrt (Real.log (n : ℝ)) := by
        field_simp [hn_pos.ne', hsqrt_pos.ne']

/-- Asymptotic separation $v_n^{\mathrm{rep}} = o(v_n)$ as $n \to \infty$. -/
theorem optimalRepValue_isLittleO_optimalValue :
    (fun n : ℕ ↦ (optimalRepValue n).toReal) =o[atTop]
      fun n : ℕ ↦ (optimalValue n).toReal := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact tendsto_optimalRepValue_div_optimalValue
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1 hzero
    have hge : (1 : ℝ) ≤ (optimalValue n).toReal :=
      (Nat.one_le_cast.mpr hn1).trans (natCast_le_toReal_optimalValue n)
    linarith

/-- Eventual strict separation $v_n^{\mathrm{rep}} < v_n$ in $\mathbb{R}_{\ge 0}^\infty$ for all
sufficiently large $n$. -/
theorem eventually_optimalRepValue_lt_optimalValue :
    ∀ᶠ n : ℕ in atTop, optimalRepValue n < optimalValue n := by
  have hev := tendsto_optimalRepValue_div_optimalValue.eventually
    (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with n hlt hn1
  have hv_pos : 0 < (optimalValue n).toReal :=
    lt_of_lt_of_le zero_lt_one ((Nat.one_le_cast.mpr hn1).trans (natCast_le_toReal_optimalValue n))
  have hreal_lt : (optimalRepValue n).toReal < (optimalValue n).toReal :=
    (div_lt_one hv_pos).mp hlt
  rw [← ENNReal.ofReal_toReal (optimalRepValue_lt_top n).ne,
    ← ENNReal.ofReal_toReal (optimalValue_lt_top n).ne]
  exact (ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr hreal_lt

/-! ### Joint Intended-Domain Non-Vacuity Verification -/

/-- Concrete intended-domain non-vacuity and joint-satisfiability check:
1. For a concrete nontrivial array size ($n = 4, b = 2$), the balanced block condition $b^2 \le 4$
   holds, `blockStrategy 4 2` and `upperStrategy 4` have finite positive expected completion times
   bounded below by $4$, the coupon-collector exact formula yields
   $T_{\mathrm{CC}}(4) = 4 H_4 = \frac{25}{3}$, and $4 \le v_4^{\mathrm{rep}} < \infty$.
2. Globally, there exists $N \ge 4$ such that for all $n \ge N$, the optimal without-replacement
   value satisfies $\frac{1}{3} n \log n \le v_n \le \frac{2}{3} n \log n$, the explicit
   with-replacement strategy satisfies $\mathbb{E}[\tau_{S_{\mathrm{rep}}^{(n)}}] < \infty$, and
   strict separation $n \le v_n^{\mathrm{rep}} < v_n < \infty$ holds simultaneously. -/
theorem nonvacuity_game_instances :
    ((4 : ℝ) ≤ (optimalValue 4).toReal ∧
      (optimalValue 4).toReal ≤ (4 : ℝ) * (harmonic 4 : ℝ) ∧
      (expectedTime (couponCollectorStrategy 4).toStrategy).toReal = 25 / 3 ∧
      expectedTime (blockStrategy 4 2).toStrategy < ⊤ ∧
      expectedTime (upperStrategy 4).toStrategy < ⊤ ∧
      optimalRepValue 4 < ⊤) ∧
    (∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      (1 / 3 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ (optimalValue n).toReal ∧
      (optimalValue n).toReal ≤ (2 / 3 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ∧
      repExpectedTime (repUpperStrategy n).toStrategy < ⊤ ∧
      (n : ℝ) ≤ (optimalRepValue n).toReal ∧
      optimalRepValue n < optimalValue n ∧
      optimalValue n < ⊤) := by
  refine ⟨⟨?_, toReal_optimalValue_le_mul_harmonic 4, ?_,
    expectedTime_blockStrategy_lt_top (by norm_num) (by norm_num),
    expectedTime_upperStrategy_lt_top 4, optimalRepValue_lt_top 4⟩, ?_⟩
  · simpa using natCast_le_toReal_optimalValue 4
  · rw [toReal_expectedTime_couponCollectorStrategy 4]
    have h4 : harmonic 4 = (25 / 12 : ℚ) := by norm_num [harmonic, Finset.sum_range_succ]
    rw [h4]
    norm_num
  · obtain ⟨C, _, hev_rep⟩ := eventually_repExpectedTime_repUpperStrategy_le
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_toReal_optimalValue_sandwich (ε := (1 / 6 : ℝ)) (by norm_num)).and
        (hev_rep.and
          (eventually_optimalRepValue_lt_optimalValue.and (eventually_ge_atTop (4 : ℕ)))))
    refine ⟨max N 4, le_max_right N 4, fun n hn ↦ ?_⟩
    obtain ⟨⟨hlo, hup⟩, hrep_le, hsep, _⟩ := hN n ((le_max_left N 4).trans hn)
    exact ⟨by linarith, by linarith, hrep_le.trans_lt ENNReal.ofReal_lt_top,
      natCast_le_toReal_optimalRepValue n, hsep, optimalValue_lt_top n⟩

end Papers.arxiv_2606_32015
