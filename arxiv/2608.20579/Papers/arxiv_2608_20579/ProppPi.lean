module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Estimating Many Constants With a Coin", arXiv:2608.20579, https://arxiv.org/abs/2608.20579.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_20579.FirstPassage

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-!
# Jim Propp's Fair-Coin Estimation of $\pi / 4$ and Multi-Round Strong Law

This module formalizes under standard Lean axioms the fair-coin first-passage experiment of
Jim Propp as presented in the opening two sections of Shalosh B. Ekhad and Doron Zeilberger,
*Estimating Many Constants With a Coin* (`arXiv:2608.20579`), together with the multi-round Monte
Carlo convergence theorem and the exact analysis of both the central-binomial Maple summation and
the complementary tails-to-tosses Catalan series.

In each round of Propp's protocol, a fair coin (`fairCoin = 1 / 2`) is tossed repeatedly until the
cumulative number of Heads strictly exceeds the cumulative number of Tails (`firstPassageTime 0`),
at which point the stopped Heads-to-tosses fraction (`stoppedWinRate 0`) is recorded:

1. **Fair-coin stopping distribution and early-exit fibers**: under `coinWalkLaw fairCoin`, the
   walk terminates almost surely (`ae_fairCoin_firstPassageTime_ne_top`), hits `+1` at step
   `2 * k + 1` with probability `catalan k * (1 / 2) ^ (2 * k + 1)`, exits at `1` toss with
   probability `1 / 2` recording `1`, and exits at `3` tosses with probability `1 / 8` recording
   `2 / 3`.
2. **Maple central-binomial series and $\pi / 4$ expectation**: the summand
   `proppMapleTerm k = (1 / (2 * k + 1)) * (1 / 2) ^ (2 * k + 1) * (2 * k)! / (k!) ^ 2` equals
   `catalan k * (1 / 2) ^ (2 * k + 1) * ((k + 1) / (2 * k + 1))` via
   `(2 * k)! / (k!) ^ 2 = (k + 1) * catalan k`, sums to `π / 4`, and matches the Bochner integral
   `∫ ω, stoppedWinRate 0 ω ∂ coinWalkLaw fairCoin`.
3. **Strong law of large numbers for multi-round averaging**: for any sequence of pairwise
   independent random variables identically distributed with `stoppedWinRate 0` under
   `coinWalkLaw fairCoin` — and concretely on the canonical infinite-round product space
   `Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw fairCoin)` over `ℕ → ℕ → ℤ` — the `N`-round
   empirical average converges almost surely (and in $\mathcal{L}^p$ for `1 ≤ p < ∞`) to `π / 4`.
4. **Tails-to-tosses series and pathwise complementarity**: the series with summand
   `proppLiteralTerm k = catalan k * (1 / 2) ^ (2 * k + 1) * (k / (2 * k + 1))` satisfies
   `proppMapleTerm k + proppLiteralTerm k = catalan k * (1 / 2) ^ (2 * k + 1)`, sums to
   `1 - π / 4 ≠ π / 4`, and equals the fair-coin expectation of the complementary stopped
   tails-to-tosses fraction `stoppedTailsRate 0`.

## Main declarations

- `Papers.arxiv_2608_20579.fairCoin`,
  `Papers.arxiv_2608_20579.coinWalkLaw_real_fairCoin_firstPassageTime`,
  `Papers.arxiv_2608_20579.ae_fairCoin_firstPassageTime_ne_top`: fair-coin parameter, Catalan
  stopping-time law, and almost-sure finite termination.
- `Papers.arxiv_2608_20579.coinWalkLaw_real_fairCoin_exit_one`,
  `Papers.arxiv_2608_20579.ae_stoppedWinRate_eq_one_on_exit_one`,
  `Papers.arxiv_2608_20579.coinWalkLaw_real_fairCoin_exit_three`,
  `Papers.arxiv_2608_20579.ae_stoppedWinRate_eq_two_thirds_on_exit_three`: concrete early-exit
  probabilities and almost-sure recorded fractions at `1` and `3` tosses.
- `Papers.arxiv_2608_20579.proppMapleTerm`,
  `Papers.arxiv_2608_20579.proppMapleTerm_eq_catalan_heads_ratio`,
  `Papers.arxiv_2608_20579.tsum_proppMapleTerm`,
  `Papers.arxiv_2608_20579.integral_fairCoin_stoppedWinRate`: central-binomial Maple summand,
  Catalan heads-ratio equivalence, `π / 4` summation, and fair-coin expectation identity.
- `Papers.arxiv_2608_20579.tendsto_empirical_stoppedWinRate_fairCoin_ae`,
  `Papers.arxiv_2608_20579.tendsto_infiniteRounds_fairCoin_ae`: abstract and canonical
  product-space strong law of large numbers for Propp's multi-round Monte Carlo estimator.
- `Papers.arxiv_2608_20579.proppLiteralTerm`,
  `Papers.arxiv_2608_20579.proppMapleTerm_add_proppLiteralTerm`,
  `Papers.arxiv_2608_20579.tsum_proppLiteralTerm`,
  `Papers.arxiv_2608_20579.tsum_proppLiteralTerm_ne_pi_div_four`,
  `Papers.arxiv_2608_20579.stoppedTailsRate`: tails-to-tosses Catalan series, exact evaluation to
  `1 - π / 4`, strict separation from `π / 4`, and pathwise expectation bridge.

## Source correspondence

Source file: `propp.tex`:
- Lines 59–69 ("Jim Propp's Way of Estimating Pi by Tossing a (fair) coin"): `fairCoin`,
  `coinWalkLaw_real_fairCoin_exit_one`, `ae_stoppedWinRate_eq_one_on_exit_one`,
  `coinWalkLaw_real_fairCoin_exit_three`, `ae_stoppedWinRate_eq_two_thirds_on_exit_three`,
  `tendsto_empirical_stoppedWinRate_fairCoin_ae`, `tendsto_infiniteRounds_fairCoin_ae`.
- Lines 79–97 ("Jim Propp's original sum"): `coinWalkLaw_real_fairCoin_firstPassageTime`,
  `proppMapleTerm`, `proppMapleTerm_eq_catalan_heads_ratio`, `summable_proppMapleTerm`,
  `tsum_proppMapleTerm`, `hasSum_proppMapleTerm`, `integral_fairCoin_stoppedWinRate`,
  `integral_fairCoin_stoppedWinRate_eq_tsum_proppMapleTerm`.

## Formalization Notes

In `propp.tex` lines 88–90 (`arXiv:2608.20579v1`), on the stopping fiber with `k + 1` Heads and
`k` Tails (`2 * k + 1` total tosses), the prose writes `\frac{k}{2k+1}` rather than
`\frac{k+1}{2k+1}` in the displayed Catalan series on line 90. Because
`(2k)! / (k!)^2 = (k + 1) C_k`, the Maple summation command on line 94
(`sum(1/(2*k+1)*(1/2)**(2*k+1)*(2*k)!/k!**2,k=0..infinity)`) evaluates the intended
Heads-to-tosses series (`π / 4`), whereas the literal displayed series on line 90 evaluates the
complementary Tails-to-tosses expectation `1 - π / 4` (`tsum_proppLiteralTerm`,
`tsum_proppLiteralTerm_ne_pi_div_four`). See `README.md#formalization-notes` for details.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2608_20579

/-! ### 1. Fair-Coin Parameter and Early-Exit Sample Fibers -/

/-- The fair-coin Heads probability parameter `1 / 2 ∈ [0, 1]`. -/
noncomputable def fairCoin : unitInterval :=
  ⟨1 / 2, by norm_num⟩

/-- Definitional expansion of `fairCoin`. -/
theorem fairCoin_def : fairCoin = ⟨1 / 2, by norm_num⟩ := by
  rfl

/-- Real coercion of `fairCoin` to `1 / 2`. -/
@[simp, grind =]
theorem coe_fairCoin : (fairCoin : ℝ) = 1 / 2 := by
  rfl

/-- Complement identity `1 - fairCoin = 1 / 2` in `ℝ`. -/
theorem one_sub_coe_fairCoin : 1 - (fairCoin : ℝ) = 1 / 2 := by
  norm_num [coe_fairCoin]

/-- Factored Catalan stopping-time probability for a fair coin: hitting `+1` for the first time
after `k + 1` Heads and `k` Tails (`2 * k + 1` total tosses) has probability
`catalan k * (1 / 2) ^ k * (1 / 2) ^ (k + 1)`. -/
theorem coinWalkLaw_real_fairCoin_firstPassageTime_factored (k : ℕ) :
    (coinWalkLaw fairCoin).real
        {ω | firstPassageTime 0 ω = ((2 * k + 1 : ℕ) : WithTop ℕ)} =
      (catalan k : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) := by
  have h := coinWalkLaw_real_firstPassageTime_eq fairCoin 0 k
  rw [Nat.add_zero, ballotCatalan_zero_right, one_sub_coe_fairCoin, coe_fairCoin] at h
  exact h

/-- Exact fair-coin first-passage distribution: under `coinWalkLaw fairCoin`, the probability of
reaching `+1` for the first time at step `2 * k + 1` equals
`catalan k * (1 / 2) ^ (2 * k + 1)`. -/
theorem coinWalkLaw_real_fairCoin_firstPassageTime (k : ℕ) :
    (coinWalkLaw fairCoin).real
        {ω | firstPassageTime 0 ω = ((2 * k + 1 : ℕ) : WithTop ℕ)} =
      (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
  rw [coinWalkLaw_real_fairCoin_firstPassageTime_factored, mul_assoc, ← pow_add,
    show k + (k + 1) = 2 * k + 1 by omega]

/-- Under `coinWalkLaw fairCoin`, the first-passage experiment to threshold `d + 1` terminates
in finite time almost surely for every `d : ℕ`. -/
theorem ae_fairCoin_firstPassageTime_ne_top_of_threshold (d : ℕ) :
    ∀ᵐ ω ∂ coinWalkLaw fairCoin, firstPassageTime d ω ≠ ⊤ :=
  ae_firstPassageTime_ne_top d (by simp only [coe_fairCoin, le_rfl])

/-- Almost-sure finite termination of Propp's fair-coin stopping rule (`d = 0`): with probability
`1` under `coinWalkLaw fairCoin`, the number of Heads eventually exceeds the number of Tails. -/
theorem ae_fairCoin_firstPassageTime_ne_top :
    ∀ᵐ ω ∂ coinWalkLaw fairCoin, firstPassageTime 0 ω ≠ ⊤ :=
  ae_fairCoin_firstPassageTime_ne_top_of_threshold 0

/-- Evaluation of `stoppedWinRate d ω` on a finite stopping fiber `firstPassageTime d ω = n`. -/
private lemma stoppedWinRate_of_eq_coe (d n : ℕ) (ω : ℕ → ℤ)
    (hτ : firstPassageTime d ω = (n : WithTop ℕ)) :
    stoppedWinRate d ω = (headsCount n ω : ℝ) / (n : ℝ) := by
  rw [stoppedWinRate_def, hτ]
  rfl

/-- Fiberwise almost-sure determination of `headsCount` at first passage to `+1`: on the event
`firstPassageTime 0 ω = 2 * k + 1`, the cumulative Heads count equals `k + 1` almost surely. -/
private lemma ae_headsCount_eq_on_firstPassageTime_zero (p : unitInterval) (k : ℕ) :
    ∀ᵐ ω ∂ coinWalkLaw p,
      firstPassageTime 0 ω = ((2 * k + 1 : ℕ) : WithTop ℕ) →
        headsCount (2 * k + 1) ω = k + 1 := by
  have hnull := coinWalkLaw_firstPassageTime_inter_headsCount_ne_eq_zero p 0 k
  have hae : ∀ᵐ ω ∂ coinWalkLaw p,
      ¬ (firstPassageTime 0 ω = ((2 * k + 1 : ℕ) : WithTop ℕ) ∧
        headsCount (2 * k + 1) ω ≠ k + 1) := by
    rw [ae_iff]
    simpa only [Classical.not_not] using hnull
  filter_upwards [hae] with ω hω hτ
  by_contra hne
  exact hω ⟨hτ, hne⟩

/-- On the stopping fiber `firstPassageTime 0 ω = 2 * k + 1`, the recorded Heads-to-tosses win rate
`stoppedWinRate 0 ω` almost surely equals `(k + 1) / (2 * k + 1)`. -/
theorem ae_stoppedWinRate_eq_on_firstPassageTime_zero (p : unitInterval) (k : ℕ) :
    ∀ᵐ ω ∂ coinWalkLaw p,
      firstPassageTime 0 ω = ((2 * k + 1 : ℕ) : WithTop ℕ) →
        stoppedWinRate 0 ω = ((k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
  filter_upwards [ae_headsCount_eq_on_firstPassageTime_zero p k] with ω hω hτ
  rw [stoppedWinRate_of_eq_coe 0 (2 * k + 1) ω hτ, hω hτ]
  push_cast
  rfl

/-- With a fair coin, the probability of exiting after `1` toss (tossing Heads immediately) is
`1 / 2`. -/
theorem coinWalkLaw_real_fairCoin_exit_one :
    (coinWalkLaw fairCoin).real {ω | firstPassageTime 0 ω = (1 : WithTop ℕ)} = 1 / 2 := by
  have h := coinWalkLaw_real_fairCoin_firstPassageTime 0
  have hcoe : ((2 * 0 + 1 : ℕ) : WithTop ℕ) = (1 : WithTop ℕ) := rfl
  rw [hcoe] at h
  rw [h]
  simp only [catalan_zero, Nat.cast_one, one_mul, mul_zero, zero_add, pow_one]

/-- When the fair-coin walk exits after `1` toss, the recorded win rate `stoppedWinRate 0 ω`
almost surely equals `1` (`1 / 1`). -/
theorem ae_stoppedWinRate_eq_one_on_exit_one :
    ∀ᵐ ω ∂ coinWalkLaw fairCoin,
      firstPassageTime 0 ω = (1 : WithTop ℕ) → stoppedWinRate 0 ω = 1 := by
  filter_upwards [ae_stoppedWinRate_eq_on_firstPassageTime_zero fairCoin 0] with ω hω hτ
  have hτ' : firstPassageTime 0 ω = ((2 * 0 + 1 : ℕ) : WithTop ℕ) := hτ
  rw [hω hτ']
  norm_num

/-- With a fair coin, the probability of exiting after `3` tosses (Tails, Heads, Heads) is
`1 / 8`. -/
theorem coinWalkLaw_real_fairCoin_exit_three :
    (coinWalkLaw fairCoin).real {ω | firstPassageTime 0 ω = (3 : WithTop ℕ)} = 1 / 8 := by
  have h := coinWalkLaw_real_fairCoin_firstPassageTime 1
  have hcoe : ((2 * 1 + 1 : ℕ) : WithTop ℕ) = (3 : WithTop ℕ) := rfl
  rw [hcoe] at h
  rw [h]
  norm_num [catalan_one]

/-- When the fair-coin walk exits after `3` tosses, the recorded win rate `stoppedWinRate 0 ω`
almost surely equals `2 / 3`. -/
theorem ae_stoppedWinRate_eq_two_thirds_on_exit_three :
    ∀ᵐ ω ∂ coinWalkLaw fairCoin,
      firstPassageTime 0 ω = (3 : WithTop ℕ) → stoppedWinRate 0 ω = 2 / 3 := by
  filter_upwards [ae_stoppedWinRate_eq_on_firstPassageTime_zero fairCoin 1] with ω hω hτ
  have hτ' : firstPassageTime 0 ω = ((2 * 1 + 1 : ℕ) : WithTop ℕ) := hτ
  rw [hω hτ']
  norm_num

/-- With a fair coin, the probability of exiting after `5` tosses is `1 / 16` (`C_2 = 2` paths of
length `5`). -/
theorem coinWalkLaw_real_fairCoin_exit_five :
    (coinWalkLaw fairCoin).real {ω | firstPassageTime 0 ω = (5 : WithTop ℕ)} = 1 / 16 := by
  have h := coinWalkLaw_real_fairCoin_firstPassageTime 2
  have hcoe : ((2 * 2 + 1 : ℕ) : WithTop ℕ) = (5 : WithTop ℕ) := rfl
  have hc2 : (catalan 2 : ℝ) = 2 := by
    rw [catalan_cast_real]
    norm_num
  rw [hcoe] at h
  rw [h, hc2]
  norm_num

/-- When the fair-coin walk exits after `5` tosses, the recorded win rate `stoppedWinRate 0 ω`
almost surely equals `3 / 5`. -/
theorem ae_stoppedWinRate_eq_three_fifths_on_exit_five :
    ∀ᵐ ω ∂ coinWalkLaw fairCoin,
      firstPassageTime 0 ω = (5 : WithTop ℕ) → stoppedWinRate 0 ω = 3 / 5 := by
  filter_upwards [ae_stoppedWinRate_eq_on_firstPassageTime_zero fairCoin 2] with ω hω hτ
  have hτ' : firstPassageTime 0 ω = ((2 * 2 + 1 : ℕ) : WithTop ℕ) := hτ
  rw [hω hτ']
  norm_num

/-! ### 2. Central-Binomial Factorial Series and Fair-Coin Expectation -/

/-- The `k`-th term `(1 / (2 * k + 1)) * (1 / 2) ^ (2 * k + 1) * (2 * k)! / (k!) ^ 2` of the
central-binomial factorial series for Propp's fair-coin win-rate expectation. -/
noncomputable def proppMapleTerm (k : ℕ) : ℝ :=
  (1 / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * k + 1) * ((2 * k)! : ℝ) / ((k ! : ℝ) ^ 2)

/-- Definitional expansion of `proppMapleTerm`. -/
theorem proppMapleTerm_def (k : ℕ) :
    proppMapleTerm k =
      (1 / (2 * (k : ℝ) + 1)) * (1 / 2 : ℝ) ^ (2 * k + 1) *
        ((2 * k)! : ℝ) / ((k ! : ℝ) ^ 2) := by
  rfl

/-- At `k = 0`, `proppMapleTerm 0 = 1 / 2` (matching probability `1 / 2` times win rate `1`). -/
@[simp, grind =]
theorem proppMapleTerm_zero : proppMapleTerm 0 = 1 / 2 := by
  rw [proppMapleTerm_def]
  norm_num

/-- At `k = 1`, `proppMapleTerm 1 = 1 / 12` (matching probability `1 / 8` times win rate
`2 / 3`). -/
theorem proppMapleTerm_one : proppMapleTerm 1 = 1 / 12 := by
  rw [proppMapleTerm_def]
  norm_num

/-- Strict positivity `0 < proppMapleTerm k` for every `k : ℕ`. -/
theorem proppMapleTerm_pos (k : ℕ) : 0 < proppMapleTerm k := by
  rw [proppMapleTerm_def]
  have h2k : (0 : ℝ) < ((2 * k)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))
  have hk : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  positivity

/-- Nonnegativity `0 ≤ proppMapleTerm k` for every `k : ℕ`. -/
theorem proppMapleTerm_nonneg (k : ℕ) : 0 ≤ proppMapleTerm k :=
  (proppMapleTerm_pos k).le

/-- Real factorial ratio identity `(2 * k)! / (k!) ^ 2 = (k + 1) * catalan k`. -/
theorem centralBinom_factorial_div_eq_succ_mul_catalan (k : ℕ) :
    ((2 * k)! : ℝ) / ((k ! : ℝ) ^ 2) = ((k : ℝ) + 1) * (catalan k : ℝ) := by
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk1_fac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [catalan_cast_real, hk1_fac]
  field_simp [hk_ne, hk1_ne]

/-- Equivalence between the central-binomial factorial summand `proppMapleTerm k` and the Catalan
Heads-to-tosses expectation summand
`catalan k * (1 / 2) ^ (2 * k + 1) * ((k + 1) / (2 * k + 1))`. -/
theorem proppMapleTerm_eq_catalan_heads_ratio (k : ℕ) :
    proppMapleTerm k =
      (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) * (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) := by
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hk1_fac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [proppMapleTerm_def, catalan_cast_real, hk1_fac]
  field_simp [hk_ne, hk1_ne, h2k1_ne]

/-- Summability of the central-binomial factorial series `proppMapleTerm`. -/
theorem summable_proppMapleTerm : Summable proppMapleTerm := by
  rw [funext proppMapleTerm_eq_catalan_heads_ratio]
  exact summable_catalan_fair_heads_ratio

/-- Exact evaluation `∑' k, proppMapleTerm k = π / 4`. -/
theorem tsum_proppMapleTerm : (∑' k : ℕ, proppMapleTerm k) = Real.pi / 4 := by
  simp_rw [proppMapleTerm_eq_catalan_heads_ratio]
  exact tsum_catalan_fair_heads_ratio

/-- Unconditional `HasSum` convergence of `proppMapleTerm` to `π / 4`. -/
theorem hasSum_proppMapleTerm : HasSum proppMapleTerm (Real.pi / 4) :=
  tsum_proppMapleTerm ▸ summable_proppMapleTerm.hasSum

/-- **Propp's Fair-Coin Win-Rate Expectation**: under `coinWalkLaw fairCoin`, the expected stopped
Heads-to-tosses ratio `stoppedWinRate 0` equals `π / 4`. -/
theorem integral_fairCoin_stoppedWinRate :
    ∫ ω, stoppedWinRate 0 ω ∂ coinWalkLaw fairCoin = Real.pi / 4 := by
  rw [fairCoin_def]
  exact integral_stoppedWinRate_zero_fair

/-- Direct identity equating the fair-coin Bochner expectation of `stoppedWinRate 0` with the
convergent central-binomial series `∑' k, proppMapleTerm k`. -/
theorem integral_fairCoin_stoppedWinRate_eq_tsum_proppMapleTerm :
    ∫ ω, stoppedWinRate 0 ω ∂ coinWalkLaw fairCoin = ∑' k : ℕ, proppMapleTerm k := by
  rw [integral_fairCoin_stoppedWinRate, tsum_proppMapleTerm]

/-! ### 3. Strong Law of Large Numbers for Multi-Round Monte Carlo Estimation -/

/-- Every stopped win-rate observable `stoppedWinRate d` belongs to `ℒ^q(coinWalkLaw p)` for all
exponents `q : ℝ≥0∞` because `0 ≤ stoppedWinRate d ≤ 1`. -/
theorem memLp_stoppedWinRate (p : unitInterval) (d : ℕ) (q : ℝ≥0∞) :
    MemLp (stoppedWinRate d) q (coinWalkLaw p) := by
  refine MemLp.of_bound (measurable_stoppedWinRate d).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (stoppedWinRate_nonneg d ω)]
  exact stoppedWinRate_le_one d ω

/-- General strong law of large numbers for multi-round first-passage win-rate sampling at
arbitrary coin bias `p : unitInterval` and threshold `d : ℕ`: for any pairwise independent sequence
`Y : ℕ → Ω → ℝ` of random variables identically distributed with `stoppedWinRate d` under
`coinWalkLaw p`, the `N`-round empirical average converges `μ`-almost everywhere to
`∫ x, stoppedWinRate d x ∂ coinWalkLaw p`. -/
theorem tendsto_empirical_stoppedWinRate_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (p : unitInterval) (d : ℕ) (Y : ℕ → Ω → ℝ)
    (hindep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ))
    (hident : ∀ i, IdentDistrib (Y i) (stoppedWinRate d) μ (coinWalkLaw p)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N, Y i ω) / (N : ℝ))
        atTop (𝓝 (∫ x, stoppedWinRate d x ∂ coinWalkLaw p)) := by
  have hint0 : Integrable (Y 0) μ :=
    (hident 0).symm.integrable_snd (integrable_stoppedWinRate p d)
  have hident0 : ∀ i, IdentDistrib (Y i) (Y 0) μ μ :=
    fun i ↦ (hident i).trans (hident 0).symm
  have hexp : ∫ ω, Y 0 ω ∂μ = ∫ x, stoppedWinRate d x ∂ coinWalkLaw p :=
    (hident 0).integral_eq
  simpa only [hexp] using strong_law_ae_real Y hint0 hindep hident0

/-- **Strong Law of Large Numbers for Propp's Fair-Coin Monte Carlo Estimator**: for any sequence
`Y : ℕ → Ω → ℝ` of pairwise independent random variables identically distributed with
`stoppedWinRate 0` under `coinWalkLaw fairCoin`, the `N`-round empirical mean
`(∑ i < N, Y i ω) / N` converges `μ`-almost everywhere to `π / 4` as `N → ∞`. -/
theorem tendsto_empirical_stoppedWinRate_fairCoin_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Y : ℕ → Ω → ℝ)
    (hindep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ))
    (hident : ∀ i, IdentDistrib (Y i) (stoppedWinRate 0) μ (coinWalkLaw fairCoin)) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N, Y i ω) / (N : ℝ))
        atTop (𝓝 (Real.pi / 4)) := by
  simpa only [integral_fairCoin_stoppedWinRate] using
    tendsto_empirical_stoppedWinRate_ae fairCoin 0 Y hindep hident

/-- $\mathcal{L}^q$ (`1 ≤ q < ∞`) convergence of Propp's multi-round fair-coin estimator to
`π / 4`. -/
theorem tendsto_empirical_stoppedWinRate_fairCoin_Lp
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq_top : q ≠ ∞)
    (Y : ℕ → Ω → ℝ)
    (hindep : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ))
    (hident : ∀ i, IdentDistrib (Y i) (stoppedWinRate 0) μ (coinWalkLaw fairCoin)) :
    Tendsto
      (fun N : ℕ ↦
        eLpNorm (fun ω ↦ (∑ i ∈ Finset.range N, Y i ω) / (N : ℝ) - Real.pi / 4) q μ)
      atTop (𝓝 0) := by
  have hmem0 : MemLp (Y 0) q μ :=
    (hident 0).symm.memLp_snd (memLp_stoppedWinRate fairCoin 0 q)
  have hident0 : ∀ i, IdentDistrib (Y i) (Y 0) μ μ :=
    fun i ↦ (hident i).trans (hident 0).symm
  have hexp : ∫ ω, Y 0 ω ∂μ = Real.pi / 4 :=
    (hident 0).integral_eq.trans integral_fairCoin_stoppedWinRate
  have hsl := strong_law_Lp hq1 hq_top Y hmem0 hindep hident0
  simpa only [hexp, smul_eq_mul, inv_mul_eq_div] using hsl

/-- Canonical infinite-product probability law on `ℕ → ℕ → ℤ` governing an infinite sequence of
independent coin-tossing rounds, each distributed according to `coinWalkLaw p`. -/
noncomputable def coinRoundsLaw (p : unitInterval) : Measure (ℕ → ℕ → ℤ) :=
  Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw p)

/-- Definitional expansion of `coinRoundsLaw`. -/
theorem coinRoundsLaw_def (p : unitInterval) :
    coinRoundsLaw p = Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw p) := by
  rfl

instance (p : unitInterval) : IsProbabilityMeasure (coinRoundsLaw p) := by
  rw [coinRoundsLaw_def]
  infer_instance

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw p)`, the round-by-round stopped win rates
`i ↦ (fun Φ ↦ stoppedWinRate d (Φ i))` form a mutually independent family. -/
theorem iIndepFun_stoppedWinRate_infinitePi (p : unitInterval) (d : ℕ) :
    iIndepFun (fun (i : ℕ) (Φ : ℕ → ℕ → ℤ) ↦ stoppedWinRate d (Φ i))
      (Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw p)) :=
  iIndepFun_infinitePi (P := fun _ : ℕ ↦ coinWalkLaw p)
    (X := fun _ ↦ stoppedWinRate d) (fun _ ↦ measurable_stoppedWinRate d)

/-- Under `Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw p)`, the `i`-th round's stopped win rate
`Φ ↦ stoppedWinRate d (Φ i)` is identically distributed with `stoppedWinRate d` under
`coinWalkLaw p`. -/
theorem identDistrib_stoppedWinRate_infinitePi (p : unitInterval) (d i : ℕ) :
    IdentDistrib (fun Φ : ℕ → ℕ → ℤ ↦ stoppedWinRate d (Φ i)) (stoppedWinRate d)
      (Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw p)) (coinWalkLaw p) :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coinWalkLaw p) i).hasLaw.identDistrib
    HasLaw.id).comp (measurable_stoppedWinRate d)

/-- Under the canonical infinite-round fair-coin law
`Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw fairCoin)`, almost every infinite sequence of rounds
`Φ : ℕ → ℕ → ℤ` terminates in finite time on *every* round `i : ℕ`. -/
theorem ae_all_infiniteRounds_fairCoin_firstPassageTime_ne_top :
    ∀ᵐ Φ : ℕ → ℕ → ℤ ∂ Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw fairCoin),
      ∀ i : ℕ, firstPassageTime 0 (Φ i) ≠ ⊤ := by
  rw [ae_all_iff]
  intro i
  have hlaw : HasLaw (Function.eval i) (coinWalkLaw fairCoin)
      (Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw fairCoin)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ coinWalkLaw fairCoin) i).hasLaw
  have hm : Measurable (fun ω : ℕ → ℤ ↦ firstPassageTime 0 ω ≠ ⊤) :=
    measurableSet_setOfPred.mp (measurableSet_firstPassageTime_ne_top 0)
  exact (hlaw.ae_iff hm).mpr ae_fairCoin_firstPassageTime_ne_top

/-- Measure-polymorphic bridge from mutual independence and identical win-rate marginals on
`ℕ → ℕ → ℤ` to almost-sure convergence of the `N`-round empirical average. -/
private lemma tendsto_rounds_of_iIndepFun_of_identDistrib
    (p : unitInterval) (d : ℕ) (μ : Measure (ℕ → ℕ → ℤ))
    (hind : iIndepFun (fun (i : ℕ) (Φ : ℕ → ℕ → ℤ) ↦ stoppedWinRate d (Φ i)) μ)
    (hid : ∀ i : ℕ, IdentDistrib (fun Φ : ℕ → ℕ → ℤ ↦ stoppedWinRate d (Φ i))
      (stoppedWinRate d) μ (coinWalkLaw p)) :
    ∀ᵐ Φ : ℕ → ℕ → ℤ ∂μ,
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N, stoppedWinRate d (Φ i)) / (N : ℝ))
        atTop (𝓝 (∫ x, stoppedWinRate d x ∂ coinWalkLaw p)) := by
  refine tendsto_empirical_stoppedWinRate_ae (μ := μ) p d
    (fun i Φ ↦ stoppedWinRate d (Φ i)) ?_ hid
  intro i j hij
  exact hind.indepFun hij

/-- On `coinRoundsLaw p`, for every bias `p : unitInterval` and threshold `d : ℕ`, the `N`-round
empirical average of `stoppedWinRate d` converges almost surely to
`∫ x, stoppedWinRate d x ∂ coinWalkLaw p`. -/
theorem tendsto_coinRoundsLaw_stoppedWinRate_ae (p : unitInterval) (d : ℕ) :
    ∀ᵐ Φ : ℕ → ℕ → ℤ ∂ coinRoundsLaw p,
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N, stoppedWinRate d (Φ i)) / (N : ℝ))
        atTop (𝓝 (∫ x, stoppedWinRate d x ∂ coinWalkLaw p)) := by
  rw [coinRoundsLaw_def]
  exact tendsto_rounds_of_iIndepFun_of_identDistrib p d
    (Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw p))
    (iIndepFun_stoppedWinRate_infinitePi p d)
    (identDistrib_stoppedWinRate_infinitePi p d)

/-- **Canonical Infinite-Round Strong Law for Propp's Fair-Coin Protocol**: on the infinite-product
probability space `Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw fairCoin)` over `ℕ → ℕ → ℤ`, for
almost every sequence of independent coin-tossing rounds `Φ`, the `N`-round empirical win-rate
average `(∑ i < N, stoppedWinRate 0 (Φ i)) / N` converges to `π / 4` as `N → ∞`. -/
theorem tendsto_infiniteRounds_fairCoin_ae :
    ∀ᵐ Φ : ℕ → ℕ → ℤ ∂ Measure.infinitePi (fun _ : ℕ ↦ coinWalkLaw fairCoin),
      Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N, stoppedWinRate 0 (Φ i)) / (N : ℝ))
        atTop (𝓝 (Real.pi / 4)) := by
  simpa only [coinRoundsLaw_def, integral_fairCoin_stoppedWinRate] using
    tendsto_coinRoundsLaw_stoppedWinRate_ae fairCoin 0

/-- Concrete non-vacuity witness on `ℕ → ℕ → ℤ`: there exists an infinite sequence of coin-tossing
trajectories `Φ` in which every single round hits `+1` in finite time and the empirical win-rate
averages converge to `π / 4`. -/
theorem exists_infiniteRounds_fairCoin_tendsto_pi_div_four :
    ∃ Φ : ℕ → ℕ → ℤ,
      (∀ i : ℕ, firstPassageTime 0 (Φ i) ≠ ⊤) ∧
        Tendsto (fun N : ℕ ↦ (∑ i ∈ Finset.range N, stoppedWinRate 0 (Φ i)) / (N : ℝ))
          atTop (𝓝 (Real.pi / 4)) :=
  (ae_all_infiniteRounds_fairCoin_firstPassageTime_ne_top.and
    tendsto_infiniteRounds_fairCoin_ae).exists

/-! ### 4. Complementarity and the Tails-to-Tosses Catalan Series -/

/-- The `k`-th term `catalan k * (1 / 2) ^ (2 * k + 1) * (k / (2 * k + 1))` of the Catalan series
weighting each stopping fiber of length `2 * k + 1` by its Tails-to-tosses ratio
`k / (2 * k + 1)`. -/
noncomputable def proppLiteralTerm (k : ℕ) : ℝ :=
  (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) * ((k : ℝ) / (2 * (k : ℝ) + 1))

/-- Definitional expansion of `proppLiteralTerm`. -/
theorem proppLiteralTerm_def (k : ℕ) :
    proppLiteralTerm k =
      (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) * ((k : ℝ) / (2 * (k : ℝ) + 1)) := by
  rfl

/-- At `k = 0` (immediate exit on Heads with `0` Tails), `proppLiteralTerm 0 = 0`. -/
@[simp, grind =]
theorem proppLiteralTerm_zero : proppLiteralTerm 0 = 0 := by
  rw [proppLiteralTerm_def]
  simp

/-- At `k = 1` (exit at `3` tosses with `1` Tail and `2` Heads),
`proppLiteralTerm 1 = 1 / 24 = (1 / 8) * (1 / 3)`. -/
theorem proppLiteralTerm_one : proppLiteralTerm 1 = 1 / 24 := by
  rw [proppLiteralTerm_def]
  norm_num [catalan_one]

/-- Nonnegativity `0 ≤ proppLiteralTerm k` for every `k : ℕ`. -/
theorem proppLiteralTerm_nonneg (k : ℕ) : 0 ≤ proppLiteralTerm k := by
  rw [proppLiteralTerm_def]
  positivity

/-- Termwise complementarity: on the `k`-th stopping fiber (`k + 1` Heads and `k` Tails), adding
the Heads-weighted term `proppMapleTerm k` and the Tails-weighted term `proppLiteralTerm k`
recovers the total fair-coin fiber probability `catalan k * (1 / 2) ^ (2 * k + 1)`. -/
theorem proppMapleTerm_add_proppLiteralTerm (k : ℕ) :
    proppMapleTerm k + proppLiteralTerm k =
      (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
  have h2k1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  rw [proppMapleTerm_eq_catalan_heads_ratio, proppLiteralTerm_def]
  calc
    (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) * (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) +
        (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) * ((k : ℝ) / (2 * (k : ℝ) + 1))
        = (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) *
            ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1)) := by ring
    _ = (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
          rw [div_self h2k1_ne, mul_one]

/-- Summability of the Tails-weighted Catalan series `proppLiteralTerm`. -/
theorem summable_proppLiteralTerm : Summable proppLiteralTerm := by
  have hsub : proppLiteralTerm =
      fun k : ℕ ↦ (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) - proppMapleTerm k := by
    ext k
    linarith [proppMapleTerm_add_proppLiteralTerm k]
  rw [hsub]
  exact summable_catalan_fair_prob.sub summable_proppMapleTerm

/-- Exact closed-form evaluation `∑' k, proppLiteralTerm k = 1 - π / 4`. -/
theorem tsum_proppLiteralTerm :
    (∑' k : ℕ, proppLiteralTerm k) = 1 - Real.pi / 4 := by
  have hadd : (∑' k : ℕ, proppMapleTerm k) + (∑' k : ℕ, proppLiteralTerm k) = 1 := by
    rw [← summable_proppMapleTerm.tsum_add summable_proppLiteralTerm]
    simp_rw [proppMapleTerm_add_proppLiteralTerm]
    exact tsum_catalan_fair_prob
  rw [tsum_proppMapleTerm] at hadd
  linarith

/-- Unconditional `HasSum` convergence of `proppLiteralTerm` to `1 - π / 4`. -/
theorem hasSum_proppLiteralTerm : HasSum proppLiteralTerm (1 - Real.pi / 4) :=
  tsum_proppLiteralTerm ▸ summable_proppLiteralTerm.hasSum

/-- Tight two-sided numerical bounds `0 < ∑' k, proppLiteralTerm k < 1 / 4`. -/
theorem tsum_proppLiteralTerm_mem_Ioo :
    (∑' k : ℕ, proppLiteralTerm k) ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
  rw [tsum_proppLiteralTerm]
  exact ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_gt_three]⟩

/-- Strict inequality `(∑' k, proppLiteralTerm k) < π / 4`. -/
theorem tsum_proppLiteralTerm_lt_pi_div_four :
    (∑' k : ℕ, proppLiteralTerm k) < Real.pi / 4 := by
  rw [tsum_proppLiteralTerm]
  linarith [Real.pi_gt_three]

/-- Discrepancy theorem: the Tails-weighted Catalan series `∑' k, proppLiteralTerm k` (`1 - π / 4`)
is strictly unequal to `π / 4`. -/
theorem tsum_proppLiteralTerm_ne_pi_div_four :
    (∑' k : ℕ, proppLiteralTerm k) ≠ Real.pi / 4 :=
  tsum_proppLiteralTerm_lt_pi_div_four.ne

/-- The Tails-weighted Catalan series `∑' k, proppLiteralTerm k` does not equal the fair-coin
expected win rate `∫ ω, stoppedWinRate 0 ω ∂ coinWalkLaw fairCoin`. -/
theorem tsum_proppLiteralTerm_ne_integral_fairCoin :
    (∑' k : ℕ, proppLiteralTerm k) ≠
      ∫ ω, stoppedWinRate 0 ω ∂ coinWalkLaw fairCoin := by
  rw [integral_fairCoin_stoppedWinRate]
  exact tsum_proppLiteralTerm_ne_pi_div_four

/-- Stopped Tails-to-tosses observable `(n - #H) / n` recorded upon first reaching `d + 1`,
defaulting to `0` on non-terminating paths (`firstPassageTime d ω = ⊤`). -/
noncomputable def stoppedTailsRate (d : ℕ) (ω : ℕ → ℤ) : ℝ :=
  match firstPassageTime d ω with
  | (n : ℕ) => ((n - headsCount n ω : ℕ) : ℝ) / (n : ℝ)
  | ⊤ => 0

/-- Definitional expansion of `stoppedTailsRate`. -/
theorem stoppedTailsRate_def (d : ℕ) (ω : ℕ → ℤ) :
    stoppedTailsRate d ω =
      match firstPassageTime d ω with
      | (n : ℕ) => ((n - headsCount n ω : ℕ) : ℝ) / (n : ℝ)
      | ⊤ => 0 := by
  rfl

/-- Evaluation of `stoppedTailsRate d ω` on a finite stopping fiber `firstPassageTime d ω = n`. -/
private lemma stoppedTailsRate_of_eq_coe (d n : ℕ) (ω : ℕ → ℤ)
    (hτ : firstPassageTime d ω = (n : WithTop ℕ)) :
    stoppedTailsRate d ω = ((n - headsCount n ω : ℕ) : ℝ) / (n : ℝ) := by
  rw [stoppedTailsRate_def, hτ]
  rfl

/-- Almost everywhere under `coinWalkLaw fairCoin`, the stopped Heads-to-tosses rate and stopped
Tails-to-tosses rate sum to `1`. -/
theorem ae_fairCoin_stoppedWinRate_add_stoppedTailsRate :
    ∀ᵐ ω ∂ coinWalkLaw fairCoin,
      stoppedWinRate 0 ω + stoppedTailsRate 0 ω = 1 := by
  have hne0 : ∀ᵐ ω ∂ coinWalkLaw fairCoin,
      firstPassageTime 0 ω ≠ ((0 : ℕ) : WithTop ℕ) := by
    rw [ae_iff]
    simpa only [Classical.not_not] using
      coinWalkLaw_firstPassageTime_eq_zero_of_not_form fairCoin 0 0 (by omega)
  filter_upwards [ae_fairCoin_firstPassageTime_ne_top, hne0] with ω htop h0
  cases hτ : firstPassageTime 0 ω with
  | top => exact absurd hτ htop
  | coe n =>
    have hn_ne : n ≠ 0 := by
      rintro rfl
      exact h0 hτ
    have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
    rw [stoppedWinRate_of_eq_coe 0 n ω hτ, stoppedTailsRate_of_eq_coe 0 n ω hτ,
      Nat.cast_sub (headsCount_le n ω)]
    field_simp [hn_real]
    ring

/-- Bochner integrability of `stoppedTailsRate 0` under `coinWalkLaw fairCoin`. -/
theorem integrable_fairCoin_stoppedTailsRate :
    Integrable (stoppedTailsRate 0) (coinWalkLaw fairCoin) := by
  have hae : (fun ω ↦ 1 - stoppedWinRate 0 ω) =ᵐ[coinWalkLaw fairCoin] stoppedTailsRate 0 := by
    filter_upwards [ae_fairCoin_stoppedWinRate_add_stoppedTailsRate] with ω hω
    linarith
  exact ((integrable_const (1 : ℝ)).sub (integrable_stoppedWinRate fairCoin 0)).congr hae

/-- Probabilistic interpretation of `proppLiteralTerm`: the literal Catalan series
`∑' k, proppLiteralTerm k = 1 - π / 4` equals the fair-coin Bochner expectation of the complementary
stopped Tails-to-tosses ratio `stoppedTailsRate 0`. -/
theorem integral_fairCoin_stoppedTailsRate_eq_tsum_proppLiteralTerm :
    ∫ ω, stoppedTailsRate 0 ω ∂ coinWalkLaw fairCoin =
      ∑' k : ℕ, proppLiteralTerm k := by
  have hae : stoppedTailsRate 0 =ᵐ[coinWalkLaw fairCoin] fun ω ↦ 1 - stoppedWinRate 0 ω := by
    filter_upwards [ae_fairCoin_stoppedWinRate_add_stoppedTailsRate] with ω hω
    linarith
  rw [integral_congr_ae hae,
    integral_sub (integrable_const (1 : ℝ)) (integrable_stoppedWinRate fairCoin 0),
    integral_const, probReal_univ, one_smul, integral_fairCoin_stoppedWinRate,
    tsum_proppLiteralTerm]

end Papers.arxiv_2608_20579
