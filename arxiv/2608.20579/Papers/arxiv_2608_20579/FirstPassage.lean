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

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.Ballot
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Combinatorics.Enumerative.Catalan

import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum
import PaperLib.Probability.RandomWalk.ReflectionPrinciple.RunningMax
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.SpecificLimits.Catalan

/-!
# Coin-Tossing First-Passage Laws, Generalized Catalan Numbers, and Stopped Expectations

This module develops under standard Lean axioms the combinatorial, hypergeometric, and
measure-theoretic foundations for the coin-tossing first-passage experiments studied by
Shalosh B. Ekhad and Doron Zeilberger (extending Jim Propp's fair-coin $\pi/4$ experiment and
the loaded-coin first-passage win-rate model of F. Thomas Bruss and Davy Paindaveine).

Starting from the canonical nearest-neighbor Markov-chain law
`coinWalkLaw p = markovChainLaw (Measure.dirac 0) (integerWalk p)` on `ℕ → ℤ`, we formalize:

1. **Generalized Catalan (ballot) numbers** `ballotCatalan k d` counting first-passage step words
   of length `2 * k + d + 1` with `k + d + 1` upward steps and `k` downward steps, proving exact
   factorial divisibility, agreement with `strictBallotWords (k + d + 1) k`, specialization to
   ordinary Catalan numbers at `d = 0`, the Pascal-step recurrence, and exponential bounds.
2. **Fair-coin Catalan hypergeometric series** via Gauss's `${}_2F_1(a, b; c; 1)$` summation
   theorem, establishing `∑' k, catalan k * (1 / 2) ^ (2 * k + 1) = 1` and Propp's identity
   `∑' k, catalan k * (1 / 2) ^ (2 * k + 1) * ((k + 1) / (2 * k + 1)) = π / 4`.
3. **First-passage stopping time, heads count, and stopped observables** (`firstPassageTime`,
   `headsCount`, `stoppedRisingRatio`, `stoppedWinRate`) on `ℕ → ℤ`, together with the exact
   Otter–Kemperman hitting-time distribution and almost-sure determination of `headsCount` on
   each hitting-time fiber.
4. **Total hitting probability and almost-sure termination** (`totalHittingProb`), proving that
   the walk hits `d + 1` with probability `1` for `p ∈ [1 / 2, 1]` and probability
   `(p / (1 - p)) ^ (d + 1)` for `p ∈ [0, 1 / 2)`.
5. **Bochner expectation bridges** expressing `∫ ω, stoppedRisingRatio r ω ∂ coinWalkLaw p` and
   `∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p` as convergent Catalan and ballot-number power series.

## Main declarations

- `Papers.arxiv_2608_20579.ballotCatalan`,
  `Papers.arxiv_2608_20579.card_strictBallotWords_eq_ballotCatalan`,
  `Papers.arxiv_2608_20579.ballotCatalan_succ_succ`: generalized Catalan / ballot numbers,
  equivalence with `strictBallotWords`, exact factorial divisibility, and Pascal-step recurrence.
- `Papers.arxiv_2608_20579.tsum_catalan_fair_prob`,
  `Papers.arxiv_2608_20579.tsum_catalan_fair_heads_ratio`: fair-coin Catalan probability and
  expected win-rate evaluations (`1` and `π / 4`).
- `Papers.arxiv_2608_20579.coinWalkLaw`,
  `Papers.arxiv_2608_20579.firstPassageTime`,
  `Papers.arxiv_2608_20579.headsCount`,
  `Papers.arxiv_2608_20579.stoppedRisingRatio`,
  `Papers.arxiv_2608_20579.stoppedWinRate`: canonical Markov-chain walk law, first-passage time
  to `d + 1`, cumulative heads count, and stopped observables.
- `Papers.arxiv_2608_20579.coinWalkLaw_real_firstPassageTime_eq`,
  `Papers.arxiv_2608_20579.coinWalkLaw_firstPassageTime_eq_zero_of_not_form`,
  `Papers.arxiv_2608_20579.coinWalkLaw_firstPassageTime_inter_headsCount_ne_eq_zero`: exact
  first-passage distribution and fiberwise heads-count concentration.
- `Papers.arxiv_2608_20579.totalHittingProb`,
  `Papers.arxiv_2608_20579.coinWalkLaw_real_firstPassageTime_ne_top`,
  `Papers.arxiv_2608_20579.totalHittingProb_eq_one`,
  `Papers.arxiv_2608_20579.totalHittingProb_eq_pow_div`,
  `Papers.arxiv_2608_20579.ae_firstPassageTime_ne_top`: total hitting probability formula and
  almost-sure termination for `1 / 2 ≤ p`.
- `Papers.arxiv_2608_20579.integral_stoppedRisingRatio_eq_tsum`,
  `Papers.arxiv_2608_20579.integral_stoppedWinRate_eq_tsum`,
  `Papers.arxiv_2608_20579.integral_stoppedWinRate_zero_fair`: Bochner integral series expansions
  for the rising-factorial observable and first-passage win rate, and Propp's `π / 4` fair-coin
  expectation theorem.

## Source correspondence

Source file: `propp.tex`:
- Lines 61–97 ("Jim Propp's Way of Estimating Pi" & "Jim Propp's original sum"):
  `catalan_cast_real`, `tsum_catalan_fair_prob`, `tsum_catalan_fair_heads_ratio`,
  `stoppedWinRate`, `integral_stoppedWinRate_zero_fair`.
- Lines 99–121 ("Generalizing"): `stoppedRisingRatio`, `integrable_stoppedRisingRatio`,
  `integral_stoppedRisingRatio_eq_tsum`.
- Lines 139–150 ("The Bruss-Paindaveine generalization"): `ballotCatalan`,
  `ballotCatalan_cast_real`, `coinWalkLaw_real_firstPassageTime_eq`, `totalHittingProb_eq_one`,
  `ae_firstPassageTime_ne_top`, `integrable_stoppedWinRate`, `integral_stoppedWinRate_eq_tsum`.

## Formalization Notes

In `propp.tex` lines 88–90 (`\frac{k}{2k+1}`) and line 144 (`\frac{k+1}{2k+d+1}`), the prose
displays typo numerators for the win-rate fraction `#H / (#H + #T)` on the fiber with `k + d + 1`
Heads and `k` Tails (`2k + d + 1` total tosses), where the actual recorded ratio defined in lines
64, 66–67, and 141 is `(k + 1) / (2k + 1)` at `d = 0` (matching the `π / 4` Maple sum on line 94,
since `(2k)! / k!^2 = (k + 1) C_k`) and `(k + d + 1) / (2k + d + 1)` for general `d`. See
`README.md#formalization-notes` for details.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Nat Topology

namespace Papers.arxiv_2608_20579

/-! ### 1. Generalized Catalan (Ballot) Numbers -/

/-- The generalized Catalan (ballot) number
`C(k, d) = ((d + 1) * (2 * k + d)!) / (k! * (k + d + 1)!)`, counting nearest-neighbor lattice
paths of length `2 * k + d + 1` from `0` that hit `d + 1` for the first time at step
`2 * k + d + 1`. -/
def ballotCatalan (k d : ℕ) : ℕ :=
  ((d + 1) * (2 * k + d)!) / (k ! * (k + d + 1)!)

/-- Definitional expansion of `ballotCatalan`. -/
theorem ballotCatalan_def (k d : ℕ) :
    ballotCatalan k d = ((d + 1) * (2 * k + d)!) / (k ! * (k + d + 1)!) := by
  rfl

/-- Multiplicative identity connecting `strictBallotWords (k + d + 1) k` directly to the factorial
numerator `(d + 1) * (2 * k + d)!`. -/
private lemma card_strictBallotWords_mul_factorial (k d : ℕ) :
    (strictBallotWords (k + d + 1) k).card * (k ! * (k + d + 1)!) =
      (d + 1) * (2 * k + d)! := by
  have hdu : k < k + d + 1 := by omega
  have hmul' := mul_card_strictBallotWords hdu
  have hsum : k + d + 1 + k = 2 * k + d + 1 := by omega
  have hsub : k + d + 1 - k = d + 1 := by omega
  have hmul : (2 * k + d + 1) * (strictBallotWords (k + d + 1) k).card =
      (d + 1) * (2 * k + d + 1).choose (k + d + 1) := by
    calc
      (2 * k + d + 1) * (strictBallotWords (k + d + 1) k).card
          = (k + d + 1 + k) * (strictBallotWords (k + d + 1) k).card := by
            congr 1; omega
      _ = (k + d + 1 - k) * (k + d + 1 + k).choose (k + d + 1) := hmul'
      _ = (d + 1) * (2 * k + d + 1).choose (k + d + 1) := by
            rw [hsum, hsub]
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (k + d + 1) k)
  have hsum' : k + (k + d + 1) = 2 * k + d + 1 := by omega
  have hsub' : (2 * k + d + 1) - (k + d + 1) = k := by omega
  rw [hsum', hsub'] at hch
  have hpos : 0 < 2 * k + d + 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (2 * k + d + 1) * ((strictBallotWords (k + d + 1) k).card * (k ! * (k + d + 1)!))
        = ((2 * k + d + 1) * (strictBallotWords (k + d + 1) k).card) *
            ((k + d + 1)! * k !) := by ring
    _ = (d + 1) * ((2 * k + d + 1).choose (k + d + 1) * (k + d + 1)! * k !) := by
          rw [hmul]; ring
    _ = (d + 1) * (2 * k + d + 1)! := by rw [hch]
    _ = (2 * k + d + 1) * ((d + 1) * (2 * k + d)!) := by
          rw [Nat.factorial_succ (2 * k + d)]; ring

/-- Exact factorial divisibility `(k! * (k + d + 1)!) ∣ (d + 1) * (2 * k + d)!` underlying the
integrality of the generalized Catalan numbers. -/
theorem factorial_mul_dvd_ballotCatalan_num (k d : ℕ) :
    (k ! * (k + d + 1)!) ∣ (d + 1) * (2 * k + d)! :=
  ⟨(strictBallotWords (k + d + 1) k).card,
    (card_strictBallotWords_mul_factorial k d).symm.trans (Nat.mul_comm _ _)⟩

/-- Exact cardinality bridge: `ballotCatalan k d` equals the number of strictly positive ballot
words with `k + d + 1` upward steps and `k` downward steps. -/
theorem card_strictBallotWords_eq_ballotCatalan (k d : ℕ) :
    (strictBallotWords (k + d + 1) k).card = ballotCatalan k d := by
  have hpos : 0 < k ! * (k + d + 1)! :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + d + 1))
  rw [ballotCatalan_def, ← card_strictBallotWords_mul_factorial k d,
    Nat.mul_div_cancel _ hpos]

/-- Multiplicative binomial-coefficient identity for `ballotCatalan k d`:
`(2 * k + d + 1) * ballotCatalan k d = (d + 1) * (2 * k + d + 1).choose (k + d + 1)`. -/
theorem mul_ballotCatalan_eq_mul_choose (k d : ℕ) :
    (2 * k + d + 1) * ballotCatalan k d =
      (d + 1) * (2 * k + d + 1).choose (k + d + 1) := by
  rw [← card_strictBallotWords_eq_ballotCatalan]
  have h := mul_card_strictBallotWords (u := k + d + 1) (d := k) (by omega)
  have hsum : k + d + 1 + k = 2 * k + d + 1 := by omega
  have hsub : k + d + 1 - k = d + 1 := by omega
  calc
    (2 * k + d + 1) * (strictBallotWords (k + d + 1) k).card
        = (k + d + 1 + k) * (strictBallotWords (k + d + 1) k).card := by
          congr 1; omega
    _ = (k + d + 1 - k) * (k + d + 1 + k).choose (k + d + 1) := h
    _ = (d + 1) * (2 * k + d + 1).choose (k + d + 1) := by
          rw [hsum, hsub]

/-- At `d = 0`, `ballotCatalan k 0` specializes to the ordinary Catalan number `catalan k`. -/
@[simp, grind =]
theorem ballotCatalan_zero_right (k : ℕ) : ballotCatalan k 0 = catalan k := by
  have hcat := succ_mul_catalan_eq_centralBinom k
  have hfac := card_strictBallotWords_mul_factorial k 0
  rw [card_strictBallotWords_eq_ballotCatalan k 0] at hfac
  simp only [Nat.add_zero, zero_add, one_mul] at hfac
  have hcb : k.centralBinom * (k ! * k !) = (2 * k)! := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k k)
    rw [Nat.centralBinom, Nat.two_mul, ← Nat.mul_assoc]
    simpa using hc
  have hpos : 0 < k ! * (k + 1)! :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1))
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    ballotCatalan k 0 * (k ! * (k + 1)!) = (2 * k)! := hfac
    _ = k.centralBinom * (k ! * k !) := hcb.symm
    _ = ((k + 1) * catalan k) * (k ! * k !) := by rw [← hcat]
    _ = catalan k * (k ! * ((k + 1) * k !)) := by ring
    _ = catalan k * (k ! * (k + 1)!) := by rw [Nat.factorial_succ]

/-- At `k = 0`, `ballotCatalan 0 d = 1` for every `d : ℕ`. -/
@[simp, grind =]
theorem ballotCatalan_zero_left (d : ℕ) : ballotCatalan 0 d = 1 := by
  have hmul := mul_ballotCatalan_eq_mul_choose 0 d
  simp only [mul_zero, zero_add, Nat.choose_self, mul_one] at hmul
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d + 1) (hmul.trans (mul_one _).symm)

/-- Real factorial ratio formula for the generalized Catalan numbers:
`(ballotCatalan k d : ℝ) = (d + 1) * (2 * k + d)! / (k! * (k + d + 1)!)`. -/
theorem ballotCatalan_cast_real (k d : ℕ) :
    (ballotCatalan k d : ℝ) =
      ((d + 1 : ℝ) * ((2 * k + d)! : ℝ)) / ((k ! : ℝ) * ((k + d + 1)! : ℝ)) := by
  have hdvd := factorial_mul_dvd_ballotCatalan_num k d
  have hden_ne : ((k ! * (k + d + 1)! : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (k + d + 1))
  rw [ballotCatalan_def, Nat.cast_div hdvd hden_ne]
  push_cast
  rfl

/-- Real factorial ratio formula for the ordinary Catalan numbers:
`(catalan k : ℝ) = (2 * k)! / (k! * (k + 1)!)`. -/
theorem catalan_cast_real (k : ℕ) :
    (catalan k : ℝ) = ((2 * k)! : ℝ) / ((k ! : ℝ) * ((k + 1)! : ℝ)) := by
  rw [← ballotCatalan_zero_right k, ballotCatalan_cast_real]
  simp

/-- Strict positivity `0 < ballotCatalan k d` for all `k, d : ℕ`. -/
theorem ballotCatalan_pos (k d : ℕ) : 0 < ballotCatalan k d := by
  have hmul := mul_ballotCatalan_eq_mul_choose k d
  have hrhs : 0 < (d + 1) * (2 * k + d + 1).choose (k + d + 1) :=
    Nat.mul_pos (Nat.succ_pos d) (Nat.choose_pos (by omega))
  rw [← hmul] at hrhs
  exact Nat.pos_of_mul_pos_left hrhs

/-- Binomial-difference representation of `ballotCatalan k d`:
`ballotCatalan k d = (2 * k + d).choose (k + d) - (2 * k + d).choose (k + d + 1)`. -/
private lemma ballotCatalan_eq_choose_sub (k d : ℕ) :
    ballotCatalan k d =
      (2 * k + d).choose (k + d) - (2 * k + d).choose (k + d + 1) := by
  rw [← card_strictBallotWords_eq_ballotCatalan,
    card_strictBallotWords_eq_sub (by omega)]
  have h1 : k + d + 1 + k - 1 = 2 * k + d := by omega
  have h2 : k + d + 1 - 1 = k + d := by omega
  rw [h1, h2]

/-- Boundary shift identity `ballotCatalan (k + 1) 0 = ballotCatalan k 1`. -/
theorem ballotCatalan_succ_zero (k : ℕ) :
    ballotCatalan (k + 1) 0 = ballotCatalan k 1 := by
  have hp := ballotCatalan_pos k 1
  rw [ballotCatalan_eq_choose_sub] at hp
  rw [ballotCatalan_eq_choose_sub, ballotCatalan_eq_choose_sub]
  have h1 : 2 * (k + 1) + 0 = (2 * k + 1) + 1 := by omega
  have h2 : k + 1 + 0 = k + 1 := by omega
  rw [h1, h2, Nat.choose_succ_succ (2 * k + 1) k, Nat.choose_succ_succ (2 * k + 1) (k + 1)]
  have hs1 : k.succ = k + 1 := rfl
  have hs2 : (k + 1).succ = k + 1 + 1 := rfl
  rw [hs1, hs2]
  have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]; congr 1; omega
  omega

/-- Pascal-step recurrence for the generalized Catalan numbers:
`ballotCatalan (k + 1) (d + 1) = ballotCatalan (k + 1) d + ballotCatalan k (d + 2)`. -/
theorem ballotCatalan_succ_succ (k d : ℕ) :
    ballotCatalan (k + 1) (d + 1) =
      ballotCatalan (k + 1) d + ballotCatalan k (d + 2) := by
  have hp1 := ballotCatalan_pos (k + 1) d
  have hp2 := ballotCatalan_pos k (d + 2)
  rw [ballotCatalan_eq_choose_sub] at hp1 hp2
  rw [ballotCatalan_eq_choose_sub, ballotCatalan_eq_choose_sub, ballotCatalan_eq_choose_sub]
  have ha1 : 2 * (k + 1) + (d + 1) = (2 * k + d + 2) + 1 := by omega
  have ha2 : (k + 1) + (d + 1) = (k + d + 1) + 1 := by omega
  have hb1 : 2 * (k + 1) + d = 2 * k + d + 2 := by omega
  have hb2 : (k + 1) + d = k + d + 1 := by omega
  have hc1 : 2 * k + (d + 2) = 2 * k + d + 2 := by omega
  have hc2 : k + (d + 2) = k + d + 2 := by omega
  rw [hb1, hb2] at hp1 ⊢
  rw [hc1, hc2] at hp2 ⊢
  rw [ha1, ha2,
    Nat.choose_succ_succ (2 * k + d + 2) (k + d + 1),
    Nat.choose_succ_succ (2 * k + d + 2) (k + d + 2)]
  have hs0 : k + d + 1 + 1 = k + d + 2 := rfl
  have hs1 : (k + d + 1).succ = k + d + 2 := rfl
  have hs2 : (k + d + 2).succ = k + d + 2 + 1 := rfl
  rw [hs0] at hp1 ⊢
  rw [hs1, hs2]
  omega

/-- Exponential upper bound `ballotCatalan k d ≤ 2 ^ (2 * k + d + 1)`. -/
theorem ballotCatalan_le_two_pow (k d : ℕ) :
    ballotCatalan k d ≤ 2 ^ (2 * k + d + 1) := by
  calc
    ballotCatalan k d ≤ (2 * k + d + 1).choose (k + d + 1) := by
      have hmul := mul_ballotCatalan_eq_mul_choose k d
      have hle : (d + 1) * ballotCatalan k d ≤ (2 * k + d + 1) * ballotCatalan k d :=
        Nat.mul_le_mul_right _ (by omega)
      rw [hmul] at hle
      exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos d)
    _ ≤ 2 ^ (2 * k + d + 1) := Nat.choose_le_two_pow _ _

/-! ### 2. Fair-Coin Catalan Hypergeometric Series Evaluations -/

/-- Auxiliary identity `(1 / 2 : ℝ) ^ (2 * k + 1) = (1 / 2) / 4 ^ k`. -/
private lemma half_pow_two_mul_add_one (k : ℕ) :
    (1 / 2 : ℝ) ^ (2 * k + 1) = (1 / 2 : ℝ) / (4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, ih, pow_succ]
    norm_num
    ring

/-- Auxiliary identity expressing `(2 * k)! / (4 ^ k * k!)` via `Γ(1 / 2 + k) / Γ(1 / 2)`. -/
private lemma gamma_half_add_nat_eq (k : ℕ) :
    Real.Gamma (1 / 2 + (k : ℝ)) / Real.Gamma (1 / 2) =
      ((2 * k)! : ℝ) / ((4 : ℝ) ^ k * (k ! : ℝ)) := by
  rw [Real.Gamma_add_nat_div (by positivity : (0 : ℝ) < 1 / 2) k]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hfac : ((2 * (k + 1))! : ℝ) =
        ((2 * k + 2 : ℝ) * (2 * k + 1 : ℝ)) * ((2 * k)! : ℝ) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hkfac : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h4 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := pow_succ' 4 k
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have h4_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [hfac, hkfac, h4]
    field_simp [hk_ne, h4_ne, hk1_ne]
    ring

/-- Pointwise rewrite identifying the fair-coin Catalan hitting probability with `1 / 2` times the
`${}_2F_1(1 / 2, 1; 2; 1)$` Gamma-ratio term. -/
private lemma catalan_fair_prob_eq_hypergeom (k : ℕ) :
    (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) =
      ((1 / 2 : ℝ) / Real.Gamma (1 / 2)) *
        ((Real.Gamma (1 / 2 + k) * Real.Gamma (1 + k)) /
          ((k ! : ℝ) * Real.Gamma (2 + k))) := by
  have hg1 : Real.Gamma (1 + (k : ℝ)) = (k ! : ℝ) := by
    rw [add_comm, Real.Gamma_nat_eq_factorial]
  have hg2 : Real.Gamma (2 + (k : ℝ)) = ((k + 1)! : ℝ) := by
    rw [show (2 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  have hgh := gamma_half_add_nat_eq k
  have hg_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have h4_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [catalan_cast_real, half_pow_two_mul_add_one, hg1, hg2]
  have hgh' : Real.Gamma (1 / 2 + (k : ℝ)) =
      (((2 * k)! : ℝ) / ((4 : ℝ) ^ k * (k ! : ℝ))) * Real.Gamma (1 / 2) :=
    (div_eq_iff hg_ne).mp hgh
  rw [hgh']
  field_simp [hg_ne, hk_ne, hk1_ne, h4_ne]

/-- Summability of the fair-coin Catalan first-passage probabilities
`k ↦ catalan k * (1 / 2) ^ (2 * k + 1)`. -/
theorem summable_catalan_fair_prob :
    Summable fun k : ℕ ↦ (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
  simp_rw [catalan_fair_prob_eq_hypergeom]
  exact (Real.summable_gaussHypergeom_one (by norm_num) (by norm_num) (by norm_num)).mul_left _

/-- The fair-coin Catalan first-passage probabilities sum to `1`:
`∑' k, catalan k * (1 / 2) ^ (2 * k + 1) = 1`. -/
theorem tsum_catalan_fair_prob :
    (∑' k : ℕ, (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1)) = 1 := by
  simp_rw [catalan_fair_prob_eq_hypergeom]
  rw [tsum_mul_left, Real.tsum_gaussHypergeom_one (by norm_num) (by norm_num) (by norm_num)]
  have hsub1 : (2 : ℝ) - 1 / 2 - 1 = 1 / 2 := by norm_num
  have hsub2 : (2 : ℝ) - 1 / 2 = 1 / 2 + 1 := by norm_num
  have hsub3 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [hsub1, hsub2, hsub3, Real.Gamma_add_one (by positivity : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one]
  have hg_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hg_ne]

/-- Pointwise rewrite identifying Propp's fair-coin win-rate summand with `(1 / 4) / Γ(1 / 2)`
times the `${}_2F_1(1 / 2, 1 / 2; 3 / 2; 1)$` Gamma-ratio term. -/
private lemma catalan_fair_heads_ratio_eq_hypergeom (k : ℕ) :
    (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) * (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) =
      ((1 / 4 : ℝ) / Real.Gamma (1 / 2)) *
        ((Real.Gamma (1 / 2 + k) * Real.Gamma (1 / 2 + k)) /
          ((k ! : ℝ) * Real.Gamma (3 / 2 + k))) := by
  have h32 : Real.Gamma (3 / 2 + (k : ℝ)) =
      (1 / 2 + (k : ℝ)) * Real.Gamma (1 / 2 + (k : ℝ)) := by
    rw [show (3 / 2 : ℝ) + (k : ℝ) = (1 / 2 + (k : ℝ)) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
  have hgk_ne : Real.Gamma (1 / 2 + (k : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg_ne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgh' : Real.Gamma (1 / 2 + (k : ℝ)) =
      (((2 * k)! : ℝ) / ((4 : ℝ) ^ k * (k ! : ℝ))) * Real.Gamma (1 / 2) :=
    (div_eq_iff hg_ne).mp (gamma_half_add_nat_eq k)
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have h2k1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h12_ne : (1 / 2 : ℝ) + (k : ℝ) ≠ 0 := by positivity
  have hcancell : (Real.Gamma (1 / 2 + k) * Real.Gamma (1 / 2 + k)) /
        ((k ! : ℝ) * Real.Gamma (3 / 2 + k)) =
      Real.Gamma (1 / 2 + k) / ((k ! : ℝ) * (1 / 2 + (k : ℝ))) := by
    rw [h32]
    field_simp [hgk_ne, hk_ne, h12_ne]
  rw [hcancell, hgh', catalan_cast_real, Nat.factorial_succ, half_pow_two_mul_add_one]
  push_cast
  field_simp [hg_ne, hk_ne, hk1_ne, h4_ne, h2k1_ne, h12_ne]
  ring

/-- Summability of Propp's fair-coin expected win-rate series
`k ↦ catalan k * (1 / 2) ^ (2 * k + 1) * ((k + 1) / (2 * k + 1))`. -/
theorem summable_catalan_fair_heads_ratio :
    Summable fun k : ℕ ↦
      (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) * (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) := by
  simp_rw [catalan_fair_heads_ratio_eq_hypergeom]
  exact (Real.summable_gaussHypergeom_one (by norm_num) (by norm_num) (by norm_num)).mul_left _

/-- **Propp's Fair-Coin Win-Rate Series Identity**:
`∑' k, catalan k * (1 / 2) ^ (2 * k + 1) * ((k + 1) / (2 * k + 1)) = π / 4`. -/
theorem tsum_catalan_fair_heads_ratio :
    (∑' k : ℕ,
      (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) *
        (((k : ℝ) + 1) / (2 * (k : ℝ) + 1))) = Real.pi / 4 := by
  simp_rw [catalan_fair_heads_ratio_eq_hypergeom]
  rw [tsum_mul_left, Real.tsum_gaussHypergeom_one (by norm_num) (by norm_num) (by norm_num)]
  have hsub1 : (3 / 2 : ℝ) - 1 / 2 - 1 / 2 = 1 / 2 := by norm_num
  have hsub2 : (3 / 2 : ℝ) - 1 / 2 = 1 := by norm_num
  rw [hsub1, hsub2, Real.Gamma_one, Real.Gamma_one_half_eq]
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp [hsqrt_ne]
  nlinarith [hsq]

/-! ### 3. First-Passage Stopping Time, Heads Count, and Stopped Observables -/

/-- Canonical law on path space `ℕ → ℤ` of the coin-tossing nearest-neighbor walk started at `0`
with Heads probability `p : unitInterval`. -/
noncomputable def coinWalkLaw (p : unitInterval) : Measure (ℕ → ℤ) :=
  markovChainLaw (Measure.dirac (0 : ℤ)) (integerWalk p)

/-- Definitional expansion of `coinWalkLaw`. -/
theorem coinWalkLaw_def (p : unitInterval) :
    coinWalkLaw p = markovChainLaw (Measure.dirac (0 : ℤ)) (integerWalk p) := by
  rfl

instance (p : unitInterval) : IsProbabilityMeasure (coinWalkLaw p) := by
  rw [coinWalkLaw_def]
  infer_instance

/-- First-passage hitting time `τ_{d + 1}` at which the coin-tossing walk first reaches
`d + 1` (taking the value `⊤ : WithTop ℕ` if `d + 1` is never reached). -/
noncomputable def firstPassageTime (d : ℕ) (ω : ℕ → ℤ) : WithTop ℕ :=
  hittingAfter (fun k w ↦ w k) {((d + 1 : ℕ) : ℤ)} 0 ω

/-- Definitional expansion of `firstPassageTime`. -/
theorem firstPassageTime_def (d : ℕ) (ω : ℕ → ℤ) :
    firstPassageTime d ω = hittingAfter (fun k w ↦ w k) {((d + 1 : ℕ) : ℤ)} 0 ω := by
  rfl

/-- Characterization of the finite hitting event `firstPassageTime d ω = n`. -/
private lemma firstPassageTime_eq_coe_iff (d n : ℕ) (ω : ℕ → ℤ) :
    firstPassageTime d ω = (n : WithTop ℕ) ↔
      ω n = ((d + 1 : ℕ) : ℤ) ∧ ∀ m < n, ω m ≠ ((d + 1 : ℕ) : ℤ) := by
  rw [firstPassageTime_def]
  constructor
  · intro hτ
    have hne : hittingAfter (fun k (w : ℕ → ℤ) ↦ w k) {((d + 1 : ℕ) : ℤ)} 0 ω ≠ ⊤ := by
      rw [hτ]; exact WithTop.coe_ne_top
    have hmem : ω n = ((d + 1 : ℕ) : ℤ) := by
      have hm := hittingAfter_mem_set_of_ne_top hne
      rw [hτ] at hm
      exact hm
    refine ⟨hmem, fun m hmn hmw ↦ ?_⟩
    exact notMem_of_lt_hittingAfter (by rw [hτ]; exact WithTop.coe_lt_coe.mpr hmn)
      (Nat.zero_le m) hmw
  · rintro ⟨hn_eq, havoid⟩
    have hle : hittingAfter (fun k w ↦ w k) {((d + 1 : ℕ) : ℤ)} 0 ω ≤ (n : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le n) hn_eq
    refine le_antisymm hle ?_
    cases hτ : hittingAfter (fun k w ↦ w k) {((d + 1 : ℕ) : ℤ)} 0 ω with
    | top => simp
    | coe m =>
      rw [hτ] at hle
      rcases eq_or_lt_of_le (WithTop.coe_le_coe.mp hle) with rfl | hlt
      · exact le_rfl
      · have hne : hittingAfter (fun k (w : ℕ → ℤ) ↦ w k) {((d + 1 : ℕ) : ℤ)} 0 ω ≠ ⊤ := by
          rw [hτ]; exact WithTop.coe_ne_top
        have hm : ω m = ((d + 1 : ℕ) : ℤ) := by
          have hm' := hittingAfter_mem_set_of_ne_top hne
          rw [hτ] at hm'
          exact hm'
        exact absurd hm (havoid m hlt)

/-- Measurability of the finite first-passage fiber `{ω | firstPassageTime d ω = n}`. -/
theorem measurableSet_firstPassageTime_eq_coe (d n : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | firstPassageTime d ω = (n : WithTop ℕ)} := by
  have heq : {ω : ℕ → ℤ | firstPassageTime d ω = (n : WithTop ℕ)} =
      {ω | ω n = ((d + 1 : ℕ) : ℤ)} ∩
        ⋂ i : Fin n, {ω : ℕ → ℤ | ω i.1 ≠ ((d + 1 : ℕ) : ℤ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, firstPassageTime_eq_coe_iff]
    exact and_congr Iff.rfl ⟨fun h i ↦ h i.1 i.2, fun h m hm ↦ h ⟨m, hm⟩⟩
  rw [heq]
  refine (measurableSet_eq_fun (measurable_pi_apply n) measurable_const).inter ?_
  exact MeasurableSet.iInter fun i ↦
    (measurableSet_eq_fun (measurable_pi_apply i.1) measurable_const).compl

/-- Measurability of the event `{ω | firstPassageTime d ω ≠ ⊤}` of finite termination. -/
theorem measurableSet_firstPassageTime_ne_top (d : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | firstPassageTime d ω ≠ ⊤} := by
  have heq : {ω : ℕ → ℤ | firstPassageTime d ω ≠ ⊤} =
      ⋃ n : ℕ, {ω : ℕ → ℤ | firstPassageTime d ω = (n : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases firstPassageTime d ω with
    | top => simp
    | coe n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ WithTop.coe_ne_top⟩
  rw [heq]
  exact MeasurableSet.iUnion (measurableSet_firstPassageTime_eq_coe d)

/-- Measurability of the non-termination event `{ω | firstPassageTime d ω = ⊤}`. -/
theorem measurableSet_firstPassageTime_eq_top (d : ℕ) :
    MeasurableSet {ω : ℕ → ℤ | firstPassageTime d ω = ⊤} := by
  have heq : {ω : ℕ → ℤ | firstPassageTime d ω = ⊤} =
      {ω : ℕ → ℤ | firstPassageTime d ω ≠ ⊤}ᶜ := by
    ext ω; simp
  rw [heq]
  exact (measurableSet_firstPassageTime_ne_top d).compl

/-- Measurability of `firstPassageTime d` into the Borel space `WithTop ℕ`. -/
theorem measurable_firstPassageTime (d : ℕ) :
    Measurable (firstPassageTime d) := by
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top => exact measurableSet_firstPassageTime_eq_top d
  | coe n => exact measurableSet_firstPassageTime_eq_coe d n

/-- Cumulative number of Heads (`+1` increments `ω (i + 1) - ω i = 1`) during the first `n` steps
of a trajectory `ω : ℕ → ℤ`. -/
def headsCount (n : ℕ) (ω : ℕ → ℤ) : ℕ :=
  #{i ∈ Finset.range n | ω (i + 1) - ω i = 1}

/-- Definitional expansion of `headsCount`. -/
theorem headsCount_def (n : ℕ) (ω : ℕ → ℤ) :
    headsCount n ω = #{i ∈ Finset.range n | ω (i + 1) - ω i = 1} := by
  rfl

/-- At `n = 0` tosses, `headsCount 0 ω = 0`. -/
@[simp, grind =]
theorem headsCount_zero (ω : ℕ → ℤ) : headsCount 0 ω = 0 := by
  simp [headsCount]

/-- The number of Heads in `n` tosses is at most `n`. -/
theorem headsCount_le (n : ℕ) (ω : ℕ → ℤ) : headsCount n ω ≤ n := by
  rw [headsCount_def]
  exact (card_filter_le (Finset.range n) _).trans (by simp)

/-- Measurability of `ω ↦ headsCount n ω`. -/
theorem measurable_headsCount (n : ℕ) : Measurable (headsCount n) := by
  have heq : headsCount n = fun ω : ℕ → ℤ ↦
      ∑ i ∈ Finset.range n, if ω (i + 1) - ω i = 1 then (1 : ℕ) else 0 := by
    ext ω
    simp [headsCount]
  rw [heq]
  refine Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_eq_fun
    ((measurable_pi_apply (i + 1)).sub (measurable_pi_apply i)) measurable_const

/-- Stopped rising-factorial observable `(#H)_r / (#H + #T)_r` recorded upon first reaching `1`
(`d = 0`), defaulting to `0` on non-terminating paths (`firstPassageTime 0 ω = ⊤`). -/
noncomputable def stoppedRisingRatio (r : ℕ) (ω : ℕ → ℤ) : ℝ :=
  match firstPassageTime 0 ω with
  | (n : ℕ) => ((headsCount n ω).ascFactorial r : ℝ) / (n.ascFactorial r : ℝ)
  | ⊤ => 0

/-- Definitional expansion of `stoppedRisingRatio`. -/
theorem stoppedRisingRatio_def (r : ℕ) (ω : ℕ → ℤ) :
    stoppedRisingRatio r ω =
      match firstPassageTime 0 ω with
      | (n : ℕ) => ((headsCount n ω).ascFactorial r : ℝ) / (n.ascFactorial r : ℝ)
      | ⊤ => 0 := by
  rfl

/-- Nonnegativity of `stoppedRisingRatio r ω`. -/
theorem stoppedRisingRatio_nonneg (r : ℕ) (ω : ℕ → ℤ) :
    0 ≤ stoppedRisingRatio r ω := by
  rw [stoppedRisingRatio_def]
  cases firstPassageTime 0 ω with
  | top => exact le_rfl
  | coe n => exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `stoppedRisingRatio r ω ≤ 1` for all `r : ℕ` and `ω : ℕ → ℤ`. -/
theorem stoppedRisingRatio_le_one (r : ℕ) (ω : ℕ → ℤ) :
    stoppedRisingRatio r ω ≤ 1 := by
  rw [stoppedRisingRatio_def]
  cases firstPassageTime 0 ω with
  | top => exact zero_le_one
  | coe n =>
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        have hh0 : headsCount 0 ω = 0 := headsCount_zero ω
        simp [hh0, Nat.zero_ascFactorial]
      · have hden_pos : (0 : ℝ) < (n.ascFactorial r : ℝ) := by
          exact_mod_cast lt_of_lt_of_le (Nat.pow_pos hn) (Nat.pow_succ_le_ascFactorial n r)
        rw [div_le_one hden_pos]
        exact_mod_cast Nat.ascFactorial_le r (headsCount_le n ω)

/-- Stopped win-rate observable `#H / (#H + #T)` recorded upon first reaching `d + 1`, defaulting
to `0` on non-terminating paths (`firstPassageTime d ω = ⊤`). -/
noncomputable def stoppedWinRate (d : ℕ) (ω : ℕ → ℤ) : ℝ :=
  match firstPassageTime d ω with
  | (n : ℕ) => (headsCount n ω : ℝ) / (n : ℝ)
  | ⊤ => 0

/-- Definitional expansion of `stoppedWinRate`. -/
theorem stoppedWinRate_def (d : ℕ) (ω : ℕ → ℤ) :
    stoppedWinRate d ω =
      match firstPassageTime d ω with
      | (n : ℕ) => (headsCount n ω : ℝ) / (n : ℝ)
      | ⊤ => 0 := by
  rfl

/-- At `d = 0`, `stoppedWinRate 0` coincides with `stoppedRisingRatio 1`. -/
@[simp, grind =]
theorem stoppedWinRate_zero : stoppedWinRate 0 = stoppedRisingRatio 1 := by
  ext ω
  rw [stoppedWinRate_def, stoppedRisingRatio_def]
  cases firstPassageTime 0 ω with
  | top => rfl
  | coe n => simp [Nat.ascFactorial_succ, Nat.ascFactorial_zero]

/-- Nonnegativity of `stoppedWinRate d ω`. -/
theorem stoppedWinRate_nonneg (d : ℕ) (ω : ℕ → ℤ) :
    0 ≤ stoppedWinRate d ω := by
  rw [stoppedWinRate_def]
  cases firstPassageTime d ω with
  | top => exact le_rfl
  | coe n => exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound `stoppedWinRate d ω ≤ 1` for all `d : ℕ` and `ω : ℕ → ℤ`. -/
theorem stoppedWinRate_le_one (d : ℕ) (ω : ℕ → ℤ) :
    stoppedWinRate d ω ≤ 1 := by
  rw [stoppedWinRate_def]
  cases firstPassageTime d ω with
  | top => exact zero_le_one
  | coe n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact_mod_cast headsCount_le n ω

/-- Exact first-passage hitting-time distribution (`Measure.real` form): under `coinWalkLaw p`,
the probability of hitting `d + 1` for the first time at step `2 * k + d + 1` equals
`ballotCatalan k d * (1 - p) ^ k * p ^ (k + d + 1)`. -/
theorem coinWalkLaw_real_firstPassageTime_eq (p : unitInterval) (d k : ℕ) :
    (coinWalkLaw p).real
        {ω | firstPassageTime d ω = ((2 * k + d + 1 : ℕ) : WithTop ℕ)} =
      (ballotCatalan k d : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (k + d + 1) := by
  set n := 2 * k + d + 1
  have hn_pos : 0 < n := by omega
  have hok := integerWalk_hittingAfter_eq_div_real p 0 (d + 1) hn_pos
  simp only [zero_add] at hok
  change (coinWalkLaw p).real {ω | firstPassageTime d ω = (n : WithTop ℕ)} =
    ((d + 1 : ℕ) : ℝ) / (n : ℝ) * (coinWalkLaw p).real {ω | ω n = ((d + 1 : ℕ) : ℤ)} at hok
  rw [hok]
  have hend : (coinWalkLaw p).real {ω | ω n = ((d + 1 : ℕ) : ℤ)} =
      (n.choose (k + d + 1) : ℝ) * (p : ℝ) ^ (k + d + 1) * (1 - (p : ℝ)) ^ k := by
    rw [measureReal_def, coinWalkLaw_def, Measure.markovChainLaw_setOf_apply_eq_comp,
      Measure.dirac_bind (Kernel.measurable _)]
    have hsing := integerWalk_pow_apply_singleton p n (k + d + 1) 0
    have h1 : (0 : ℤ) + 2 * ((k + d + 1 : ℕ) : ℤ) - (n : ℤ) = ((d + 1 : ℕ) : ℤ) := by omega
    have h2 : n - (k + d + 1) = k := by omega
    rw [h1, h2] at hsing
    rw [hsing, ENNReal.toReal_ofReal]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
      (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  rw [hend]
  have hbal : ((d + 1 : ℕ) : ℝ) / (n : ℝ) * (n.choose (k + d + 1) : ℝ) =
      (ballotCatalan k d : ℝ) := by
    have hmul := congrArg (Nat.cast (R := ℝ)) (mul_ballotCatalan_eq_mul_choose k d)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    change ((n * ballotCatalan k d : ℕ) : ℝ) =
      (((d + 1) * n.choose (k + d + 1) : ℕ) : ℝ) at hmul
    push_cast at hmul
    rw [div_mul_eq_mul_div, div_eq_iff hn_ne]
    push_cast
    linarith
  calc
    ((d + 1 : ℕ) : ℝ) / (n : ℝ) *
        ((n.choose (k + d + 1) : ℝ) * (p : ℝ) ^ (k + d + 1) * (1 - (p : ℝ)) ^ k)
        = (((d + 1 : ℕ) : ℝ) / (n : ℝ) * (n.choose (k + d + 1) : ℝ)) *
            (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (k + d + 1) := by ring
    _ = (ballotCatalan k d : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (k + d + 1) := by rw [hbal]

/-- Exact first-passage hitting-time distribution (`ℝ≥0∞` form). -/
theorem coinWalkLaw_firstPassageTime_eq (p : unitInterval) (d k : ℕ) :
    coinWalkLaw p {ω | firstPassageTime d ω = ((2 * k + d + 1 : ℕ) : WithTop ℕ)} =
      ENNReal.ofReal ((ballotCatalan k d : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (k + d + 1)) := by
  have hne : coinWalkLaw p
      {ω | firstPassageTime d ω = ((2 * k + d + 1 : ℕ) : WithTop ℕ)} ≠ ⊤ :=
    measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hne, ← measureReal_def, coinWalkLaw_real_firstPassageTime_eq]

/-- Parity and threshold vanishing: if `n` is not of the form `2 * k + d + 1`, then the walk has
zero probability of hitting `d + 1` for the first time at step `n`. -/
theorem coinWalkLaw_firstPassageTime_eq_zero_of_not_form (p : unitInterval) (d n : ℕ)
    (hn : ¬ ∃ k, n = 2 * k + d + 1) :
    coinWalkLaw p {ω | firstPassageTime d ω = (n : WithTop ℕ)} = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hsub : {ω : ℕ → ℤ | firstPassageTime d ω = (0 : WithTop ℕ)} ⊆ {ω | ω 0 ≠ 0} := by
      intro ω hω h0
      have hm := (firstPassageTime_eq_coe_iff d 0 ω).mp hω
      omega
    refine measure_mono_null hsub ?_
    rw [coinWalkLaw_def]
    simpa only [ae_iff, ne_eq] using markovChainLaw_dirac_ae_apply_zero (integerWalk p) (0 : ℤ)
  · have hok := integerWalk_otter_kemperman p 0 (d + 1) n
    simp only [zero_add] at hok
    have hend0 : markovChainLaw (Measure.dirac (0 : ℤ)) (integerWalk p)
        {ω | ω n = ((d + 1 : ℕ) : ℤ)} = 0 := by
      rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (Kernel.measurable _),
        integerWalk_pow_apply_singleton_eq_zero p n 0 ((d + 1 : ℕ) : ℤ)]
      rintro ⟨u, hun, hua⟩
      have hk : n = 2 * (n - u) + d + 1 := by omega
      exact hn ⟨n - u, hk⟩
    rw [hend0, mul_zero, mul_eq_zero] at hok
    rcases hok with hcast | hmeas
    · exact absurd (Nat.cast_eq_zero.mp hcast) hn_pos.ne'
    · exact hmeas

/-- Equivalence between step-increment counts indexed by `Fin n` and `headsCount n ω`. -/
private lemma card_fin_step_eq_headsCount (n : ℕ) (ω : ℕ → ℤ) :
    #{i : Fin n | ω i.succ.1 - ω i.castSucc.1 = 1} = headsCount n ω := by
  rw [headsCount_def]
  refine card_bij (fun i _ ↦ i.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro i hi
    exact mem_filter.mpr ⟨Finset.mem_range.mpr i.2, (mem_filter.mp hi).2⟩
  · intro m hm
    rcases mem_filter.mp hm with ⟨hmr, hstep⟩
    exact ⟨⟨m, Finset.mem_range.mp hmr⟩, mem_filter.mpr ⟨mem_univ _, hstep⟩, rfl⟩

/-- Along any finite binary trajectory `binaryWalkPos 0 ε`, `headsCount n` equals the number of
`true` bits in `ε : Fin n → Bool`. -/
private lemma headsCount_binaryWalkPos {n : ℕ} (ε : Fin n → Bool) :
    headsCount n (binaryWalkPos 0 ε) = #{j : Fin n | ε j = true} := by
  rw [← card_fin_step_eq_headsCount]
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
  rw [binaryWalkPos_succ_of_lt 0 ε i.2, add_sub_cancel_left]
  cases ε i <;> simp

/-- On the event `firstPassageTime d ω = 2 * k + d + 1`, the cumulative heads count
`headsCount (2 * k + d + 1) ω` almost surely equals `k + d + 1`. -/
theorem coinWalkLaw_firstPassageTime_inter_headsCount_ne_eq_zero (p : unitInterval) (d k : ℕ) :
    coinWalkLaw p
        {ω | firstPassageTime d ω = ((2 * k + d + 1 : ℕ) : WithTop ℕ) ∧
          headsCount (2 * k + d + 1) ω ≠ k + d + 1} = 0 := by
  classical
  set n := 2 * k + d + 1
  have hsub : {ω : ℕ → ℤ | firstPassageTime d ω = (n : WithTop ℕ) ∧
        headsCount n ω ≠ k + d + 1} ⊆
      {ω : ℕ → ℤ | ω (Fin.last n).1 = ((d + 1 : ℕ) : ℤ) ∧
        #{i : Fin n | ω i.succ.1 - ω i.castSucc.1 = 1} ≠ k + d + 1} := by
    intro ω ⟨hτ, hne⟩
    exact ⟨((firstPassageTime_eq_coe_iff d n ω).mp hτ).1, by rwa [card_fin_step_eq_headsCount]⟩
  refine measure_mono_null hsub ?_
  rw [coinWalkLaw_def,
    markovChainLaw_integerWalk_prefix_event p 0 n
      (fun w ↦ w (Fin.last n) = ((d + 1 : ℕ) : ℤ) ∧
        #{i : Fin n | w i.succ - w i.castSucc = 1} ≠ k + d + 1)]
  have hempty : ({ε : Fin n → Bool |
      binaryWalkPos 0 ε (Fin.last n).1 = ((d + 1 : ℕ) : ℤ) ∧
        #{i : Fin n | binaryWalkPos 0 ε i.succ.1 -
          binaryWalkPos 0 ε i.castSucc.1 = 1} ≠ k + d + 1} : Finset (Fin n → Bool)) = ∅ := by
    ext ε
    simp only [mem_filter, mem_univ, true_and, Fin.val_last, notMem_empty, iff_false, not_and]
    intro hend hne
    rw [binaryWalkPos_end] at hend
    rw [card_fin_step_eq_headsCount, headsCount_binaryWalkPos] at hne
    omega
  rw [hempty]
  simp

/-! ### 4. Total Hitting Probability and Almost-Sure Termination -/

/-- Total hitting probability series
`totalHittingProb d p = ∑' k, ballotCatalan k d * (1 - p) ^ k * p ^ (k + d + 1)`. -/
noncomputable def totalHittingProb (d : ℕ) (p : ℝ) : ℝ :=
  ∑' k : ℕ, (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1)

/-- Definitional expansion of `totalHittingProb`. -/
theorem totalHittingProb_def (d : ℕ) (p : ℝ) :
    totalHittingProb d p =
      ∑' k : ℕ, (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) := by
  rfl

/-- Fair-coin summability of the generalized Catalan probabilities for every threshold `d : ℕ`. -/
private lemma summable_ballotCatalan_fair (d : ℕ) :
    Summable fun k : ℕ ↦
      (ballotCatalan k d : ℝ) * (1 - (1 / 2 : ℝ)) ^ k * (1 / 2 : ℝ) ^ (k + d + 1) := by
  have heq : ∀ d : ℕ, (fun k : ℕ ↦
      (ballotCatalan k d : ℝ) * (1 - (1 / 2 : ℝ)) ^ k * (1 / 2 : ℝ) ^ (k + d + 1)) =
      fun k : ℕ ↦ (ballotCatalan k d : ℝ) * (1 / 2 : ℝ) ^ (2 * k + d + 1) := by
    intro d
    ext k
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      show k + (k + d + 1) = 2 * k + d + 1 by omega]
  rw [heq d]
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d
    · simpa only [ballotCatalan_zero_right, Nat.add_zero] using summable_catalan_fair_prob
    · have hshift : (fun k : ℕ ↦ (ballotCatalan k 1 : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1 + 1)) =
          fun k : ℕ ↦ (2 : ℝ) * ((catalan (k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * (k + 1) + 1)) := by
        ext k
        rw [← ballotCatalan_succ_zero k, ballotCatalan_zero_right]
        rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, pow_succ]
        ring
      rw [hshift]
      exact ((summable_nat_add_iff 1).mpr summable_catalan_fair_prob).mul_left 2
    · have hd0 : Summable fun k : ℕ ↦
          (ballotCatalan k d : ℝ) * (1 / 2 : ℝ) ^ (2 * k + d + 1) := ih d (by omega)
      have hd1 : Summable fun k : ℕ ↦
          (ballotCatalan k (d + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * k + (d + 1) + 1) :=
        ih (d + 1) (by omega)
      have hrel : (fun k : ℕ ↦
          (ballotCatalan k (d + 2) : ℝ) * (1 / 2 : ℝ) ^ (2 * k + (d + 2) + 1)) =
          fun k : ℕ ↦
            (2 : ℝ) * ((ballotCatalan (k + 1) (d + 1) : ℝ) *
              (1 / 2 : ℝ) ^ (2 * (k + 1) + (d + 1) + 1)) -
            (ballotCatalan (k + 1) d : ℝ) *
              (1 / 2 : ℝ) ^ (2 * (k + 1) + d + 1) := by
        ext k
        have hrec : (ballotCatalan k (d + 2) : ℝ) =
            (ballotCatalan (k + 1) (d + 1) : ℝ) - (ballotCatalan (k + 1) d : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) (ballotCatalan_succ_succ k d)
          push_cast at this
          linarith
        have he1 : 2 * (k + 1) + (d + 1) + 1 = (2 * k + (d + 2) + 1) + 1 := by omega
        have he2 : 2 * (k + 1) + d + 1 = 2 * k + (d + 2) + 1 := by omega
        rw [hrec, he1, he2, pow_succ]
        ring
      rw [hrel]
      exact (((summable_nat_add_iff 1).mpr hd1).mul_left 2).sub
        ((summable_nat_add_iff 1).mpr hd0)

/-- Summability of the generalized Catalan first-passage probabilities across the entire closed
unit interval `p ∈ [0, 1]`. -/
theorem summable_ballotCatalan_prob (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Summable fun k : ℕ ↦ (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1) := by
  rcases hp with ⟨hp0, hp1⟩
  by_cases hph : p = 1 / 2
  · subst hph
    exact summable_ballotCatalan_fair d
  · have hqp_nn : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
    have hqp_lt : 4 * (p * (1 - p)) < 1 := by
      have hsq : 0 < (2 * p - 1) ^ 2 := sq_pos_of_ne_zero (by intro h; exact hph (by linarith))
      nlinarith
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hp1) _))
        (pow_nonneg hp0 _))
      (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) hqp_lt).mul_left
        ((2 : ℝ) ^ (d + 1) * p ^ (d + 1)))
    have hcat : (ballotCatalan k d : ℝ) ≤ (2 : ℝ) ^ (2 * k + d + 1) := by
      exact_mod_cast ballotCatalan_le_two_pow k d
    calc
      (ballotCatalan k d : ℝ) * (1 - p) ^ k * p ^ (k + d + 1)
          ≤ (2 : ℝ) ^ (2 * k + d + 1) * (1 - p) ^ k * p ^ (k + d + 1) := by
            gcongr
      _ = ((2 : ℝ) ^ (d + 1) * p ^ (d + 1)) * (4 * (p * (1 - p))) ^ k := by
            have h2k : 2 * k + d + 1 = 2 * k + (d + 1) := by omega
            have hkd : k + d + 1 = k + (d + 1) := by omega
            rw [h2k, hkd, pow_add, pow_mul, pow_add p k (d + 1), mul_pow, mul_pow]
            norm_num
            ring

/-- Under `coinWalkLaw p`, the real probability of eventually reaching `d + 1` equals
`totalHittingProb d p`. -/
theorem coinWalkLaw_real_firstPassageTime_ne_top (p : unitInterval) (d : ℕ) :
    (coinWalkLaw p).real {ω | firstPassageTime d ω ≠ ⊤} = totalHittingProb d (p : ℝ) := by
  have hiUnion : {ω : ℕ → ℤ | firstPassageTime d ω ≠ ⊤} =
      ⋃ n : ℕ, {ω : ℕ → ℤ | firstPassageTime d ω = (n : WithTop ℕ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases firstPassageTime d ω with
    | top => simp
    | coe n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ WithTop.coe_ne_top⟩
  have hdisj : Pairwise (Function.onFun Disjoint
      fun n : ℕ ↦ {ω : ℕ → ℤ | firstPassageTime d ω = (n : WithTop ℕ)}) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ω hm hn ↦ hmn ?_
    exact WithTop.coe_inj.mp (hm.symm.trans hn)
  have hmeas_enn : coinWalkLaw p {ω | firstPassageTime d ω ≠ ⊤} =
      ∑' k : ℕ, coinWalkLaw p
        {ω | firstPassageTime d ω = ((2 * k + d + 1 : ℕ) : WithTop ℕ)} := by
    rw [hiUnion, measure_iUnion hdisj (measurableSet_firstPassageTime_eq_coe d)]
    symm
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + d + 1) := fun k₁ k₂ h ↦ by
      dsimp only at h
      omega
    refine hinj.tsum_eq fun n (hn : coinWalkLaw p
        {ω | firstPassageTime d ω = (n : WithTop ℕ)} ≠ 0) ↦ ?_
    by_contra hrange
    have hn_zero := coinWalkLaw_firstPassageTime_eq_zero_of_not_form p d n
      (fun ⟨k, hk⟩ ↦ hrange ⟨k, hk.symm⟩)
    exact hn hn_zero
  have hnn : ∀ k : ℕ,
      0 ≤ (ballotCatalan k d : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (k + d + 1) :=
    fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))
      (pow_nonneg p.2.1 _)
  have hsum := summable_ballotCatalan_prob d ⟨p.2.1, p.2.2⟩
  rw [measureReal_def, hmeas_enn]
  simp_rw [coinWalkLaw_firstPassageTime_eq,
    ← ENNReal.ofReal_tsum_of_nonneg hnn hsum,
    ENNReal.toReal_ofReal (tsum_nonneg hnn), totalHittingProb_def]

/-- Upper bound `totalHittingProb d p ≤ 1` for every `p ∈ [0, 1]`. -/
private lemma totalHittingProb_le_one (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    totalHittingProb d p ≤ 1 := by
  let pu : unitInterval := ⟨p, hp⟩
  have h := coinWalkLaw_real_firstPassageTime_ne_top pu d
  change (coinWalkLaw pu).real {ω | firstPassageTime d ω ≠ ⊤} = totalHittingProb d p at h
  rw [← h]
  exact measureReal_le_one

/-- Evaluation of `totalHittingProb 0 p` for `p ∈ [1 / 2, 1]`. -/
private lemma totalHittingProb_zero_eq_one {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    totalHittingProb 0 p = 1 := by
  rcases hp with ⟨hp_half, hp1⟩
  have hrewrite : totalHittingProb 0 p =
      p * ∑' k : ℕ, (catalan k : ℝ) * (p * (1 - p)) ^ k := by
    rw [totalHittingProb_def, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [ballotCatalan_zero_right, Nat.add_zero, pow_succ, mul_pow]
    ring
  rcases eq_or_lt_of_le hp_half with rfl | hp_gt
  · rw [totalHittingProb_def]
    have heq : (fun k : ℕ ↦
        (ballotCatalan k 0 : ℝ) * (1 - (1 / 2 : ℝ)) ^ k * (1 / 2 : ℝ) ^ (k + 0 + 1)) =
        fun k : ℕ ↦ (catalan k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) := by
      ext k
      rw [ballotCatalan_zero_right, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        mul_assoc, ← pow_add, show k + (k + 0 + 1) = 2 * k + 1 by omega]
    rw [heq]
    exact tsum_catalan_fair_prob
  · rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
    · rw [totalHittingProb_def, tsum_eq_single 0]
      · simp
      · intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
        simp
    · set q := p * (1 - p)
      have hq_pos : 0 < q := mul_pos (by linarith) (by linarith)
      have hq_norm : ‖q‖ < (4 : ℝ)⁻¹ := by
        rw [Real.norm_of_nonneg hq_pos.le]
        have hsq : 0 < (2 * p - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
        nlinarith
      set c := ∑' k : ℕ, (catalan k : ℝ) * q ^ k
      have hquad := TauCeti.tsum_catalan_mul_pow_sq_mul_add_one hq_norm
      change c ^ 2 * q + 1 = c at hquad
      have hfac : (p * c - 1) * ((1 - p) * c - 1) = 0 := by
        have hqp : p * (1 - p) = q := rfl
        calc
          (p * c - 1) * ((1 - p) * c - 1)
              = p * (1 - p) * c ^ 2 - c + 1 := by ring
          _ = c ^ 2 * q + 1 - c := by rw [hqp]; ring
          _ = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hpc | h1pc
      · rw [hrewrite]; linarith
      · exfalso
        have hle1 : p * c ≤ 1 := by
          have hb := totalHittingProb_le_one 0 ⟨by linarith, hp1⟩
          rwa [hrewrite] at hb
        have hc_pos : 0 < c := by nlinarith
        have hlt : (1 - p) * c < p * c := mul_lt_mul_of_pos_right (by linarith) hc_pos
        linarith

/-- Evaluation of `totalHittingProb 0 p` for `p ∈ [0, 1 / 2)`. -/
private lemma totalHittingProb_zero_eq_div {p : ℝ} (hp : p ∈ Set.Ico 0 (1 / 2)) :
    totalHittingProb 0 p = p / (1 - p) := by
  rcases hp with ⟨hp0, hp_lt⟩
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [totalHittingProb_def]
  · have h1p_mem : 1 - p ∈ Set.Icc (1 / 2) 1 := ⟨by linarith, by linarith⟩
    have hsym := totalHittingProb_zero_eq_one h1p_mem
    have h1p_ne : 1 - p ≠ 0 := by linarith
    have hrel : (1 - p) * totalHittingProb 0 p = p * totalHittingProb 0 (1 - p) := by
      rw [totalHittingProb_def, totalHittingProb_def, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      simp only [Nat.add_zero]
      ring
    rw [hsym, mul_one] at hrel
    exact (eq_div_iff h1p_ne).mpr (by linarith)

/-- Shift identity connecting `totalHittingProb 1 p` and `totalHittingProb 0 p` for `p ∈ [0, 1]`. -/
private lemma totalHittingProb_one_rel {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (1 - p) * totalHittingProb 1 p = totalHittingProb 0 p - p := by
  have hs0 := summable_ballotCatalan_prob 0 hp
  rw [totalHittingProb_def, totalHittingProb_def, ← tsum_mul_left, hs0.tsum_eq_zero_add]
  have h0 : (ballotCatalan 0 0 : ℝ) * (1 - p) ^ 0 * p ^ (0 + 0 + 1) = p := by simp
  have heq : (∑' k : ℕ,
        (1 - p) * ((ballotCatalan k 1 : ℝ) * (1 - p) ^ k * p ^ (k + 1 + 1))) =
      ∑' k : ℕ,
        (ballotCatalan (k + 1) 0 : ℝ) * (1 - p) ^ (k + 1) * p ^ ((k + 1) + 0 + 1) := by
    refine tsum_congr fun k ↦ ?_
    rw [ballotCatalan_succ_zero, pow_succ]
    ring_nf
  rw [h0, heq]
  ring

/-- Three-term recurrence connecting `totalHittingProb (d + 2) p`, `totalHittingProb (d + 1) p`,
and `totalHittingProb d p` for `p ∈ [0, 1]`. -/
private lemma totalHittingProb_add_two_rel (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (1 - p) * totalHittingProb (d + 2) p =
      totalHittingProb (d + 1) p - p * totalHittingProb d p := by
  have hs0 := summable_ballotCatalan_prob d hp
  have hs1 := summable_ballotCatalan_prob (d + 1) hp
  have hs0_shift : Summable fun k : ℕ ↦
      (ballotCatalan (k + 1) d : ℝ) * (1 - p) ^ (k + 1) * p ^ ((k + 1) + d + 1) :=
    (summable_nat_add_iff 1).mpr hs0
  have hs1_shift : Summable fun k : ℕ ↦
      (ballotCatalan (k + 1) (d + 1) : ℝ) * (1 - p) ^ (k + 1) * p ^ ((k + 1) + (d + 1) + 1) :=
    (summable_nat_add_iff 1).mpr hs1
  have hterm : ∀ k : ℕ,
      (1 - p) * ((ballotCatalan k (d + 2) : ℝ) * (1 - p) ^ k * p ^ (k + (d + 2) + 1)) =
        (ballotCatalan (k + 1) (d + 1) : ℝ) * (1 - p) ^ (k + 1) *
            p ^ ((k + 1) + (d + 1) + 1) -
          p * ((ballotCatalan (k + 1) d : ℝ) * (1 - p) ^ (k + 1) *
            p ^ ((k + 1) + d + 1)) := by
    intro k
    have hrec : (ballotCatalan k (d + 2) : ℝ) =
        (ballotCatalan (k + 1) (d + 1) : ℝ) - (ballotCatalan (k + 1) d : ℝ) := by
      have := congrArg (Nat.cast (R := ℝ)) (ballotCatalan_succ_succ k d)
      push_cast at this
      linarith
    have hp1 : k + (d + 2) + 1 = (k + 1) + (d + 1) + 1 := by omega
    have hp2 : (k + 1) + (d + 1) + 1 = ((k + 1) + d + 1) + 1 := by omega
    rw [hrec, hp1, hp2, pow_succ (1 - p) k, pow_succ p ((k + 1) + d + 1)]
    ring
  rw [totalHittingProb_def (d + 2) p, ← tsum_mul_left]
  simp_rw [hterm]
  rw [hs1_shift.tsum_sub (hs0_shift.mul_left p), tsum_mul_left]
  have hsplit0 := hs0.tsum_eq_zero_add
  have hsplit1 := hs1.tsum_eq_zero_add
  have hz0 : (ballotCatalan 0 d : ℝ) * (1 - p) ^ 0 * p ^ (0 + d + 1) = p ^ (d + 1) := by simp
  have hz1 : (ballotCatalan 0 (d + 1) : ℝ) * (1 - p) ^ 0 * p ^ (0 + (d + 1) + 1) =
      p * p ^ (d + 1) := by
    simp [pow_succ']
  rw [hz0] at hsplit0
  rw [hz1] at hsplit1
  rw [totalHittingProb_def (d + 1) p, totalHittingProb_def d p, hsplit1, hsplit0]
  ring

/-- For every biased-toward-Heads or fair coin `p ∈ [1 / 2, 1]` and every threshold `d : ℕ`, the
total hitting probability equals `1`. -/
theorem totalHittingProb_eq_one (d : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    totalHittingProb d p = 1 := by
  have hp01 : p ∈ Set.Icc 0 1 := ⟨by linarith [hp.1], hp.2⟩
  rcases eq_or_lt_of_le hp.2 with rfl | hp_lt1
  · rw [totalHittingProb_def, tsum_eq_single 0]
    · simp
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp
  · have h1p_ne : 1 - p ≠ 0 := by linarith
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases d with _ | _ | d
      · exact totalHittingProb_zero_eq_one hp
      · have hrel := totalHittingProb_one_rel hp01
        rw [totalHittingProb_zero_eq_one hp] at hrel
        exact mul_left_cancel₀ h1p_ne (by linarith)
      · have hrel := totalHittingProb_add_two_rel d hp01
        rw [ih d (by omega), ih (d + 1) (by omega)] at hrel
        exact mul_left_cancel₀ h1p_ne (by linarith)

/-- For `p ∈ [0, 1 / 2)` and every threshold `d : ℕ`, the total hitting probability equals
`(p / (1 - p)) ^ (d + 1)`. -/
theorem totalHittingProb_eq_pow_div (d : ℕ) {p : ℝ} (hp : p ∈ Set.Ico 0 (1 / 2)) :
    totalHittingProb d p = (p / (1 - p)) ^ (d + 1) := by
  have hp01 : p ∈ Set.Icc 0 1 := ⟨hp.1, by linarith [hp.2]⟩
  have h1p_ne : 1 - p ≠ 0 := by linarith [hp.2]
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | d
    · simpa using totalHittingProb_zero_eq_div hp
    · have hrel := totalHittingProb_one_rel hp01
      rw [totalHittingProb_zero_eq_div hp] at hrel
      apply mul_left_cancel₀ h1p_ne
      rw [hrel, div_pow]
      field_simp [h1p_ne]
      ring
    · have hrel := totalHittingProb_add_two_rel d hp01
      rw [ih d (by omega), ih (d + 1) (by omega)] at hrel
      apply mul_left_cancel₀ h1p_ne
      rw [hrel, div_pow, div_pow, div_pow]
      field_simp [h1p_ne]
      ring

/-- Almost-sure termination of the coin-tossing first-passage experiment for `(1 / 2 : ℝ) ≤ p`:
`firstPassageTime d ω ≠ ⊤` holds `coinWalkLaw p`-almost everywhere. -/
theorem ae_firstPassageTime_ne_top (d : ℕ) {p : unitInterval} (hp : (1 / 2 : ℝ) ≤ (p : ℝ)) :
    ∀ᵐ ω ∂ coinWalkLaw p, firstPassageTime d ω ≠ ⊤ := by
  have hreal : (coinWalkLaw p).real {ω | firstPassageTime d ω ≠ ⊤} = 1 := by
    rw [coinWalkLaw_real_firstPassageTime_ne_top, totalHittingProb_eq_one d ⟨hp, p.2.2⟩]
  have hprob : coinWalkLaw p {ω | firstPassageTime d ω ≠ ⊤} = 1 := by
    have hne : coinWalkLaw p {ω | firstPassageTime d ω ≠ ⊤} ≠ ⊤ := measure_ne_top _ _
    rw [measureReal_def] at hreal
    rw [← ENNReal.ofReal_toReal hne, hreal, ENNReal.ofReal_one]
  rw [ae_iff]
  change coinWalkLaw p ({ω | firstPassageTime d ω ≠ ⊤}ᶜ) = 0
  rwa [prob_compl_eq_zero_iff (measurableSet_firstPassageTime_ne_top d)]

/-! ### 5. Bochner Expectation Bridges -/

/-- General measurable decomposition of a non-negative stopped path observable defined on
`firstPassageTime d` fibers. -/
private lemma measurable_stopped_fiber (d : ℕ) (g : ℕ → (ℕ → ℤ) → ℝ)
    (hg : ∀ n, Measurable (g n)) (hg_nn : ∀ n ω, 0 ≤ g n ω) :
    Measurable (fun ω : ℕ → ℤ ↦
      match firstPassageTime d ω with
      | (n : ℕ) => g n ω
      | ⊤ => (0 : ℝ)) := by
  have heq : (fun ω : ℕ → ℤ ↦
        match firstPassageTime d ω with
        | (n : ℕ) => g n ω
        | ⊤ => (0 : ℝ)) =
      fun ω ↦ (∑' n : ℕ,
        ({w : ℕ → ℤ | firstPassageTime d w = (n : WithTop ℕ)}).indicator
          (fun w ↦ ENNReal.ofReal (g n w)) ω).toReal := by
    ext ω
    cases hτ : firstPassageTime d ω with
    | top =>
      have h0 : ∀ n : ℕ,
          ({w : ℕ → ℤ | firstPassageTime d w = (n : WithTop ℕ)}).indicator
            (fun w ↦ ENNReal.ofReal (g n w)) ω = 0 := by
        intro n
        have hnot : ω ∉ {w : ℕ → ℤ | firstPassageTime d w = (n : WithTop ℕ)} := by simp [hτ]
        exact Set.indicator_of_notMem hnot _
      simp [h0]
    | coe m =>
      rw [tsum_eq_single m]
      · have hmem : ω ∈ {w : ℕ → ℤ | firstPassageTime d w = (m : WithTop ℕ)} := hτ
        rw [Set.indicator_of_mem hmem, ENNReal.toReal_ofReal (hg_nn m ω)]
      · intro n hnm
        have hnot : ω ∉ {w : ℕ → ℤ | firstPassageTime d w = (n : WithTop ℕ)} := by
          simp [hτ, Ne.symm hnm]
        exact Set.indicator_of_notMem hnot _
  rw [heq]
  exact (Measurable.tsum fun n ↦
    (hg n).ennreal_ofReal.indicator (measurableSet_firstPassageTime_eq_coe d n)).ennreal_toReal

/-- Measurability of `stoppedRisingRatio r`. -/
theorem measurable_stoppedRisingRatio (r : ℕ) : Measurable (stoppedRisingRatio r) := by
  refine measurable_stopped_fiber 0
    (fun n ω ↦ ((headsCount n ω).ascFactorial r : ℝ) / (n.ascFactorial r : ℝ))
    (fun n ↦ ?_)
    (fun n ω ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hnum : Measurable (fun ω : ℕ → ℤ ↦ ((headsCount n ω).ascFactorial r : ℝ)) :=
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m.ascFactorial r : ℝ)).comp
      (measurable_headsCount n)
  exact hnum.div_const _

/-- Measurability of `stoppedWinRate d`. -/
theorem measurable_stoppedWinRate (d : ℕ) : Measurable (stoppedWinRate d) := by
  refine measurable_stopped_fiber d
    (fun n ω ↦ (headsCount n ω : ℝ) / (n : ℝ))
    (fun n ↦ ?_)
    (fun n ω ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hnum : Measurable (fun ω : ℕ → ℤ ↦ (headsCount n ω : ℝ)) :=
    (Measurable.of_discrete : Measurable (Nat.cast (R := ℝ))).comp (measurable_headsCount n)
  exact hnum.div_const _

/-- Bochner integrability of `stoppedRisingRatio r` under `coinWalkLaw p` for every
`p : unitInterval` and `r : ℕ`. -/
theorem integrable_stoppedRisingRatio (p : unitInterval) (r : ℕ) :
    Integrable (stoppedRisingRatio r) (coinWalkLaw p) := by
  refine Integrable.of_bound (measurable_stoppedRisingRatio r).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (stoppedRisingRatio_nonneg r ω)]
  exact stoppedRisingRatio_le_one r ω

/-- Bochner integrability of `stoppedWinRate d` under `coinWalkLaw p` for every
`p : unitInterval` and `d : ℕ`. -/
theorem integrable_stoppedWinRate (p : unitInterval) (d : ℕ) :
    Integrable (stoppedWinRate d) (coinWalkLaw p) := by
  refine Integrable.of_bound (measurable_stoppedWinRate d).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (stoppedWinRate_nonneg d ω)]
  exact stoppedWinRate_le_one d ω

/-- General Bochner fiber-decomposition lemma for bounded observables supported on
`{ω | firstPassageTime d ω ≠ ⊤}` that depend on `ω` through `(n, headsCount n ω)` on each finite
hitting fiber `{ω | firstPassageTime d ω = n}`. -/
private lemma integral_stopped_fiber_eq_tsum (p : unitInterval) (d : ℕ)
    (F : ℕ → ℕ → ℝ)
    (f : (ℕ → ℤ) → ℝ)
    (hf_int : Integrable f (coinWalkLaw p))
    (hf_top : ∀ ω, firstPassageTime d ω = ⊤ → f ω = 0)
    (hf_coe : ∀ (n : ℕ) (ω : ℕ → ℤ),
      firstPassageTime d ω = (n : WithTop ℕ) → f ω = F n (headsCount n ω)) :
    ∫ ω, f ω ∂ coinWalkLaw p =
      ∑' k : ℕ, (ballotCatalan k d : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (k + d + 1) *
        F (2 * k + d + 1) (k + d + 1) := by
  set S : Set (ℕ → ℤ) := {ω | firstPassageTime d ω ≠ ⊤}
  set E : ℕ → Set (ℕ → ℤ) := fun n ↦ {ω | firstPassageTime d ω = (n : WithTop ℕ)}
  have hS_eq : S = ⋃ n : ℕ, E n := by
    ext ω
    simp only [S, E, Set.mem_ofPred_eq, Set.mem_iUnion]
    cases firstPassageTime d ω with
    | top => simp
    | coe n => exact ⟨fun _ ↦ ⟨n, rfl⟩, fun _ ↦ WithTop.coe_ne_top⟩
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ω hm hn ↦ hmn ?_
    exact WithTop.coe_inj.mp (hm.symm.trans hn)
  have hint_univ : ∫ ω, f ω ∂ coinWalkLaw p = ∫ ω in S, f ω ∂ coinWalkLaw p := by
    have hind := integral_indicator (μ := coinWalkLaw p) (f := f)
      (measurableSet_firstPassageTime_ne_top d)
    change ∫ ω, S.indicator f ω ∂ coinWalkLaw p = ∫ ω in S, f ω ∂ coinWalkLaw p at hind
    rw [← hind]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : ω ∈ S
    · exact (Set.indicator_of_mem hω f).symm
    · have htop : firstPassageTime d ω = ⊤ := by simpa [S] using hω
      rw [Set.indicator_of_notMem hω, hf_top ω htop]
  rw [hint_univ, hS_eq,
    integral_iUnion (measurableSet_firstPassageTime_eq_coe d) hdisj hf_int.integrableOn]
  have hreindex : (∑' n : ℕ, ∫ ω in E n, f ω ∂ coinWalkLaw p) =
      ∑' k : ℕ, ∫ ω in E (2 * k + d + 1), f ω ∂ coinWalkLaw p := by
    symm
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + d + 1) := fun k₁ k₂ h ↦ by
      dsimp only at h
      omega
    refine hinj.tsum_eq fun n (hn : ∫ ω in E n, f ω ∂ coinWalkLaw p ≠ 0) ↦ ?_
    by_contra hrange
    have hzero : coinWalkLaw p (E n) = 0 :=
      coinWalkLaw_firstPassageTime_eq_zero_of_not_form p d n
        (fun ⟨k, hk⟩ ↦ hrange ⟨k, hk.symm⟩)
    exact hn (setIntegral_measure_zero f hzero)
  rw [hreindex]
  refine tsum_congr fun k ↦ ?_
  set n := 2 * k + d + 1
  have hae_const : ∀ᵐ ω ∂ coinWalkLaw p, ω ∈ E n → f ω = F n (k + d + 1) := by
    have hnull : coinWalkLaw p
        {ω | firstPassageTime d ω = (n : WithTop ℕ) ∧ headsCount n ω ≠ k + d + 1} = 0 :=
      coinWalkLaw_firstPassageTime_inter_headsCount_ne_eq_zero p d k
    have hae : ∀ᵐ ω ∂ coinWalkLaw p,
        ¬ (firstPassageTime d ω = (n : WithTop ℕ) ∧ headsCount n ω ≠ k + d + 1) := by
      rw [ae_iff]
      simpa only [Classical.not_not] using hnull
    filter_upwards [hae] with ω hω hEn
    have hhc : headsCount n ω = k + d + 1 := by
      by_contra hne
      exact hω ⟨hEn, hne⟩
    rw [hf_coe n ω hEn, hhc]
  rw [setIntegral_congr_ae (measurableSet_firstPassageTime_eq_coe d n) hae_const,
    setIntegral_const, smul_eq_mul, coinWalkLaw_real_firstPassageTime_eq]

/-- **Bochner Expectation Series for `stoppedRisingRatio`**: for every `p : unitInterval` and
`r : ℕ`, the expected stopped rising-factorial ratio equals the Catalan power series
`∑' k, catalan k * ((k + 1).ascFactorial r / (2 * k + 1).ascFactorial r) *
  (1 - p) ^ k * p ^ (k + 1)`. -/
theorem integral_stoppedRisingRatio_eq_tsum (p : unitInterval) (r : ℕ) :
    ∫ ω, stoppedRisingRatio r ω ∂ coinWalkLaw p =
      ∑' k : ℕ, (catalan k : ℝ) *
        (((k + 1).ascFactorial r : ℝ) / ((2 * k + 1).ascFactorial r : ℝ)) *
        (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (k + 1) := by
  rw [integral_stopped_fiber_eq_tsum p 0
    (fun n h ↦ (h.ascFactorial r : ℝ) / (n.ascFactorial r : ℝ))
    (stoppedRisingRatio r)
    (integrable_stoppedRisingRatio p r)
    (fun ω htop ↦ by rw [stoppedRisingRatio_def, htop])
    (fun n ω hcoe ↦ by rw [stoppedRisingRatio_def, hcoe]; rfl)]
  refine tsum_congr fun k ↦ ?_
  simp only [ballotCatalan_zero_right, Nat.add_zero]
  ring

/-- **Bochner Expectation Series for `stoppedWinRate`**: for every `p : unitInterval` and
`d : ℕ`, the expected stopped win rate equals the generalized Catalan power series
`∑' k, ballotCatalan k d * (1 - p) ^ k * p ^ (k + d + 1) * ((k + d + 1) / (2 * k + d + 1))`. -/
theorem integral_stoppedWinRate_eq_tsum (p : unitInterval) (d : ℕ) :
    ∫ ω, stoppedWinRate d ω ∂ coinWalkLaw p =
      ∑' k : ℕ, (ballotCatalan k d : ℝ) * (1 - (p : ℝ)) ^ k * (p : ℝ) ^ (k + d + 1) *
        (((k : ℝ) + d + 1) / (2 * (k : ℝ) + d + 1)) := by
  rw [integral_stopped_fiber_eq_tsum p d
    (fun n h ↦ (h : ℝ) / (n : ℝ))
    (stoppedWinRate d)
    (integrable_stoppedWinRate p d)
    (fun ω htop ↦ by rw [stoppedWinRate_def, htop])
    (fun n ω hcoe ↦ by rw [stoppedWinRate_def, hcoe]; rfl)]
  refine tsum_congr fun k ↦ ?_
  push_cast
  ring

/-- **Propp's Fair-Coin Win-Rate Expectation Theorem**: for a fair coin `p = 1 / 2` and threshold
`d = 0` (stopping when Heads first exceeds Tails by `1`), the expected stopped win rate equals
`π / 4`. -/
theorem integral_stoppedWinRate_zero_fair :
    ∫ ω, stoppedWinRate 0 ω ∂ coinWalkLaw ⟨1 / 2, by norm_num⟩ = Real.pi / 4 := by
  rw [integral_stoppedWinRate_eq_tsum, ← tsum_catalan_fair_heads_ratio]
  refine tsum_congr fun k ↦ ?_
  rw [ballotCatalan_zero_right]
  simp only [Nat.cast_zero, add_zero]
  rw [show (1 : ℝ) - (1 / 2 : ℝ) = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) ^ (2 * k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k + 1) by
      rw [← pow_add]; congr 1; omega]
  ring

end Papers.arxiv_2608_20579
