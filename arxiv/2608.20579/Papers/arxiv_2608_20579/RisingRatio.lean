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

public import Papers.arxiv_2608_20579.FirstPassage

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rising-Factorial First-Passage Expectations and Zeilberger's Third-Order Recurrence

This module formalizes under standard Lean axioms the loaded-coin rising-factorial generalization
of Jim Propp's fair-coin $\pi / 4$ experiment studied by Shalosh B. Ekhad and Doron Zeilberger.

When a coin with Heads probability $p \in [0, 1]$ is tossed repeatedly until the cumulative number
of Heads first exceeds the number of Tails by $1$ (first-passage threshold $d = 0$), recording the
rising-factorial ratio $(\#H)_r / (\#H + \#T)_r$ at termination yields the expectation series
$$
A_r(p) = \sum_{k = 0}^{\infty}
  \frac{(2k)!^2 (k + r)!}{k!^2 (k + 1)! (2k + r)!} \, p^{k + 1} (1 - p)^k.
$$
Rather than evaluating each hypergeometric series $A_r(p)$ from scratch, the Zeilberger creative
telescoping algorithm produces an explicit rational certificate certifying an inhomogeneous
third-order linear recurrence in $r$ with polynomial coefficients in $(r, p)$.

We formalize:

1. **Rising-factorial expectation series and Bochner bridge**: exact definition of
   `risingRatioTerm` and `risingRatioSeries`, equivalence with the Catalan and ascending-factorial
   representation, summability and monotonicity across $p \in [0, 1]$ and $r \in \mathbb{N}$, and
   identification with the path-space Bochner expectation
   `∫ ω, stoppedRisingRatio r ω ∂ coinWalkLaw p`.
2. **Zeilberger creative telescoping and third-order linear recurrence**: the polynomial recurrence
   coefficients `risingRecCoeff0`–`risingRecCoeff3`, the explicit rational WZ certificate
   `risingRatioWZCert`, the exact summand creative-telescoping identity, finite-sum telescoping
   over `Finset.range N`, asymptotic vanishing `risingRatioWZCert r p k → 0` as $k \to \infty$ for
   $p \in [0, 1]$, non-degeneracy `0 < risingRecCoeff3 r p` for $p \in (0, 1)$, and the resulting
   third-order recurrence `risingRatioSeries_recurrence`.
3. **Closed-form initial values, exact fair-coin constants, and rationality structure**: closed
   forms for $r = 0$, the universal linear relation $A_2(p) = \frac{3}{2} A_1(p) - \frac{1}{2}
   A_0(p)$, exact fair-coin evaluations $A_0(1 / 2) = 1$, $A_1(1 / 2) = \pi / 4$,
   $A_2(1 / 2) = 3 \pi / 8 - 1 / 2$, $A_3(1 / 2) = 33 \pi / 64 - 1$, and
   $A_4(1 / 2) = 85 \pi / 128 - 3 / 2$, together with the proof that every rational bias
   $q \in \mathbb{Q} \cap [1 / 2, 1)$ satisfies $A_r(q) \in \mathbb{Q} \cdot A_1(q) + \mathbb{Q}$
   and hence $A_r(1 / 2) \in \mathbb{Q} \cdot \pi + \mathbb{Q}$ for all $r \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2608_20579.risingRatioTerm`,
  `Papers.arxiv_2608_20579.risingRatioSeries`,
  `Papers.arxiv_2608_20579.risingRatioTerm_eq_catalan_mul_ascFactorial`,
  `Papers.arxiv_2608_20579.summable_risingRatioTerm`,
  `Papers.arxiv_2608_20579.integral_stoppedRisingRatio_eq_risingRatioSeries`: the rising-factorial
  expectation summand and series, Catalan / ascending-factorial identity, summability on `[0, 1]`,
  and Bochner integral bridge.
- `Papers.arxiv_2608_20579.risingRecCoeff0`,
  `Papers.arxiv_2608_20579.risingRecCoeff1`,
  `Papers.arxiv_2608_20579.risingRecCoeff2`,
  `Papers.arxiv_2608_20579.risingRecCoeff3`,
  `Papers.arxiv_2608_20579.risingRatioWZCert`: polynomial coefficients and rational WZ
  certificate for Zeilberger's third-order recurrence.
- `Papers.arxiv_2608_20579.risingRatioTerm_creative_telescoping`,
  `Papers.arxiv_2608_20579.sum_range_risingRatioTerm_recurrence`,
  `Papers.arxiv_2608_20579.tendsto_risingRatioWZCert_atTop`,
  `Papers.arxiv_2608_20579.risingRatioSeries_recurrence`,
  `Papers.arxiv_2608_20579.risingRecCoeff3_pos`: exact creative telescoping, finite-range
  telescoping, asymptotic vanishing of the WZ certificate, inhomogeneous third-order linear
  recurrence, and leading-coefficient positivity.
- `Papers.arxiv_2608_20579.risingRatioSeries_zero_eq_totalHittingProb`,
  `Papers.arxiv_2608_20579.risingRatioSeries_zero_of_ge_half`,
  `Papers.arxiv_2608_20579.risingRatioSeries_two_eq`,
  `Papers.arxiv_2608_20579.risingRatioSeries_one_half`,
  `Papers.arxiv_2608_20579.risingRatioSeries_two_half`,
  `Papers.arxiv_2608_20579.risingRatioSeries_two_half_ne`,
  `Papers.arxiv_2608_20579.risingRatioSeries_three_half`,
  `Papers.arxiv_2608_20579.risingRatioSeries_four_half`,
  `Papers.arxiv_2608_20579.exists_rat_risingRatioSeries_of_rat`,
  `Papers.arxiv_2608_20579.exists_rat_risingRatioSeries_half`: initial values, exact fair-coin
  evaluations, disproof and repair of the shifted fair-coin constant, and $\mathbb{Q}$-linear
  structure over $A_1(q)$ and $\pi$.

## Source correspondence

Source file: `propp.tex`:
- Lines 99–116 ("Generalizing", definition of $(\#H)_r / (\#H + \#T)_r$ and series $A_r$):
  `risingRatioTerm`, `risingRatioSeries`, `risingRatioTerm_eq_catalan_mul_ascFactorial`,
  `summable_risingRatioTerm`, `integral_stoppedRisingRatio_eq_risingRatioSeries`.
- Lines 118–138 (exact fair-coin values, Zeilberger third-order linear recurrence, and loaded-coin
  table generation): `risingRecCoeff0`–`risingRecCoeff3`, `risingRatioWZCert`,
  `risingRatioTerm_creative_telescoping`, `risingRatioSeries_recurrence`,
  `risingRatioSeries_one_half`, `risingRatioSeries_two_half`, `risingRatioSeries_two_half_ne`,
  `risingRatioSeries_three_half`, `exists_rat_risingRatioSeries_of_rat`,
  `exists_rat_risingRatioSeries_half`.

## Formalization Notes

In `propp.tex` lines 119–120, the prose remarks that for $p = 1 / 2$ and $r = 2$ the exact value of
$A_r$ is $\frac{33 \pi}{64} - 1$. That value is in fact $A_3(1 / 2) = \frac{33 \pi}{64} - 1$
(`risingRatioSeries_three_half`), whereas for $r = 2$ the exact sum is
$A_2(1 / 2) = \frac{3 \pi}{8} - \frac{1}{2}$ (`risingRatioSeries_two_half`, with
`risingRatioSeries_two_half_ne` establishing $\frac{3 \pi}{8} - \frac{1}{2} \neq
\frac{33 \pi}{64} - 1$). See `README.md#formalization-notes` for details.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Nat Topology

namespace Papers.arxiv_2608_20579

/-! ### 1. Rising-Factorial Expectation Summand, Series, and Bochner Bridge -/

/-- The `k`-th summand
`((2 * k)! ^ 2 * (k + r)!) / (k! ^ 2 * (k + 1)! * (2 * k + r)!) * p ^ (k + 1) * (1 - p) ^ k`
of the rising-factorial first-passage expectation series `A_r(p)`. -/
noncomputable def risingRatioTerm (r : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (((2 * k)! ^ 2 * (k + r)! : ℕ) : ℝ) / (((k ! ^ 2 * (k + 1)! * (2 * k + r)! : ℕ) : ℝ)) *
    p ^ (k + 1) * (1 - p) ^ k

/-- Definitional expansion of `risingRatioTerm`. -/
theorem risingRatioTerm_def (r : ℕ) (p : ℝ) (k : ℕ) :
    risingRatioTerm r p k =
      (((2 * k)! ^ 2 * (k + r)! : ℕ) : ℝ) / (((k ! ^ 2 * (k + 1)! * (2 * k + r)! : ℕ) : ℝ)) *
        p ^ (k + 1) * (1 - p) ^ k := by
  rfl

/-- The rising-factorial first-passage expectation series
`A_r(p) = ∑' k : ℕ, risingRatioTerm r p k`. -/
noncomputable def risingRatioSeries (r : ℕ) (p : ℝ) : ℝ :=
  ∑' k : ℕ, risingRatioTerm r p k

/-- Definitional expansion of `risingRatioSeries`. -/
theorem risingRatioSeries_def (r : ℕ) (p : ℝ) :
    risingRatioSeries r p = ∑' k : ℕ, risingRatioTerm r p k := by
  rfl

/-- At `k = 0` (termination after a single Heads toss), `risingRatioTerm r p 0 = p` for every
`r : ℕ` and `p : ℝ`. -/
@[simp, grind =]
theorem risingRatioTerm_zero_right (r : ℕ) (p : ℝ) :
    risingRatioTerm r p 0 = p := by
  rw [risingRatioTerm_def]
  have hr_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  simp [hr_ne]

/-- Reformulation of `risingRatioTerm r p k` as the Catalan first-passage weight multiplied by the
ascending-factorial ratio `(k + 1)_r / (2 * k + 1)_r`:
`risingRatioTerm r p k =
  catalan k * ((k + 1).ascFactorial r / (2 * k + 1).ascFactorial r) * p ^ (k + 1) * (1 - p) ^ k`. -/
theorem risingRatioTerm_eq_catalan_mul_ascFactorial (r : ℕ) (p : ℝ) (k : ℕ) :
    risingRatioTerm r p k =
      (catalan k : ℝ) * (((k + 1).ascFactorial r : ℝ) / ((2 * k + 1).ascFactorial r : ℝ)) *
        p ^ (k + 1) * (1 - p) ^ k := by
  rw [risingRatioTerm_def, catalan_cast_real,
    ← Nat.factorial_mul_ascFactorial k r,
    ← Nat.factorial_mul_ascFactorial (2 * k) r]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have h2k_ne : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k).factorial_ne_zero
  have hasc_ne : ((2 * k + 1).ascFactorial r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos (2 * k) r).ne'
  push_cast
  field_simp [hk_ne, hk1_ne, h2k_ne, hasc_ne]

/-- At `r = 0`, `risingRatioTerm 0 p k` reduces to the Catalan hitting probability
`catalan k * p ^ (k + 1) * (1 - p) ^ k`. -/
@[simp, grind =]
theorem risingRatioTerm_zero_left (p : ℝ) (k : ℕ) :
    risingRatioTerm 0 p k = (catalan k : ℝ) * p ^ (k + 1) * (1 - p) ^ k := by
  rw [risingRatioTerm_eq_catalan_mul_ascFactorial]
  simp

/-- At `r = 1`, `risingRatioTerm 1 p k` reduces to the first-passage win-rate summand
`catalan k * ((k + 1) / (2 * k + 1)) * p ^ (k + 1) * (1 - p) ^ k`. -/
theorem risingRatioTerm_one_left (p : ℝ) (k : ℕ) :
    risingRatioTerm 1 p k =
      (catalan k : ℝ) * (((k : ℝ) + 1) / (2 * (k : ℝ) + 1)) * p ^ (k + 1) * (1 - p) ^ k := by
  rw [risingRatioTerm_eq_catalan_mul_ascFactorial]
  simp [Nat.ascFactorial_succ, Nat.ascFactorial_zero]

/-- The ascending-factorial ratio `(k + 1)_r / (2 * k + 1)_r` is at most `1`. -/
private lemma ascFactorial_ratio_le_one (r k : ℕ) :
    ((k + 1).ascFactorial r : ℝ) / ((2 * k + 1).ascFactorial r : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < ((2 * k + 1).ascFactorial r : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos (2 * k) r
  rw [div_le_one hpos]
  exact_mod_cast Nat.ascFactorial_le r (by omega)

/-- Nonnegativity of `risingRatioTerm r p k` for `p ∈ [0, 1]`. -/
theorem risingRatioTerm_nonneg (r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    0 ≤ risingRatioTerm r p k := by
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [risingRatioTerm_eq_catalan_mul_ascFactorial]
  positivity

/-- Termwise domination of `risingRatioTerm r p k` by the Catalan first-passage probability
`catalan k * (1 - p) ^ k * p ^ (k + 1)` for `p ∈ [0, 1]`. -/
theorem risingRatioTerm_le_catalan_prob (r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    risingRatioTerm r p k ≤ (catalan k : ℝ) * (1 - p) ^ k * p ^ (k + 1) := by
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hrat := ascFactorial_ratio_le_one r k
  rw [risingRatioTerm_eq_catalan_mul_ascFactorial]
  calc
    (catalan k : ℝ) * (((k + 1).ascFactorial r : ℝ) / ((2 * k + 1).ascFactorial r : ℝ)) *
        p ^ (k + 1) * (1 - p) ^ k
        = ((catalan k : ℝ) * (1 - p) ^ k * p ^ (k + 1)) *
            (((k + 1).ascFactorial r : ℝ) / ((2 * k + 1).ascFactorial r : ℝ)) := by ring
    _ ≤ ((catalan k : ℝ) * (1 - p) ^ k * p ^ (k + 1)) * 1 := by gcongr
    _ = (catalan k : ℝ) * (1 - p) ^ k * p ^ (k + 1) := mul_one _

/-- Summability of `risingRatioTerm r p` across the entire closed unit interval `p ∈ [0, 1]`. -/
theorem summable_risingRatioTerm (r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Summable (risingRatioTerm r p) := by
  refine Summable.of_nonneg_of_le
    (risingRatioTerm_nonneg r hp)
    (fun k ↦ ?_)
    (summable_ballotCatalan_prob 0 hp)
  simpa only [ballotCatalan_zero_right, Nat.add_zero] using risingRatioTerm_le_catalan_prob r hp k

/-- **Bochner Expectation Bridge for `risingRatioSeries`**: for every `p : unitInterval` and
`r : ℕ`, the expected stopped rising-factorial ratio `(#H)_r / (#H + #T)_r` under `coinWalkLaw p`
equals `risingRatioSeries r p`. -/
theorem integral_stoppedRisingRatio_eq_risingRatioSeries (p : unitInterval) (r : ℕ) :
    ∫ ω, stoppedRisingRatio r ω ∂ coinWalkLaw p = risingRatioSeries r (p : ℝ) := by
  rw [integral_stoppedRisingRatio_eq_tsum, risingRatioSeries_def]
  refine tsum_congr fun k ↦ ?_
  rw [risingRatioTerm_eq_catalan_mul_ascFactorial]
  ring

/-- Nonnegativity of `risingRatioSeries r p` for `p ∈ [0, 1]`. -/
theorem risingRatioSeries_nonneg (r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ risingRatioSeries r p := by
  rw [risingRatioSeries_def]
  exact tsum_nonneg (risingRatioTerm_nonneg r hp)

/-- Upper bound `risingRatioSeries r p ≤ totalHittingProb 0 p` for `p ∈ [0, 1]`. -/
theorem risingRatioSeries_le_totalHittingProb (r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    risingRatioSeries r p ≤ totalHittingProb 0 p := by
  rw [risingRatioSeries_def, totalHittingProb_def]
  refine (summable_risingRatioTerm r hp).tsum_le_tsum (fun k ↦ ?_)
    (summable_ballotCatalan_prob 0 hp)
  simpa only [ballotCatalan_zero_right, Nat.add_zero] using risingRatioTerm_le_catalan_prob r hp k

/-- Universal upper bound `risingRatioSeries r p ≤ 1` for `p ∈ [0, 1]`. -/
theorem risingRatioSeries_le_one (r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    risingRatioSeries r p ≤ 1 := by
  let pu : unitInterval := ⟨p, hp⟩
  rw [← integral_stoppedRisingRatio_eq_risingRatioSeries pu r]
  calc
    ∫ ω, stoppedRisingRatio r ω ∂ coinWalkLaw pu
        ≤ ∫ _, (1 : ℝ) ∂ coinWalkLaw pu :=
          integral_mono (integrable_stoppedRisingRatio pu r) (integrable_const 1)
            (stoppedRisingRatio_le_one r)
    _ = 1 := by simp

/-- At `p = 0` (a deterministic Tails coin that never reaches `+1`), `risingRatioSeries r 0 = 0`
for every `r : ℕ`. -/
@[simp, grind =]
theorem risingRatioSeries_at_zero (r : ℕ) :
    risingRatioSeries r 0 = 0 := by
  rw [risingRatioSeries_def]
  simp [risingRatioTerm_def]

/-- At `p = 1` (a deterministic Heads coin that terminates on the first toss with ratio `1`),
`risingRatioSeries r 1 = 1` for every `r : ℕ`. -/
@[simp, grind =]
theorem risingRatioSeries_at_one (r : ℕ) :
    risingRatioSeries r 1 = 1 := by
  rw [risingRatioSeries_def, tsum_eq_single 0]
  · simp
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp [risingRatioTerm_def]

/-! ### 2. Zeilberger Creative-Telescoping Certificate and Third-Order Linear Recurrence -/

/-- Zeroth-shift polynomial coefficient `c_0(r, p) = -r * (r + 2) * (r + 3)` in Zeilberger's
third-order linear recurrence for `risingRatioSeries`. -/
def risingRecCoeff0 (r : ℕ) : ℝ → ℝ :=
  fun _ ↦ -(r : ℝ) * ((r : ℝ) + 2) * ((r : ℝ) + 3)

/-- Definitional expansion of `risingRecCoeff0`. -/
theorem risingRecCoeff0_def (r : ℕ) (p : ℝ) :
    risingRecCoeff0 r p = -(r : ℝ) * ((r : ℝ) + 2) * ((r : ℝ) + 3) := by
  rfl

/-- First-shift polynomial coefficient
`c_1(r, p) = (r + 3) * ((r - 1) * (r + 2) + 4 * (2 * r + 3) ^ 2 * (p * (1 - p)))` in Zeilberger's
third-order linear recurrence for `risingRatioSeries`. -/
def risingRecCoeff1 (r : ℕ) (p : ℝ) : ℝ :=
  ((r : ℝ) + 3) * (((r : ℝ) - 1) * ((r : ℝ) + 2) + 4 * (2 * (r : ℝ) + 3) ^ 2 * (p * (1 - p)))

/-- Definitional expansion of `risingRecCoeff1`. -/
theorem risingRecCoeff1_def (r : ℕ) (p : ℝ) :
    risingRecCoeff1 r p =
      ((r : ℝ) + 3) *
        (((r : ℝ) - 1) * ((r : ℝ) + 2) + 4 * (2 * (r : ℝ) + 3) ^ 2 * (p * (1 - p))) := by
  rfl

/-- Second-shift polynomial coefficient
`c_2(r, p) = -8 * (4 * (r + 2) ^ 3 - 2 * (r + 2) + 1) * (p * (1 - p))` in Zeilberger's
third-order linear recurrence for `risingRatioSeries`. -/
def risingRecCoeff2 (r : ℕ) (p : ℝ) : ℝ :=
  -8 * (4 * ((r : ℝ) + 2) ^ 3 - 2 * ((r : ℝ) + 2) + 1) * (p * (1 - p))

/-- Definitional expansion of `risingRecCoeff2`. -/
theorem risingRecCoeff2_def (r : ℕ) (p : ℝ) :
    risingRecCoeff2 r p =
      -8 * (4 * ((r : ℝ) + 2) ^ 3 - 2 * ((r : ℝ) + 2) + 1) * (p * (1 - p)) := by
  rfl

/-- Leading third-shift polynomial coefficient
`c_3(r, p) = 16 * (r + 2) ^ 3 * (p * (1 - p))` in Zeilberger's third-order linear recurrence for
`risingRatioSeries`. -/
def risingRecCoeff3 (r : ℕ) (p : ℝ) : ℝ :=
  16 * ((r : ℝ) + 2) ^ 3 * (p * (1 - p))

/-- Definitional expansion of `risingRecCoeff3`. -/
theorem risingRecCoeff3_def (r : ℕ) (p : ℝ) :
    risingRecCoeff3 r p = 16 * ((r : ℝ) + 2) ^ 3 * (p * (1 - p)) := by
  rfl

/-- Strict positivity of the leading recurrence coefficient `risingRecCoeff3 r p` for every
`r : ℕ` and every non-deterministic coin `p ∈ (0, 1)`. -/
theorem risingRecCoeff3_pos (r : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < risingRecCoeff3 r p := by
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [risingRecCoeff3_def]
  positivity

/-- Non-vanishing of the leading recurrence coefficient `risingRecCoeff3 r p` for every `r : ℕ`
and every `p ∈ (0, 1)`. -/
theorem risingRecCoeff3_ne_zero (r : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    risingRecCoeff3 r p ≠ 0 :=
  (risingRecCoeff3_pos r hp).ne'

/-- Explicit rational Wilf–Zeilberger creative-telescoping certificate
`G(r, p, k) = ((r + 1) * (r + 2) * (r + 3) * (k + 1) / (2 * k + r + 1)) * risingRatioTerm r p k`
certifying the third-order linear recurrence for `risingRatioSeries`. -/
noncomputable def risingRatioWZCert (r : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((k : ℝ) + 1) /
    (2 * (k : ℝ) + (r : ℝ) + 1)) * risingRatioTerm r p k

/-- Definitional expansion of `risingRatioWZCert`. -/
theorem risingRatioWZCert_def (r : ℕ) (p : ℝ) (k : ℕ) :
    risingRatioWZCert r p k =
      (((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) * ((k : ℝ) + 1) /
        (2 * (k : ℝ) + (r : ℝ) + 1)) * risingRatioTerm r p k := by
  rfl

/-- Evaluation of the WZ certificate at `k = 0`:
`risingRatioWZCert r p 0 = (r + 2) * (r + 3) * p`. -/
@[simp, grind =]
theorem risingRatioWZCert_zero (r : ℕ) (p : ℝ) :
    risingRatioWZCert r p 0 = ((r : ℝ) + 2) * ((r : ℝ) + 3) * p := by
  rw [risingRatioWZCert_def, risingRatioTerm_zero_right]
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hr1_ne]
  ring

/-- Parameter-shift identity expressing `risingRatioTerm (r + 1) p k` as a rational multiple of
`risingRatioTerm r p k`. -/
theorem risingRatioTerm_succ_left (r : ℕ) (p : ℝ) (k : ℕ) :
    risingRatioTerm (r + 1) p k =
      (((k : ℝ) + (r : ℝ) + 1) / (2 * (k : ℝ) + (r : ℝ) + 1)) * risingRatioTerm r p k := by
  rw [risingRatioTerm_def, risingRatioTerm_def]
  have hkr : ((k + (r + 1))! : ℝ) = ((k : ℝ) + (r : ℝ) + 1) * ((k + r)! : ℝ) := by
    rw [show k + (r + 1) = (k + r) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have h2kr : ((2 * k + (r + 1))! : ℝ) = (2 * (k : ℝ) + (r : ℝ) + 1) * ((2 * k + r)! : ℝ) := by
    rw [show 2 * k + (r + 1) = (2 * k + r) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1_ne : ((k + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have h2k_ne : ((2 * k + r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k + r).factorial_ne_zero
  have hden_ne : 2 * (k : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  rw [hkr, h2kr]
  field_simp [hk_ne, hk1_ne, h2k_ne, hden_ne]

/-- Antitonicity of `r ↦ risingRatioTerm r p k` for every `p ∈ [0, 1]` and `k : ℕ`. -/
theorem risingRatioTerm_anti {p : ℝ} (hp : p ∈ Set.Icc 0 1) (k : ℕ) :
    Antitone (fun r : ℕ ↦ risingRatioTerm r p k) := by
  refine antitone_nat_of_succ_le fun r ↦ ?_
  rw [risingRatioTerm_succ_left]
  have hnn : 0 ≤ risingRatioTerm r p k := risingRatioTerm_nonneg r hp k
  have hrat_le : ((k : ℝ) + (r : ℝ) + 1) / (2 * (k : ℝ) + (r : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  calc
    (((k : ℝ) + (r : ℝ) + 1) / (2 * (k : ℝ) + (r : ℝ) + 1)) * risingRatioTerm r p k
        ≤ 1 * risingRatioTerm r p k := by gcongr
    _ = risingRatioTerm r p k := one_mul _

/-- Antitonicity of `r ↦ risingRatioSeries r p` for every `p ∈ [0, 1]`. -/
theorem risingRatioSeries_anti {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Antitone (fun r : ℕ ↦ risingRatioSeries r p) := by
  intro r₁ r₂ hr
  dsimp only
  rw [risingRatioSeries_def, risingRatioSeries_def]
  exact (summable_risingRatioTerm r₂ hp).tsum_le_tsum
    (fun k ↦ risingRatioTerm_anti hp k hr)
    (summable_risingRatioTerm r₁ hp)

/-- Cleared index-shift identity expressing `(k + 2) * risingRatioTerm r p (k + 1)` as a rational
multiple of `risingRatioTerm r p k`. -/
private lemma mul_risingRatioTerm_succ_right (r : ℕ) (p : ℝ) (k : ℕ) :
    ((k : ℝ) + 2) * risingRatioTerm r p (k + 1) =
      (4 * (2 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) + (r : ℝ) + 1) * (p * (1 - p)) /
        ((2 * (k : ℝ) + (r : ℝ) + 1) * (2 * (k : ℝ) + (r : ℝ) + 2))) *
        risingRatioTerm r p k := by
  rw [risingRatioTerm_def, risingRatioTerm_def]
  have h2k : ((2 * (k + 1))! : ℝ) =
      2 * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 * k)! : ℝ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hkr : (((k + 1) + r)! : ℝ) = ((k : ℝ) + (r : ℝ) + 1) * ((k + r)! : ℝ) := by
    rw [show (k + 1) + r = (k + r) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hk2 : (((k + 1) + 1)! : ℝ) = ((k : ℝ) + 2) * ((k + 1)! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hk1 : ((k + 1)! : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h2kr : ((2 * (k + 1) + r)! : ℝ) =
      (2 * (k : ℝ) + (r : ℝ) + 2) * (2 * (k : ℝ) + (r : ℝ) + 1) * ((2 * k + r)! : ℝ) := by
    rw [show 2 * (k + 1) + r = (2 * k + r + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hpow_p : p ^ ((k + 1) + 1) = p * p ^ (k + 1) := pow_succ' p (k + 1)
  have hpow_q : (1 - p) ^ (k + 1) = (1 - p) * (1 - p) ^ k := pow_succ' (1 - p) k
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have h2kr_ne : ((2 * k + r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * k + r).factorial_ne_zero
  have hk1c_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2c_ne : (k : ℝ) + 2 ≠ 0 := by positivity
  have hd1_ne : 2 * (k : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
  have hd2_ne : 2 * (k : ℝ) + (r : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  rw [h2k, hkr, hk2, hk1, h2kr, hpow_p, hpow_q]
  field_simp [hk_ne, h2kr_ne, hk1c_ne, hk2c_ne, hd1_ne, hd2_ne]
  ring

/-- Shifted WZ certificate `risingRatioWZCert r p (k + 1)` expressed directly as a rational
multiple of `risingRatioTerm r p k` after cancelling `k + 2`. -/
private lemma risingRatioWZCert_succ (r : ℕ) (p : ℝ) (k : ℕ) :
    risingRatioWZCert r p (k + 1) =
      (4 * ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3) *
        (2 * (k : ℝ) + 1) ^ 2 * ((k : ℝ) + (r : ℝ) + 1) * (p * (1 - p)) /
        ((2 * (k : ℝ) + (r : ℝ) + 1) * (2 * (k : ℝ) + (r : ℝ) + 2) *
          (2 * (k : ℝ) + (r : ℝ) + 3))) * risingRatioTerm r p k := by
  have hcert : risingRatioWZCert r p (k + 1) =
      ((((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3)) / (2 * (k : ℝ) + (r : ℝ) + 3)) *
        (((k : ℝ) + 2) * risingRatioTerm r p (k + 1)) := by
    rw [risingRatioWZCert_def]
    push_cast
    have hd3_eq : 2 * ((k : ℝ) + 1) + (r : ℝ) + 1 = 2 * (k : ℝ) + (r : ℝ) + 3 := by ring
    have hd1_eq : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
    rw [hd3_eq, hd1_eq]
    ring
  have hd1_ne : 2 * (k : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
  have hd2_ne : 2 * (k : ℝ) + (r : ℝ) + 2 ≠ 0 := by positivity
  have hd3_ne : 2 * (k : ℝ) + (r : ℝ) + 3 ≠ 0 := by positivity
  rw [hcert, mul_risingRatioTerm_succ_right]
  field_simp [hd1_ne, hd2_ne, hd3_ne]

/-- **Zeilberger Creative-Telescoping Identity for `risingRatioTerm`**: for all `r : ℕ`, `p : ℝ`,
and `k : ℕ`, the third-order linear combination of `risingRatioTerm (r + j) p k` (`j = 0, 1, 2, 3`)
equals the forward difference `risingRatioWZCert r p (k + 1) - risingRatioWZCert r p k`. -/
theorem risingRatioTerm_creative_telescoping (r : ℕ) (p : ℝ) (k : ℕ) :
    risingRecCoeff0 r p * risingRatioTerm r p k +
      risingRecCoeff1 r p * risingRatioTerm (r + 1) p k +
      risingRecCoeff2 r p * risingRatioTerm (r + 2) p k +
      risingRecCoeff3 r p * risingRatioTerm (r + 3) p k =
        risingRatioWZCert r p (k + 1) - risingRatioWZCert r p k := by
  have hr2 : risingRatioTerm (r + 2) p k =
      (((k : ℝ) + (r : ℝ) + 2) / (2 * (k : ℝ) + (r : ℝ) + 2)) *
        (((k : ℝ) + (r : ℝ) + 1) / (2 * (k : ℝ) + (r : ℝ) + 1)) *
        risingRatioTerm r p k := by
    rw [show r + 2 = (r + 1) + 1 by omega, risingRatioTerm_succ_left (r + 1),
      risingRatioTerm_succ_left r]
    push_cast
    ring_nf
  have hr3 : risingRatioTerm (r + 3) p k =
      (((k : ℝ) + (r : ℝ) + 3) / (2 * (k : ℝ) + (r : ℝ) + 3)) *
        (((k : ℝ) + (r : ℝ) + 2) / (2 * (k : ℝ) + (r : ℝ) + 2)) *
        (((k : ℝ) + (r : ℝ) + 1) / (2 * (k : ℝ) + (r : ℝ) + 1)) *
        risingRatioTerm r p k := by
    rw [show r + 3 = (r + 2) + 1 by omega, risingRatioTerm_succ_left (r + 2), hr2]
    push_cast
    ring_nf
  have hd1_ne : 2 * (k : ℝ) + (r : ℝ) + 1 ≠ 0 := by positivity
  have hd2_ne : 2 * (k : ℝ) + (r : ℝ) + 2 ≠ 0 := by positivity
  have hd3_ne : 2 * (k : ℝ) + (r : ℝ) + 3 ≠ 0 := by positivity
  rw [hr3, hr2, risingRatioTerm_succ_left r p k, risingRatioWZCert_succ, risingRatioWZCert_def,
    risingRecCoeff0_def, risingRecCoeff1_def, risingRecCoeff2_def, risingRecCoeff3_def]
  field_simp [hd1_ne, hd2_ne, hd3_ne]
  ring

/-- Finite-sum creative telescoping over `Finset.range N`. -/
theorem sum_range_risingRatioTerm_recurrence (r : ℕ) (p : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      (risingRecCoeff0 r p * risingRatioTerm r p k +
        risingRecCoeff1 r p * risingRatioTerm (r + 1) p k +
        risingRecCoeff2 r p * risingRatioTerm (r + 2) p k +
        risingRecCoeff3 r p * risingRatioTerm (r + 3) p k)) =
      risingRatioWZCert r p N - risingRatioWZCert r p 0 := by
  simp_rw [risingRatioTerm_creative_telescoping]
  exact Finset.sum_range_sub (risingRatioWZCert r p) N

/-- Asymptotic vanishing of the WZ certificate: `risingRatioWZCert r p k → 0` as `k → ∞` for every
`r : ℕ` and `p ∈ [0, 1]`. -/
theorem tendsto_risingRatioWZCert_atTop (r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Tendsto (risingRatioWZCert r p) atTop (nhds 0) := by
  set C : ℝ := ((r : ℝ) + 1) * ((r : ℝ) + 2) * ((r : ℝ) + 3)
  have hC_nn : 0 ≤ C := by positivity
  have hterm_zero : Tendsto (risingRatioTerm r p) atTop (nhds 0) :=
    (summable_risingRatioTerm r hp).tendsto_atTop_zero
  have hupper_zero : Tendsto (fun k : ℕ ↦ C * risingRatioTerm r p k) atTop (nhds 0) := by
    simpa only [mul_zero] using hterm_zero.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_zero
    (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [risingRatioWZCert_def]
    have hnn := risingRatioTerm_nonneg r hp k
    positivity
  · rw [risingRatioWZCert_def]
    have hnn := risingRatioTerm_nonneg r hp k
    have hrat_le : ((k : ℝ) + 1) / (2 * (k : ℝ) + (r : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc
      (C * ((k : ℝ) + 1) / (2 * (k : ℝ) + (r : ℝ) + 1)) * risingRatioTerm r p k
          = C * (((k : ℝ) + 1) / (2 * (k : ℝ) + (r : ℝ) + 1)) * risingRatioTerm r p k := by
            ring
      _ ≤ C * 1 * risingRatioTerm r p k := by gcongr
      _ = C * risingRatioTerm r p k := by ring

/-- **Zeilberger's Third-Order Linear Recurrence for `risingRatioSeries`**: for every `r : ℕ` and
`p ∈ [0, 1]`, the rising-factorial expectation series `A_r(p)` satisfies the inhomogeneous
third-order linear recurrence
`c_0(r, p) A_r(p) + c_1(r, p) A_{r + 1}(p) + c_2(r, p) A_{r + 2}(p) + c_3(r, p) A_{r + 3}(p)
  = -(r + 2) * (r + 3) * p`. -/
theorem risingRatioSeries_recurrence (r : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    risingRecCoeff0 r p * risingRatioSeries r p +
      risingRecCoeff1 r p * risingRatioSeries (r + 1) p +
      risingRecCoeff2 r p * risingRatioSeries (r + 2) p +
      risingRecCoeff3 r p * risingRatioSeries (r + 3) p =
        -((r : ℝ) + 2) * ((r : ℝ) + 3) * p := by
  have hs0 : HasSum (risingRatioTerm r p) (risingRatioSeries r p) :=
    (summable_risingRatioTerm r hp).hasSum
  have hs1 : HasSum (risingRatioTerm (r + 1) p) (risingRatioSeries (r + 1) p) :=
    (summable_risingRatioTerm (r + 1) hp).hasSum
  have hs2 : HasSum (risingRatioTerm (r + 2) p) (risingRatioSeries (r + 2) p) :=
    (summable_risingRatioTerm (r + 2) hp).hasSum
  have hs3 : HasSum (risingRatioTerm (r + 3) p) (risingRatioSeries (r + 3) p) :=
    (summable_risingRatioTerm (r + 3) hp).hasSum
  have hcomb : HasSum
      (fun k : ℕ ↦
        risingRecCoeff0 r p * risingRatioTerm r p k +
          risingRecCoeff1 r p * risingRatioTerm (r + 1) p k +
          risingRecCoeff2 r p * risingRatioTerm (r + 2) p k +
          risingRecCoeff3 r p * risingRatioTerm (r + 3) p k)
      (risingRecCoeff0 r p * risingRatioSeries r p +
        risingRecCoeff1 r p * risingRatioSeries (r + 1) p +
        risingRecCoeff2 r p * risingRatioSeries (r + 2) p +
        risingRecCoeff3 r p * risingRatioSeries (r + 3) p) :=
    (((hs0.mul_left _).add (hs1.mul_left _)).add (hs2.mul_left _)).add (hs3.mul_left _)
  have htend_lhs := hcomb.tendsto_sum_nat
  simp_rw [sum_range_risingRatioTerm_recurrence, risingRatioWZCert_zero] at htend_lhs
  have htend_rhs : Tendsto
      (fun N : ℕ ↦ risingRatioWZCert r p N - ((r : ℝ) + 2) * ((r : ℝ) + 3) * p)
      atTop (nhds (-((r : ℝ) + 2) * ((r : ℝ) + 3) * p)) := by
    have hsub := (tendsto_risingRatioWZCert_atTop r hp).sub
      (tendsto_const_nhds (x := ((r : ℝ) + 2) * ((r : ℝ) + 3) * p))
    have heq : (0 : ℝ) - ((r : ℝ) + 2) * ((r : ℝ) + 3) * p =
        -((r : ℝ) + 2) * ((r : ℝ) + 3) * p := by ring
    rwa [heq] at hsub
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-! ### 3. Initial Values, Exact Fair-Coin Constants, and Rationality Structure -/

/-- At `r = 0`, `risingRatioSeries 0 p` coincides identically with the total hitting probability
series `totalHittingProb 0 p`. -/
theorem risingRatioSeries_zero_eq_totalHittingProb (p : ℝ) :
    risingRatioSeries 0 p = totalHittingProb 0 p := by
  rw [risingRatioSeries_def, totalHittingProb_def]
  refine tsum_congr fun k ↦ ?_
  rw [risingRatioTerm_zero_left, ballotCatalan_zero_right, Nat.add_zero]
  ring

/-- For every fair or Heads-biased coin `p ∈ [1 / 2, 1]`, `risingRatioSeries 0 p = 1`. -/
theorem risingRatioSeries_zero_of_ge_half {p : ℝ} (hp : p ∈ Set.Icc (1 / 2) 1) :
    risingRatioSeries 0 p = 1 := by
  rw [risingRatioSeries_zero_eq_totalHittingProb]
  exact totalHittingProb_eq_one 0 hp

/-- For every Tails-biased coin `p ∈ [0, 1 / 2)`, `risingRatioSeries 0 p = p / (1 - p)`. -/
theorem risingRatioSeries_zero_of_lt_half {p : ℝ} (hp : p ∈ Set.Ico 0 (1 / 2)) :
    risingRatioSeries 0 p = p / (1 - p) := by
  rw [risingRatioSeries_zero_eq_totalHittingProb]
  exact totalHittingProb_eq_pow_div 0 hp |>.trans (pow_one _)

/-- At `r = 1`, `risingRatioSeries 1 p` coincides with the expected stopped win rate
`∫ ω, stoppedWinRate 0 ω ∂ coinWalkLaw p` at threshold `d = 0`. -/
theorem integral_stoppedWinRate_zero_eq_risingRatioSeries_one (p : unitInterval) :
    ∫ ω, stoppedWinRate 0 ω ∂ coinWalkLaw p = risingRatioSeries 1 (p : ℝ) := by
  rw [stoppedWinRate_zero, integral_stoppedRisingRatio_eq_risingRatioSeries]

/-- Exact summand identity expressing `risingRatioTerm 2 p k` as
`(3 / 2) * risingRatioTerm 1 p k - (1 / 2) * risingRatioTerm 0 p k`. -/
theorem risingRatioTerm_two_eq (p : ℝ) (k : ℕ) :
    risingRatioTerm 2 p k =
      (3 / 2 : ℝ) * risingRatioTerm 1 p k - (1 / 2 : ℝ) * risingRatioTerm 0 p k := by
  rw [risingRatioTerm_eq_catalan_mul_ascFactorial 2 p k, risingRatioTerm_one_left,
    risingRatioTerm_zero_left]
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  push_cast
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k1_ne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h2k2_eq : 2 * (k : ℝ) + 1 + 1 = 2 * ((k : ℝ) + 1) := by ring
  rw [h2k2_eq]
  field_simp [hk1_ne, h2k1_ne]
  ring

/-- Universal linear relation expressing `A_2(p)` in terms of `A_1(p)` and `A_0(p)` across
`p ∈ [0, 1]`:
`risingRatioSeries 2 p = (3 / 2) * risingRatioSeries 1 p - (1 / 2) * risingRatioSeries 0 p`. -/
theorem risingRatioSeries_two_eq {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    risingRatioSeries 2 p =
      (3 / 2 : ℝ) * risingRatioSeries 1 p - (1 / 2 : ℝ) * risingRatioSeries 0 p := by
  have hs0 := (summable_risingRatioTerm 0 hp).mul_left (1 / 2 : ℝ)
  have hs1 := (summable_risingRatioTerm 1 hp).mul_left (3 / 2 : ℝ)
  rw [risingRatioSeries_def 2 p]
  simp_rw [risingRatioTerm_two_eq]
  rw [hs1.tsum_sub hs0, tsum_mul_left, tsum_mul_left, ← risingRatioSeries_def,
    ← risingRatioSeries_def]

/-- Fair-coin value `A_0(1 / 2) = 1`. -/
theorem risingRatioSeries_zero_half :
    risingRatioSeries 0 (1 / 2) = 1 :=
  risingRatioSeries_zero_of_ge_half ⟨le_rfl, by norm_num⟩

/-- **Propp's Fair-Coin Constant (`r = 1`)**: `A_1(1 / 2) = π / 4`. -/
theorem risingRatioSeries_one_half :
    risingRatioSeries 1 (1 / 2) = Real.pi / 4 := by
  rw [risingRatioSeries_def, ← tsum_catalan_fair_heads_ratio]
  refine tsum_congr fun k ↦ ?_
  rw [risingRatioTerm_one_left, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hpow : (1 / 2 : ℝ) ^ (2 * k + 1) = (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  ring

/-- **Exact Fair-Coin Constant at `r = 2`**: `A_2(1 / 2) = 3 * π / 8 - 1 / 2`. -/
theorem risingRatioSeries_two_half :
    risingRatioSeries 2 (1 / 2) = 3 * Real.pi / 8 - 1 / 2 := by
  rw [risingRatioSeries_two_eq ⟨by norm_num, by norm_num⟩,
    risingRatioSeries_one_half, risingRatioSeries_zero_half]
  ring

/-- Disproof of the shifted fair-coin constant in the source text: at `r = 2`,
`risingRatioSeries 2 (1 / 2) ≠ 33 * π / 64 - 1`. -/
theorem risingRatioSeries_two_half_ne :
    risingRatioSeries 2 (1 / 2) ≠ 33 * Real.pi / 64 - 1 := by
  rw [risingRatioSeries_two_half]
  intro h
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  linarith

/-- **Exact Fair-Coin Constant at `r = 3`**: `A_3(1 / 2) = 33 * π / 64 - 1`, derived directly from
Zeilberger's third-order recurrence at `r = 0` and `p = 1 / 2`. -/
theorem risingRatioSeries_three_half :
    risingRatioSeries 3 (1 / 2) = 33 * Real.pi / 64 - 1 := by
  have hrec := risingRatioSeries_recurrence 0 (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  simp only [Nat.zero_add] at hrec
  rw [risingRecCoeff0_def, risingRecCoeff1_def, risingRecCoeff2_def, risingRecCoeff3_def,
    risingRatioSeries_zero_half, risingRatioSeries_one_half, risingRatioSeries_two_half] at hrec
  norm_num at hrec
  linarith

/-- **Exact Fair-Coin Constant at `r = 4`**: `A_4(1 / 2) = 85 * π / 128 - 3 / 2`, derived from
Zeilberger's third-order recurrence at `r = 1` and `p = 1 / 2` where all four recurrence
coefficients are nonzero. -/
theorem risingRatioSeries_four_half :
    risingRatioSeries 4 (1 / 2) = 85 * Real.pi / 128 - 3 / 2 := by
  have hrec := risingRatioSeries_recurrence 1 (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [risingRecCoeff0_def, risingRecCoeff1_def, risingRecCoeff2_def, risingRecCoeff3_def,
    risingRatioSeries_one_half, risingRatioSeries_two_half, risingRatioSeries_three_half] at hrec
  norm_num at hrec
  linarith

/-- For every rational Heads probability `q : ℚ` with `(q : ℝ) ∈ [1 / 2, 1)` and every `r : ℕ`,
`risingRatioSeries r q` is a `ℚ`-linear combination of `risingRatioSeries 1 q` and `1`. -/
theorem exists_rat_risingRatioSeries_of_rat (q : ℚ) (hq : (q : ℝ) ∈ Set.Ico (1 / 2) 1) (r : ℕ) :
    ∃ a b : ℚ, risingRatioSeries r (q : ℝ) =
      (a : ℝ) * risingRatioSeries 1 (q : ℝ) + (b : ℝ) := by
  rcases hq with ⟨hq_half, hq_lt1⟩
  have hq01 : (q : ℝ) ∈ Set.Icc 0 1 := ⟨by linarith, hq_lt1.le⟩
  have hq_ioo : (q : ℝ) ∈ Set.Ioo 0 1 := ⟨by linarith, hq_lt1⟩
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | _ | _ | m
    · refine ⟨0, 1, ?_⟩
      rw [risingRatioSeries_zero_of_ge_half ⟨hq_half, hq_lt1.le⟩]
      simp
    · refine ⟨1, 0, ?_⟩
      simp
    · refine ⟨3 / 2, -(1 / 2), ?_⟩
      rw [risingRatioSeries_two_eq hq01,
        risingRatioSeries_zero_of_ge_half ⟨hq_half, hq_lt1.le⟩]
      push_cast
      ring
    · obtain ⟨a₀, b₀, h₀⟩ := ih m (by omega)
      obtain ⟨a₁, b₁, h₁⟩ := ih (m + 1) (by omega)
      obtain ⟨a₂, b₂, h₂⟩ := ih (m + 2) (by omega)
      set c₀ : ℚ := -(m : ℚ) * ((m : ℚ) + 2) * ((m : ℚ) + 3)
      set c₁ : ℚ := ((m : ℚ) + 3) *
        (((m : ℚ) - 1) * ((m : ℚ) + 2) + 4 * (2 * (m : ℚ) + 3) ^ 2 * (q * (1 - q)))
      set c₂ : ℚ := -8 * (4 * ((m : ℚ) + 2) ^ 3 - 2 * ((m : ℚ) + 2) + 1) * (q * (1 - q))
      set c₃ : ℚ := 16 * ((m : ℚ) + 2) ^ 3 * (q * (1 - q))
      set rhs : ℚ := -((m : ℚ) + 2) * ((m : ℚ) + 3) * q
      have hc₀ : (c₀ : ℝ) = risingRecCoeff0 m (q : ℝ) := by
        rw [risingRecCoeff0_def]; push_cast [c₀]; ring
      have hc₁ : (c₁ : ℝ) = risingRecCoeff1 m (q : ℝ) := by
        rw [risingRecCoeff1_def]; push_cast [c₁]; ring
      have hc₂ : (c₂ : ℝ) = risingRecCoeff2 m (q : ℝ) := by
        rw [risingRecCoeff2_def]; push_cast [c₂]; ring
      have hc₃ : (c₃ : ℝ) = risingRecCoeff3 m (q : ℝ) := by
        rw [risingRecCoeff3_def]; push_cast [c₃]; ring
      have hrhs : (rhs : ℝ) = -((m : ℝ) + 2) * ((m : ℝ) + 3) * (q : ℝ) := by
        push_cast [rhs]; ring
      have hc₃_ne : (c₃ : ℝ) ≠ 0 := by
        rw [hc₃]
        exact risingRecCoeff3_ne_zero m hq_ioo
      have hrec := risingRatioSeries_recurrence m hq01
      rw [← hc₀, ← hc₁, ← hc₂, ← hc₃, ← hrhs, h₀, h₁, h₂] at hrec
      refine ⟨-(c₀ * a₀ + c₁ * a₁ + c₂ * a₂) / c₃,
        (rhs - (c₀ * b₀ + c₁ * b₁ + c₂ * b₂)) / c₃, ?_⟩
      apply mul_left_cancel₀ hc₃_ne
      push_cast
      field_simp [hc₃_ne]
      linarith

/-- For a fair coin `p = 1 / 2`, every rising-factorial first-passage constant
`A_r(1 / 2) = risingRatioSeries r (1 / 2)` is a `ℚ`-linear combination of `π` and `1`. -/
theorem exists_rat_risingRatioSeries_half (r : ℕ) :
    ∃ a b : ℚ, risingRatioSeries r (1 / 2) = (a : ℝ) * Real.pi + (b : ℝ) := by
  have hmem : ((1 / 2 : ℚ) : ℝ) ∈ Set.Ico (1 / 2) 1 := by norm_num
  obtain ⟨a, b, hab⟩ := exists_rat_risingRatioSeries_of_rat (1 / 2) hmem r
  refine ⟨a / 4, b, ?_⟩
  push_cast at hab ⊢
  rw [hab, risingRatioSeries_one_half]
  ring

end Papers.arxiv_2608_20579
