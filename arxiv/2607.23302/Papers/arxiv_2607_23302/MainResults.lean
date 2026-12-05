module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricky Cipollini, "Optimality of Wouter van
   Doorn's Upper Bound for the Mayer-Erdős Farey Problem", arXiv:2607.23302,
   https://arxiv.org/abs/2607.23302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2607_23302.LowerBound
public import Papers.arxiv_2607_23302.UpperBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Asymptotic Results for the Mayer–Erdős Farey Problem

This module formalizes the main asymptotic results from Ricky Cipollini's preprint
*Optimality of Wouter van Doorn's Upper Bound for the Mayer--Erdős Farey Problem*
(`arXiv:2607.23302`) under standard Lean axioms, combining the uniform asymptotic lower bound
from `LowerBound` with van Doorn's upper bound from `UpperBound`:

- **Asymptotics for $f(n)$**: `minBadlyOrderedCount_asymptotic_eps`,
  `isLittleO_minBadlyOrderedCount_sub`, and `tendsto_minBadlyOrderedCount_div`, establishing
  $f(n) = (1/4 + o(1)) n$ and $\lim_{n \to \infty} f(n) / n = 1/4$.
- **Asymptotics for Erdős Problem 1005**: `maxSimilarlyOrderedRange_asymptotic_eps`,
  `isLittleO_maxSimilarlyOrderedRange_sub`, and `tendsto_maxSimilarlyOrderedRange_div`,
  transferring the asymptotic via `maxSimilarlyOrderedRange_eq_succ` ($K(n) = f(n) + 1$ for
  $n \ge 4$) to resolve Erdős Problem 1005 with constant $c = 1/4$.
- **Combined main theorem**: `mayer_erdos_farey_main`.

## Main declarations

- `Papers.arxiv_2607_23302.minBadlyOrderedCount_asymptotic_eps`
- `Papers.arxiv_2607_23302.isLittleO_minBadlyOrderedCount_sub`
- `Papers.arxiv_2607_23302.tendsto_minBadlyOrderedCount_div`
- `Papers.arxiv_2607_23302.maxSimilarlyOrderedRange_asymptotic_eps`
- `Papers.arxiv_2607_23302.isLittleO_maxSimilarlyOrderedRange_sub`
- `Papers.arxiv_2607_23302.tendsto_maxSimilarlyOrderedRange_div`
- `Papers.arxiv_2607_23302.mayer_erdos_farey_main`

## Source correspondence

- `Erdos1005.tex`:
  - Section 1 and Section 6 (`Conclusion`):
    `minBadlyOrderedCount_asymptotic_eps`, `isLittleO_minBadlyOrderedCount_sub`,
    `tendsto_minBadlyOrderedCount_div`, `maxSimilarlyOrderedRange_asymptotic_eps`,
    `isLittleO_maxSimilarlyOrderedRange_sub`, `tendsto_maxSimilarlyOrderedRange_div`,
    and `mayer_erdos_farey_main`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_23302

/-- Two-sided $\varepsilon$-asymptotic estimate for `minBadlyOrderedCount`: for every
$\varepsilon > 0$, $|f(n) - n / 4| \le \varepsilon n$ for all sufficiently large
$n \in \mathbb{N}$. -/
theorem minBadlyOrderedCount_asymptotic_eps :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      |(minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4| ≤ ε * (n : ℝ) := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := minBadlyOrderedCount_lower_bound ε hε
  obtain ⟨C, _, hC⟩ := minBadlyOrderedCount_upper_bound
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (C / ε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hlow : (1 / 4 - ε) * (n : ℝ) ≤ (minBadlyOrderedCount n : ℝ) :=
    hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have hup : (minBadlyOrderedCount n : ℝ) ≤ (n : ℝ) / 4 + C := hC n
  have hn_ge : C / ε ≤ (n : ℝ) :=
    hN₂.trans (Nat.cast_le.mpr (le_trans (le_max_right N₁ N₂) hn))
  have hC_le : C ≤ ε * (n : ℝ) :=
    ((div_le_iff₀ hε).mp hn_ge).trans_eq (mul_comm (n : ℝ) ε)
  rw [abs_le]
  constructor <;> linarith

/-- Little-o asymptotic formula for `minBadlyOrderedCount`:
$f(n) - n / 4 = o(n)$ as $n \to \infty$. -/
theorem isLittleO_minBadlyOrderedCount_sub :
    (fun n : ℕ ↦ (minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := minBadlyOrderedCount_asymptotic_eps c hc
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  exact hN n hn

/-- Ratio limit for `minBadlyOrderedCount`: $\lim_{n \to \infty} f(n) / n = 1 / 4$. -/
theorem tendsto_minBadlyOrderedCount_div :
    Filter.Tendsto (fun n : ℕ ↦ (minBadlyOrderedCount n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 4)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := minBadlyOrderedCount_asymptotic_eps (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbound := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq]
  calc
    |(minBadlyOrderedCount n : ℝ) / (n : ℝ) - 1 / 4|
        = |(minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4| / (n : ℝ) := by
          rw [show (minBadlyOrderedCount n : ℝ) / (n : ℝ) - 1 / 4 =
              ((minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4) / (n : ℝ) from by field_simp,
            abs_div, abs_of_pos hn_pos]
    _ ≤ ((ε / 2) * (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hbound hn_pos.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Two-sided $\varepsilon$-asymptotic estimate for `maxSimilarlyOrderedRange`: for every
$\varepsilon > 0$, $|K(n) - n / 4| \le \varepsilon n$ for all sufficiently large
$n \in \mathbb{N}$. -/
theorem maxSimilarlyOrderedRange_asymptotic_eps :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      |(maxSimilarlyOrderedRange n : ℝ) - (n : ℝ) / 4| ≤ ε * (n : ℝ) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := minBadlyOrderedCount_asymptotic_eps (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (1 / (ε / 2))
  refine ⟨max (max N₁ N₂) 4, fun n hn ↦ ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ 4) hn)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ 4) hn)
  have hn4 : 4 ≤ n := le_trans (le_max_right _ 4) hn
  have hsucc : (maxSimilarlyOrderedRange n : ℝ) = (minBadlyOrderedCount n : ℝ) + 1 := by
    exact_mod_cast maxSimilarlyOrderedRange_eq_succ hn4
  have hbound : |(minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4| ≤ (ε / 2) * (n : ℝ) :=
    hN₁ n hnN₁
  have h1_le : (1 : ℝ) ≤ (ε / 2) * (n : ℝ) := by
    have hn_ge : 1 / (ε / 2) ≤ (n : ℝ) := hN₂.trans (Nat.cast_le.mpr hnN₂)
    exact ((div_le_iff₀ hε2).mp hn_ge).trans_eq (mul_comm (n : ℝ) (ε / 2))
  have htri : |(minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4 + 1| ≤
      |(minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4| + 1 := by
    simpa only [abs_one] using abs_add_le ((minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4) 1
  rw [hsucc]
  calc
    |(minBadlyOrderedCount n : ℝ) + 1 - (n : ℝ) / 4|
        = |(minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4 + 1| := by ring_nf
    _ ≤ |(minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4| + 1 := htri
    _ ≤ (ε / 2) * (n : ℝ) + (ε / 2) * (n : ℝ) := add_le_add hbound h1_le
    _ = ε * (n : ℝ) := by ring

/-- Little-o asymptotic formula for `maxSimilarlyOrderedRange`:
$K(n) - n / 4 = o(n)$ as $n \to \infty$. -/
theorem isLittleO_maxSimilarlyOrderedRange_sub :
    (fun n : ℕ ↦ (maxSimilarlyOrderedRange n : ℝ) - (n : ℝ) / 4) =o[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := maxSimilarlyOrderedRange_asymptotic_eps c hc
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  exact hN n hn

/-- Ratio limit for `maxSimilarlyOrderedRange`, establishing the asymptotic constant $c = 1 / 4$
for Erdős Problem 1005: $\lim_{n \to \infty} K(n) / n = 1 / 4$. -/
theorem tendsto_maxSimilarlyOrderedRange_div :
    Filter.Tendsto (fun n : ℕ ↦ (maxSimilarlyOrderedRange n : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1 / 4)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := maxSimilarlyOrderedRange_asymptotic_eps (ε / 2) (half_pos hε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbound := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq]
  calc
    |(maxSimilarlyOrderedRange n : ℝ) / (n : ℝ) - 1 / 4|
        = |(maxSimilarlyOrderedRange n : ℝ) - (n : ℝ) / 4| / (n : ℝ) := by
          rw [show (maxSimilarlyOrderedRange n : ℝ) / (n : ℝ) - 1 / 4 =
              ((maxSimilarlyOrderedRange n : ℝ) - (n : ℝ) / 4) / (n : ℝ) from by field_simp,
            abs_div, abs_of_pos hn_pos]
    _ ≤ ((ε / 2) * (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hbound hn_pos.le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- Combined asymptotic main theorem for the Mayer–Erdős Farey problem and Erdős Problem 1005,
collecting the ratio limits and little-$o$ estimates with constant $1 / 4$ for both
`minBadlyOrderedCount` and `maxSimilarlyOrderedRange`. -/
theorem mayer_erdos_farey_main :
    Filter.Tendsto (fun n : ℕ ↦ (minBadlyOrderedCount n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 / 4)) ∧
      Filter.Tendsto (fun n : ℕ ↦ (maxSimilarlyOrderedRange n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 / 4)) ∧
      (fun n : ℕ ↦ (minBadlyOrderedCount n : ℝ) - (n : ℝ) / 4) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) ∧
      (fun n : ℕ ↦ (maxSimilarlyOrderedRange n : ℝ) - (n : ℝ) / 4) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨tendsto_minBadlyOrderedCount_div, tendsto_maxSimilarlyOrderedRange_div,
    isLittleO_minBadlyOrderedCount_sub, isLittleO_maxSimilarlyOrderedRange_sub⟩

end Papers.arxiv_2607_23302
