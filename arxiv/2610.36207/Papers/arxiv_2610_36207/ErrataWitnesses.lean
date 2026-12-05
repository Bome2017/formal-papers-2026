/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.SidonCorollaries

/-!
# Source Proof-Step and Formula Counterexamples for arXiv:2610.36207

Explicit, self-contained counterexamples proved under standard Lean axioms on canonical carriers
witnessing seven statement, proof-step, and formula discrepancies in
`main.tex` (`arXiv:2610.36207`):

1. `\label{cor:Sidon}` (`main.tex` line 484): the algebraic interval-cardinality proof deduction
   from `\label{eq:Sidon bound}` (and even from `\label{eq:explicit}` with exact `smallK0Alpha`,
   `smallK0Beta`) fails as a real/integer implication below `#A = 920` (witnessed by integer
   pairs `(k, N) = (4, 4)` — which has no `4`-element Sidon realization — `(30, 613)`, and
   `(30, 617)`, rather than explicit Sidon sets).
2. `\label{cor:asymptotic}` and `\label{cor:Golomb}` (`main.tex` lines 490--492): replacing
   `k - γ` with `k` and rounding to `0.94304` admits integer pairs refuting the `+ 0.44466`
   proof deduction at `(k, N) = (483, 213681)` and for arbitrarily large `k, N`, and even the
   unrelaxed `\label{eq:explicit}` bound with exact `bestBAlpha`, `bestBBeta` at `γ = 1` fails as
   a pure algebraic implication to give `+ 0.44466` at `(k, N) = (483, 213700)` (leaving
   `483 ≤ #A < 9350` unproved by that deduction rather than disproved on Sidon sets).
3. Proof of `\label{thm:Largest Gap}` (`main.tex` lines 948--954): on the `9`-element Sidon set
   `largestGapErratumSet`, `m₁ + m₂` equals `4 υ' - (2 + a_k - g) / k^(3/2)` rather than
   `4 υ' - (2 + a_k + g) / k^(3/2)`, and `m₁ + m₂ > 2 υ'` occurs with `τ = √2`; moreover
   `Finset.Icc (0 : ℤ) 8` with `γ = 9` satisfies the threshold `k ≥ 9` without satisfying `γ < k`
   required by `\label{thm:ET}`.
4. Proof of `\label{claim:ET}` (`main.tex` lines 1365--1371): the piecewise formula for
   `1_{[0, 1)} * 1_{[-1, 2)}` differs from `realConv_stepIndicator_zero_one_neg_one_two` at
   `x = -1 / 2`, `5 / 2`, and `7 / 2`.
5. `\label{sec:optimization}` (`main.tex` line 1154): because `stepTable`
   indexes `h` in reversed order, the unreflected dot product `(g · h[j, j + N - 1]) * δ` differs
   from `(w * t)(j * δ)` (which equals `(g · h[2N - j, 3N - 1 - j]) * δ`), witnessed explicitly at
   `υ = 2`, `N = 2`, `j = 0`.
6. `\label{thm:lower bound}` (`main.tex` line 991): the proof-step inequality
   `E[⟨f, t * w⟩] ≥ ⟨f, 1_{(0, σ)}⟩` does not hold for general nonnegative `f` without
   `supp(f) ⊆ [0, σ]` or `E[w * t] ≥ 0` outside `(0, σ)`.
7. `\label{sec:optimization}` (`main.tex` lines 1146--1149): enforcing
   `G_{ij} ≥ 0` alone ensures `w ≥ 0` (`IsWTTriple`), not `t ≥ 0` (`IsStrongWTTriple`).

## Main declarations

* `Papers.arxiv_2610_36207.sidon_bound_line484_counterexample`,
  `Papers.arxiv_2610_36207.sidon_bound_line484_counterexample_thirty`,
  `Papers.arxiv_2610_36207.sidon_explicit_counterexample_thirty`: counterexamples for the
  `\label{cor:Sidon}` interval-bound derivation.
* `Papers.arxiv_2610_36207.golomb_line492_relaxed_counterexample`,
  `Papers.arxiv_2610_36207.golomb_line492_relaxed_asymptotic_disproof`,
  `Papers.arxiv_2610_36207.golomb_explicit_counterexample_483`: counterexamples for the
  `\label{cor:asymptotic}` and `\label{cor:Golomb}` interval-bound derivations.
* `Papers.arxiv_2610_36207.largestGapErratumSet`,
  `Papers.arxiv_2610_36207.largestGapErratumSet_def`,
  `Papers.arxiv_2610_36207.largestGapErratumSet_isAddGolomb`,
  `Papers.arxiv_2610_36207.largestGapErratumSet_card`,
  `Papers.arxiv_2610_36207.largestGapErratumSet_addDiam`,
  `Papers.arxiv_2610_36207.largestGapErratumSet_maxGap`,
  `Papers.arxiv_2610_36207.largestGapErratumSet_orderEmbOfFin`,
  `Papers.arxiv_2610_36207.largestGapErratumSet_counterexample`,
  `Papers.arxiv_2610_36207.largestGap_small_gamma_not_et`: `9`-element Sidon counterexample and
  `γ = k = 9` boundary witness for the proof of `\label{thm:Largest Gap}`.
* `Papers.arxiv_2610_36207.claimET_tex_formula_counterexamples`: pointwise counterexamples to the
  piecewise convolution formula in `\label{claim:ET}`.
* `Papers.arxiv_2610_36207.stepEnsemble_mirrored_index_counterexample`: explicit `υ = 2, N = 2`
  step-ensemble witness for the gridpoint index reflection in `\label{eq:condition3}`.
* `Papers.arxiv_2610_36207.lowerBound_line991_adjoint_counterexample`: explicit nonnegative
  `f ∈ L¹ ∩ L²` and `υ = 2, N = 2` WT-triple witness showing `⟨f, w * t⟩ < ⟨f, 1_{(0, σ)}⟩`.
* `Papers.arxiv_2610_36207.stepEnsemble_eq_condition2_nonneg_table_counterexample`: explicit
  `υ = 2, N = 2` witness with `G ≥ 0` satisfying `\ref{eq:condition0}`--`\ref{eq:condition5}`
  that is a WT-triple witness but not a strong WT-triple witness.

## Source correspondence

Corresponds to the proof of `\label{cor:Sidon}` (line 484), proofs of `\label{cor:asymptotic}` and
`\label{cor:Golomb}` (lines 490--492), proof of `\label{thm:Largest Gap}` (lines 948--954), proof
of `\label{thm:lower bound}` (line 991), `\label{sec:optimization}` (`\label{eq:condition2}`
lines 1146--1149 and `\label{eq:condition3}` line 1154), and proof of `\label{claim:ET}`
(lines 1365--1371) in `main.tex` (`arXiv:2610.36207`).

## Formalization Notes

Each declaration in this module formalizes a witness to the corresponding statement, proof-step, or
formula discrepancy in `main.tex`, complementing the repaired
theorems in `SidonCorollaries`, `GapBounds`, `WTTripleTransforms`, `LowerBounds`, and
`StepEnsemble`.
-/

public section

namespace Papers.arxiv_2610_36207

open Finset
open scoped Finset

section SidonAndGolombIntervalErrata

private lemma rpow_neg_three_halves_eq {k : ℝ} (hk : 0 < k) :
    k ^ (-(3 / 2 : ℝ)) = (k * Real.sqrt k)⁻¹ := by
  rw [Real.rpow_neg hk.le, rpow_three_halves hk.le, pow_succ', Real.sq_sqrt hk.le, mul_comm]

private lemma rpow_one_fourth_eq_sqrt_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

private lemma explicit_bound_le_of_bounds {k a c c_lb r_ub rhs : ℝ} (hk : 0 < k) (ha : 0 ≤ a)
    (hc_lb : 0 < c_lb) (hc : c_lb ≤ c) (hr_ub : 0 < r_ub) (hk_le : k ≤ r_ub ^ 2)
    (hnum : k ^ 2 * (1 / (1 + a * c_lb / (k * r_ub)) - c_lb / r_ub) - 1 ≤ rhs) :
    k ^ 2 * (1 / (1 + a * c / (k * Real.sqrt k)) - c / Real.sqrt k) - 1 ≤ rhs := by
  have hr_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hr_le : Real.sqrt k ≤ r_ub := Real.sqrt_le_iff.mpr ⟨hr_ub.le, hk_le⟩
  have hden1 : 0 < 1 + a * c_lb / (k * r_ub) := by positivity
  have harg : a * c_lb / (k * r_ub) ≤ a * c / (k * Real.sqrt k) := by
    calc a * c_lb / (k * r_ub)
        ≤ a * c / (k * r_ub) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc ha) (by positivity)
      _ ≤ a * c / (k * Real.sqrt k) :=
          div_le_div_of_nonneg_left (mul_nonneg ha (hc_lb.le.trans hc)) (mul_pos hk hr_pos)
            (mul_le_mul_of_nonneg_left hr_le hk.le)
  have hinv : 1 / (1 + a * c / (k * Real.sqrt k)) ≤ 1 / (1 + a * c_lb / (k * r_ub)) :=
    one_div_le_one_div_of_le hden1 (add_le_add le_rfl harg)
  have hsub : c_lb / r_ub ≤ c / Real.sqrt k := by
    calc c_lb / r_ub ≤ c / r_ub := div_le_div_of_nonneg_right hc hr_ub.le
      _ ≤ c / Real.sqrt k := div_le_div_of_nonneg_left (hc_lb.le.trans hc) hr_pos hr_le
  have hdiff : 1 / (1 + a * c / (k * Real.sqrt k)) - c / Real.sqrt k ≤
      1 / (1 + a * c_lb / (k * r_ub)) - c_lb / r_ub := by linarith
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hdiff (sq_nonneg k)) 1).trans hnum

private lemma upper_lt_of_sqrt_bounds {N : ℕ} {c R_ub Q_ub C K : ℝ} (hc : 0 ≤ c)
    (hR_ub : 0 ≤ R_ub) (hQ_ub : 0 ≤ Q_ub) (hN_le : (N : ℝ) ≤ R_ub ^ 2)
    (hR_le : R_ub ≤ Q_ub ^ 2) (hlt : R_ub + c * Q_ub + C < K) :
    Real.sqrt (N : ℝ) + c * (N : ℝ) ^ (1 / 4 : ℝ) + C < K := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsqrt : Real.sqrt (N : ℝ) ≤ R_ub := Real.sqrt_le_iff.mpr ⟨hR_ub, hN_le⟩
  have hq : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Q_ub := by
    rw [rpow_one_fourth_eq_sqrt_sqrt hN_nn]
    exact (Real.sqrt_le_sqrt hsqrt).trans (Real.sqrt_le_iff.mpr ⟨hQ_ub, hR_le⟩)
  nlinarith

/-- Integer pair `(k, N) = (4, 4)` refuting the line-484 algebraic implication (note `[1, 4]` has
no `4`-element Sidon subset): `4 ≤ 4` and the rounded Sidon diameter lower bound is at most
`4 - 1`, yet `√4 + 0.945 * 4^(1/4) + 0.447 < 4`. -/
theorem sidon_bound_line484_counterexample :
    (4 : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt 4) - 0.945 / Real.sqrt 4) - 1 ≤ (4 : ℝ) - 1 ∧
      Real.sqrt 4 + 0.945 * (4 : ℝ) ^ (1 / 4 : ℝ) + 0.447 < 4 := by
  refine ⟨?_, ?_⟩
  · have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    norm_num
  · exact upper_lt_of_sqrt_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 2) (by norm_num : (2 : ℝ) ≤ (1.42 : ℝ) ^ 2)
      (by norm_num)

/-- Integer pair `(k, N) = (30, 613)` refuting the line-484 algebraic implication from
`\label{eq:Sidon bound}` for `30 ≤ k`: the rounded Sidon diameter lower bound is at most `613 - 1`,
yet `√613 + 0.945 * 613^(1/4) + 0.447 < 30`. -/
theorem sidon_bound_line484_counterexample_thirty :
    (30 : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt 30) - 0.945 / Real.sqrt 30) - 1 ≤
        (613 : ℝ) - 1 ∧
      Real.sqrt 613 + 0.945 * (613 : ℝ) ^ (1 / 4 : ℝ) + 0.447 < 30 := by
  refine ⟨?_, ?_⟩
  · have hbound := explicit_bound_le_of_bounds (k := (30 : ℝ)) (a := (30 : ℝ))
      (c := (0.945 : ℝ)) (c_lb := (0.945 : ℝ)) (r_ub := (5.4773 : ℝ)) (rhs := (613 : ℝ) - 1)
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    rwa [show (30 : ℝ) * (0.945 : ℝ) / ((30 : ℝ) * Real.sqrt 30) = 0.945 / Real.sqrt 30 by
      field_simp] at hbound
  · exact upper_lt_of_sqrt_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (613 : ℝ) ≤ (24.76 : ℝ) ^ 2) (by norm_num : (24.76 : ℝ) ≤ (4.976 : ℝ) ^ 2)
      (by norm_num)

/-- Integer pair `(k, N) = (30, 617)` refuting the algebraic `+ 0.447` deduction even from the
unweakened explicit WT-triple bound `\label{eq:explicit}` with exact parameters `smallK0Alpha`,
`smallK0Beta`: the `k₀ ≤ 30` threshold and exact diameter inequality at `N = 617` both hold, yet
`√617 + 0.945 * 617^(1/4) + 0.447 < 30`. -/
theorem sidon_explicit_counterexample_thirty :
    4 * (1 + 3 * Real.sqrt (smallK0Beta / smallK0Alpha)) ^ 2 ≤ 30 ∧
      (30 : ℝ) ^ 2 *
          (1 / (1 + ((30 : ℝ) - 1) * (30 : ℝ) ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (smallK0Alpha * smallK0Beta)) -
          Real.sqrt (smallK0Alpha * smallK0Beta) / (30 : ℝ) ^ (1 / 2 : ℝ)) - 1 ≤
        (617 : ℝ) - 1 ∧
      Real.sqrt 617 + 0.945 * (617 : ℝ) ^ (1 / 4 : ℝ) + 0.447 < 30 := by
  have hα_lb : (1.630562 : ℝ) ≤ smallK0Alpha := by rw [smallK0Alpha_def]; norm_num
  have hβ_lb : (0.547609 : ℝ) ≤ smallK0Beta := by rw [smallK0Beta_def]; norm_num
  refine ⟨threshold_smallK0_le.trans (by norm_num), ?_, ?_⟩
  · have hc_lb : (0.9449 : ℝ) ≤ Real.sqrt (smallK0Alpha * smallK0Beta) :=
      Real.le_sqrt_of_sq_le ((by norm_num : (0.9449 : ℝ) ^ 2 ≤ 1.630562 * 0.547609).trans
        (mul_le_mul hα_lb hβ_lb (by norm_num) (by linarith)))
    have hbound := explicit_bound_le_of_bounds (k := (30 : ℝ)) (a := (30 : ℝ) - 1)
      (c := Real.sqrt (smallK0Alpha * smallK0Beta)) (c_lb := (0.9449 : ℝ))
      (r_ub := (5.4773 : ℝ)) (rhs := (617 : ℝ) - 1)
      (by norm_num) (by norm_num) (by norm_num) hc_lb (by norm_num) (by norm_num) (by norm_num)
    have hrpow3 : (30 : ℝ) ^ (-(3 / 2 : ℝ)) = ((30 : ℝ) * Real.sqrt 30)⁻¹ :=
      rpow_neg_three_halves_eq (by norm_num)
    have hrpow1 : (30 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 30 := (Real.sqrt_eq_rpow 30).symm
    rwa [hrpow3, hrpow1, show ((30 : ℝ) - 1) * ((30 : ℝ) * Real.sqrt 30)⁻¹ *
      Real.sqrt (smallK0Alpha * smallK0Beta) =
      ((30 : ℝ) - 1) * Real.sqrt (smallK0Alpha * smallK0Beta) /
        ((30 : ℝ) * Real.sqrt 30) by ring]
  · exact upper_lt_of_sqrt_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (617 : ℝ) ≤ (24.84 : ℝ) ^ 2) (by norm_num : (24.84 : ℝ) ≤ (4.984 : ℝ) ^ 2)
      (by norm_num)

/-- Integer pair `(k, N) = (483, 213681)` refuting the line-492 algebraic implication at `γ = 1`:
both `2 * 10^5 ≤ N` and the relaxed `k - γ ↦ k` diameter inequality with constant `0.94304` hold,
yet `√213681 + 0.94304 * 213681^(1/4) + 0.44466 < 483`. -/
theorem golomb_line492_relaxed_counterexample :
    2 * 10 ^ 5 ≤ (213681 : ℕ) ∧
      (483 : ℝ) ^ 2 *
          (1 / (1 + 0.94304 * 483 * (483 : ℝ) ^ (-(3 / 2 : ℝ))) - 0.94304 / Real.sqrt 483) - 1 ≤
        (213681 : ℝ) - 1 ∧
      Real.sqrt 213681 + 0.94304 * (213681 : ℝ) ^ (1 / 4 : ℝ) + 0.44466 < 483 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have hbound := explicit_bound_le_of_bounds (k := (483 : ℝ)) (a := (483 : ℝ))
      (c := (0.94304 : ℝ)) (c_lb := (0.94304 : ℝ)) (r_ub := (21.9773 : ℝ))
      (rhs := (213681 : ℝ) - 1) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (by norm_num) (by norm_num)
    have hrpow3 : (483 : ℝ) ^ (-(3 / 2 : ℝ)) = ((483 : ℝ) * Real.sqrt 483)⁻¹ :=
      rpow_neg_three_halves_eq (by norm_num)
    rw [hrpow3, show 0.94304 * (483 : ℝ) * ((483 : ℝ) * Real.sqrt 483)⁻¹ =
      (483 : ℝ) * 0.94304 / ((483 : ℝ) * Real.sqrt 483) by ring]
    exact hbound
  · exact upper_lt_of_sqrt_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (213681 : ℝ) ≤ (462.26 : ℝ) ^ 2)
      (by norm_num : (462.26 : ℝ) ≤ (21.501 : ℝ) ^ 2) (by norm_num)

/-- Infinite family of integer pairs `(k, N)` refuting the line-492 relaxed algebraic deduction:
because `0.94304^2 / 2 = 0.4446622208 > 0.44466`, the relaxed `k - γ ↦ k` diameter inequality
admits integer solutions `(k, N)` with `k ≥ max M 483` and `N ≥ max M (2 * 10^5)` for every
`M : ℕ` satisfying `√N + 0.94304 * N^(1/4) + 0.44466 < k`. -/
theorem golomb_line492_relaxed_asymptotic_disproof (M : ℕ) :
    ∃ k N : ℕ, M ≤ k ∧ 483 ≤ k ∧ 2 * 10 ^ 5 ≤ N ∧ M ≤ N ∧
      (k : ℝ) ^ 2 *
          (1 / (1 + 0.94304 * (k : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ))) -
            0.94304 / Real.sqrt (k : ℝ)) - 1 ≤ (N : ℝ) - 1 ∧
      Real.sqrt (N : ℝ) + 0.94304 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.44466 < (k : ℝ) := by
  let r : ℕ := max M 1000
  let k : ℕ := r ^ 2
  have hr_ge : 1000 ≤ r := le_max_right M 1000
  have hr_real : (1000 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hk_ge_M : M ≤ k :=
    (le_max_left M 1000).trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) r)
  have hk_ge_483 : 483 ≤ k := by
    have : 1000 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr_ge 2
    omega
  have hk_real : (k : ℝ) = (r : ℝ) ^ 2 := by push_cast [k]; rfl
  have hk_pos : (0 : ℝ) < (k : ℝ) := by rw [hk_real]; positivity
  have hsqrt_k : Real.sqrt (k : ℝ) = (r : ℝ) := by
    rw [hk_real, Real.sqrt_sq hr_pos.le]
  let c : ℝ := 0.94304
  let x : ℝ := (r : ℝ) ^ 4 * (1 / (1 + c / (r : ℝ)) - c / (r : ℝ))
  have hx_eq :
      (k : ℝ) ^ 2 *
          (1 / (1 + 0.94304 * (k : ℝ) * (k : ℝ) ^ (-(3 / 2 : ℝ))) -
            0.94304 / Real.sqrt (k : ℝ)) = x := by
    have hrpow3 : (k : ℝ) ^ (-(3 / 2 : ℝ)) = ((k : ℝ) * Real.sqrt (k : ℝ))⁻¹ :=
      rpow_neg_three_halves_eq hk_pos
    rw [hrpow3, hsqrt_k, hk_real]
    dsimp only [x, c]
    have hmul : 0.94304 * (r : ℝ) ^ 2 * ((r : ℝ) ^ 2 * (r : ℝ))⁻¹ = 0.94304 / (r : ℝ) := by
      field_simp [hr_pos.ne']
    rw [hmul]
    ring
  have hden_pos : (0 : ℝ) < (r : ℝ) + c := by dsimp [c]; linarith
  have hr_le_r4 : (r : ℝ) ≤ (r : ℝ) ^ 4 / 2 := by
    have h1 : 2 ≤ (r : ℝ) ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hr_real 3]
    calc (r : ℝ) = (r : ℝ) * 1 := (mul_one _).symm
      _ ≤ (r : ℝ) * ((r : ℝ) ^ 3 / 2) := mul_le_mul_of_nonneg_left (by linarith) hr_pos.le
      _ = (r : ℝ) ^ 4 / 2 := by ring
  have hN_ge_big_r4 : (2 * 10 ^ 5 : ℝ) ≤ (r : ℝ) ^ 4 / 2 := by
    have h1000 : (1000 : ℝ) ^ 4 ≤ (r : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hr_real 4
    linarith
  have hx_lb : (r : ℝ) ^ 4 / 2 ≤ x := by
    have hid : x - (r : ℝ) ^ 4 / 2 =
        (r : ℝ) ^ 3 * ((r : ℝ) * ((r : ℝ) - 3 * c) - 2 * c ^ 2) / (2 * ((r : ℝ) + c)) := by
      dsimp only [x]; field_simp [hr_pos.ne', hden_pos.ne']; ring
    have hnum_nn : 0 ≤ (r : ℝ) * ((r : ℝ) - 3 * c) - 2 * c ^ 2 := by
      have h1 : (997 : ℝ) ≤ (r : ℝ) - 3 * c := by dsimp [c]; linarith
      have h2 : (1000 : ℝ) * 997 ≤ (r : ℝ) * ((r : ℝ) - 3 * c) :=
        mul_le_mul hr_real h1 (by norm_num) hr_pos.le
      dsimp [c] at h2 ⊢; linarith
    have hdiv_nn : 0 ≤ (r : ℝ) ^ 3 * ((r : ℝ) * ((r : ℝ) - 3 * c) - 2 * c ^ 2) /
        (2 * ((r : ℝ) + c)) :=
      div_nonneg (mul_nonneg (pow_pos hr_pos 3).le hnum_nn) (by linarith)
    linarith
  have hx_nonneg : 0 ≤ x := le_trans (by positivity) hx_lb
  have hx1_lt_sq : x + 1 < ((r : ℝ) ^ 2 - c * (r : ℝ)) ^ 2 := by
    have hid : ((r : ℝ) ^ 2 - c * (r : ℝ)) ^ 2 - (x + 1) =
        (c ^ 3 * (r : ℝ) ^ 2 - (r : ℝ) - c) / ((r : ℝ) + c) := by
      dsimp only [x]; field_simp [hr_pos.ne', hden_pos.ne']; ring
    have hnum_pos : 0 < c ^ 3 * (r : ℝ) ^ 2 - (r : ℝ) - c := by
      have hc3 : (0.8 : ℝ) ≤ c ^ 3 := by dsimp [c]; norm_num
      have hrr : (r : ℝ) ≤ 0.001 * (r : ℝ) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hr_real hr_pos.le
        linarith
      have hr2_ge : (1000 : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hr_real 2
      have hmul2 : (0.8 : ℝ) * (r : ℝ) ^ 2 ≤ c ^ 3 * (r : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
      dsimp [c] at hmul2 ⊢; linarith
    exact sub_pos.mp (hid ▸ div_pos hnum_pos hden_pos)
  have hrc_pos : 0 < (r : ℝ) ^ 2 - c * (r : ℝ) := by
    have h1 : c < (r : ℝ) := by dsimp [c]; linarith
    have hmul := mul_lt_mul_of_pos_right h1 hr_pos
    linarith [show (r : ℝ) ^ 2 = (r : ℝ) * (r : ℝ) by ring]
  have hhalf_pos : 0 < (r : ℝ) - c / 2 := by dsimp [c]; linarith
  have hsq_half : (r : ℝ) ^ 2 - c * (r : ℝ) < ((r : ℝ) - c / 2) ^ 2 := by
    have hc_pos : 0 < c := by dsimp [c]; norm_num
    linarith [show ((r : ℝ) - c / 2) ^ 2 = (r : ℝ) ^ 2 - c * (r : ℝ) + c ^ 2 / 4 by ring,
      sq_pos_of_pos hc_pos]
  let N : ℕ := Nat.floor x + 1
  have hx_lt_N : x < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one x
  have hN_le_x1 : (N : ℝ) ≤ x + 1 := by
    dsimp only [N]; push_cast; linarith [Nat.floor_le hx_nonneg]
  have hN_ge_big : 2 * 10 ^ 5 ≤ N := by
    have hlt : ((2 * 10 ^ 5 : ℕ) : ℝ) < (N : ℝ) := by
      push_cast; linarith
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  have hN_ge_M : M ≤ N := by
    have hM_le_r : (M : ℝ) ≤ (r : ℝ) := by exact_mod_cast le_max_left M 1000
    have hlt : (M : ℝ) < (N : ℝ) := by linarith
    exact Nat.le_of_lt (by exact_mod_cast hlt)
  have hN_lt_sq : (N : ℝ) < ((r : ℝ) ^ 2 - c * (r : ℝ)) ^ 2 := lt_of_le_of_lt hN_le_x1 hx1_lt_sq
  have hsqrtN_lt : Real.sqrt (N : ℝ) < (r : ℝ) ^ 2 - c * (r : ℝ) := by
    rw [← Real.sqrt_sq hrc_pos.le]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg N) hN_lt_sq
  have hqN_lt : (N : ℝ) ^ (1 / 4 : ℝ) < (r : ℝ) - c / 2 := by
    rw [rpow_one_fourth_eq_sqrt_sqrt (Nat.cast_nonneg N), ← Real.sqrt_sq hhalf_pos.le]
    exact Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) (hsqrtN_lt.trans hsq_half)
  refine ⟨k, N, hk_ge_M, hk_ge_483, hN_ge_big, hN_ge_M, ?_, ?_⟩
  · rw [hx_eq]; linarith
  · have hc_pos : 0 < c := by dsimp [c]; norm_num
    have hsum : Real.sqrt (N : ℝ) + c * (N : ℝ) ^ (1 / 4 : ℝ) + 0.44466 <
        ((r : ℝ) ^ 2 - c * (r : ℝ)) + c * ((r : ℝ) - c / 2) + 0.44466 :=
      add_lt_add_left (add_lt_add hsqrtN_lt (mul_lt_mul_of_pos_left hqN_lt hc_pos)) 0.44466
    have hid_gap : ((r : ℝ) ^ 2 - c * (r : ℝ)) + c * ((r : ℝ) - c / 2) + 0.44466 +
        (c ^ 2 / 2 - 0.44466) = (k : ℝ) := by
      rw [hk_real]; ring
    have hconst : (0 : ℝ) < c ^ 2 / 2 - 0.44466 := by dsimp [c]; norm_num
    calc Real.sqrt (N : ℝ) + c * (N : ℝ) ^ (1 / 4 : ℝ) + 0.44466
        < ((r : ℝ) ^ 2 - c * (r : ℝ)) + c * ((r : ℝ) - c / 2) + 0.44466 := hsum
      _ < ((r : ℝ) ^ 2 - c * (r : ℝ)) + c * ((r : ℝ) - c / 2) + 0.44466 +
            (c ^ 2 / 2 - 0.44466) := lt_add_of_pos_right _ hconst
      _ = (k : ℝ) := hid_gap

/-- Integer pair `(k, N) = (483, 213700)` refuting the algebraic `+ 0.44466` deduction at `γ = 1`
even from the unrelaxed explicit WT-triple bound `\label{eq:explicit}` with exact parameters
`bestBAlpha`, `bestBBeta`: the `k₀ ≤ 483` threshold and exact diameter inequality at `N = 213700`
both hold, yet `√213700 + 0.94304 * 213700^(1/4) + 0.44466 < 483`. -/
theorem golomb_explicit_counterexample_483 :
    4 * (1 + 10 * Real.sqrt (bestBBeta / bestBAlpha)) ^ 2 ≤ 483 ∧
      (483 : ℝ) ^ 2 / (1 : ℝ) *
          (1 / (1 + ((483 : ℝ) - 1) * (483 : ℝ) ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (bestBAlpha * bestBBeta)) -
          Real.sqrt (bestBAlpha * bestBBeta) / (483 : ℝ) ^ (1 / 2 : ℝ)) - 1 ≤
        (213700 : ℝ) - 1 ∧
      Real.sqrt 213700 + 0.94304 * (213700 : ℝ) ^ (1 / 4 : ℝ) + 0.44466 < 483 := by
  have hα_lb : (0.944813 : ℝ) ≤ bestBAlpha := by rw [bestBAlpha_def]; norm_num
  have hβ_lb : (0.941258 : ℝ) ≤ bestBBeta := by rw [bestBBeta_def]; norm_num
  refine ⟨threshold_bestB_le.trans (by norm_num), ?_, ?_⟩
  · have hc_lb : (0.94302 : ℝ) ≤ Real.sqrt (bestBAlpha * bestBBeta) :=
      Real.le_sqrt_of_sq_le ((by norm_num : (0.94302 : ℝ) ^ 2 ≤ 0.944813 * 0.941258).trans
        (mul_le_mul hα_lb hβ_lb (by norm_num) (by linarith)))
    have hbound := explicit_bound_le_of_bounds (k := (483 : ℝ)) (a := (483 : ℝ) - 1)
      (c := Real.sqrt (bestBAlpha * bestBBeta)) (c_lb := (0.94302 : ℝ))
      (r_ub := (21.9773 : ℝ)) (rhs := (213700 : ℝ) - 1)
      (by norm_num) (by norm_num) (by norm_num) hc_lb (by norm_num) (by norm_num) (by norm_num)
    have hrpow3 : (483 : ℝ) ^ (-(3 / 2 : ℝ)) = ((483 : ℝ) * Real.sqrt 483)⁻¹ :=
      rpow_neg_three_halves_eq (by norm_num)
    have hrpow1 : (483 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 483 := (Real.sqrt_eq_rpow 483).symm
    rwa [div_one, hrpow3, hrpow1, show ((483 : ℝ) - 1) * ((483 : ℝ) * Real.sqrt 483)⁻¹ *
      Real.sqrt (bestBAlpha * bestBBeta) =
      ((483 : ℝ) - 1) * Real.sqrt (bestBAlpha * bestBBeta) /
        ((483 : ℝ) * Real.sqrt 483) by ring]
  · exact upper_lt_of_sqrt_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num : (213700 : ℝ) ≤ (462.277 : ℝ) ^ 2)
      (by norm_num : (462.277 : ℝ) ≤ (21.5007 : ℝ) ^ 2) (by norm_num)

end SidonAndGolombIntervalErrata

section LargestGapErrata

/-- Explicit `9`-element Sidon set `{0, 1, 6, 8, 108, 111, 120, 124, 134}` with additive diameter
`134` and maximum adjacent gap `100` (between `8` and `108`). -/
def largestGapErratumSet : Finset ℤ := {0, 1, 6, 8, 108, 111, 120, 124, 134}

/-- Definitional unfolding of `largestGapErratumSet`. -/
theorem largestGapErratumSet_def :
    largestGapErratumSet = {0, 1, 6, 8, 108, 111, 120, 124, 134} := by rfl

private def gapVals : Fin 9 → ℤ
  | 0 => 0 | 1 => 1 | 2 => 6 | 3 => 8 | 4 => 108
  | 5 => 111 | 6 => 120 | 7 => 124 | 8 => 134

private lemma gapVals_sub_inj {i j k l : Fin 9} (hij : i < j) (hkl : k < l)
    (heq : gapVals j - gapVals i = gapVals l - gapVals k) : i = k ∧ j = l := by
  revert i j k l; decide

/-- `largestGapErratumSet` has cardinality `9`. -/
theorem largestGapErratumSet_card : #largestGapErratumSet = 9 := by
  rw [largestGapErratumSet_def]
  decide

private lemma gapVals_mem (j : Fin 9) : gapVals j ∈ largestGapErratumSet := by
  revert j; rw [largestGapErratumSet_def]; decide

private lemma gapVals_strictMono : StrictMono gapVals :=
  fun i j hij ↦ (by revert i j hij; decide : ∀ x y : Fin 9, x < y → gapVals x < gapVals y) i j hij

private lemma gapVals_step_le (x : Fin 8) :
    gapVals ⟨x.1 + 1, by omega⟩ - gapVals ⟨x.1, by omega⟩ ≤ 100 := by
  revert x; decide

private lemma mem_largestGapErratumSet_iff (x : ℤ) :
    x ∈ largestGapErratumSet ↔ ∃ j : Fin 9, gapVals j = x := by
  rw [largestGapErratumSet_def]
  constructor
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩
  · rintro ⟨j, rfl⟩
    rw [← largestGapErratumSet_def]
    exact gapVals_mem j

/-- `largestGapErratumSet` is a genuine Sidon set (`1`-Golomb ruler). -/
theorem largestGapErratumSet_isAddGolomb :
    IsAddGolomb 1 (largestGapErratumSet : Set ℤ) := by
  rw [isAddGolomb_one_iff_isAddSidon, Set.isAddSidon_iff_sub_eq_sub]
  intro a ha b hb c hc d hd hab hsub
  obtain ⟨i, rfl⟩ := (mem_largestGapErratumSet_iff a).mp (Finset.mem_coe.mp ha)
  obtain ⟨j, rfl⟩ := (mem_largestGapErratumSet_iff b).mp (Finset.mem_coe.mp hb)
  obtain ⟨k, rfl⟩ := (mem_largestGapErratumSet_iff c).mp (Finset.mem_coe.mp hc)
  obtain ⟨l, rfl⟩ := (mem_largestGapErratumSet_iff d).mp (Finset.mem_coe.mp hd)
  have hne_ij : i ≠ j := fun hij ↦ hab (congrArg gapVals hij)
  rcases lt_or_gt_of_ne hne_ij with hij | hji
  · have hlt2 : gapVals k < gapVals l := by linarith [gapVals_strictMono hij]
    have hkl : k < l := gapVals_strictMono.lt_iff_lt.mp hlt2
    obtain ⟨rfl, rfl⟩ := gapVals_sub_inj hij hkl (by linarith)
    exact ⟨rfl, rfl⟩
  · have hlt2 : gapVals l < gapVals k := by linarith [gapVals_strictMono hji]
    have hlk : l < k := gapVals_strictMono.lt_iff_lt.mp hlt2
    obtain ⟨rfl, rfl⟩ := gapVals_sub_inj hji hlk hsub
    exact ⟨rfl, rfl⟩

/-- `largestGapErratumSet` has additive diameter `134`. -/
theorem largestGapErratumSet_addDiam : addDiam largestGapErratumSet = 134 := by
  rw [largestGapErratumSet_def]
  decide

private lemma orderEmbOfFin_largestGapErratumSet :
    (fun j : Fin #largestGapErratumSet ↦ gapVals (j.cast largestGapErratumSet_card)) =
      ⇑(largestGapErratumSet.orderEmbOfFin rfl) :=
  orderEmbOfFin_unique rfl (fun j ↦ gapVals_mem (j.cast largestGapErratumSet_card))
    (fun _ _ hij ↦ gapVals_strictMono (Fin.cast_strictMono largestGapErratumSet_card hij))

/-- Sorted-enumeration values of `largestGapErratumSet` at indices `3`, `4`, and `8` (`8`, `108`,
and `134` in `0`-indexed `orderEmbOfFin`). -/
theorem largestGapErratumSet_orderEmbOfFin :
    largestGapErratumSet.orderEmbOfFin rfl ⟨3, by rw [largestGapErratumSet_card]; decide⟩ = 8 ∧
      largestGapErratumSet.orderEmbOfFin rfl ⟨4, by rw [largestGapErratumSet_card]; decide⟩ =
        108 ∧
      largestGapErratumSet.orderEmbOfFin rfl ⟨8, by rw [largestGapErratumSet_card]; decide⟩ =
        134 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← orderEmbOfFin_largestGapErratumSet] <;> decide

/-- `largestGapErratumSet` has maximum adjacent gap `100` (between `8` and `108`). -/
theorem largestGapErratumSet_maxGap : maxGap largestGapErratumSet = 100 := by
  have hle : maxGap largestGapErratumSet ≤ 100 := by
    have hcard : 2 ≤ #largestGapErratumSet := by rw [largestGapErratumSet_card]; decide
    obtain ⟨i, hi⟩ := exists_orderEmbOfFin_diff_eq_maxGap hcard
    rw [← orderEmbOfFin_largestGapErratumSet] at hi
    have hi_lt : i.1 < 8 := by
      have hi1 : i.1 < #largestGapErratumSet - 1 := i.isLt
      have hc9 : #largestGapErratumSet = 9 := largestGapErratumSet_card
      omega
    have hx := gapVals_step_le ⟨i.1, hi_lt⟩
    change gapVals ⟨i.1 + 1, _⟩ - gapVals ⟨i.1, _⟩ = _ at hi
    change gapVals ⟨i.1 + 1, _⟩ - gapVals ⟨i.1, _⟩ ≤ 100 at hx
    omega
  have hge : 100 ≤ maxGap largestGapErratumSet := by
    have hstep := le_maxGap_step largestGapErratumSet
      ⟨3, by rw [largestGapErratumSet_card]; decide⟩
    obtain ⟨h3, h4, _⟩ := largestGapErratumSet_orderEmbOfFin
    rw [h3, h4] at hstep
    omega
  omega

/-- On the `9`-element Sidon set `largestGapErratumSet` (`γ = 1`, strong WT-triple `(1, 1, 1)`
rescaled by `τ = √2`, `υ' = 1 / √2`), the cardinality threshold
`4 * (1 + 1 * √(1 / (2 * (1 + 1))))^2 ≤ 9` holds, `0 < m₁`, `0 < m₂`, `m₁ + m₂ > 2 υ'`, and
`m₁ + m₂ = 4 υ' - (2 + 134 - 100) / 9^(3/2)` rather than
`4 υ' - (2 + 134 + 100) / 9^(3/2) < 2 υ'`. -/
theorem largestGapErratumSet_counterexample :
    let m₁ : ℝ := 2 * (1 / Real.sqrt 2) - (8 + 1 : ℝ) / (9 : ℝ) ^ (3 / 2 : ℝ)
    let m₂ : ℝ := 2 * (1 / Real.sqrt 2) - (134 + 1 - 108 : ℝ) / (9 : ℝ) ^ (3 / 2 : ℝ)
    IsAddGolomb 1 (largestGapErratumSet : Set ℤ) ∧
      #largestGapErratumSet = 9 ∧
      addDiam largestGapErratumSet = 134 ∧
      maxGap largestGapErratumSet = 100 ∧
      4 * (1 + 1 * Real.sqrt (1 / (2 * (1 + 1)))) ^ 2 ≤ (9 : ℝ) ∧
      0 < m₁ ∧ 0 < m₂ ∧
      2 * (1 / Real.sqrt 2) < m₁ + m₂ ∧
      m₁ + m₂ = 4 * (1 / Real.sqrt 2) - (2 + 134 - 100 : ℝ) / (9 : ℝ) ^ (3 / 2 : ℝ) ∧
      4 * (1 / Real.sqrt 2) - (2 + 134 + 100 : ℝ) / (9 : ℝ) ^ (3 / 2 : ℝ) <
        2 * (1 / Real.sqrt 2) ∧
      m₁ + m₂ ≠ 4 * (1 / Real.sqrt 2) - (2 + 134 + 100 : ℝ) / (9 : ℝ) ^ (3 / 2 : ℝ) := by
  intro m₁ m₂
  have h9 : (9 : ℝ) ^ (3 / 2 : ℝ) = 27 := by
    rw [rpow_three_halves (by norm_num),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hsqrt4 : Real.sqrt (1 / (2 * (1 + 1))) = 1 / 2 := by
    rw [show (1 / (2 * (1 + 1)) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr2_gt : 4 / 3 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1_lt : 2 / 3 < 1 / Real.sqrt 2 := (div_lt_div_iff₀ (by norm_num) hr2_pos).mpr (by linarith)
  have h1_gt : 1 / Real.sqrt 2 < 3 / 4 := (div_lt_div_iff₀ hr2_pos (by norm_num)).mpr (by linarith)
  have hm₁_pos : 0 < m₁ := by dsimp [m₁]; rw [h9]; linarith
  have hm₂_pos : 0 < m₂ := by dsimp [m₂]; rw [h9]; linarith
  have hsum_eq :
      m₁ + m₂ = 4 * (1 / Real.sqrt 2) - (2 + 134 - 100 : ℝ) / (9 : ℝ) ^ (3 / 2 : ℝ) := by
    dsimp [m₁, m₂]; ring
  have hsum_gt : 2 * (1 / Real.sqrt 2) < m₁ + m₂ := by
    rw [hsum_eq, h9]; linarith
  have hwrong_lt :
      4 * (1 / Real.sqrt 2) - (2 + 134 + 100 : ℝ) / (9 : ℝ) ^ (3 / 2 : ℝ) <
        2 * (1 / Real.sqrt 2) := by
    rw [h9]; linarith
  have hne :
      m₁ + m₂ ≠ 4 * (1 / Real.sqrt 2) - (2 + 134 + 100 : ℝ) / (9 : ℝ) ^ (3 / 2 : ℝ) := by
    linarith
  refine ⟨largestGapErratumSet_isAddGolomb, largestGapErratumSet_card,
    largestGapErratumSet_addDiam, largestGapErratumSet_maxGap, ?_, hm₁_pos, hm₂_pos, hsum_gt,
    hsum_eq, hwrong_lt, hne⟩
  rw [hsqrt4]; norm_num

/-- The integer interval `A := Finset.Icc (0 : ℤ) 8` with `γ = 9` satisfies
`IsAddGolomb 9 (A : Set ℤ)`, `#A = 9`, and `4 * (1 + 1 * √(1 / (2 * (1 + 1))))^2 ≤ #A`, yet
`¬ (9 < #A)`. -/
theorem largestGap_small_gamma_not_et :
    let A : Finset ℤ := Finset.Icc (0 : ℤ) 8
    IsAddGolomb 9 (A : Set ℤ) ∧
      #A = 9 ∧
      4 * (1 + 1 * Real.sqrt (1 / (2 * (1 + 1)))) ^ 2 ≤ (#A : ℝ) ∧
      ¬ (9 < #A) := by
  intro A
  have hcard : #A = 9 := by decide
  have hgol : IsAddGolomb 9 (A : Set ℤ) := by
    rw [isAddGolomb_coe_iff_card_filter]
    intro n _
    have hinj : ∀ p ∈ (A ×ˢ A).filter (fun p : ℤ × ℤ ↦ p.1 - p.2 = n),
        ∀ q ∈ (A ×ˢ A).filter (fun p : ℤ × ℤ ↦ p.1 - p.2 = n), p.1 = q.1 → p = q := by
      intro p hp q hq hpq
      have hp' := (mem_filter.mp hp).2
      have hq' := (mem_filter.mp hq).2
      ext <;> omega
    have hsub : ((A ×ˢ A).filter fun p : ℤ × ℤ ↦ p.1 - p.2 = n).image Prod.fst ⊆ A := by
      intro x hx
      rcases mem_image.mp hx with ⟨p, hp, rfl⟩
      exact (mem_product.mp (mem_filter.mp hp).1).1
    have hc1 := card_image_of_injOn hinj
    have hc2 := card_le_card hsub
    omega
  have hsqrt4 : Real.sqrt (1 / (2 * (1 + 1))) = 1 / 2 := by
    rw [show (1 / (2 * (1 + 1)) : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hgol, hcard, ?_, by omega⟩
  rw [show (#A : ℝ) = 9 by exact_mod_cast hcard, hsqrt4]
  norm_num

end LargestGapErrata

section StepIndicatorAndEnsembleErrata

/-- Pointwise evaluations of `Real.realConv (stepIndicator 0 1) (stepIndicator (-1) 2)` showing its
value is `1 / 2 ≠ -1 / 2` at `-1 / 2`, `1 / 2 ≠ 4 - 5 / 2` at `5 / 2`, and `0` on all of `[3, ∞)`
(including `7 / 2`). -/
theorem claimET_tex_formula_counterexamples :
    Real.realConv (stepIndicator 0 1) (stepIndicator (-1) 2) (-1 / 2) = 1 / 2 ∧
      Real.realConv (stepIndicator 0 1) (stepIndicator (-1) 2) (-1 / 2) ≠ -1 / 2 ∧
      Real.realConv (stepIndicator 0 1) (stepIndicator (-1) 2) (5 / 2) = 1 / 2 ∧
      Real.realConv (stepIndicator 0 1) (stepIndicator (-1) 2) (5 / 2) ≠ 4 - 5 / 2 ∧
      Real.realConv (stepIndicator 0 1) (stepIndicator (-1) 2) (7 / 2) = 0 ∧
      ∀ x : ℝ, 3 ≤ x → Real.realConv (stepIndicator 0 1) (stepIndicator (-1) 2) x = 0 := by
  refine ⟨by rw [realConv_stepIndicator_zero_one_neg_one_two]; norm_num,
    by rw [realConv_stepIndicator_zero_one_neg_one_two]; norm_num,
    by rw [realConv_stepIndicator_zero_one_neg_one_two]; norm_num,
    by rw [realConv_stepIndicator_zero_one_neg_one_two]; norm_num,
    by rw [realConv_stepIndicator_zero_one_neg_one_two]; norm_num, fun x hx ↦ ?_⟩
  rw [realConv_stepIndicator_zero_one_neg_one_two]
  have h1 : x ∉ Set.Ico (-1) 0 := fun hm ↦ by linarith [hm.2]
  have h2 : x ∉ Set.Icc 0 2 := fun hm ↦ by linarith [hm.2]
  rcases eq_or_lt_of_le hx with rfl | hgt
  · simp [h1, h2]
  · have h3 : x ∉ Set.Ioc 2 3 := fun hm ↦ by linarith [hm.2]
    simp [h1, h2, h3]

/-- For `υ = 2` and `N = 2` (step width `δ = 1`), the nonnegative unit-normalized step window
`g = ![1, 0]` and middle-flat nonnegative step table `h = ![0, 0, 1, 1, 2, 0]` satisfy
`(∑ r : Fin 2, g r * h ⟨0 + r.1, _⟩) * (2 / 2) = 0` at `j = 0`, whereas
`Real.realConv (stepWindow 2 g) (stepTable 2 h) 0 = 2 ≠ 0`, matching the reflected gridpoint
formula `(∑ r : Fin 2, g r * h ⟨2 * 2 - 0 + r.1, _⟩) * (2 / 2) = 2`. -/
theorem stepEnsemble_mirrored_index_counterexample :
    let g : Fin 2 → ℝ := ![1, 0]
    let h : Fin (3 * 2) → ℝ := ![0, 0, 1, 1, 2, 0]
    (∀ r : Fin 2, 0 ≤ g r) ∧
      (∑ r : Fin 2, g r * ((2 : ℝ) / (2 : ℕ)) = 1) ∧
      (∀ j : Fin (3 * 2), 0 ≤ h j) ∧
      (∀ j : Fin (3 * 2), 2 ≤ j.1 → j.1 < 2 * 2 → h j = 1) ∧
      (∑ r : Fin 2, g r * h ⟨0 + r.1, by omega⟩) * ((2 : ℝ) / (2 : ℕ)) = 0 ∧
      Real.realConv (stepWindow 2 g) (stepTable 2 (N := 2) h) 0 = 2 ∧
      Real.realConv (stepWindow 2 g) (stepTable 2 (N := 2) h) 0 =
        (∑ r : Fin 2, g r * h ⟨2 * 2 - 0 + r.1, by omega⟩) * ((2 : ℝ) / (2 : ℕ)) ∧
      Real.realConv (stepWindow 2 g) (stepTable 2 (N := 2) h) 0 ≠
        (∑ r : Fin 2, g r * h ⟨0 + r.1, by omega⟩) * ((2 : ℝ) / (2 : ℕ)) := by
  intro g h
  have hgrid := realConv_stepWindow_stepTable_grid (υ := 2) (by norm_num) (N := 2) (by norm_num)
    g h (m := 0) (by omega)
  rw [Nat.cast_zero, zero_mul] at hgrid
  have hrefl : (∑ r : Fin 2, g r * h ⟨2 * 2 - 0 + r.1, by omega⟩) * ((2 : ℝ) / (2 : ℕ)) = 2 := by
    rw [Fin.sum_univ_two]; norm_num [g, h]
  have hunrefl : (∑ r : Fin 2, g r * h ⟨0 + r.1, by omega⟩) * ((2 : ℝ) / (2 : ℕ)) = 0 := by
    rw [Fin.sum_univ_two]; norm_num [g, h]
  refine ⟨fun r ↦ by fin_cases r <;> norm_num [g],
    by rw [Fin.sum_univ_two]; norm_num [g],
    fun j ↦ by fin_cases j <;> norm_num [h],
    fun j hj1 hj2 ↦ by fin_cases j <;> (dsimp at hj1 hj2; first | omega | norm_num [h]),
    hunrefl, hgrid.trans hrefl, hgrid, by rw [hgrid, hrefl, hunrefl]; norm_num⟩

/-- For `υ = 2` and `N = 2` (step width `δ = 1`), the probability vector `p = ![1]`, nonnegative
unit-normalized window `g = ![2 / 3, 1 / 3]`, and table `h = ![1, 1, 1, 1, 3, -1]` satisfy all
discrete constraints `\ref{eq:condition0}`--`\ref{eq:condition5}` (yielding a valid
`IsWTTripleWitness` for `(2, 10, 5 / 9)` at scale `σ = 4`), yet `stepTable 2 h` equals `-1 < 0` on
`[-2, -1)` and therefore fails `IsStrongWTTripleWitness`. -/
theorem stepEnsemble_eq_condition2_nonneg_table_counterexample :
    let g : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let h : Fin (3 * 2) → ℝ := ![1, 1, 1, 1, 3, -1]
    (∀ r : Fin 2, 0 ≤ g r) ∧
      (∑ r : Fin 2, g r * ((2 : ℝ) / (2 : ℕ)) = 1) ∧
      (∀ j : Fin (3 * 2), 2 ≤ j.1 → j.1 < 2 * 2 → h j = 1) ∧
      (∑ j : Fin (3 * 2), h j ^ 2) * ((2 : ℝ) / (2 : ℕ)) ≤ 2 * 2 + 10 ∧
      (∑ r : Fin 2, g r ^ 2) * ((2 : ℝ) / (2 : ℕ)) ≤ 5 / 9 ∧
      (∀ j : Fin (2 * 2 + 1),
        1 ≤ (∑ a : Fin 2, g a * h ⟨j.1 + a.1, by omega⟩) * ((2 : ℝ) / (2 : ℕ))) ∧
      IsWTTripleWitness 2 10 (5 / 9) (2 * 2) (fun _ : Fin 1 ↦ 1)
        (fun _ ↦ stepWindow 2 g) (fun _ ↦ stepTable 2 (N := 2) h) ∧
      (∀ x ∈ Set.Ico (-2 : ℝ) (-1), stepTable 2 (N := 2) h x = -1) ∧
      ¬ IsStrongWTTripleWitness 2 10 (5 / 9) (2 * 2) (fun _ : Fin 1 ↦ 1)
        (fun _ ↦ stepWindow 2 g) (fun _ ↦ stepTable 2 (N := 2) h) := by
  intro g h
  have hg_nn : ∀ r : Fin 2, 0 ≤ g r := fun r ↦ by fin_cases r <;> norm_num [g]
  have hg_norm : ∑ r : Fin 2, g r * ((2 : ℝ) / (2 : ℕ)) = 1 := by
    rw [Fin.sum_univ_two]; norm_num [g]
  have hh_mid : ∀ j : Fin (3 * 2), 2 ≤ j.1 → j.1 < 2 * 2 → h j = 1 := fun j hj1 hj2 ↦ by
    fin_cases j <;> (dsimp at hj1 hj2; first | omega | norm_num [h])
  have hA_le : (∑ j : Fin (3 * 2), h j ^ 2) * ((2 : ℝ) / (2 : ℕ)) ≤ 2 * 2 + 10 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num [h]
  have hB_le : (∑ r : Fin 2, g r ^ 2) * ((2 : ℝ) / (2 : ℕ)) ≤ 5 / 9 := by
    rw [Fin.sum_univ_two]; norm_num [g]
  have hconv_grid : ∀ j : Fin (2 * 2 + 1),
      1 ≤ (∑ a : Fin 2, g a * h ⟨j.1 + a.1, by omega⟩) * ((2 : ℝ) / (2 : ℕ)) := by
    intro j; rw [Fin.sum_univ_two]; fin_cases j <;> norm_num [g, h]
  have hw : IsWTTripleWitness 2 10 (5 / 9) (2 * 2) (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ stepWindow 2 g) (fun _ ↦ stepTable 2 (N := 2) h) :=
    isWTTripleWitness_of_discrete_matrices (υ := 2) (α := 10) (β := 5 / 9) (K := 1) (N := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ zero_le_one) (by simp) (fun _ j hj1 hj2 ↦ hh_mid j hj1 hj2)
      (fun _ ↦ hg_norm) (fun _ r ↦ hg_nn r)
      (by simpa [Fin.sum_univ_one] using hA_le)
      (by simpa [Fin.sum_univ_one] using hB_le)
      (fun j ↦ by simpa [Fin.sum_univ_one] using hconv_grid j)
  have ht_neg : ∀ x ∈ Set.Ico (-2 : ℝ) (-1), stepTable 2 (N := 2) h x = -1 := by
    intro x hx
    rw [stepTable_def, Finset.sum_eq_single (0 : Fin (3 * 2))]
    · have hrev : Fin.rev (0 : Fin (3 * 2)) = 5 := rfl
      have hmem : x ∈ Set.Ico (((0 : Fin (3 * 2)) : ℝ) * ((2 : ℝ) / (2 : ℕ)) - 2)
          ((((0 : Fin (3 * 2)) : ℝ) + 1) * ((2 : ℝ) / (2 : ℕ)) - 2) := by
        convert hx using 2 <;> norm_num
      rw [stepIndicator_of_mem hmem, mul_one, hrev]; norm_num [h]
    · intro j _ hj0
      have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
      have hnot : x ∉ Set.Ico (((j : ℝ) * ((2 : ℝ) / (2 : ℕ)) - 2))
          ((((j : ℝ) + 1) * ((2 : ℝ) / (2 : ℕ)) - 2)) := fun hm ↦ by
        have hlt : x < -1 := hx.2
        have hge : (-1 : ℝ) ≤ (j : ℝ) * ((2 : ℝ) / (2 : ℕ)) - 2 := by
          rw [show ((2 : ℝ) / (2 : ℕ)) = 1 by norm_num]; linarith
        linarith [hm.1]
      rw [stepIndicator_of_notMem hnot, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ (0 : Fin (3 * 2))) hmem
  refine ⟨hg_nn, hg_norm, hh_mid, hA_le, hB_le, hconv_grid, hw, ht_neg, fun hS ↦ ?_⟩
  have hneg := hS.t_nonneg 0 (-3 / 2)
  rw [ht_neg (-3 / 2) ⟨by norm_num, by norm_num⟩] at hneg
  norm_num at hneg

/-- For `υ = 2` and `N = 2` (step width `δ = 1`), the `K = 1` WT-triple witness
`(p = ![1], g = ![1 / 2, 1 / 2], h = ![-4, 6, 1, 1, 1, 1])` for `(2, 52, 1 / 2)` at `σ = 4`
together with the nonnegative integrable and square-integrable function
`f = stepIndicator 0 4 + (150 : ℝ) • stepIndicator 5 (11 / 2)` satisfies
`∫ x, f x * (Set.Ioo 0 (2 * 2)).indicator 1 x = 4`, whereas
`∫ x, f x * Real.realConv (stepWindow 2 g) (stepTable 2 h) x ≤ -19 < 4`. This explicitly refutes
the proof-step inequality `E[⟨f, t * w⟩] ≥ ⟨f, 1_{(0, σ)}⟩` at line 991 of `main.tex` for
general nonnegative `f` without `supp(f) ⊆ [0, σ]`. -/
theorem lowerBound_line991_adjoint_counterexample :
    let g : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let h : Fin (3 * 2) → ℝ := ![-4, 6, 1, 1, 1, 1]
    let w : ℝ → ℝ := stepWindow 2 g
    let t : ℝ → ℝ := stepTable 2 (N := 2) h
    let f : ℝ → ℝ := stepIndicator 0 4 + (150 : ℝ) • stepIndicator 5 (11 / 2)
    IsWTTripleWitness 2 52 (1 / 2) (2 * 2) (fun _ : Fin 1 ↦ 1) (fun _ ↦ w) (fun _ ↦ t) ∧
      (∀ x : ℝ, 0 ≤ f x) ∧
      MeasureTheory.Integrable f ∧
      MeasureTheory.Integrable (fun x : ℝ ↦ f x ^ 2) ∧
      ∫ x : ℝ, f x * (Set.Ioo 0 (2 * 2)).indicator (1 : ℝ → ℝ) x = 4 ∧
      ∫ x : ℝ, f x * Real.realConv w t x ≤ -19 ∧
      ∫ x : ℝ, (∑ _ : Fin 1, (1 : ℝ) * (f x * Real.realConv w t x)) <
        ∫ x : ℝ, f x * (Set.Ioo 0 (2 * 2)).indicator (1 : ℝ → ℝ) x := by
  intro g h w t f
  have hw : IsWTTripleWitness 2 52 (1 / 2) (2 * 2) (fun _ : Fin 1 ↦ 1)
      (fun _ ↦ w) (fun _ ↦ t) := by
    refine isWTTripleWitness_of_discrete_matrices (υ := 2) (α := 52) (β := 1 / 2) (K := 1) (N := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ ↦ zero_le_one) (by simp)
      (G := fun _ ↦ g) (H := fun _ ↦ h)
      (fun _ j hj1 hj2 ↦ by fin_cases j <;> (dsimp at hj1 hj2; first | omega | norm_num [h]))
      (fun _ ↦ by rw [Fin.sum_univ_two]; norm_num [g])
      (fun _ r ↦ by fin_cases r <;> norm_num [g])
      (by rw [Fin.sum_univ_one]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; norm_num [h])
      (by rw [Fin.sum_univ_one, Fin.sum_univ_two]; norm_num [g])
      (fun j ↦ by
        rw [Fin.sum_univ_one, Fin.sum_univ_two]
        fin_cases j <;> norm_num [g, h])
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦
    add_nonneg (stepIndicator_nonneg _ _ x)
      (mul_nonneg (by norm_num) (stepIndicator_nonneg _ _ x))
  have hf_int : MeasureTheory.Integrable f :=
    (integrable_stepIndicator 0 4).add ((integrable_stepIndicator 5 (11 / 2)).smul (150 : ℝ))
  have hf_bdd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C := by
    refine ⟨151, fun x ↦ ?_⟩
    rw [abs_of_nonneg (hf_nn x)]
    change stepIndicator 0 4 x + (150 : ℝ) * stepIndicator 5 (11 / 2) x ≤ 151
    linarith [stepIndicator_le_one 0 4 x, stepIndicator_le_one 5 (11 / 2) x]
  have hf2_int : MeasureTheory.Integrable (fun x : ℝ ↦ f x ^ 2) :=
    integrable_sq_of_integrable_of_bdd hf_int hf_bdd
  have hIoo_eq : ∫ x : ℝ, f x * (Set.Ioo 0 (2 * 2)).indicator (1 : ℝ → ℝ) x = 4 := by
    have hae : (fun x : ℝ ↦ f x * (Set.Ioo 0 (2 * 2)).indicator (1 : ℝ → ℝ) x) =ᵐ[
        MeasureTheory.volume] stepIndicator 0 4 := by
      have h0 : ∀ᵐ x ∂MeasureTheory.volume, x ≠ (0 : ℝ) :=
        MeasureTheory.ae_iff.mpr (by
          convert (Set.toFinite ({(0 : ℝ)} : Set ℝ)).measure_zero MeasureTheory.volume using 2
          ext y; simp)
      filter_upwards [h0] with x hx0
      by_cases hx : x ∈ Set.Ioo (0 : ℝ) 4
      · have hx5 : stepIndicator 5 (11 / 2) x = 0 :=
          stepIndicator_of_notMem (fun hm ↦ by linarith [hm.1, hx.2])
        have hx04 : stepIndicator 0 4 x = 1 := stepIndicator_of_mem ⟨hx.1.le, hx.2⟩
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx5, hx04, mul_zero, add_zero,
          show x ∈ Set.Ioo (0 : ℝ) (2 * 2) from ⟨hx.1, by linarith [hx.2]⟩,
          Set.indicator_of_mem, Pi.one_apply, mul_one]
      · have hx_n : x ∉ Set.Ioo (0 : ℝ) (2 * 2) := fun hm ↦ hx ⟨hm.1, by linarith [hm.2]⟩
        have hx04_n : x ∉ Set.Ico (0 : ℝ) 4 := fun hm ↦
          hx ⟨lt_of_le_of_ne hm.1 (Ne.symm hx0), hm.2⟩
        rw [Set.indicator_of_notMem hx_n, mul_zero, stepIndicator_of_notMem hx04_n]
    rw [MeasureTheory.integral_congr_ae hae, integral_stepIndicator]; norm_num
  have hconv_eq (x : ℝ) : Real.realConv w t x =
      ∑ a : Fin 2, ∑ r : Fin 6,
        g a * h r * tent (x - ((2 * (2 : ℤ) + (a : ℤ) - (r : ℤ) : ℤ) : ℝ)) := by
    have hr := realConv_stepWindow_stepTable (υ := 2) (by norm_num) (N := 2) (by norm_num) g h x
    rw [show ((2 : ℝ) / (2 : ℕ)) = 1 by norm_num, one_mul, div_one] at hr
    exact hr.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ by
      push_cast; norm_num)
  have hwt_abs (x : ℝ) : |Real.realConv w t x| ≤ 14 := by
    rw [hconv_eq x]
    have h1 : |∑ a : Fin 2, ∑ r : Fin 6,
        g a * h r * tent (x - ((2 * (2 : ℤ) + (a : ℤ) - (r : ℤ) : ℤ) : ℝ))| ≤
        ∑ a : Fin 2, ∑ r : Fin 6, |g a * h r| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_))
      rw [abs_mul, abs_of_nonneg (tent_nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (tent_le_one _)
    have h2 : ∑ a : Fin 2, ∑ r : Fin 6, |g a * h r| = 14 := by
      rw [Fin.sum_univ_two]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [g, h]
    linarith
  have hwt_neg {x : ℝ} (hx : x ∈ Set.Ico (5 : ℝ) (11 / 2)) : Real.realConv w t x ≤ -1 := by
    rw [hconv_eq x, Finset.sum_eq_single (1 : Fin 2)]
    · rw [Finset.sum_eq_single (0 : Fin 6)]
      · have h5 : ((2 * (2 : ℤ) + ((1 : Fin 2) : ℤ) - ((0 : Fin 6) : ℤ) : ℤ) : ℝ) = 5 := by
          norm_num
        rw [h5]
        have htent : (1 / 2 : ℝ) ≤ tent (x - 5) := by
          rw [tent_def, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          exact le_max_of_le_right (by linarith [hx.2])
        have hcoeff : g 1 * h 0 = -2 := by norm_num [g, h]
        rw [hcoeff]; linarith
      · intro r _ hr0
        have hr1 : 1 ≤ r.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)
        have hle_z : (2 * (2 : ℤ) + ((1 : Fin 2) : ℤ) - ((r : Fin 6) : ℤ)) ≤ 4 := by
          change (2 * 2 + 1 - (r.1 : ℤ)) ≤ 4; omega
        have hle_r : ((2 * (2 : ℤ) + ((1 : Fin 2) : ℤ) - ((r : Fin 6) : ℤ) : ℤ) : ℝ) ≤ 4 := by
          exact_mod_cast hle_z
        have hle : 1 ≤ |x - ((2 * (2 : ℤ) + ((1 : Fin 2) : ℤ) - ((r : Fin 6) : ℤ) : ℤ) : ℝ)| :=
          le_abs.mpr (Or.inl (by linarith [hx.1]))
        rw [tent_eq_zero_of_one_le hle, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ (0 : Fin 6)) hm
    · intro a _ ha1
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have ha0 : a.1 = 0 := by omega
      have hle_z : (2 * (2 : ℤ) + ((a : Fin 2) : ℤ) - ((r : Fin 6) : ℤ)) ≤ 4 := by omega
      have hle_r : ((2 * (2 : ℤ) + ((a : Fin 2) : ℤ) - ((r : Fin 6) : ℤ) : ℤ) : ℝ) ≤ 4 := by
        exact_mod_cast hle_z
      have hle : 1 ≤ |x - ((2 * (2 : ℤ) + ((a : Fin 2) : ℤ) - ((r : Fin 6) : ℤ) : ℤ) : ℝ)| :=
        le_abs.mpr (Or.inl (by linarith [hx.1]))
      rw [tent_eq_zero_of_one_le hle, mul_zero]
    · intro hm; exact absurd (Finset.mem_univ (1 : Fin 2)) hm
  have hwt_meas : MeasureTheory.AEStronglyMeasurable (Real.realConv w t) MeasureTheory.volume :=
    (continuous_realConv_of_sq_integrable (hw.w_meas 0) (hw.t_meas 0)
      (hw.w_sq_int 0) (hw.t_sq_int 0)).aestronglyMeasurable
  have hint1 : MeasureTheory.Integrable (fun x : ℝ ↦ stepIndicator 0 4 x * Real.realConv w t x) :=
    integrable_mul_of_integrable_of_bdd (integrable_stepIndicator 0 4) hwt_meas ⟨14, hwt_abs⟩
  have hint2 : MeasureTheory.Integrable
      (fun x : ℝ ↦ stepIndicator 5 (11 / 2) x * Real.realConv w t x) :=
    integrable_mul_of_integrable_of_bdd (integrable_stepIndicator 5 (11 / 2)) hwt_meas
      ⟨14, hwt_abs⟩
  have h1_le : ∫ x : ℝ, stepIndicator 0 4 x * Real.realConv w t x ≤ 56 := by
    have hmono := MeasureTheory.integral_mono hint1
      ((integrable_stepIndicator 0 4).const_mul (14 : ℝ)) fun x ↦ ?_
    · rw [MeasureTheory.integral_const_mul, integral_stepIndicator] at hmono
      linarith [show max (0 : ℝ) (4 - 0) = 4 by norm_num]
    · dsimp only; rw [mul_comm (14 : ℝ)]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (hwt_abs x)).2 (stepIndicator_nonneg _ _ x)
  have h2_le : ∫ x : ℝ, stepIndicator 5 (11 / 2) x * Real.realConv w t x ≤ -(1 / 2) := by
    have hmono := MeasureTheory.integral_mono hint2
      ((integrable_stepIndicator 5 (11 / 2)).const_mul (-1 : ℝ)) fun x ↦ ?_
    · rw [MeasureTheory.integral_const_mul, integral_stepIndicator] at hmono
      linarith [show max (0 : ℝ) (11 / 2 - 5) = 1 / 2 by norm_num]
    · dsimp only
      by_cases hx : x ∈ Set.Ico (5 : ℝ) (11 / 2)
      · rw [stepIndicator_of_mem hx, one_mul, mul_one]; exact hwt_neg hx
      · rw [stepIndicator_of_notMem hx, zero_mul, mul_zero]
  have htot_le : ∫ x : ℝ, f x * Real.realConv w t x ≤ -19 := by
    have hfun : (fun x : ℝ ↦ f x * Real.realConv w t x) =
        fun x : ℝ ↦ stepIndicator 0 4 x * Real.realConv w t x +
          150 * (stepIndicator 5 (11 / 2) x * Real.realConv w t x) := by
      ext x; simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfun, MeasureTheory.integral_add hint1 (hint2.const_mul 150),
      MeasureTheory.integral_const_mul]
    linarith
  refine ⟨hw, hf_nn, hf_int, hf2_int, hIoo_eq, htot_le, ?_⟩
  simpa only [Fin.sum_univ_one, one_mul] using htot_le.trans_lt (by linarith [hIoo_eq])

end StepIndicatorAndEnsembleErrata

end Papers.arxiv_2610_36207
