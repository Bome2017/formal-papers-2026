module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aung Phone Maw, "Revisiting an infinitely
   nested radical", arXiv:2602.07122, https://arxiv.org/abs/2602.07122v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07122.Identities

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1 & Corollaries 4–7 of `arXiv:2602.07122`: Concrete Nested Radical Evaluations

This module formalizes all five concrete infinitely nested radical evaluations of
`arXiv:2602.07122` (Ramanujan's classical nested radical in Equation (1.1) and the four new nested
radicals in Equations (1.3)–(1.6) / Corollaries 4–7), deriving each both as an exact finite-depth
specialization of Propositions 1–3 and as an unconditional analytic limit of the zero-terminated
approximant sequences as `N → ∞`:

1. **Equation (1.1)**:
   `3 = √(1 + 2 √(1 + 3 √(1 + 4 √(1 + ⋯))))`, obtained from Proposition 1 with `x = 3`,
   `a_i = 0`, and `n_i = 1` (giving layer `k` radicand `1 + (k + 2) * F(k + 4)`).
2. **Equation (1.3) & Corollary 4 (lines 60–62, 144–148)**:
   `3 = √(1² + (5 + 1² - 4) √(3² + (5 + 2² - 8) √(⋯ √((2n - 1)² + (5 + n² - 4n) √(⋯)))))`,
   derived from Proposition 1 with `x = 3`, `a_i = 0`, `n_i = 2i - 1`, together with the paper's
   explicit partial-sum identity `3 + ∑_{i=1}^{n-1} (2i - 1) - (2n - 1) = 5 + n² - 4n`.
3. **Equation (1.4) & Corollary 5 (lines 64–66, 149–155)**:
   `3 = √(2² + 1² √(4² + (2² - 3) √(⋯ √((2n)² + (n² - 3(n - 1)) √(⋯)))))`,
   derived from Proposition 1 with `x = 3`, `a_i = 0`, `n_i = 2i`, together with the partial-sum
   identity `3 + ∑_{i=1}^{n-1} 2i - 2n = n² - 3(n - 1)` and equality of `evenQuadraticIntroSeq`
   (Eq. (1.4)) and `evenQuadraticSeq` (Corollary 5).
4. **Equation (1.5) & Corollary 6 (lines 67–69, 156–161)**:
   `9 = ((8 + 3 + 1 * ((8 + 6 + 2 * (⋯ ((8 + 3n + n * (⋯)) ^ (2/3)) ⋯)) ^ (2/3))) ^ (2/3))`,
   derived from Proposition 2 with `x = 3`, `n_i = 1`.
5. **Equation (1.6) & Corollary 7 (lines 70–72, 162–167)**:
   `1 = √(√2 - 1 + (√2 - 1) √(√3 - 1 + (√3 - 1) √(√4 - 1 + (√4 - 1) √(⋯))))`,
   derived from Proposition 3 with `x = 1`, `a_i = 1`, `n_i = 1`.

## Main declarations

* `Papers.arxiv_2602_07122.ramanujan1911_exact`,
  `Papers.arxiv_2602_07122.tendsto_ramanujan1911Seq`: Equation (1.1).
* `Papers.arxiv_2602_07122.sum_odd_coeff_eq`,
  `Papers.arxiv_2602_07122.corollary_four_exact`,
  `Papers.arxiv_2602_07122.tendsto_oddQuadraticSeq`: Equation (1.3) and Corollary 4.
* `Papers.arxiv_2602_07122.sum_even_coeff_eq`,
  `Papers.arxiv_2602_07122.evenQuadraticIntroSeq_eq_evenQuadraticSeq`,
  `Papers.arxiv_2602_07122.corollary_five_exact`,
  `Papers.arxiv_2602_07122.tendsto_evenQuadraticSeq`,
  `Papers.arxiv_2602_07122.tendsto_evenQuadraticIntroSeq`: Equation (1.4) and Corollary 5.
* `Papers.arxiv_2602_07122.corollary_six_exact`,
  `Papers.arxiv_2602_07122.tendsto_degreeThreeSeq`: Equation (1.5) and Corollary 6.
* `Papers.arxiv_2602_07122.corollary_seven_exact`,
  `Papers.arxiv_2602_07122.tendsto_irrationalShiftSeq`: Equation (1.6) and Corollary 7.

## Source correspondence

* `main.tex` (`arXiv:2602.07122`):
  - Eq. (1.1) (`\label{exp1}`, lines 49–52): `ramanujan1911_exact`, `tendsto_ramanujan1911Seq`.
  - Eq. (1.3) & Corollary 4 (lines 60–62, 144–148): `sum_odd_coeff_eq`, `corollary_four_exact`,
    `tendsto_oddQuadraticSeq`.
  - Eq. (1.4) & Corollary 5 (lines 64–66, 149–155): `sum_even_coeff_eq`,
    `evenQuadraticIntroSeq_eq_evenQuadraticSeq`, `corollary_five_exact`,
    `tendsto_evenQuadraticSeq`, `tendsto_evenQuadraticIntroSeq`.
  - Eq. (1.5) & Corollary 6 (lines 67–69, 156–161): `corollary_six_exact`,
    `tendsto_degreeThreeSeq`.
  - Eq. (1.6) & Corollary 7 (lines 70–72, 162–167): `corollary_seven_exact`,
    `tendsto_irrationalShiftSeq`.

## Formalization Notes

None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2602_07122

/-! ### Asymptotic helper for polynomial-versus-exponential ratios -/

private lemma tendsto_rpow_geom_of_inv_poly {u : ℕ → ℝ} {α c : ℝ} {p : ℕ}
    (hα0 : 0 < α) (hα1 : α < 1) (hc : 0 < c)
    (hu_le : ∀ᶠ N in atTop, u N ≤ 1)
    (hu_ge : ∀ᶠ N in atTop, c / ((N + 2 : ℕ) : ℝ) ^ p ≤ u N) :
    Tendsto (fun N ↦ (u N) ^ (α ^ N)) atTop (𝓝 1) := by
  let lo : ℕ → ℝ := fun N ↦ c / ((N + 2 : ℕ) : ℝ) ^ p
  have hlo_pos : ∀ N, 0 < lo N := fun N ↦ by positivity
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (lo N) * α ^ N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ Real.log c * α ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).const_mul (Real.log c)
    have h2 : Tendsto (fun N : ℕ ↦ (p : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ) * α ^ N))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) * α ^ N) atTop (𝓝 0) := by
        have hmul : Tendsto (fun M : ℕ ↦ (M : ℝ) * α ^ M) atTop (𝓝 0) :=
          tendsto_self_mul_const_pow_of_lt_one hα0.le hα1
        have hshift : Tendsto (fun N : ℕ ↦ ((N + 2 : ℕ) : ℝ) * α ^ (N + 2)) atTop (𝓝 0) :=
          hmul.comp (tendsto_add_atTop_nat 2)
        have hdiv : Tendsto (fun N : ℕ ↦ (((N + 2 : ℕ) : ℝ) * α ^ (N + 2)) / α ^ 2)
            atTop (𝓝 0) := by
          simpa [zero_div] using hshift.div_const (α ^ 2)
        have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα0.ne'
        refine hdiv.congr fun N ↦ ?_
        rw [pow_add, mul_div_assoc, mul_div_cancel_right₀ _ hα2]
      have hlog_squeeze : Tendsto (fun N : ℕ ↦ Real.log ((N + 2 : ℕ) : ℝ) * α ^ N)
          atTop (𝓝 0) := by
        refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) hlin
        · exact mul_nonneg (Real.log_nonneg (by norm_cast; omega)) (pow_nonneg hα0.le N)
        · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hα0.le N)
          have hpos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
          linarith [Real.log_le_sub_one_of_pos hpos]
      simpa using hlog_squeeze.const_mul (p : ℝ)
    have hdiff : Tendsto (fun N : ℕ ↦ Real.log c * α ^ N -
        (p : ℝ) * (Real.log ((N + 2 : ℕ) : ℝ) * α ^ N)) atTop (𝓝 0) := by
      simpa using h1.sub h2
    refine hdiff.congr fun N ↦ ?_
    have hden_pos : (0 : ℝ) < ((N + 2 : ℕ) : ℝ) ^ p := by positivity
    dsimp [lo]
    rw [Real.log_div hc.ne' hden_pos.ne', Real.log_pow]
    ring
  have hlo_rpow : Tendsto (fun N ↦ (lo N) ^ (α ^ N)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun N ↦ Real.exp (Real.log (lo N) * α ^ N)) atTop (𝓝 1) := by
      have hcomp := Real.continuous_exp.continuousAt.tendsto.comp hlog
      rw [Real.exp_zero] at hcomp
      exact hcomp
    refine hexp.congr fun N ↦ ?_
    exact (Real.rpow_def_of_pos (hlo_pos N) (α ^ N)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_rpow tendsto_const_nhds ?_ ?_
  · filter_upwards [hu_ge] with N hN
    exact Real.rpow_le_rpow (hlo_pos N).le hN (pow_nonneg hα0.le N)
  · filter_upwards [hu_ge, hu_le] with N hN1 hN2
    have hu_nn : 0 ≤ u N := (hlo_pos N).le.trans hN1
    exact Real.rpow_le_one hu_nn hN2 (pow_nonneg hα0.le N)

/-! ### Equation (1.1): Ramanujan's classical nested radical -/

/-- Exact finite-depth specialization of Proposition 1 to `x = 3`, `a_k = 0`,
and `n_k = 1`, yielding Ramanujan's nested radical (Equation (1.1)) with exact
terminal value `3 + N`. -/
theorem ramanujan1911_exact (N : ℕ) :
    Real.nestedSqrt (fun _ ↦ 1) (fun k ↦ ((k + 2 : ℕ) : ℝ)) N (3 + (N : ℝ)) = 3 := by
  have hps : ∀ k, partialSum 3 (fun _ ↦ (1 : ℝ)) k = 3 + (k : ℝ) := by
    intro k
    rw [partialSum_def]
    simp
  have hc1 : ramanujanConst (fun _ ↦ 0) (fun _ ↦ 1) 3 = fun _ ↦ (1 : ℝ) := by
    ext k
    rw [ramanujanConst_def]
    ring
  have hc2 : ramanujanCoeff (fun _ ↦ 0) (fun _ ↦ 1) 3 = fun k ↦ ((k + 2 : ℕ) : ℝ) := by
    ext k
    rw [ramanujanCoeff_def, hps]
    push_cast
    ring
  have hex := proposition_one_exact (fun _ ↦ 0) (fun _ ↦ 1) 3 N (fun k _ ↦ by
    rw [hps]
    positivity)
  rw [ramanujanIter_def, hc1, hc2, hps N] at hex
  exact hex

/-- **Equation (1.1) (`\label{exp1}`, lines 49–52)**: Ramanujan's infinitely nested radical
`√(1 + 2 √(1 + 3 √(1 + 4 √(1 + ⋯))))` converges to `3`. -/
theorem tendsto_ramanujan1911Seq :
    Tendsto ramanujan1911Seq atTop (𝓝 3) := by
  have hps : ∀ k, partialSum 3 (fun _ ↦ (1 : ℝ)) k = 3 + (k : ℝ) := fun k ↦ by
    rw [partialSum_def]
    simp
  have hc1 : ramanujanConst (fun _ ↦ 0) (fun _ ↦ 1) 3 = fun _ ↦ (1 : ℝ) := by
    ext k
    rw [ramanujanConst_def]
    ring
  have hc2 : ramanujanCoeff (fun _ ↦ 0) (fun _ ↦ 1) 3 = fun k ↦ ((k + 2 : ℕ) : ℝ) := by
    ext k
    rw [ramanujanCoeff_def, hps]
    push_cast
    ring
  have hlim :
      Tendsto (fun N ↦
        (√(ramanujanConst (fun _ ↦ 0) (fun _ ↦ 1) 3 N) /
          partialSum 3 (fun _ ↦ 1) N) ^ ((1 / 2 : ℝ) ^ N))
        atTop (𝓝 1) := by
    refine tendsto_rpow_geom_of_inv_poly (p := 1) (c := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · refine Eventually.of_forall fun N ↦ ?_
      rw [hc1, hps, Real.sqrt_one, div_le_one (by positivity)]
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    · refine Eventually.of_forall fun N ↦ ?_
      rw [hc1, hps, Real.sqrt_one, pow_one]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      linarith
  have hconv := proposition_one_tendsto_zero (fun _ ↦ 0) (fun _ ↦ 1) (x := 3)
    (fun k ↦ by rw [hc1]; norm_num)
    (fun k ↦ by rw [hc2]; positivity)
    (fun k ↦ by rw [hps]; positivity)
    hlim
  refine hconv.congr fun N ↦ ?_
  rw [ramanujanIter_def, ramanujan1911Seq_def, hc1, hc2]

/-! ### Equation (1.3) & Corollary 4: Odd-square nested radical -/

private lemma sum_range_odd_real (k : ℕ) :
    (∑ i ∈ Finset.range k, (2 * (i : ℝ) + 1)) = (k : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Partial-sum algebra from line 144 of `main.tex` (`1`-indexed `n ≥ 1`):
`3 + (∑_{i=1}^{n-1} (2i - 1)) - (2n - 1) = 5 + n ^ 2 - 4n`. -/
theorem sum_odd_coeff_eq (n : ℕ) (hn : 1 ≤ n) :
    3 + (∑ i ∈ Finset.Ico 1 n, (2 * (i : ℝ) - 1)) - (2 * (n : ℝ) - 1) =
      5 + (n : ℝ) ^ 2 - 4 * (n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum :
      (∑ i ∈ Finset.Ico 1 (k + 1), (2 * (i : ℝ) - 1)) =
        ∑ j ∈ Finset.range k, (2 * (j : ℝ) + 1) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub hi.1, Nat.cast_one]
      rw [hi1]
      ring
  rw [hsum, sum_range_odd_real]
  push_cast
  ring

/-- Exact finite-depth specialization of Proposition 1 to `x = 3`, `a_k = 0`,
and `n_k = 2k + 1`, giving Corollary 4 with exact terminal value `3 + N ^ 2`. -/
theorem corollary_four_exact (N : ℕ) :
    Real.nestedSqrt
      (fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2)
      (fun k ↦ 5 + ((k + 1 : ℕ) : ℝ) ^ 2 - 4 * ((k + 1 : ℕ) : ℝ))
      N (3 + (N : ℝ) ^ 2) = 3 := by
  let nSeq : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 1
  have hps : ∀ k, partialSum 3 nSeq k = 3 + (k : ℝ) ^ 2 := by
    intro k
    rw [partialSum_def, sum_range_odd_real]
  have hc1 :
      ramanujanConst (fun _ ↦ 0) nSeq 3 =
        fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 := by
    ext k
    rw [ramanujanConst_def]
    dsimp [nSeq]
    push_cast
    ring
  have hc2 :
      ramanujanCoeff (fun _ ↦ 0) nSeq 3 =
        fun k ↦ 5 + ((k + 1 : ℕ) : ℝ) ^ 2 - 4 * ((k + 1 : ℕ) : ℝ) := by
    ext k
    rw [ramanujanCoeff_def, hps]
    dsimp [nSeq]
    push_cast
    ring
  have hex := proposition_one_exact (fun _ ↦ 0) nSeq 3 N (fun k _ ↦ by
    rw [hps]
    positivity)
  rw [ramanujanIter_def, hc1, hc2, hps N] at hex
  exact hex

/-- **Equation (1.3) and Corollary 4 (lines 60–62, 145–148)**:
`3 = √(1² + (5 + 1² - 4) √(3² + (5 + 2² - 8) √(⋯ √((2n - 1)² + (5 + n² - 4n) √(⋯)))))`. -/
theorem tendsto_oddQuadraticSeq :
    Tendsto oddQuadraticSeq atTop (𝓝 3) := by
  let nSeq : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) + 1
  have hps : ∀ k, partialSum 3 nSeq k = 3 + (k : ℝ) ^ 2 := fun k ↦ by
    rw [partialSum_def, sum_range_odd_real]
  have hc1 :
      ramanujanConst (fun _ ↦ 0) nSeq 3 =
        fun k ↦ (2 * ((k + 1 : ℕ) : ℝ) - 1) ^ 2 := by
    ext k; rw [ramanujanConst_def]; dsimp [nSeq]; push_cast; ring
  have hc2 :
      ramanujanCoeff (fun _ ↦ 0) nSeq 3 =
        fun k ↦ 5 + ((k + 1 : ℕ) : ℝ) ^ 2 - 4 * ((k + 1 : ℕ) : ℝ) := by
    ext k; rw [ramanujanCoeff_def, hps]; dsimp [nSeq]; push_cast; ring
  have hc2_nonneg : ∀ k, 0 ≤ ramanujanCoeff (fun _ ↦ 0) nSeq 3 k := by
    intro k
    rw [hc2]
    have hsq : 0 ≤ (((k + 1 : ℕ) : ℝ) - 2) ^ 2 := sq_nonneg _
    linarith
  have hlim :
      Tendsto (fun N ↦
        (√(ramanujanConst (fun _ ↦ 0) nSeq 3 N) /
          partialSum 3 nSeq N) ^ ((1 / 2 : ℝ) ^ N))
        atTop (𝓝 1) := by
    refine tendsto_rpow_geom_of_inv_poly (p := 2) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · refine Eventually.of_forall fun N ↦ ?_
      rw [hc1, hps]
      have hpos_odd : 0 ≤ 2 * ((N + 1 : ℕ) : ℝ) - 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [Real.sqrt_sq hpos_odd, div_le_one (by positivity)]
      push_cast
      nlinarith [sq_nonneg ((N : ℝ) - 1)]
    · refine Eventually.of_forall fun N ↦ ?_
      rw [hc1, hps]
      have hpos_odd : 0 ≤ 2 * ((N + 1 : ℕ) : ℝ) - 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [Real.sqrt_sq hpos_odd, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hconv := proposition_one_tendsto_zero (fun _ ↦ 0) nSeq (x := 3)
    (fun k ↦ by rw [hc1]; positivity)
    hc2_nonneg
    (fun k ↦ by rw [hps]; positivity)
    hlim
  refine hconv.congr fun N ↦ ?_
  rw [ramanujanIter_def, oddQuadraticSeq_def, hc1, hc2]

/-! ### Equation (1.4) & Corollary 5: Even-square nested radical -/

private lemma sum_range_even_real (k : ℕ) :
    (∑ i ∈ Finset.range k, 2 * ((i + 1 : ℕ) : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Partial-sum algebra from line 149 of `main.tex` (`1`-indexed `n ≥ 1`):
`3 + (∑_{i=1}^{n-1} 2i) - 2n = n ^ 2 - 3(n - 1)`. -/
theorem sum_even_coeff_eq (n : ℕ) (hn : 1 ≤ n) :
    3 + (∑ i ∈ Finset.Ico 1 n, (2 * (i : ℝ))) - 2 * (n : ℝ) =
      (n : ℝ) ^ 2 - 3 * ((n : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsum :
      (∑ i ∈ Finset.Ico 1 (k + 1), (2 * (i : ℝ))) =
        ∑ j ∈ Finset.range k, 2 * ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨j + 1, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have hi1 : i - 1 + 1 = i := by omega
      rw [hi1]
  rw [hsum, sum_range_even_real]
  push_cast
  ring

/-- The Introduction form in Equation (1.4) (`3 + n² - 3n`) and the Corollary 5 form
(`n² - 3(n - 1)`) define the exact same nested radical sequence at every depth `N`. -/
theorem evenQuadraticIntroSeq_eq_evenQuadraticSeq (N : ℕ) :
    evenQuadraticIntroSeq N = evenQuadraticSeq N := by
  rw [evenQuadraticIntroSeq_def, evenQuadraticSeq_def]
  congr 2
  ext k
  ring

/-- Exact finite-depth specialization of Proposition 1 to `x = 3`, `a_k = 0`,
and `n_k = 2(k + 1)`, giving Corollary 5 with exact terminal value `3 + N(N + 1)`. -/
theorem corollary_five_exact (N : ℕ) :
    Real.nestedSqrt
      (fun k ↦ (2 * ((k + 1 : ℕ) : ℝ)) ^ 2)
      (fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * (((k + 1 : ℕ) : ℝ) - 1))
      N (3 + (N : ℝ) * ((N : ℝ) + 1)) = 3 := by
  let nSeq : ℕ → ℝ := fun k ↦ 2 * ((k + 1 : ℕ) : ℝ)
  have hps : ∀ k, partialSum 3 nSeq k = 3 + (k : ℝ) * ((k : ℝ) + 1) := by
    intro k
    rw [partialSum_def, sum_range_even_real]
  have hc1 :
      ramanujanConst (fun _ ↦ 0) nSeq 3 =
        fun k ↦ (2 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
    ext k
    rw [ramanujanConst_def]
    dsimp [nSeq]
    ring
  have hc2 :
      ramanujanCoeff (fun _ ↦ 0) nSeq 3 =
        fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * (((k + 1 : ℕ) : ℝ) - 1) := by
    ext k
    rw [ramanujanCoeff_def, hps]
    dsimp [nSeq]
    push_cast
    ring
  have hex := proposition_one_exact (fun _ ↦ 0) nSeq 3 N (fun k _ ↦ by
    rw [hps]
    positivity)
  rw [ramanujanIter_def, hc1, hc2, hps N] at hex
  exact hex

/-- **Corollary 5 (lines 151–155)**:
`3 = √(2² + 1² √(4² + (2² - 3) √(⋯ √((2n)² + (n² - 3(n - 1)) √(⋯)))))`. -/
theorem tendsto_evenQuadraticSeq :
    Tendsto evenQuadraticSeq atTop (𝓝 3) := by
  let nSeq : ℕ → ℝ := fun k ↦ 2 * ((k + 1 : ℕ) : ℝ)
  have hps : ∀ k, partialSum 3 nSeq k = 3 + (k : ℝ) * ((k : ℝ) + 1) := fun k ↦ by
    rw [partialSum_def, sum_range_even_real]
  have hc1 :
      ramanujanConst (fun _ ↦ 0) nSeq 3 =
        fun k ↦ (2 * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
    ext k; rw [ramanujanConst_def]; dsimp [nSeq]; ring
  have hc2 :
      ramanujanCoeff (fun _ ↦ 0) nSeq 3 =
        fun k ↦ ((k + 1 : ℕ) : ℝ) ^ 2 - 3 * (((k + 1 : ℕ) : ℝ) - 1) := by
    ext k; rw [ramanujanCoeff_def, hps]; dsimp [nSeq]; push_cast; ring
  have hc2_nonneg : ∀ k, 0 ≤ ramanujanCoeff (fun _ ↦ 0) nSeq 3 k := by
    intro k
    rw [hc2]
    have hsq : 0 ≤ (((k + 1 : ℕ) : ℝ) - 3 / 2) ^ 2 := sq_nonneg _
    linarith
  have hlim :
      Tendsto (fun N ↦
        (√(ramanujanConst (fun _ ↦ 0) nSeq 3 N) /
          partialSum 3 nSeq N) ^ ((1 / 2 : ℝ) ^ N))
        atTop (𝓝 1) := by
    refine tendsto_rpow_geom_of_inv_poly (p := 2) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · refine Eventually.of_forall fun N ↦ ?_
      rw [hc1, hps]
      have hpos_even : 0 ≤ 2 * ((N + 1 : ℕ) : ℝ) := by positivity
      rw [Real.sqrt_sq hpos_even, div_le_one (by positivity)]
      push_cast
      nlinarith [sq_nonneg ((N : ℝ) - 1 / 2)]
    · refine Eventually.of_forall fun N ↦ ?_
      rw [hc1, hps]
      have hpos_even : 0 ≤ 2 * ((N + 1 : ℕ) : ℝ) := by positivity
      rw [Real.sqrt_sq hpos_even, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hconv := proposition_one_tendsto_zero (fun _ ↦ 0) nSeq (x := 3)
    (fun k ↦ by rw [hc1]; positivity)
    hc2_nonneg
    (fun k ↦ by rw [hps]; positivity)
    hlim
  refine hconv.congr fun N ↦ ?_
  rw [ramanujanIter_def, evenQuadraticSeq_def, hc1, hc2]

/-- **Equation (1.4) (lines 64–66)**: the Introduction display form of the even-square nested
radical converges to `3`. -/
theorem tendsto_evenQuadraticIntroSeq :
    Tendsto evenQuadraticIntroSeq atTop (𝓝 3) :=
  tendsto_evenQuadraticSeq.congr fun N ↦ (evenQuadraticIntroSeq_eq_evenQuadraticSeq N).symm

/-! ### Equation (1.5) & Corollary 6: Degree-three nested `(3/2)`-th root -/

/-- Exact finite-depth specialization of Proposition 2 to `x = 3` and
`n_k = 1`, giving Corollary 6 with exact terminal value `(3 + N) ^ 2`. -/
theorem corollary_six_exact (N : ℕ) :
    Real.nestedRadical (2 / 3 : ℝ)
      (fun k ↦ 8 + 3 * ((k + 1 : ℕ) : ℝ))
      (fun k ↦ ((k + 1 : ℕ) : ℝ))
      N ((3 + (N : ℝ)) ^ 2) = 9 := by
  have hps : ∀ k, partialSum 3 (fun _ ↦ (1 : ℝ)) k = 3 + (k : ℝ) := fun k ↦ by
    rw [partialSum_def]
    simp
  have hc1 :
      degreeThreeConst (fun _ ↦ 1) 3 =
        fun k ↦ 8 + 3 * ((k + 1 : ℕ) : ℝ) := by
    ext k
    rw [degreeThreeConst_def, hps]
    push_cast
    ring
  have hc2 :
      degreeThreeCoeff (fun _ ↦ 1) 3 = fun k ↦ ((k + 1 : ℕ) : ℝ) := by
    ext k
    rw [degreeThreeCoeff_def, hps]
    push_cast
    ring
  have hex := proposition_two_exact (fun _ ↦ 1) 3 N (fun k _ ↦ by
    rw [hps]
    positivity)
  rw [degreeThreeIter_def, hc1, hc2, hps N] at hex
  have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
  rw [h9] at hex
  exact hex

/-- **Equation (1.5) and Corollary 6 (lines 67–69, 157–161)**:
the degree-three nested `(3 / 2)`-th root sequence `degreeThreeSeq` with layer `(k + 1)` radicand
`8 + 3 * (k + 1) + (k + 1) * ⋯` converges to `9`. -/
theorem tendsto_degreeThreeSeq :
    Tendsto degreeThreeSeq atTop (𝓝 9) := by
  have hps : ∀ k, partialSum 3 (fun _ ↦ (1 : ℝ)) k = 3 + (k : ℝ) := fun k ↦ by
    rw [partialSum_def]
    simp
  have hc1 :
      degreeThreeConst (fun _ ↦ 1) 3 =
        fun k ↦ 8 + 3 * ((k + 1 : ℕ) : ℝ) := by
    ext k; rw [degreeThreeConst_def, hps]; push_cast; ring
  have hc2 :
      degreeThreeCoeff (fun _ ↦ 1) 3 = fun k ↦ ((k + 1 : ℕ) : ℝ) := by
    ext k; rw [degreeThreeCoeff_def, hps]; push_cast; ring
  have hlim :
      Tendsto (fun N ↦
        ((degreeThreeConst (fun _ ↦ 1) 3 N) ^ (2 / 3 : ℝ) /
          (partialSum 3 (fun _ ↦ 1) N) ^ 2) ^ ((2 / 3 : ℝ) ^ N))
        atTop (𝓝 1) := by
    refine tendsto_rpow_geom_of_inv_poly (p := 2) (c := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · refine Eventually.of_forall fun N ↦ ?_
      rw [hc1, hps, div_le_one (by positivity)]
      have hcube :
          8 + 3 * ((N + 1 : ℕ) : ℝ) ≤ (3 + (N : ℝ)) ^ 3 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg (N : ℝ)]
      have hpos3 : 0 ≤ 3 + (N : ℝ) := by positivity
      calc
        (8 + 3 * ((N + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ)
            ≤ ((3 + (N : ℝ)) ^ 3) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hcube (by norm_num)
        _ = (3 + (N : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast (3 + (N : ℝ)) 3, ← Real.rpow_mul hpos3]
          norm_num
    · refine Eventually.of_forall fun N ↦ ?_
      rw [hc1, hps]
      have h8 : (4 : ℝ) ≤ (8 + 3 * ((N + 1 : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
        have h4 : (4 : ℝ) = (8 : ℝ) ^ (2 / 3 : ℝ) := by
          have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          rw [this, ← Real.rpow_natCast 2 3, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [h4]
        apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
        linarith [(by positivity : (0 : ℝ) ≤ 3 * ((N + 1 : ℕ) : ℝ))]
      have hden : (3 + (N : ℝ)) ^ 2 ≤ 4 * ((N + 2 : ℕ) : ℝ) ^ 2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(by positivity : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) ^ 2)]
  have hconv := proposition_two_tendsto_zero (fun _ ↦ 1) (x := 3)
    (fun k ↦ by rw [hc1]; positivity)
    (fun k ↦ by rw [hc2]; positivity)
    (fun k ↦ by rw [hps]; positivity)
    hlim
  have h9 : ((3 : ℝ) ^ 2 : ℝ) = 9 := by norm_num
  rw [h9] at hconv
  refine hconv.congr fun N ↦ ?_
  rw [degreeThreeIter_def, degreeThreeSeq_def, hc1, hc2]

/-! ### Equation (1.6) & Corollary 7: Irrational-shift nested radical -/

/-- Exact finite-depth specialization of Proposition 3 to `x = 1`, `a_k = 1`,
and `n_k = 1`, giving Corollary 7 with exact terminal value `√(N + 1)`. -/
theorem corollary_seven_exact (N : ℕ) :
    Real.nestedSqrt
      (fun k ↦ √((k + 2 : ℕ) : ℝ) - 1)
      (fun k ↦ √((k + 2 : ℕ) : ℝ) - 1)
      N √((N + 1 : ℕ) : ℝ) = 1 := by
  have hrad : ∀ k, radicandSum 1 (fun _ ↦ (1 : ℝ)) k = ((k + 2 : ℕ) : ℝ) := by
    intro k
    rw [radicandSum_def]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    push_cast
    ring
  have htraj : ∀ k, nestedSqrtTrajectory 1 (fun _ ↦ (1 : ℝ)) k = √((k + 1 : ℕ) : ℝ) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [nestedSqrtTrajectory_succ, shiftedSqrt_def, hrad k]
  have hc1 :
      nestedSqrtConst (fun _ ↦ 1) (fun _ ↦ 1) 1 = fun k ↦ √((k + 2 : ℕ) : ℝ) - 1 := by
    ext k
    rw [nestedSqrtConst_def, shiftedSqrt_def, hrad k, one_mul]
  have hc2 :
      nestedSqrtCoeff (fun _ ↦ 1) (fun _ ↦ 1) 1 = fun k ↦ √((k + 2 : ℕ) : ℝ) - 1 := by
    ext k
    rw [nestedSqrtCoeff_def, shiftedSqrt_def, hrad k]
  have hex := proposition_three_exact (fun _ ↦ 1) (fun _ ↦ 1) (x := 1) (by norm_num) N
    (fun k _ ↦ by rw [hrad k]; positivity)
  rw [nestedSqrtIter_def, hc1, hc2, htraj N] at hex
  exact hex

/-- **Equation (1.6) and Corollary 7 (lines 70–72, 163–167)**:
`1 = √(√2 - 1 + (√2 - 1) √(√3 - 1 + (√3 - 1) √(√4 - 1 + (√4 - 1) √(⋯))))`. -/
theorem tendsto_irrationalShiftSeq :
    Tendsto irrationalShiftSeq atTop (𝓝 1) := by
  have hrad : ∀ k, radicandSum 1 (fun _ ↦ (1 : ℝ)) k = ((k + 2 : ℕ) : ℝ) := by
    intro k
    rw [radicandSum_def]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
    push_cast
    ring
  have htraj : ∀ k, nestedSqrtTrajectory 1 (fun _ ↦ (1 : ℝ)) k = √((k + 1 : ℕ) : ℝ) := by
    intro k
    cases k with
    | zero => simp
    | succ k => rw [nestedSqrtTrajectory_succ, shiftedSqrt_def, hrad k]
  have hc1 :
      nestedSqrtConst (fun _ ↦ 1) (fun _ ↦ 1) 1 = fun k ↦ √((k + 2 : ℕ) : ℝ) - 1 := by
    ext k; rw [nestedSqrtConst_def, shiftedSqrt_def, hrad k, one_mul]
  have hc2 :
      nestedSqrtCoeff (fun _ ↦ 1) (fun _ ↦ 1) 1 = fun k ↦ √((k + 2 : ℕ) : ℝ) - 1 := by
    ext k; rw [nestedSqrtCoeff_def, shiftedSqrt_def, hrad k]
  have hsub_pos : ∀ k : ℕ, 0 < √((k + 2 : ℕ) : ℝ) - 1 := by
    intro k
    have hgt : (1 : ℝ) < √((k + 2 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_cast; omega)
    linarith
  have hlim :
      Tendsto (fun N ↦
        (√(nestedSqrtConst (fun _ ↦ 1) (fun _ ↦ 1) 1 N) /
          nestedSqrtTrajectory 1 (fun _ ↦ 1) N) ^ ((1 / 2 : ℝ) ^ N))
        atTop (𝓝 1) := by
    refine tendsto_rpow_geom_of_inv_poly (p := 1) (c := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      rw [hc1, htraj]
      have hden_pos : 0 < √((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_one hden_pos, Real.sqrt_le_sqrt_iff (by positivity)]
      have hle_self : √((N + 2 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hge2 : (2 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by norm_cast; omega
        nlinarith
      push_cast at hle_self ⊢
      linarith
    · filter_upwards [eventually_ge_atTop 2] with N hN
      rw [hc1, htraj, pow_one]
      have hsqrt_ge2 : (2 : ℝ) ≤ √((N + 2 : ℕ) : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        norm_cast
        omega
      have hnum_ge1 : (1 : ℝ) ≤ √(√((N + 2 : ℕ) : ℝ) - 1) := by
        rw [Real.one_le_sqrt]
        linarith
      have hden_pos : 0 < √((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hden_le : √((N + 1 : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [(by positivity : (0 : ℝ) ≤ ((N + 2 : ℕ) : ℝ))]
  have hconv := proposition_three_tendsto_zero (fun _ ↦ 1) (fun _ ↦ 1) (x := 1)
    (by norm_num)
    (fun k ↦ by rw [hrad k]; positivity)
    (fun k ↦ by rw [hc1]; exact (hsub_pos k).le)
    (fun k ↦ by rw [hc2]; exact (hsub_pos k).le)
    hlim
  refine hconv.congr fun N ↦ ?_
  rw [nestedSqrtIter_def, irrationalShiftSeq_def, hc1, hc2]

end Papers.arxiv_2602_07122
