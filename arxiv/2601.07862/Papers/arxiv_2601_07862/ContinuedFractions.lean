module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, Nikita Kalinin, "Weighted
   error-sum identities for periodic continued fractions and their generalizations",
   arXiv:2601.07862 (v2), https://arxiv.org/abs/2601.07862. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.PurePeriodic

import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries

/-!
# Regular Continued Fractions, Lagrange and Galois Theorems, and Weighted Error Sums

Formalization of Section 1 and the introductory weighted linear error-sum identity of
Kevin Calderon and Nikita Kalinin, *Weighted error-sum identities for periodic continued
fractions and their generalizations* (`FQtemplate25g.tex`,
`arXiv:2601.07862v2`, updated `2026-08-03`):

1. **Integer-indexed continued fraction sequences (`n ≥ -2`)**: defines `cfCoeff`, `cfNumZ`,
   `cfDenZ`, and `cfErr` on `ℝ` bridged to `Dynamics.cfPartQuot`, `Dynamics.convNum`, and
   `Dynamics.convDen`, together with evaluation lemmas, two-step recurrences, the unimodular
   determinant identity, convergence of convergents `h_n / k_n → ξ`, convergence `ε_n → 0`,
   strict monotonicity of `|ε_n|`, and distinctness of all convergents `h_n / k_n`.
2. **Lagrange's and Galois's characterization theorems**:
   `lagrange_eventuallyPeriodic_iff_isQuadraticIrrational` (eventual periodicity of
   `cfPartQuot ξ` iff `Real.IsQuadraticIrrational ξ` for irrational `ξ`) and
   `galois_isPurelyPeriodic_iff` (pure periodicity iff `ξ > 1` and `-1 < ξ̄ < 0`).
3. **Kalinin–Shkolnikov weighted error-sum identities**:
   `hasSum_weighted_cfErr_sq` (`∑_{n=-1}^∞ a_{n+1} (h_n - ξ k_n)^2 = ξ`) and
   `hasSum_weighted_abs_cfErr` (`∑_{n=-1}^∞ a_{n+1} |h_n - ξ k_n| = ξ + 1`) for every
   irrational `ξ : ℝ`.
4. **Domain-authentic witnesses**: explicit verification on `√2` (eventually periodic, not
   purely periodic) and `(1 + √5) / 2` (purely periodic of period `1`).

## Main declarations

- `Papers.arxiv_2601_07862.cfCoeff`, `Papers.arxiv_2601_07862.cfCoeff_def`,
  `Papers.arxiv_2601_07862.cfCoeff_zero`, `Papers.arxiv_2601_07862.cfCoeff_natCast`,
  `Papers.arxiv_2601_07862.cfCoeff_of_neg`
- `Papers.arxiv_2601_07862.cfNumZ`, `Papers.arxiv_2601_07862.cfNumZ_def`,
  `Papers.arxiv_2601_07862.cfNumZ_neg_two`, `Papers.arxiv_2601_07862.cfNumZ_neg_one`,
  `Papers.arxiv_2601_07862.cfNumZ_natCast`
- `Papers.arxiv_2601_07862.cfDenZ`, `Papers.arxiv_2601_07862.cfDenZ_def`,
  `Papers.arxiv_2601_07862.cfDenZ_neg_two`, `Papers.arxiv_2601_07862.cfDenZ_neg_one`,
  `Papers.arxiv_2601_07862.cfDenZ_natCast`
- `Papers.arxiv_2601_07862.cfErr`, `Papers.arxiv_2601_07862.cfErr_def`,
  `Papers.arxiv_2601_07862.cfErr_neg_two`, `Papers.arxiv_2601_07862.cfErr_neg_one`,
  `Papers.arxiv_2601_07862.cfErr_natCast`
- `Papers.arxiv_2601_07862.cfNumZ_recurrence`, `Papers.arxiv_2601_07862.cfDenZ_recurrence`,
  `Papers.arxiv_2601_07862.cfErr_recurrence`,
  `Papers.arxiv_2601_07862.cfNumZ_mul_cfDenZ_pred_sub`,
  `Papers.arxiv_2601_07862.tendsto_cfNumZ_div_cfDenZ`,
  `Papers.arxiv_2601_07862.abs_cfErr_eq_cfApproxDist`,
  `Papers.arxiv_2601_07862.cfErr_tendsto_zero`,
  `Papers.arxiv_2601_07862.cfErr_strictAnti_abs`,
  `Papers.arxiv_2601_07862.abs_cfErr_lt_one`,
  `Papers.arxiv_2601_07862.cfNumZ_div_cfDenZ_ne`
- `Papers.arxiv_2601_07862.lagrange_eventuallyPeriodic_iff_isQuadraticIrrational`
- `Papers.arxiv_2601_07862.galois_isPurelyPeriodic_iff`
- `Papers.arxiv_2601_07862.hasSum_weighted_cfErr_sq`,
  `Papers.arxiv_2601_07862.hasSum_weighted_abs_cfErr`
- `Papers.arxiv_2601_07862.sqrtTwo_section1_witness`,
  `Papers.arxiv_2601_07862.goldenRatio_section1_witness`

## Source correspondence

All references are to `FQtemplate25g.tex` (`lines 106–247`,
`929–935`, `1396–1399`):
- Lines 108–139: `cfCoeff`, `cfNumZ`, `cfDenZ`, `cfErr`, `cfNumZ_recurrence`, `cfDenZ_recurrence`,
  `cfErr_recurrence`, `cfNumZ_mul_cfDenZ_pred_sub`, `tendsto_cfNumZ_div_cfDenZ`,
  `cfErr_tendsto_zero`, `cfNumZ_div_cfDenZ_ne`.
- `\label{th1}` (lines 141–143): `lagrange_eventuallyPeriodic_iff_isQuadraticIrrational`.
- `\label{th2}` (lines 148–151): `galois_isPurelyPeriodic_iff`.
- `\label{eq:frist}` (lines 158–161): `hasSum_weighted_cfErr_sq`.
- Lines 933 and 1398: `hasSum_weighted_abs_cfErr`.
-/

public section

namespace Papers.arxiv_2601_07862

open Filter Topology PaperLib

/-! ### 1. Integer-Indexed Continued Fraction Sequences -/

section Sequences

/-- The `n`-th continued fraction partial quotient `a_n(ξ)` indexed on `ℤ` (`0` for `n < 0`). -/
noncomputable def cfCoeff (ξ : ℝ) (n : ℤ) : ℤ :=
  if n < 0 then 0 else Dynamics.cfPartQuot ξ n.toNat

/-- Definitional formula for `cfCoeff ξ n`. -/
theorem cfCoeff_def (ξ : ℝ) (n : ℤ) :
    cfCoeff ξ n = if n < 0 then 0 else Dynamics.cfPartQuot ξ n.toNat :=
  by rfl

@[simp, grind =]
theorem cfCoeff_zero (ξ : ℝ) : cfCoeff ξ 0 = ⌊ξ⌋ := by
  simp [cfCoeff_def, Dynamics.cfPartQuot_zero]

@[simp, grind =]
theorem cfCoeff_natCast (ξ : ℝ) (k : ℕ) : cfCoeff ξ k = Dynamics.cfPartQuot ξ k := by
  rw [cfCoeff_def]
  split_ifs with h
  · omega
  · rw [Int.toNat_natCast]

/-- For negative indices `n < 0`, `cfCoeff ξ n = 0`. -/
theorem cfCoeff_of_neg {ξ : ℝ} {n : ℤ} (hn : n < 0) : cfCoeff ξ n = 0 := by
  rw [cfCoeff_def]
  split_ifs
  rfl

/-- The `n`-th convergent numerator `h_n(ξ)` indexed on `ℤ`, with `h_{-2} = 0` and `h_{-1} = 1`. -/
noncomputable def cfNumZ (ξ : ℝ) (n : ℤ) : ℤ :=
  if n < -1 then 0 else if n = -1 then 1 else Dynamics.convNum ξ n.toNat

/-- Definitional formula for `cfNumZ ξ n`. -/
theorem cfNumZ_def (ξ : ℝ) (n : ℤ) :
    cfNumZ ξ n = if n < -1 then 0 else if n = -1 then 1 else Dynamics.convNum ξ n.toNat :=
  by rfl

@[simp, grind =]
theorem cfNumZ_neg_two (ξ : ℝ) : cfNumZ ξ (-2) = 0 := by
  rw [cfNumZ_def]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega

@[simp, grind =]
theorem cfNumZ_neg_one (ξ : ℝ) : cfNumZ ξ (-1) = 1 := by
  rw [cfNumZ_def]
  split_ifs with h1 h2
  · omega
  · rfl
  · contradiction

@[simp, grind =]
theorem cfNumZ_natCast (ξ : ℝ) (k : ℕ) : cfNumZ ξ k = Dynamics.convNum ξ k := by
  rw [cfNumZ_def]
  split_ifs with h1 h2
  · omega
  · exact False.elim h2
  · rw [Int.toNat_natCast]

/-- The `n`-th convergent denominator `k_n(ξ)` indexed on `ℤ`, with `k_{-2} = 1` and `k_{-1} = 0`.
-/
noncomputable def cfDenZ (ξ : ℝ) (n : ℤ) : ℤ :=
  if n < -1 then 1 else if n = -1 then 0 else (Dynamics.convDen ξ n.toNat : ℤ)

/-- Definitional formula for `cfDenZ ξ n`. -/
theorem cfDenZ_def (ξ : ℝ) (n : ℤ) :
    cfDenZ ξ n =
      if n < -1 then 1 else if n = -1 then 0 else (Dynamics.convDen ξ n.toNat : ℤ) :=
  by rfl

@[simp, grind =]
theorem cfDenZ_neg_two (ξ : ℝ) : cfDenZ ξ (-2) = 1 := by
  rw [cfDenZ_def]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega

@[simp, grind =]
theorem cfDenZ_neg_one (ξ : ℝ) : cfDenZ ξ (-1) = 0 := by
  rw [cfDenZ_def]
  split_ifs with h1 h2
  · omega
  · rfl
  · contradiction

@[simp, grind =]
theorem cfDenZ_natCast (ξ : ℝ) (k : ℕ) : cfDenZ ξ k = (Dynamics.convDen ξ k : ℤ) := by
  rw [cfDenZ_def]
  split_ifs with h1 h2
  · omega
  · exact False.elim h2
  · rw [Int.toNat_natCast]

/-- The `n`-th continued fraction approximation error `ε_n(ξ) = h_n(ξ) - ξ k_n(ξ)` on `ℤ`. -/
noncomputable def cfErr (ξ : ℝ) (n : ℤ) : ℝ :=
  (cfNumZ ξ n : ℝ) - ξ * (cfDenZ ξ n : ℝ)

/-- Definitional formula for `cfErr ξ n`. -/
theorem cfErr_def (ξ : ℝ) (n : ℤ) : cfErr ξ n = (cfNumZ ξ n : ℝ) - ξ * (cfDenZ ξ n : ℝ) :=
  by rfl

@[simp, grind =]
theorem cfErr_neg_two (ξ : ℝ) : cfErr ξ (-2) = -ξ := by
  simp [cfErr_def]

@[simp, grind =]
theorem cfErr_neg_one (ξ : ℝ) : cfErr ξ (-1) = 1 := by
  simp [cfErr_def]

/-- Evaluation of `cfErr ξ` at nonnegative integer index `(k : ℕ)`. -/
theorem cfErr_natCast (ξ : ℝ) (k : ℕ) :
    cfErr ξ k = (Dynamics.convNum ξ k : ℝ) - ξ * (Dynamics.convDen ξ k : ℝ) := by
  simp [cfErr_def]

/-- Two-step recurrence `h_n = a_n h_{n-1} + h_{n-2}` for all `ξ : ℝ` and `0 ≤ n : ℤ`. -/
theorem cfNumZ_recurrence (ξ : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    cfNumZ ξ n = cfCoeff ξ n * cfNumZ ξ (n - 1) + cfNumZ ξ (n - 2) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rcases k with _ | _ | m
  · change cfNumZ ξ ((0 : ℕ) : ℤ) = cfCoeff ξ ((0 : ℕ) : ℤ) * cfNumZ ξ (-1) + cfNumZ ξ (-2)
    rw [cfNumZ_natCast, cfCoeff_natCast, cfNumZ_neg_one, cfNumZ_neg_two, Dynamics.convNum_zero]
    ring
  · rw [show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by rfl, show ((1 : ℕ) : ℤ) - 2 = -1 by rfl,
      cfNumZ_natCast, cfNumZ_natCast, cfCoeff_natCast, cfNumZ_neg_one, Dynamics.convNum_one,
      Dynamics.convNum_zero]
  · rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, cfNumZ_natCast, cfNumZ_natCast,
      cfNumZ_natCast, cfCoeff_natCast, Dynamics.convNum_add_two]

private lemma cfPartQuotNat_cast_eq {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    (Dynamics.cfPartQuotNat ξ (k + 1) : ℤ) = Dynamics.cfPartQuot ξ (k + 1) := by
  rw [Dynamics.cfPartQuotNat_def]
  exact Int.toNat_of_nonneg (le_trans zero_le_one (Dynamics.one_le_cfPartQuot_succ hξ k))

/-- Two-step recurrence `k_n = a_n k_{n-1} + k_{n-2}` for irrational `ξ : ℝ` and `0 ≤ n : ℤ`. -/
theorem cfDenZ_recurrence {ξ : ℝ} (hξ : Irrational ξ) {n : ℤ} (hn : 0 ≤ n) :
    cfDenZ ξ n = cfCoeff ξ n * cfDenZ ξ (n - 1) + cfDenZ ξ (n - 2) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  rcases k with _ | _ | m
  · change cfDenZ ξ ((0 : ℕ) : ℤ) = cfCoeff ξ ((0 : ℕ) : ℤ) * cfDenZ ξ (-1) + cfDenZ ξ (-2)
    rw [cfDenZ_natCast, cfDenZ_neg_one, cfDenZ_neg_two, Dynamics.convDen_zero]
    ring
  · rw [show ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) by rfl, show ((1 : ℕ) : ℤ) - 2 = -1 by rfl,
      cfDenZ_natCast, cfDenZ_natCast, cfCoeff_natCast, cfDenZ_neg_one, Dynamics.convDen_one,
      Dynamics.convDen_zero, cfPartQuotNat_cast_eq hξ 0]
    ring
  · rw [show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
      show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, cfDenZ_natCast, cfDenZ_natCast,
      cfDenZ_natCast, cfCoeff_natCast, Dynamics.convDen_add_two, Nat.cast_add, Nat.cast_mul,
      cfPartQuotNat_cast_eq hξ (m + 1)]

/-- Two-step recurrence `ε_n = a_n ε_{n-1} + ε_{n-2}` for irrational `ξ : ℝ` and `0 ≤ n : ℤ`. -/
theorem cfErr_recurrence {ξ : ℝ} (hξ : Irrational ξ) {n : ℤ} (hn : 0 ≤ n) :
    cfErr ξ n = (cfCoeff ξ n : ℝ) * cfErr ξ (n - 1) + cfErr ξ (n - 2) := by
  simp only [cfErr_def]
  rw [cfNumZ_recurrence ξ hn, cfDenZ_recurrence hξ hn]
  push_cast
  ring

/-- Unimodular determinant identity `h_{n-1} k_n - k_{n-1} h_n = (-1) ^ n` for irrational `ξ`
and all `n : ℕ`. -/
theorem cfNumZ_mul_cfDenZ_pred_sub {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    cfNumZ ξ ((n : ℤ) - 1) * cfDenZ ξ n - cfDenZ ξ ((n : ℤ) - 1) * cfNumZ ξ n = (-1) ^ n := by
  cases n with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) = (0 : ℤ) from rfl, zero_sub, cfNumZ_neg_one, cfDenZ_neg_one]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cfDenZ_natCast, Dynamics.convDen_zero]
    ring
  | succ k =>
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega, cfNumZ_natCast, cfDenZ_natCast,
      cfNumZ_natCast, cfDenZ_natCast]
    simpa [Dynamics.convNumPred_succ, Dynamics.convDenPred_succ] using
      Dynamics.convNumPred_mul_convDen_sub hξ (k + 1)

/-- Convergence of convergents `(h_n : ℝ) / k_n → ξ` for irrational `ξ : ℝ`. -/
theorem tendsto_cfNumZ_div_cfDenZ {ξ : ℝ} (hξ : Irrational ξ) :
    Tendsto (fun n : ℕ ↦ (cfNumZ ξ n : ℝ) / (cfDenZ ξ n : ℝ)) atTop (𝓝 ξ) := by
  have hconvs : (fun n : ℕ ↦ (cfNumZ ξ n : ℝ) / (cfDenZ ξ n : ℝ)) = (GenContFract.of ξ).convs := by
    ext n
    rw [cfNumZ_natCast, cfDenZ_natCast, GenContFract.conv_eq_num_div_den,
      Dynamics.genContFract_of_nums_eq_convNum hξ n,
      Dynamics.genContFract_of_dens_eq_convDen hξ n]
    simp
  rw [hconvs]
  exact GenContFract.of_convergence ξ

/-- Absolute approximation error `|ε_n| = |q_n ξ - p_n| = Dynamics.cfApproxDist ξ n`. -/
theorem abs_cfErr_eq_cfApproxDist (ξ : ℝ) (n : ℕ) :
    |cfErr ξ n| = Dynamics.cfApproxDist ξ n := by
  rw [cfErr_natCast, Dynamics.cfApproxDist_def, abs_sub_comm, mul_comm]

/-- For irrational `ξ : ℝ`, the approximation errors `ε_n` converge to `0` as `n → ∞`. -/
theorem cfErr_tendsto_zero {ξ : ℝ} (hξ : Irrational ξ) :
    Tendsto (fun n : ℕ ↦ cfErr ξ n) atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ ↦ (Dynamics.convDen ξ (n + 1) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ ↦ ((ξ.convergent (n + 1)).den : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        ((Real.tendsto_den_convergent hξ).comp (tendsto_add_atTop_nat 1))
    refine h1.congr fun n ↦ ?_
    rw [Dynamics.den_convergent_eq_convDen hξ (n + 1)]
  have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (Dynamics.convDen ξ (n + 1) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine squeeze_zero_norm (fun n ↦ ?_) hzero
  rw [Real.norm_eq_abs, abs_cfErr_eq_cfApproxDist]
  exact (Dynamics.cfApproxDist_lt_one_div_convDen hξ n).le

/-- Strict decrease `|ε_{n+1}| < |ε_n|` for irrational `ξ : ℝ` and `n : ℕ`. -/
theorem cfErr_strictAnti_abs {ξ : ℝ} (hξ : Irrational ξ) :
    StrictAnti (fun n : ℕ ↦ |cfErr ξ n|) :=
  strictAnti_nat_of_succ_lt fun n ↦ by
    rw [abs_cfErr_eq_cfApproxDist, abs_cfErr_eq_cfApproxDist]
    exact Dynamics.cfApproxDist_succ_lt hξ n

/-- For irrational `ξ : ℝ` and every `n ≥ 0`, `|ε_n| < 1`. -/
theorem abs_cfErr_lt_one {ξ : ℝ} (hξ : Irrational ξ) {n : ℤ} (hn : 0 ≤ n) :
    |cfErr ξ n| < 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  calc |cfErr ξ (k : ℕ)|
      ≤ |cfErr ξ ((0 : ℕ) : ℤ)| := (cfErr_strictAnti_abs hξ).antitone (Nat.zero_le k)
    _ = Int.fract ξ := by
        rw [abs_cfErr_eq_cfApproxDist, Dynamics.cfApproxDist_zero]
    _ < 1 := Int.fract_lt_one ξ

private lemma cfNumZ_div_cfDenZ_eq_convergent {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    (cfNumZ ξ k : ℝ) / (cfDenZ ξ k : ℝ) = (ξ.convergent k : ℝ) := by
  rw [cfNumZ_natCast, cfDenZ_natCast, Dynamics.convNum_eq_num_convergent hξ k,
    ← Dynamics.den_convergent_eq_convDen hξ k, Int.cast_natCast, Rat.cast_def]

/-- For irrational `ξ : ℝ`, all convergents `h_n / k_n` (`n : ℕ`) are pairwise distinct. -/
theorem cfNumZ_div_cfDenZ_ne {ξ : ℝ} (hξ : Irrational ξ) {m n : ℕ} (hmn : m < n) :
    (cfNumZ ξ m : ℝ) / (cfDenZ ξ m : ℝ) ≠ (cfNumZ ξ n : ℝ) / (cfDenZ ξ n : ℝ) := by
  rw [cfNumZ_div_cfDenZ_eq_convergent hξ m, cfNumZ_div_cfDenZ_eq_convergent hξ n]
  rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩ <;> rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact (Dynamics.convergent_two_mul_lt_of_lt hξ (by omega : j < k)).ne
  · exact ((Dynamics.convergent_two_mul_lt_self hξ j).trans
      (Dynamics.lt_convergent_two_mul_add_one hξ k)).ne
  · exact ((Dynamics.convergent_two_mul_lt_self hξ k).trans
      (Dynamics.lt_convergent_two_mul_add_one hξ j)).ne'
  · exact (Dynamics.convergent_two_mul_add_one_lt_of_lt hξ (by omega : j < k)).ne'

end Sequences

/-! ### 2. Lagrange's and Galois's Characterization Theorems -/

section Characterizations

private lemma cfPartQuotNat_succ_eq_cfDigit {ξ : ℝ} (k : ℕ) :
    Dynamics.cfPartQuotNat ξ (k + 1) = GenContFract.cfDigit (Int.fract ξ) (k + 1) := by
  rw [Dynamics.cfPartQuotNat_succ, GenContFract.cfDigit_succ]

private lemma isQuadraticIrrational_step_back {ξ : ℝ} (k : ℕ)
    (h : Real.IsQuadraticIrrational (Dynamics.cfIter ξ (k + 1))) :
    Real.IsQuadraticIrrational (Dynamics.cfIter ξ k) := by
  rw [Dynamics.cfIter_succ] at h
  exact Real.isQuadraticIrrational_fract_iff.mp (Real.isQuadraticIrrational_inv_iff.mp h)

/-- **Lagrange's theorem**: an irrational real number `ξ` has an eventually periodic continued
fraction expansion if and only if `ξ` is quadratic irrational. -/
theorem lagrange_eventuallyPeriodic_iff_isQuadraticIrrational {ξ : ℝ} (hξ : Irrational ξ) :
    (∃ n₀ N : ℕ, 1 ≤ N ∧ ∀ n > n₀, Dynamics.cfPartQuot ξ (n + N) = Dynamics.cfPartQuot ξ n) ↔
      Real.IsQuadraticIrrational ξ := by
  constructor
  · rintro ⟨n₀, N, hN, hper⟩
    have hiter_eq : Dynamics.cfIter ξ (n₀ + 1) = Dynamics.cfIter ξ (n₀ + 1 + N) := by
      refine Dynamics.eq_of_cfPartQuot_eq (Dynamics.irrational_cfIter hξ (n₀ + 1))
        (Dynamics.irrational_cfIter hξ (n₀ + 1 + N)) fun k ↦ ?_
      rw [← Dynamics.cfPartQuot_add ξ (n₀ + 1) k, ← Dynamics.cfPartQuot_add ξ (n₀ + 1 + N) k,
        show n₀ + 1 + N + k = (n₀ + 1 + k) + N by omega]
      exact (hper (n₀ + 1 + k) (by omega)).symm
    set β : ℝ := Dynamics.cfIter ξ (n₀ + 1)
    have hβ_irr : Irrational β := Dynamics.irrational_cfIter hξ (n₀ + 1)
    have hβ_per : Dynamics.cfIter β (N - 1 + 1) = β := by
      rw [show N - 1 + 1 = N by omega]
      change Dynamics.cfIter (Dynamics.cfIter ξ (n₀ + 1)) N = _
      rw [← Dynamics.cfIter_add]
      exact hiter_eq.symm
    have hmob := Dynamics.self_eq_mobius_cfIter hβ_irr (N - 1)
    rw [hβ_per] at hmob
    have hβ_pos : 0 < β := zero_lt_one.trans (Dynamics.one_lt_cfIter_succ hξ n₀)
    have hq_pos : (0 : ℝ) < Dynamics.convDen β (N - 1) := by
      exact_mod_cast Dynamics.one_le_convDen hβ_irr (N - 1)
    have hden_pos :
        0 < β * (Dynamics.convDen β (N - 1) : ℝ) + (Dynamics.convDenPred β (N - 1) : ℝ) := by
      positivity
    have hcross := congrArg
      (· * (β * (Dynamics.convDen β (N - 1) : ℝ) + (Dynamics.convDenPred β (N - 1) : ℝ)))
      hmob
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hcross
    have hβ_qi : Real.IsQuadraticIrrational β := by
      refine ⟨hβ_irr, (Dynamics.convDen β (N - 1) : ℤ),
        (Dynamics.convDenPred β (N - 1) : ℤ) - Dynamics.convNum β (N - 1),
        -Dynamics.convNumPred β (N - 1), ?_, ?_⟩
      · exact_mod_cast Nat.ne_of_gt (Dynamics.one_le_convDen hβ_irr (N - 1))
      · push_cast
        linear_combination hcross
    have hdown : ∀ m : ℕ, Real.IsQuadraticIrrational (Dynamics.cfIter ξ m) →
        Real.IsQuadraticIrrational ξ := by
      intro m hm
      induction m with
      | zero => simpa [Dynamics.cfIter_zero] using hm
      | succ m ih => exact ih (isQuadraticIrrational_step_back m hm)
    exact hdown (n₀ + 1) hβ_qi
  · intro hq
    obtain ⟨s, m, hm0, _, hper⟩ := hq.exists_eventuallyPeriodic_cfDigit
    refine ⟨s, m, hm0, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have h1 := cfPartQuotNat_cast_eq hξ (k + m)
    have h2 := cfPartQuotNat_cast_eq hξ k
    have hdig : GenContFract.cfDigit (Int.fract ξ) (k + m + 1) =
        GenContFract.cfDigit (Int.fract ξ) (k + 1) := by
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hper k (by omega)
    rw [show k + 1 + m = k + m + 1 by omega, ← h1, ← h2,
      cfPartQuotNat_succ_eq_cfDigit, cfPartQuotNat_succ_eq_cfDigit, hdig]

/-- **Galois's theorem**: a real quadratic irrational `ξ` has a purely periodic regular continued
fraction if and only if `ξ > 1` and `-1 < h.conj < 0`. -/
theorem galois_isPurelyPeriodic_iff {ξ : ℝ} (h : Real.IsQuadraticIrrational ξ) :
    Real.IsPurelyPeriodic ξ ↔ 1 < ξ ∧ -1 < h.conj ∧ h.conj < 0 :=
  Real.isPurelyPeriodic_iff_gt_one_and_conj_mem_Ioo h

end Characterizations

/-! ### 3. Weighted Error-Sum Identities -/

section WeightedSums

/-- **Quadratic weighted error-sum identity**: for every irrational `ξ : ℝ`,
`∑_{n=-1}^∞ a_{n+1} (h_n - ξ k_n)^2 = ξ`. -/
theorem hasSum_weighted_cfErr_sq {ξ : ℝ} (hξ : Irrational ξ) :
    HasSum (fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * (cfErr ξ ((n : ℤ) - 1)) ^ 2) ξ := by
  let f : ℕ → ℝ := fun n ↦ (cfCoeff ξ n : ℝ) * (cfErr ξ ((n : ℤ) - 1)) ^ 2
  let g : ℕ → ℝ := fun n ↦ cfErr ξ ((n : ℤ) - 1) * cfErr ξ n
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f (m + 1) := fun m ↦ by
    have ha : (0 : ℝ) ≤ (cfCoeff ξ (m + 1 : ℕ) : ℝ) := by
      rw [cfCoeff_natCast]
      exact_mod_cast le_trans zero_le_one (Dynamics.one_le_cfPartQuot_succ hξ m)
    exact mul_nonneg (by simpa [Nat.cast_add, Nat.cast_one] using ha) (sq_nonneg _)
  have htel : ∀ m : ℕ, f (m + 1) = g (m + 1) - g m := fun m ↦ by
    have hm_eq : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
    have hrec := cfErr_recurrence hξ (Int.natCast_nonneg (m + 1))
    rw [hm_eq, show (m : ℤ) + 1 - 1 = (m : ℤ) by omega,
      show (m : ℤ) + 1 - 2 = (m : ℤ) - 1 by omega] at hrec
    dsimp only [f, g]
    rw [hm_eq, show (m : ℤ) + 1 - 1 = (m : ℤ) by omega]
    have hmul := congrArg (· * cfErr ξ m) hrec
    linarith
  have hg_shift : Tendsto (fun m : ℕ ↦ g (m + 1)) atTop (𝓝 0) := by
    have h0 := cfErr_tendsto_zero hξ
    have h1 := h0.comp (tendsto_add_atTop_nat 1)
    simpa [g, show ∀ m : ℕ, ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by intro m; omega, mul_zero] using
      h0.mul h1
  have hg_zero : Tendsto g atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp hg_shift
  have hsum_tail : HasSum (fun m : ℕ ↦ f (m + 1)) (ξ - ⌊ξ⌋) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hf_nonneg]
    have hpart : (fun n : ℕ ↦ ∑ m ∈ Finset.range n, f (m + 1)) = fun n : ℕ ↦ g n - g 0 := by
      ext n
      calc ∑ m ∈ Finset.range n, f (m + 1)
          = ∑ m ∈ Finset.range n, (g (m + 1) - g m) := Finset.sum_congr rfl fun m _ ↦ htel m
        _ = g n - g 0 := Finset.sum_range_sub g n
    have hg0 : g 0 = ⌊ξ⌋ - ξ := by
      simp [g, cfErr_natCast, Dynamics.convNum_zero, Dynamics.convDen_zero,
        Dynamics.cfPartQuot_zero]
    rw [hpart, hg0]
    simpa [sub_sub_eq_add_sub, add_comm, sub_eq_add_neg] using hg_zero.sub_const (⌊ξ⌋ - ξ)
  have hrem : ξ - ∑ i ∈ Finset.range 1, f i = ξ - ⌊ξ⌋ := by
    simp [f]
  rw [← hrem] at hsum_tail
  exact (hasSum_nat_add_iff' (f := f) (g := ξ) 1).mp hsum_tail

/-- **Linear weighted absolute error-sum identity**: for every irrational `ξ : ℝ`,
`∑_{n=-1}^∞ a_{n+1} |h_n - ξ k_n| = ξ + 1`. -/
theorem hasSum_weighted_abs_cfErr {ξ : ℝ} (hξ : Irrational ξ) :
    HasSum (fun n : ℕ ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)|) (ξ + 1) := by
  let f : ℕ → ℝ := fun n ↦ (cfCoeff ξ n : ℝ) * |cfErr ξ ((n : ℤ) - 1)|
  let h : ℕ → ℝ := fun n ↦ Dynamics.cfApproxDistPred ξ n + Dynamics.cfApproxDist ξ n
  have hf_nonneg : ∀ m : ℕ, 0 ≤ f (m + 1) := fun m ↦ by
    have ha : (0 : ℝ) ≤ (cfCoeff ξ (m + 1 : ℕ) : ℝ) := by
      rw [cfCoeff_natCast]
      exact_mod_cast le_trans zero_le_one (Dynamics.one_le_cfPartQuot_succ hξ m)
    exact mul_nonneg (by simpa [Nat.cast_add, Nat.cast_one] using ha) (abs_nonneg _)
  have htel : ∀ m : ℕ, f (m + 1) = h m - h (m + 1) := fun m ↦ by
    have hm_eq : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
    have hrec := Dynamics.cfApproxDist_succ_add_mul_eq hξ m
    have ha_eq : (cfCoeff ξ ((m : ℤ) + 1) : ℝ) = (Dynamics.cfPartQuotNat ξ (m + 1) : ℝ) := by
      rw [← hm_eq, cfCoeff_natCast]
      exact_mod_cast (cfPartQuotNat_cast_eq hξ m).symm
    dsimp only [f, h]
    rw [hm_eq, show (m : ℤ) + 1 - 1 = (m : ℤ) by omega, ha_eq, abs_cfErr_eq_cfApproxDist,
      Dynamics.cfApproxDistPred_succ]
    linarith
  have hh_shift : Tendsto (fun m : ℕ ↦ h (m + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ |cfErr ξ m|) atTop (𝓝 0) := by
      simpa using (cfErr_tendsto_zero hξ).abs
    have h1 := h0.comp (tendsto_add_atTop_nat 1)
    have hadd := h0.add h1
    rw [add_zero] at hadd
    refine hadd.congr fun m ↦ ?_
    dsimp only [h, Function.comp_def]
    rw [Dynamics.cfApproxDistPred_succ, abs_cfErr_eq_cfApproxDist, abs_cfErr_eq_cfApproxDist]
  have hh_zero : Tendsto h atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).mp hh_shift
  have hsum_tail : HasSum (fun m : ℕ ↦ f (m + 1)) (1 + Int.fract ξ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hf_nonneg]
    have hpart : (fun n : ℕ ↦ ∑ m ∈ Finset.range n, f (m + 1)) = fun n : ℕ ↦ h 0 - h n := by
      ext n
      calc ∑ m ∈ Finset.range n, f (m + 1)
          = ∑ m ∈ Finset.range n, (h m - h (m + 1)) := Finset.sum_congr rfl fun m _ ↦ htel m
        _ = h 0 - h n := Finset.sum_range_sub' h n
    have hh0 : h 0 = 1 + Int.fract ξ := by
      simp [h, Dynamics.cfApproxDistPred_zero, Dynamics.cfApproxDist_zero]
    rw [hpart, hh0]
    simpa using (tendsto_const_nhds (x := 1 + Int.fract ξ)).sub hh_zero
  have hrem : (ξ + 1) - ∑ i ∈ Finset.range 1, f i = 1 + Int.fract ξ := by
    simp only [Finset.sum_range_one, f, Nat.cast_zero, zero_sub, cfCoeff_zero, cfErr_neg_one,
      abs_one, mul_one]
    linarith [Int.floor_add_fract ξ]
  rw [← hrem] at hsum_tail
  exact (hasSum_nat_add_iff' (f := f) (g := ξ + 1) 1).mp hsum_tail

end WeightedSums

/-! ### 4. Domain-Authentic Concrete Witnesses -/

section Witnesses

/-- Concrete witness on `√2 = [1; 2, 2, …]`: not purely periodic, satisfies Lagrange's eventual
periodicity criterion, has explicit partial quotients `a₀ = 1` and `a_{k+1} = 2`, and satisfies
both weighted error-sum identities. -/
theorem sqrtTwo_section1_witness :
    ¬ Real.IsPurelyPeriodic √2 ∧
      (∃ n₀ N : ℕ, 1 ≤ N ∧ ∀ n > n₀, Dynamics.cfPartQuot √2 (n + N) = Dynamics.cfPartQuot √2 n) ∧
      cfCoeff √2 0 = 1 ∧ (∀ k : ℕ, cfCoeff √2 (k + 1) = 2) ∧
      HasSum (fun n : ℕ ↦ (cfCoeff √2 n : ℝ) * (cfErr √2 ((n : ℤ) - 1)) ^ 2) √2 ∧
      HasSum (fun n : ℕ ↦ (cfCoeff √2 n : ℝ) * |cfErr √2 ((n : ℤ) - 1)|) (√2 + 1) := by
  have h1lt : (1 : ℝ) < √2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hlt2 : √2 < 2 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha0 : cfCoeff √2 0 = 1 := by
    rw [cfCoeff_zero]
    exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hasucc : ∀ k : ℕ, cfCoeff √2 (k + 1) = 2 := fun k ↦ by
    have hnat : Dynamics.cfPartQuotNat √2 (k + 1) = 2 := GenContFract.cfPartQuotNat_sqrtTwo_succ k
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by omega, cfCoeff_natCast,
      ← cfPartQuotNat_cast_eq irrational_sqrt_two k, hnat]
    rfl
  exact ⟨Real.sqrt_two_not_isPurelyPeriodic,
    (lagrange_eventuallyPeriodic_iff_isQuadraticIrrational irrational_sqrt_two).mpr
      Real.isQuadraticIrrational_sqrt_two,
    ha0, hasucc, hasSum_weighted_cfErr_sq irrational_sqrt_two,
    hasSum_weighted_abs_cfErr irrational_sqrt_two⟩

/-- Concrete witness on the golden ratio `φ = (1 + √5) / 2 = [\overline{1}]`: purely periodic,
satisfies Galois's criterion with conjugate `(1 - √5) / 2 ∈ (-1, 0)`, has all nonnegative partial
quotients equal to `1`, and satisfies both weighted error-sum identities. -/
theorem goldenRatio_section1_witness :
    let φ : ℝ := (1 + √5) / 2
    Real.IsPurelyPeriodic φ ∧
      (∃ h : Real.IsQuadraticIrrational φ,
        1 < φ ∧ -1 < h.conj ∧ h.conj < 0 ∧ h.conj = (1 - √5) / 2) ∧
      (∀ n : ℕ, cfCoeff φ n = 1) ∧
      HasSum (fun n : ℕ ↦ (cfCoeff φ n : ℝ) * (cfErr φ ((n : ℤ) - 1)) ^ 2) φ ∧
      HasSum (fun n : ℕ ↦ (cfCoeff φ n : ℝ) * |cfErr φ ((n : ℤ) - 1)|) (φ + 1) := by
  intro φ
  have hp1 : Real.IsPurelyPeriodicWith φ 1 := Real.goldenRatio_isPurelyPeriodicWith_one.1
  have hp : Real.IsPurelyPeriodic φ := ⟨1, hp1⟩
  have hqi : Real.IsQuadraticIrrational φ := hp.isQuadraticIrrational
  have hgal := (galois_isPurelyPeriodic_iff hqi).mp hp
  have hsq5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : ((1 : ℤ) : ℝ) * φ ^ 2 + ((-1 : ℤ) : ℝ) * φ + ((-1 : ℤ) : ℝ) = 0 := by
    dsimp only [φ]
    push_cast
    linear_combination (1 / 4 : ℝ) * hsq5
  have hconj_eq : hqi.conj = (1 - √5) / 2 := by
    rw [hqi.conj_eq_neg_div_sub one_ne_zero hquad]
    dsimp only [φ]
    push_cast
    ring
  have h2lt : (2 : ℝ) < √5 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : √5 < 3 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ha0 : Dynamics.cfPartQuot φ 0 = 1 := by
    rw [Dynamics.cfPartQuot_zero]
    exact Int.floor_eq_iff.mpr ⟨by dsimp only [φ]; push_cast; linarith,
      by dsimp only [φ]; push_cast; linarith⟩
  have han : ∀ n : ℕ, cfCoeff φ n = 1 := fun n ↦ by
    rw [cfCoeff_natCast]
    induction n with
    | zero => exact ha0
    | succ n ih =>
      rw [← hp1.period_eq n] at ih
      exact ih
  exact ⟨hp, ⟨hqi, hgal.1, hgal.2.1, hgal.2.2, hconj_eq⟩, han,
    hasSum_weighted_cfErr_sq hp1.irrational, hasSum_weighted_abs_cfErr hp1.irrational⟩

end Witnesses

end Papers.arxiv_2601_07862
