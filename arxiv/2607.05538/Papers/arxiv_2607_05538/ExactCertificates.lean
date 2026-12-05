module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos S. P. Salazar, "Riccati Reductions
   for Modified Bessel Ratios: Bernstein Positivity, Exact Certificates, and Transfer
   Obstructions", arXiv:2607.05538, https://arxiv.org/abs/2607.05538. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Exact Rational Certificates for Modified Bessel Ratios

This file formalizes the geometric tail enclosure and the exact rational arithmetic certificates
for modified Bessel functions of the first kind at argument `u = 10`. Using the power-series
expansions of `I_0(10)` and `I_1(10)`, a 21-term rational lower bound `L_0 < I_0(10)` and a
21-term plus geometric-tail rational upper bound `I_1(10) ≤ U_1` certify the strict inequality
`I_1(10) / I_0(10) < 9487 / 10000`, together with the exact quadratic Riccati evaluation
`199 / 200 - (9487 / 10000) / 10 - (9487 / 10000) ^ 2 = 9831 / 10 ^ 8`.

## Main declarations

* `Papers.arxiv_2607_05538.summable_of_ratio_le`: summability of a positive real sequence whose
  successive term ratios are bounded above by `q < 1` from index `N + 1` onward.
* `Papers.arxiv_2607_05538.sum_lt_tsum_and_tsum_le_add_geometric_tail`: two-sided geometric tail
  enclosure `∑ k ≤ N, t k < ∑' k, t k ≤ ∑ k ≤ N, t k + t (N + 1) / (1 - q)` for a positive
  sequence with tail ratio at most `q < 1`.
* `Papers.arxiv_2607_05538.hasSum_besselI_zero_ten`,
  `Papers.arxiv_2607_05538.besselI_zero_ten_eq_tsum`: power-series representation
  `I_0(10) = ∑' k, 25 ^ k / (k!) ^ 2`.
* `Papers.arxiv_2607_05538.hasSum_besselI_one_ten`,
  `Papers.arxiv_2607_05538.besselI_one_ten_eq_tsum`: power-series representation
  `I_1(10) = ∑' k, 5 * 25 ^ k / (k! * (k + 1)!)`.
* `Papers.arxiv_2607_05538.certLowerI0`, `Papers.arxiv_2607_05538.certUpperI1`: explicit
  rational enclosure constants `L_0` and `U_1` for `I_0(10)` and `I_1(10)`.
* `Papers.arxiv_2607_05538.certLowerI0_lt_besselI_zero_ten`,
  `Papers.arxiv_2607_05538.besselI_one_ten_le_certUpperI1`: certified bounds
  `L_0 < I_0(10)` and `I_1(10) ≤ U_1`.
* `Papers.arxiv_2607_05538.certLowerI0_certUpperI1_margin`: exact rational margin identity for
  `9487 * L_0 - 10000 * U_1`.
* `Papers.arxiv_2607_05538.besselI_one_ten_div_lt_cert_div`,
  `Papers.arxiv_2607_05538.cert_div_lt_9487_div_10000`: ratio certificate chain
  `I_1(10) / I_0(10) < U_1 / L_0 < 9487 / 10000`.
* `Papers.arxiv_2607_05538.besselI_one_ten_div_besselI_zero_ten_lt`: certified upper bound
  `I_1(10) / I_0(10) < 9487 / 10000`.
* `Papers.arxiv_2607_05538.riccati_quad_eval_9487_div_10000`: exact rational evaluation
  `199 / 200 - (9487 / 10000) / 10 - (9487 / 10000) ^ 2 = 9831 / 10 ^ 8`.
* `Papers.arxiv_2607_05538.certificate_arithmetic_package`: combined exact arithmetic package
  certifying both the modified Bessel ratio bound at `10` and the quadratic evaluation at
  `9487 / 10000`.

## Source correspondence

* Appendix `\label{app:certificates}`: geometric tail enclosure `\label{lem:tail}` and
  `\label{eq:tail-enclosure}` (`summable_of_ratio_le`,
  `sum_lt_tsum_and_tsum_le_add_geometric_tail`).
* Power-series identities and enclosures `\label{eq:appendix-bessel-series}`,
  `\label{eq:appendix-L0}`, `\label{eq:appendix-tail-ratio}`, `\label{eq:appendix-U1}`,
  `\label{eq:appendix-integer-witness}`, `\label{eq:appendix-ratio-certificate}`, and
  `\label{eq:appendix-h-value}` (`hasSum_besselI_zero_ten`, `besselI_zero_ten_eq_tsum`,
  `hasSum_besselI_one_ten`, `besselI_one_ten_eq_tsum`, `certLowerI0`, `certUpperI1`,
  `certLowerI0_pos`, `certLowerI0_lt_besselI_zero_ten`, `besselI_one_ten_le_certUpperI1`,
  `certLowerI0_certUpperI1_margin`, `besselI_one_ten_div_lt_cert_div`,
  `cert_div_lt_9487_div_10000`).
* Exact arithmetic package `\label{prop:certificate-arithmetic}`
  (`besselI_one_ten_div_besselI_zero_ten_lt`, `riccati_quad_eval_9487_div_10000`,
  `certificate_arithmetic_package`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_05538

private lemma tail_le_mul_pow_of_ratio_le {t : ℕ → ℝ} {N : ℕ} {q : ℝ}
    (ht : ∀ k, 0 < t k) (hratio : ∀ k ≥ N + 1, t (k + 1) / t k ≤ q) :
    ∀ j : ℕ, t (j + (N + 1)) ≤ t (N + 1) * q ^ j
  | 0 => by simp
  | j + 1 => by
    have hq_nonneg : 0 ≤ q :=
      le_trans (div_pos (ht (N + 2)) (ht (N + 1))).le (hratio (N + 1) le_rfl)
    have hstep : t (j + (N + 1) + 1) ≤ t (j + (N + 1)) * q := by
      have hr := (div_le_iff₀ (ht (j + (N + 1)))).mp
        (hratio (j + (N + 1)) (Nat.le_add_left (N + 1) j))
      linarith
    have hind := mul_le_mul_of_nonneg_right
      (tail_le_mul_pow_of_ratio_le ht hratio j) hq_nonneg
    calc
      t (j + 1 + (N + 1)) = t (j + (N + 1) + 1) := by ring_nf
      _ ≤ t (j + (N + 1)) * q := hstep
      _ ≤ t (N + 1) * q ^ j * q := hind
      _ = t (N + 1) * q ^ (j + 1) := by rw [mul_assoc, ← pow_succ]

/-- A positive real sequence whose successive ratios `t (k + 1) / t k` are bounded above by
`q < 1` for all `k ≥ N + 1` is summable. -/
theorem summable_of_ratio_le {t : ℕ → ℝ} {N : ℕ} {q : ℝ} (ht : ∀ k, 0 < t k) (hq : q < 1)
    (hratio : ∀ k ≥ N + 1, t (k + 1) / t k ≤ q) : Summable t := by
  have hq0 : 0 < q := lt_of_lt_of_le (div_pos (ht (N + 2)) (ht (N + 1))) (hratio (N + 1) le_rfl)
  have hgeom : Summable (fun j : ℕ ↦ t (N + 1) * q ^ j) :=
    (summable_geometric_of_lt_one hq0.le hq).mul_left (t (N + 1))
  have hshift : Summable (fun j : ℕ ↦ t (j + (N + 1))) :=
    Summable.of_nonneg_of_le (fun j ↦ (ht (j + (N + 1))).le)
      (tail_le_mul_pow_of_ratio_le ht hratio) hgeom
  exact (summable_nat_add_iff (N + 1)).mp hshift

/-- For a positive sequence `t : ℕ → ℝ` satisfying `t (k + 1) / t k ≤ q < 1` for all `k ≥ N + 1`,
the infinite series `∑' k, t k` strictly exceeds the finite partial sum `∑ k ≤ N, t k` and is at
most `∑ k ≤ N, t k + t (N + 1) / (1 - q)`. -/
theorem sum_lt_tsum_and_tsum_le_add_geometric_tail {t : ℕ → ℝ} {N : ℕ} {q : ℝ}
    (ht : ∀ k, 0 < t k) (hq : q < 1) (hratio : ∀ k ≥ N + 1, t (k + 1) / t k ≤ q) :
    ∑ k ∈ Finset.range (N + 1), t k < ∑' k : ℕ, t k ∧
      ∑' k : ℕ, t k ≤ ∑ k ∈ Finset.range (N + 1), t k + t (N + 1) / (1 - q) := by
  have hsum : Summable t := summable_of_ratio_le ht hq hratio
  have hq0 : 0 < q := lt_of_lt_of_le (div_pos (ht (N + 2)) (ht (N + 1))) (hratio (N + 1) le_rfl)
  have hshift : Summable (fun j : ℕ ↦ t (j + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr hsum
  have hgeom : Summable (fun j : ℕ ↦ t (N + 1) * q ^ j) :=
    (summable_geometric_of_lt_one hq0.le hq).mul_left (t (N + 1))
  have hsplit : ∑ k ∈ Finset.range (N + 1), t k + ∑' j : ℕ, t (j + (N + 1)) = ∑' k : ℕ, t k :=
    hsum.sum_add_tsum_nat_add (N + 1)
  refine ⟨?_, ?_⟩
  · have htail_pos : 0 < ∑' j : ℕ, t (j + (N + 1)) := by
      have h0le : t (0 + (N + 1)) ≤ ∑' j : ℕ, t (j + (N + 1)) :=
        hshift.le_tsum 0 (fun j _ ↦ (ht (j + (N + 1))).le)
      exact lt_of_lt_of_le (ht (0 + (N + 1))) h0le
    linarith
  · have htail_le : ∑' j : ℕ, t (j + (N + 1)) ≤ ∑' j : ℕ, t (N + 1) * q ^ j :=
      hshift.tsum_le_tsum (tail_le_mul_pow_of_ratio_le ht hratio) hgeom
    have hgeom_val : (∑' j : ℕ, t (N + 1) * q ^ j) = t (N + 1) / (1 - q) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq, div_eq_mul_inv]
    linarith

/-- The modified Bessel value `I_0(10)` has the convergent power series
`∑_{k = 0}^∞ 25 ^ k / (k!) ^ 2`. -/
theorem hasSum_besselI_zero_ten :
    HasSum (fun k : ℕ ↦ (25 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)) (Real.besselI 0 10) := by
  have h := Real.hasSum_besselI_natCast 0 10
  simpa only [Nat.cast_zero] using h.congr_fun fun k ↦ by
    have hpow : ((10 : ℝ) / 2) ^ (2 * k + 0) = (25 : ℝ) ^ k := by
      rw [add_zero, pow_mul]
      norm_num
    rw [hpow, add_zero, sq]

/-- Series identity `I_0(10) = ∑' k : ℕ, 25 ^ k / (k!) ^ 2`. -/
theorem besselI_zero_ten_eq_tsum :
    Real.besselI 0 10 = ∑' k : ℕ, (25 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) :=
  hasSum_besselI_zero_ten.tsum_eq.symm

/-- The modified Bessel value `I_1(10)` has the convergent power series
`∑_{k = 0}^∞ 5 * 25 ^ k / (k! * (k + 1)!)`. -/
theorem hasSum_besselI_one_ten :
    HasSum (fun k : ℕ ↦ 5 * (25 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
      (Real.besselI 1 10) := by
  have h := Real.hasSum_besselI_natCast 1 10
  simpa only [Nat.cast_one] using h.congr_fun fun k ↦ by
    have hpow : ((10 : ℝ) / 2) ^ (2 * k + 1) = 5 * (25 : ℝ) ^ k := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    rw [hpow]

/-- Series identity `I_1(10) = ∑' k : ℕ, 5 * 25 ^ k / (k! * (k + 1)!)`. -/
theorem besselI_one_ten_eq_tsum :
    Real.besselI 1 10 =
      ∑' k : ℕ, 5 * (25 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)) :=
  hasSum_besselI_one_ten.tsum_eq.symm

/-- Explicit 21-term rational lower enclosure `L_0 = ∑_{k = 0}^{20} 25 ^ k / (k!) ^ 2` for
`I_0(10)`. -/
def certLowerI0 : ℝ :=
  ∑ k ∈ Finset.range 21, (25 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)

/-- Unfolds `certLowerI0` to its defining 21-term partial sum. -/
theorem certLowerI0_def :
    certLowerI0 = ∑ k ∈ Finset.range 21, (25 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) := by
  rfl

/-- Explicit rational upper enclosure
`U_1 = ∑_{k = 0}^{20} 5 * 25 ^ k / (k! * (k + 1)!) + 5 * 25 ^ 21 / (21! * 22!) * (506 / 481)`
for `I_1(10)`. -/
def certUpperI1 : ℝ :=
  (∑ k ∈ Finset.range 21, 5 * (25 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) +
    5 * (25 : ℝ) ^ 21 / ((21 : ℕ).factorial * (22 : ℕ).factorial) * (506 / 481)

/-- Unfolds `certUpperI1` to its defining 21-term partial sum plus geometric tail term. -/
theorem certUpperI1_def :
    certUpperI1 =
      (∑ k ∈ Finset.range 21,
          5 * (25 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) +
        5 * (25 : ℝ) ^ 21 / ((21 : ℕ).factorial * (22 : ℕ).factorial) * (506 / 481) := by
  rfl

/-- The lower certificate constant `L_0` is strictly positive. -/
theorem certLowerI0_pos : 0 < certLowerI0 := by
  rw [certLowerI0_def]
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  positivity

private lemma besselI_zero_ten_tail_ratio_le {k : ℕ} (hk : k ≥ 21) :
    ((25 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) /
        ((25 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)) ≤ 25 / 484 := by
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h25 : (25 : ℝ) ^ k ≠ 0 := by positivity
  have hrat :
      ((25 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) ^ 2)) /
          ((25 : ℝ) ^ k / ((k.factorial : ℝ) ^ 2)) =
        25 / (((k : ℝ) + 1) ^ 2) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [hfac, hk1, h25]
  rw [hrat]
  have hk22 : (22 : ℝ) ≤ (k : ℝ) + 1 := by
    have : (21 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith
  have hsq : (484 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq

/-- The 21-term partial sum `L_0` is a strict lower bound for `I_0(10)`. -/
theorem certLowerI0_lt_besselI_zero_ten : certLowerI0 < Real.besselI 0 10 := by
  rw [certLowerI0_def, besselI_zero_ten_eq_tsum]
  refine (sum_lt_tsum_and_tsum_le_add_geometric_tail (N := 20) (q := 25 / 484) ?_ ?_ ?_).1
  · intro k
    have hfac : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    positivity
  · norm_num
  · intro k hk
    exact besselI_zero_ten_tail_ratio_le hk

private lemma besselI_one_ten_tail_ratio_le {k : ℕ} (hk : k ≥ 21) :
    (5 * (25 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) * ((k + 2).factorial : ℝ))) /
        (5 * (25 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) ≤ 25 / 506 := by
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfac1 : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k + 1).factorial_ne_zero
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h25 : (25 : ℝ) ^ k ≠ 0 := by positivity
  have hrat :
      (5 * (25 : ℝ) ^ (k + 1) / (((k + 1).factorial : ℝ) * ((k + 2).factorial : ℝ))) /
          (5 * (25 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ))) =
        25 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    have h2 : (k + 2).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
    have h1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    rw [h2, Nat.cast_mul, h1, Nat.cast_mul, pow_succ]
    push_cast
    field_simp [hfac, hk1, hk2, h25]
  rw [hrat]
  have hk21 : (21 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hprod : (506 : ℝ) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by nlinarith
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hprod

/-- The rational certificate `U_1` is an upper bound for `I_1(10)`. -/
theorem besselI_one_ten_le_certUpperI1 : Real.besselI 1 10 ≤ certUpperI1 := by
  rw [besselI_one_ten_eq_tsum, certUpperI1_def]
  have h := (sum_lt_tsum_and_tsum_le_add_geometric_tail
    (t := fun k : ℕ ↦ 5 * (25 : ℝ) ^ k / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
    (N := 20) (q := 25 / 506) ?_ (by norm_num) ?_).2
  · refine h.trans_eq ?_
    congr 1
    norm_num
  · intro k
    have hfac0 : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
    have hfac1 : 0 < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (k + 1).factorial_pos
    positivity
  · intro k hk
    exact besselI_one_ten_tail_ratio_le hk

/-- Exact rational margin identity for `9487 * L_0 - 10000 * U_1`. -/
theorem certLowerI0_certUpperI1_margin :
    9487 * certLowerI0 - 10000 * certUpperI1 =
      (9066027287067976494607015156102735792727 : ℝ) /
        3214199764297248897429588860517482496 := by
  rw [certLowerI0_def, certUpperI1_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num

/-- The modified Bessel ratio `I_1(10) / I_0(10)` is strictly bounded above by `U_1 / L_0`. -/
theorem besselI_one_ten_div_lt_cert_div :
    Real.besselI 1 10 / Real.besselI 0 10 < certUpperI1 / certLowerI0 := by
  have hI0_pos : 0 < Real.besselI 0 10 := Real.besselI_zero_left_pos 10
  have hI1_pos : 0 < Real.besselI 1 10 := Real.besselI_pos (by norm_num) (by norm_num)
  have hL0_pos : 0 < certLowerI0 := certLowerI0_pos
  have hlt1 : Real.besselI 1 10 / Real.besselI 0 10 < Real.besselI 1 10 / certLowerI0 :=
    div_lt_div_of_pos_left hI1_pos hL0_pos certLowerI0_lt_besselI_zero_ten
  have hle2 : Real.besselI 1 10 / certLowerI0 ≤ certUpperI1 / certLowerI0 :=
    div_le_div_of_nonneg_right besselI_one_ten_le_certUpperI1 hL0_pos.le
  exact lt_of_lt_of_le hlt1 hle2

/-- The rational enclosure ratio `U_1 / L_0` is strictly less than `9487 / 10000`. -/
theorem cert_div_lt_9487_div_10000 : certUpperI1 / certLowerI0 < 9487 / 10000 := by
  have hL0_pos : 0 < certLowerI0 := certLowerI0_pos
  rw [div_lt_div_iff₀ hL0_pos (by norm_num : (0 : ℝ) < 10000)]
  have hmargin := certLowerI0_certUpperI1_margin
  have hpos : (0 : ℝ) <
      (9066027287067976494607015156102735792727 : ℝ) /
        3214199764297248897429588860517482496 := by norm_num
  linarith

/-- Certified strict rational upper bound `I_1(10) / I_0(10) < 9487 / 10000`. -/
theorem besselI_one_ten_div_besselI_zero_ten_lt :
    Real.besselI 1 10 / Real.besselI 0 10 < 9487 / 10000 :=
  besselI_one_ten_div_lt_cert_div.trans cert_div_lt_9487_div_10000

/-- Exact rational evaluation of the Riccati quadratic `199 / 200 - r / 10 - r ^ 2` at
`r = 9487 / 10000`. -/
theorem riccati_quad_eval_9487_div_10000 :
    (199 / 200 : ℝ) - (9487 / 10000 : ℝ) / 10 - (9487 / 10000 : ℝ) ^ 2 = 9831 / 10 ^ 8 := by
  norm_num

/-- Exact arithmetic certificate package at `u = 10`: the modified Bessel ratio satisfies
`I_1(10) / I_0(10) < 9487 / 10000` and the Riccati quadratic `199 / 200 - r / 10 - r ^ 2`
evaluates at `r = 9487 / 10000` to `9831 / 10 ^ 8`. -/
theorem certificate_arithmetic_package :
    Real.besselI 1 10 / Real.besselI 0 10 < 9487 / 10000 ∧
      (199 / 200 : ℝ) - (9487 / 10000 : ℝ) / 10 - (9487 / 10000 : ℝ) ^ 2 = 9831 / 10 ^ 8 :=
  ⟨besselI_one_ten_div_besselI_zero_ten_lt, riccati_quad_eval_9487_div_10000⟩

end Papers.arxiv_2607_05538
