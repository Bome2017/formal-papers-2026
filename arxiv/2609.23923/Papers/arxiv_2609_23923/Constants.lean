module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Dimension-Dependent Improved Berezin–Li–Yau Constants

This module formalizes the scalar root equations, radial capacity factors, universal eigenvalue
lower-bound coefficients, closed-form four-dimensional evaluation, and rigorous rational enclosures
for Yifan Wang and Hehu Xie, *"Improved leading coefficient in the individual Berezin–Li–Yau bound
via energy orthogonality"* (`arXiv:2609.23923`).

In dimensions $n \ge 3$, minimizing the radial second moment under the combined $L^2$ Bessel cap
and energy-orthogonality $|\xi|^{-2}$ cap leads to the scalar polynomial
$$P_n(x) = (n - 2) x^n - n x^{n - 2} + \frac{8}{n + 2},$$
which admits a unique root $x_n \in (1, \infty)$ (`Papers.arxiv_2609_23923.highDimRoot`). This root
determines the capacity factor $K_n = (n x_n^{n - 2} - 2) / (n - 2)$
(`Papers.arxiv_2609_23923.highDimCapacityFactor`) and the universal leading coefficient
$c_n = K_n^{-2/n} \in (n / (n + 2), 1)$ (`Papers.arxiv_2609_23923.highDimCoeff`). In dimension
$n = 2$, the logarithmic tail leads to the transcendental equation $y - \log y = 3 / 2$, with unique
root $y_2 \in (1, \infty)$ (`Papers.arxiv_2609_23923.twoDimRoot`), capacity factor
$K_2 = 1 + \log y_2 = y_2 - 1 / 2$ (`Papers.arxiv_2609_23923.twoDimCapacityFactor`), and
coefficient $c_2 = K_2^{-1} = 0.5383068077\ldots \in (1 / 2, 1)$
(`Papers.arxiv_2609_23923.twoDimCoeff`).

## Main declarations

* **Higher-dimensional root & constants ($n \ge 3$)**:
  * `Papers.arxiv_2609_23923.highDimPoly`, `Papers.arxiv_2609_23923.strictMonoOn_highDimPoly`,
    `highDimPoly_one_lt_zero`, `highDimPoly_two_pos`,
    `Papers.arxiv_2609_23923.existsUnique_highDimRoot`.
  * `Papers.arxiv_2609_23923.highDimRoot`, `Papers.arxiv_2609_23923.one_lt_highDimRoot`,
    `Papers.arxiv_2609_23923.highDimRoot_lt_two`, `Papers.arxiv_2609_23923.highDimPoly_highDimRoot`,
    `Papers.arxiv_2609_23923.highDimRoot_unique`,
    `Papers.arxiv_2609_23923.highDimPoly_nonpos_iff_le_highDimRoot`.
  * `Papers.arxiv_2609_23923.highDimCapacityFactor`, `Papers.arxiv_2609_23923.highDimCoeff`,
    `Papers.arxiv_2609_23923.highDimCapacityFactor_eq_pow_sub`,
    `Papers.arxiv_2609_23923.one_lt_highDimCapacityFactor`,
    `Papers.arxiv_2609_23923.highDimCoeff_pos`, `Papers.arxiv_2609_23923.highDimCoeff_mem_Ioo`.
* **Two-dimensional root & constants ($n = 2$)**:
  * `Papers.arxiv_2609_23923.strictMonoOn_sub_log`,
    `Papers.arxiv_2609_23923.existsUnique_twoDimRoot`, `Papers.arxiv_2609_23923.twoDimRoot`,
    `Papers.arxiv_2609_23923.one_lt_twoDimRoot`, `Papers.arxiv_2609_23923.twoDimRoot_sub_log`,
    `Papers.arxiv_2609_23923.twoDimRoot_unique`,
    `Papers.arxiv_2609_23923.sub_log_le_iff_le_twoDimRoot`.
  * `Papers.arxiv_2609_23923.twoDimCapacityFactor`,
    `Papers.arxiv_2609_23923.twoDimCapacityFactor_eq_sub_half`,
    `Papers.arxiv_2609_23923.one_lt_twoDimCapacityFactor`, `Papers.arxiv_2609_23923.twoDimCoeff`,
    `Papers.arxiv_2609_23923.twoDimCoeff_pos`, `Papers.arxiv_2609_23923.twoDimCoeff_mem_Ioo`.
* **Unified coefficient, relative gain, closed form ($n = 4$), and rational enclosures**:
  * `Papers.arxiv_2609_23923.improvedLiYauCoeff`,
    `Papers.arxiv_2609_23923.improvedLiYauCoeff_mem_Ioo`,
    `Papers.arxiv_2609_23923.relativeLiYauGain`, `Papers.arxiv_2609_23923.relativeLiYauGain_pos`.
  * `Papers.arxiv_2609_23923.highDimRoot_four`,
    `Papers.arxiv_2609_23923.highDimCapacityFactor_four`,
    `Papers.arxiv_2609_23923.highDimCoeff_four`,
    `Papers.arxiv_2609_23923.improvedLiYauCoeff_four`.
  * `Papers.arxiv_2609_23923.twoDimRoot_bounds`, `Papers.arxiv_2609_23923.twoDimCoeff_bounds`,
    `Papers.arxiv_2609_23923.abs_twoDimCoeff_sub_approx_lt`,
    `Papers.arxiv_2609_23923.relativeLiYauGain_two_bounds`,
    `Papers.arxiv_2609_23923.abs_relativeLiYauGain_two_pct_sub_lt`.
  * `Papers.arxiv_2609_23923.table_constants_enclosures`,
    `Papers.arxiv_2609_23923.sampled_relativeLiYauGain_strict_decreasing`.

## Source correspondence

Corresponds to `arXiv:2609.23923v1` (Section 4):
* Eq. (4.2) and Eq. (4.10) — `Papers.arxiv_2609_23923.highDimPoly`,
  `Papers.arxiv_2609_23923.existsUnique_highDimRoot`, `Papers.arxiv_2609_23923.highDimRoot`,
  `Papers.arxiv_2609_23923.highDimPoly_nonpos_iff_le_highDimRoot`.
* Eq. (4.3) and Eq. (4.5) — `Papers.arxiv_2609_23923.highDimCapacityFactor`,
  `Papers.arxiv_2609_23923.highDimCoeff`,
  `Papers.arxiv_2609_23923.highDimCapacityFactor_eq_pow_sub`,
  `Papers.arxiv_2609_23923.highDimCoeff_mem_Ioo`.
* Eq. (4.11) and Eq. (4.12) — `Papers.arxiv_2609_23923.existsUnique_twoDimRoot`,
  `Papers.arxiv_2609_23923.twoDimRoot`, `Papers.arxiv_2609_23923.sub_log_le_iff_le_twoDimRoot`,
  `Papers.arxiv_2609_23923.twoDimCapacityFactor`, `Papers.arxiv_2609_23923.twoDimCoeff`,
  `Papers.arxiv_2609_23923.twoDimCoeff_mem_Ioo`.
* Eq. (4.13) — `Papers.arxiv_2609_23923.twoDimCoeff_bounds`,
  `Papers.arxiv_2609_23923.abs_twoDimCoeff_sub_approx_lt`,
  `Papers.arxiv_2609_23923.relativeLiYauGain_two_bounds`.
* Table 1 — `Papers.arxiv_2609_23923.improvedLiYauCoeff`,
  `Papers.arxiv_2609_23923.relativeLiYauGain`, `Papers.arxiv_2609_23923.table_constants_two`,
  `Papers.arxiv_2609_23923.table_constants_three`,
  `Papers.arxiv_2609_23923.table_constants_four`, `Papers.arxiv_2609_23923.table_constants_five`,
  `Papers.arxiv_2609_23923.table_constants_six`, `Papers.arxiv_2609_23923.table_constants_eight`,
  `Papers.arxiv_2609_23923.table_constants_ten`,
  `Papers.arxiv_2609_23923.table_constants_enclosures`,
  `Papers.arxiv_2609_23923.sampled_relativeLiYauGain_strict_decreasing`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_23923

/-! ### Higher-dimensional scalar equations and constants (`n ≥ 3`) -/

/-- The scalar polynomial `P_n(x) = (n - 2) x^n - n x^{n - 2} + 8 / (n + 2)` whose unique root in
`(1, ∞)` for `n ≥ 3` characterizes the critical filling-radius ratio in the improved individual
Berezin–Li–Yau bound. -/
def highDimPoly (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) - 2) * x ^ n - (n : ℝ) * x ^ (n - 2) + 8 / ((n : ℝ) + 2)

/-- Unfolding equation for `highDimPoly`. -/
theorem highDimPoly_def (n : ℕ) (x : ℝ) :
    highDimPoly n x = ((n : ℝ) - 2) * x ^ n - (n : ℝ) * x ^ (n - 2) + 8 / ((n : ℝ) + 2) := by
  rfl

/-- Evaluation of `highDimPoly n` at `x = 1`. -/
@[simp, grind =]
theorem highDimPoly_one (n : ℕ) :
    highDimPoly n 1 = (4 - 2 * (n : ℝ)) / ((n : ℝ) + 2) := by
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [highDimPoly_def, one_pow, one_pow]
  field_simp
  ring

private lemma hasDerivAt_highDimPoly {n : ℕ} (hn : 3 ≤ n) (x : ℝ) :
    HasDerivAt (highDimPoly n) ((n : ℝ) * ((n : ℝ) - 2) * x ^ (n - 3) * (x ^ 2 - 1)) x := by
  unfold highDimPoly
  have h1 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) - 2) * t ^ n)
      (((n : ℝ) - 2) * ((n : ℝ) * x ^ (n - 1))) x :=
    (hasDerivAt_pow n x).const_mul ((n : ℝ) - 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t ^ (n - 2))
      ((n : ℝ) * (((n - 2 : ℕ) : ℝ) * x ^ (n - 3))) x := by
    have hsub : n - 2 - 1 = n - 3 := by omega
    simpa [hsub] using (hasDerivAt_pow (n - 2) x).const_mul (n : ℝ)
  have hdiff : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) - 2) * t ^ n - (n : ℝ) * t ^ (n - 2))
      (((n : ℝ) - 2) * ((n : ℝ) * x ^ (n - 1)) -
        (n : ℝ) * (((n - 2 : ℕ) : ℝ) * x ^ (n - 3))) x := by
    simpa [Pi.sub_def] using h1.sub h2
  convert hdiff.add_const (8 / ((n : ℝ) + 2)) using 1
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hpow : x ^ (n - 1) = x ^ (n - 3) * x ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [hcast, hpow]
  ring

/-- For every dimension `n ≥ 3`, the scalar polynomial `highDimPoly n` is strictly increasing on
`[1, ∞)`. -/
theorem strictMonoOn_highDimPoly {n : ℕ} (hn : 3 ≤ n) :
    StrictMonoOn (highDimPoly n) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun x hx ↦ ?_
  · unfold highDimPoly
    fun_prop
  · rw [interior_Ici, Set.mem_Ioi] at hx
    rw [(hasDerivAt_highDimPoly hn x).deriv]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    have hx_pow : 0 < x ^ (n - 3) := pow_pos (by linarith) (n - 3)
    have hx_sq : 0 < x ^ 2 - 1 := by nlinarith
    positivity

/-- For `n ≥ 3`, evaluating `highDimPoly n` at `1` gives a strictly negative value. -/
theorem highDimPoly_one_lt_zero {n : ℕ} (hn : 3 ≤ n) : highDimPoly n 1 < 0 := by
  rw [highDimPoly_one]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  linarith

/-- For `n ≥ 3`, evaluating `highDimPoly n` at `2` gives a strictly positive value. -/
theorem highDimPoly_two_pos {n : ℕ} (hn : 3 ≤ n) : 0 < highDimPoly n 2 := by
  rw [highDimPoly_def]
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 2) * 4 := by
    have hn_eq : n = n - 2 + 2 := by omega
    conv_lhs => rw [hn_eq, pow_add]
    norm_num
  have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
  have hfrac_pos : (0 : ℝ) < 8 / ((n : ℝ) + 2) := by positivity
  have hmain : 0 < ((n : ℝ) - 2) * (2 : ℝ) ^ n - (n : ℝ) * (2 : ℝ) ^ (n - 2) := by
    rw [hpow]
    have hlin : (0 : ℝ) < 3 * (n : ℝ) - 8 := by linarith
    have hfac : ((n : ℝ) - 2) * ((2 : ℝ) ^ (n - 2) * 4) - (n : ℝ) * (2 : ℝ) ^ (n - 2) =
        (2 : ℝ) ^ (n - 2) * (3 * (n : ℝ) - 8) := by ring
    rw [hfac]
    positivity
  linarith

/-- For every `n ≥ 3`, `highDimPoly n` has a unique root in the open half-line `(1, ∞)`. -/
theorem existsUnique_highDimRoot {n : ℕ} (hn : 3 ≤ n) :
    ∃! x : ℝ, 1 < x ∧ highDimPoly n x = 0 := by
  have hcont : ContinuousOn (highDimPoly n) (Set.Icc 1 2) := by
    unfold highDimPoly
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (highDimPoly n 1) (highDimPoly n 2) :=
    ⟨(highDimPoly_one_lt_zero hn).le, (highDimPoly_two_pos hn).le⟩
  obtain ⟨x, hx_mem, hx_zero⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont h0_mem
  have hx_gt_one : 1 < x := by
    refine lt_of_le_of_ne hx_mem.1 ?_
    intro h_eq
    have h1 := highDimPoly_one_lt_zero hn
    rw [h_eq, hx_zero] at h1
    exact lt_irrefl 0 h1
  refine ⟨x, ⟨hx_gt_one, hx_zero⟩, fun y ⟨hy_gt_one, hy_zero⟩ ↦ ?_⟩
  exact (strictMonoOn_highDimPoly hn).injOn hy_gt_one.le hx_gt_one.le (hy_zero.trans hx_zero.symm)

/-- The unique root `x_n ∈ (1, ∞)` of `highDimPoly n` for `n ≥ 3`, defaulting to `1` for `n < 3`. -/
def highDimRoot (n : ℕ) : ℝ :=
  if hn : 3 ≤ n then (existsUnique_highDimRoot hn).choose else 1

/-- Unfolding equation for `highDimRoot`. -/
theorem highDimRoot_def (n : ℕ) :
    highDimRoot n = if hn : 3 ≤ n then (existsUnique_highDimRoot hn).choose else 1 := by
  rfl

/-- For every `n ≥ 3`, the critical root `highDimRoot n` is strictly greater than `1`. -/
theorem one_lt_highDimRoot {n : ℕ} (hn : 3 ≤ n) : 1 < highDimRoot n := by
  simp only [highDimRoot_def, hn, ↓reduceDIte]
  exact (existsUnique_highDimRoot hn).choose_spec.1.1

/-- For every `n ≥ 3`, `highDimRoot n` is a zero of `highDimPoly n`. -/
theorem highDimPoly_highDimRoot {n : ℕ} (hn : 3 ≤ n) :
    highDimPoly n (highDimRoot n) = 0 := by
  simp only [highDimRoot_def, hn, ↓reduceDIte]
  exact (existsUnique_highDimRoot hn).choose_spec.1.2

/-- Uniqueness of `highDimRoot n` as a zero of `highDimPoly n` in `(1, ∞)` for `n ≥ 3`. -/
theorem highDimRoot_unique {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 < x)
    (hroot : highDimPoly n x = 0) : x = highDimRoot n := by
  simp only [highDimRoot_def, hn, ↓reduceDIte]
  exact (existsUnique_highDimRoot hn).choose_spec.2 x ⟨hx, hroot⟩

/-- For `n ≥ 3` and `x ≥ 1`, `highDimPoly n x ≤ 0` holds if and only if `x ≤ highDimRoot n`. -/
theorem highDimPoly_nonpos_iff_le_highDimRoot {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 ≤ x) :
    highDimPoly n x ≤ 0 ↔ x ≤ highDimRoot n := by
  rw [← highDimPoly_highDimRoot hn]
  exact (strictMonoOn_highDimPoly hn).le_iff_le hx (one_lt_highDimRoot hn).le

/-- Upper-bracket criterion: if `n ≥ 3`, `x ≥ 1`, and `0 < highDimPoly n x`, then
`highDimRoot n < x`. -/
theorem highDimRoot_lt_of_pos {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 ≤ x)
    (hpos : 0 < highDimPoly n x) : highDimRoot n < x := by
  rw [← not_le, ← highDimPoly_nonpos_iff_le_highDimRoot hn hx]
  exact not_le_of_gt hpos

/-- Lower-bracket criterion: if `n ≥ 3`, `x ≥ 1`, and `highDimPoly n x < 0`, then
`x < highDimRoot n`. -/
theorem lt_highDimRoot_of_neg {n : ℕ} (hn : 3 ≤ n) {x : ℝ} (hx : 1 ≤ x)
    (hneg : highDimPoly n x < 0) : x < highDimRoot n := by
  rw [← highDimPoly_highDimRoot hn] at hneg
  exact ((strictMonoOn_highDimPoly hn).lt_iff_lt hx (one_lt_highDimRoot hn).le).mp hneg

/-- For every `n ≥ 3`, the critical root `highDimRoot n` is strictly less than `2`. -/
theorem highDimRoot_lt_two {n : ℕ} (hn : 3 ≤ n) : highDimRoot n < 2 :=
  highDimRoot_lt_of_pos hn (by norm_num) (highDimPoly_two_pos hn)

/-- The dimensionless radial capacity factor `K_n = (n x_n^{n - 2} - 2) / (n - 2)` in dimension
`n ≥ 3`. -/
def highDimCapacityFactor (n : ℕ) : ℝ :=
  ((n : ℝ) * (highDimRoot n) ^ (n - 2) - 2) / ((n : ℝ) - 2)

/-- Unfolding equation for `highDimCapacityFactor`. -/
theorem highDimCapacityFactor_def (n : ℕ) :
    highDimCapacityFactor n = ((n : ℝ) * (highDimRoot n) ^ (n - 2) - 2) / ((n : ℝ) - 2) := by
  rfl

/-- The improved individual Berezin–Li–Yau leading coefficient `c_n = K_n^{-2 / n}` for `n ≥ 3`. -/
def highDimCoeff (n : ℕ) : ℝ :=
  (highDimCapacityFactor n) ^ (-(2 : ℝ) / (n : ℝ))

/-- Unfolding equation for `highDimCoeff`. -/
theorem highDimCoeff_def (n : ℕ) :
    highDimCoeff n = (highDimCapacityFactor n) ^ (-(2 : ℝ) / (n : ℝ)) := by
  rfl

/-- For `n ≥ 3`, the defining polynomial identity `highDimPoly n (highDimRoot n) = 0` rewrites the
capacity factor `highDimCapacityFactor n` as `(highDimRoot n)^n - 2 / (n + 2)`. -/
theorem highDimCapacityFactor_eq_pow_sub {n : ℕ} (hn : 3 ≤ n) :
    highDimCapacityFactor n = (highDimRoot n) ^ n - 2 / ((n : ℝ) + 2) := by
  have hpoly := highDimPoly_highDimRoot hn
  rw [highDimPoly_def] at hpoly
  have hn2_ne : ((n : ℝ) - 2) ≠ 0 := by
    have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn_add_ne : ((n : ℝ) + 2) ≠ 0 := by positivity
  rw [highDimCapacityFactor_def, div_eq_iff hn2_ne]
  have hident :
      ((highDimRoot n) ^ n - 2 / ((n : ℝ) + 2)) * ((n : ℝ) - 2) -
        ((n : ℝ) * (highDimRoot n) ^ (n - 2) - 2) =
      ((n : ℝ) - 2) * (highDimRoot n) ^ n - (n : ℝ) * (highDimRoot n) ^ (n - 2) +
        8 / ((n : ℝ) + 2) := by
    field_simp
    ring
  linarith

/-- For every `n ≥ 3`, the radial capacity factor `highDimCapacityFactor n` exceeds `1`. -/
theorem one_lt_highDimCapacityFactor {n : ℕ} (hn : 3 ≤ n) :
    1 < highDimCapacityFactor n := by
  rw [highDimCapacityFactor_def]
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [one_lt_div hn2_pos]
  have hpow : 1 < (highDimRoot n) ^ (n - 2) :=
    one_lt_pow₀ (one_lt_highDimRoot hn) (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  nlinarith

/-- For every `n ≥ 3`, `highDimCoeff n` is strictly positive. -/
theorem highDimCoeff_pos {n : ℕ} (hn : 3 ≤ n) : 0 < highDimCoeff n := by
  rw [highDimCoeff_def]
  exact Real.rpow_pos_of_pos (by linarith [one_lt_highDimCapacityFactor hn]) _

private def rhoProfile (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) * t ^ (n - 2) - 2) / ((n : ℝ) - 2)

private lemma one_lt_rhoProfile {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 1 < t) :
    1 < rhoProfile n t := by
  rw [rhoProfile]
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  rw [one_lt_div hn2_pos]
  have hpow : 1 < t ^ (n - 2) := one_lt_pow₀ ht (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  nlinarith

private lemma rhoProfile_rpow_lt_sq {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : 1 < t) :
    (rhoProfile n t) ^ (2 / (n : ℝ)) < t ^ 2 := by
  have hmono : StrictMonoOn
      (fun s : ℝ ↦ highDimPoly n s + (2 - 8 / ((n : ℝ) + 2))) (Set.Ici 1) :=
    (strictMonoOn_highDimPoly hn).add_const _
  have h1_lt : highDimPoly n 1 + (2 - 8 / ((n : ℝ) + 2)) <
      highDimPoly n t + (2 - 8 / ((n : ℝ) + 2)) :=
    hmono le_rfl ht.le ht
  have h1_zero : highDimPoly n 1 + (2 - 8 / ((n : ℝ) + 2)) = 0 := by
    rw [highDimPoly_def, one_pow, one_pow]
    ring
  rw [h1_zero, highDimPoly_def] at h1_lt
  have hq : 0 < ((n : ℝ) - 2) * t ^ n - (n : ℝ) * t ^ (n - 2) + 2 := by linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hrho_lt : rhoProfile n t < t ^ n := by
    rw [rhoProfile, div_lt_iff₀ hn2_pos]
    linarith
  have hrho_pos : 0 < rhoProfile n t := lt_trans zero_lt_one (one_lt_rhoProfile hn ht)
  have hexp_pos : (0 : ℝ) < 2 / (n : ℝ) := by positivity
  have hrpow := Real.rpow_lt_rpow hrho_pos.le hrho_lt hexp_pos
  have ht_pos : 0 < t := lt_trans zero_lt_one ht
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hrhs : (t ^ n) ^ (2 / (n : ℝ)) = t ^ 2 := by
    rw [← Real.rpow_natCast t n, ← Real.rpow_mul ht_pos.le, mul_div_cancel₀ 2 hn_ne,
      Real.rpow_two]
  rwa [hrhs] at hrpow

/-- For every `n ≥ 3`, the improved individual Berezin–Li–Yau coefficient `highDimCoeff n` lies
strictly between the classical individual Li–Yau constant `n / (n + 2)` and the Pólya constant
`1`. -/
theorem highDimCoeff_mem_Ioo {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 2) < highDimCoeff n ∧ highDimCoeff n < 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn2_ne : ((n : ℝ) - 2) ≠ 0 := by
    have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hn_add_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  constructor
  · let D : ℝ → ℝ := fun t ↦
      (t ^ n - 2 / ((n : ℝ) + 2)) -
        ((n : ℝ) / ((n : ℝ) + 2)) * (rhoProfile n t) ^ (1 + 2 / (n : ℝ))
    have hD_mono : StrictMonoOn D (Set.Ici 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun t ht ↦ ?_
      · have hexp_nonneg : 0 ≤ 1 + 2 / (n : ℝ) := by positivity
        have hrho_cont : Continuous (rhoProfile n) := by
          unfold rhoProfile
          fun_prop
        exact (Continuous.sub (by fun_prop)
          (continuous_const.mul (hrho_cont.rpow_const fun _ ↦ Or.inr hexp_nonneg))).continuousOn
      · rw [interior_Ici, Set.mem_Ioi] at ht
        have hrho_gt : 1 < rhoProfile n t := one_lt_rhoProfile hn ht
        have hrho_pos : 0 < rhoProfile n t := lt_trans zero_lt_one hrho_gt
        have hrho_deriv : HasDerivAt (rhoProfile n) ((n : ℝ) * t ^ (n - 3)) t := by
          unfold rhoProfile
          have hsub : n - 2 - 1 = n - 3 := by omega
          have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
          have hnum : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s ^ (n - 2) - 2)
              ((n : ℝ) * (((n : ℝ) - 2) * t ^ (n - 3))) t := by
            simpa [hsub, hcast, Pi.sub_def] using
              ((hasDerivAt_pow (n - 2) t).const_mul (n : ℝ)).sub_const 2
          convert hnum.div_const ((n : ℝ) - 2) using 1
          field_simp
        have hrpow_deriv : HasDerivAt
            (fun s : ℝ ↦ ((n : ℝ) / ((n : ℝ) + 2)) * (rhoProfile n s) ^ (1 + 2 / (n : ℝ)))
            ((rhoProfile n t) ^ (2 / (n : ℝ)) * ((n : ℝ) * t ^ (n - 3))) t := by
          convert (hrho_deriv.rpow_const (Or.inl hrho_pos.ne')).const_mul
            ((n : ℝ) / ((n : ℝ) + 2)) using 1
          have hexp_sub : 1 + 2 / (n : ℝ) - 1 = 2 / (n : ℝ) := by ring
          rw [hexp_sub]
          field_simp
        have hmain_deriv : HasDerivAt (fun s : ℝ ↦ s ^ n - 2 / ((n : ℝ) + 2))
            ((n : ℝ) * t ^ (n - 1)) t :=
          (hasDerivAt_pow n t).sub_const _
        have hD_deriv : HasDerivAt D
            ((n : ℝ) * t ^ (n - 1) -
              (rhoProfile n t) ^ (2 / (n : ℝ)) * ((n : ℝ) * t ^ (n - 3))) t := by
          simpa [D, Pi.sub_def] using hmain_deriv.sub hrpow_deriv
        rw [hD_deriv.deriv]
        have hpow : t ^ (n - 1) = t ^ (n - 3) * t ^ 2 := by
          rw [← pow_add]
          congr 1
          omega
        have hfac : (n : ℝ) * t ^ (n - 1) -
            (rhoProfile n t) ^ (2 / (n : ℝ)) * ((n : ℝ) * t ^ (n - 3)) =
            (n : ℝ) * t ^ (n - 3) * (t ^ 2 - (rhoProfile n t) ^ (2 / (n : ℝ))) := by
          rw [hpow]
          ring
        rw [hfac]
        have ht_pow : 0 < t ^ (n - 3) := pow_pos (lt_trans zero_lt_one ht) (n - 3)
        have hdiff : 0 < t ^ 2 - (rhoProfile n t) ^ (2 / (n : ℝ)) :=
          sub_pos.mpr (rhoProfile_rpow_lt_sq hn ht)
        positivity
    have hD1 : D 1 = 0 := by
      have hrho1 : rhoProfile n 1 = 1 := by
        rw [rhoProfile, one_pow, mul_one, div_self hn2_ne]
      simp only [D, hrho1, one_pow, Real.one_rpow, mul_one]
      field_simp
      ring
    have hroot_gt : 1 < highDimRoot n := one_lt_highDimRoot hn
    have hD_pos : 0 < D (highDimRoot n) := by
      rw [← hD1]
      exact hD_mono le_rfl hroot_gt.le hroot_gt
    have hrho_root : rhoProfile n (highDimRoot n) = highDimCapacityFactor n := rfl
    have hcap_pos : 0 < highDimCapacityFactor n :=
      lt_trans zero_lt_one (one_lt_highDimCapacityFactor hn)
    have hineq : ((n : ℝ) / ((n : ℝ) + 2)) *
        (highDimCapacityFactor n) ^ (1 + 2 / (n : ℝ)) < highDimCapacityFactor n := by
      dsimp only [D] at hD_pos
      rw [← highDimCapacityFactor_eq_pow_sub hn, hrho_root] at hD_pos
      linarith
    have hmul_pos : 0 < (highDimCapacityFactor n) ^ (-(1 + 2 / (n : ℝ))) :=
      Real.rpow_pos_of_pos hcap_pos _
    have hmul := mul_lt_mul_of_pos_right hineq hmul_pos
    have hlhs : ((n : ℝ) / ((n : ℝ) + 2)) *
        (highDimCapacityFactor n) ^ (1 + 2 / (n : ℝ)) *
        (highDimCapacityFactor n) ^ (-(1 + 2 / (n : ℝ))) =
        (n : ℝ) / ((n : ℝ) + 2) := by
      rw [mul_assoc, ← Real.rpow_add hcap_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hrhs : highDimCapacityFactor n *
        (highDimCapacityFactor n) ^ (-(1 + 2 / (n : ℝ))) = highDimCoeff n := by
      calc
        highDimCapacityFactor n * (highDimCapacityFactor n) ^ (-(1 + 2 / (n : ℝ)))
          = (highDimCapacityFactor n) ^ (1 : ℝ) *
              (highDimCapacityFactor n) ^ (-(1 + 2 / (n : ℝ))) := by
            rw [Real.rpow_one]
        _ = highDimCoeff n := by
            rw [← Real.rpow_add hcap_pos, highDimCoeff_def]
            congr 1
            ring
    rwa [hlhs, hrhs] at hmul
  · rw [highDimCoeff_def]
    have hexp_neg : -(2 : ℝ) / (n : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hn_pos
    exact Real.rpow_lt_one_of_one_lt_of_neg (one_lt_highDimCapacityFactor hn) hexp_neg

/-! ### Two-dimensional scalar equation and constants (`n = 2`) -/

/-- The scalar function `y ↦ y - log y` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_sub_log : StrictMonoOn (fun y : ℝ ↦ y - Real.log y) (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ fun y hy ↦ ?_
  · refine continuousOn_id.sub (Real.continuousOn_log.mono fun z hz ↦ ?_)
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    rw [Set.mem_Ici] at hz
    linarith
  · rw [interior_Ici, Set.mem_Ioi] at hy
    have hy_ne : y ≠ 0 := by linarith
    have hderiv : HasDerivAt (fun y : ℝ ↦ y - Real.log y) (1 - y⁻¹) y := by
      simpa [Pi.sub_def] using (hasDerivAt_id y).sub (Real.hasDerivAt_log hy_ne)
    rw [hderiv.deriv]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hy)

/-- The transcendental equation `y - log y = 3 / 2` has a unique solution in `(1, ∞)`. -/
theorem existsUnique_twoDimRoot : ∃! y : ℝ, 1 < y ∧ y - Real.log y = 3 / 2 := by
  have hcont : ContinuousOn (fun y : ℝ ↦ y - Real.log y) (Set.Icc 1 4) := by
    refine continuousOn_id.sub (Real.continuousOn_log.mono fun z hz ↦ ?_)
    rw [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [hz.1]
  have h1 : (1 : ℝ) - Real.log 1 < 3 / 2 := by
    rw [Real.log_one]
    norm_num
  have h4 : (3 : ℝ) / 2 ≤ 4 - Real.log 4 := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have hsq : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [hsq, Real.log_pow]
      norm_num
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  obtain ⟨y, hy_mem, hy_eq⟩ :=
    intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4) hcont ⟨h1.le, h4⟩
  have hy_gt_one : 1 < y := by
    refine lt_of_le_of_ne hy_mem.1 ?_
    intro h_eq
    dsimp only at hy_eq
    rw [← h_eq] at hy_eq
    linarith
  refine ⟨y, ⟨hy_gt_one, hy_eq⟩, fun z ⟨hz_gt_one, hz_eq⟩ ↦ ?_⟩
  exact strictMonoOn_sub_log.injOn hz_gt_one.le hy_gt_one.le (hz_eq.trans hy_eq.symm)

/-- The unique root `y_2 ∈ (1, ∞)` of the two-dimensional capacity-moment equation
`y - log y = 3 / 2`. -/
def twoDimRoot : ℝ :=
  existsUnique_twoDimRoot.choose

/-- Unfolding equation for `twoDimRoot`. -/
theorem twoDimRoot_def : twoDimRoot = existsUnique_twoDimRoot.choose := by
  rfl

/-- The two-dimensional critical parameter `twoDimRoot` satisfies `1 < twoDimRoot`. -/
theorem one_lt_twoDimRoot : 1 < twoDimRoot :=
  existsUnique_twoDimRoot.choose_spec.1.1

/-- Defining scalar equation `twoDimRoot - log twoDimRoot = 3 / 2`. -/
theorem twoDimRoot_sub_log : twoDimRoot - Real.log twoDimRoot = 3 / 2 :=
  existsUnique_twoDimRoot.choose_spec.1.2

/-- Uniqueness of `twoDimRoot` as a solution to `y - log y = 3 / 2` in `(1, ∞)`. -/
theorem twoDimRoot_unique {y : ℝ} (hy : 1 < y) (heq : y - Real.log y = 3 / 2) :
    y = twoDimRoot :=
  existsUnique_twoDimRoot.choose_spec.2 y ⟨hy, heq⟩

/-- For `y ≥ 1`, `y - log y ≤ 3 / 2` holds if and only if `y ≤ twoDimRoot`. -/
theorem sub_log_le_iff_le_twoDimRoot {y : ℝ} (hy : 1 ≤ y) :
    y - Real.log y ≤ 3 / 2 ↔ y ≤ twoDimRoot := by
  rw [← twoDimRoot_sub_log]
  exact strictMonoOn_sub_log.le_iff_le hy one_lt_twoDimRoot.le

/-- The two-dimensional radial capacity factor `K_2 = 1 + log y_2`. -/
def twoDimCapacityFactor : ℝ :=
  1 + Real.log twoDimRoot

/-- Unfolding equation for `twoDimCapacityFactor`. -/
theorem twoDimCapacityFactor_def : twoDimCapacityFactor = 1 + Real.log twoDimRoot := by
  rfl

/-- Algebraic rewrite `twoDimCapacityFactor = twoDimRoot - 1 / 2` from `y_2 - log y_2 = 3 / 2`. -/
theorem twoDimCapacityFactor_eq_sub_half : twoDimCapacityFactor = twoDimRoot - 1 / 2 := by
  linarith [twoDimCapacityFactor_def, twoDimRoot_sub_log]

/-- Strict inequality `1 < twoDimCapacityFactor`. -/
theorem one_lt_twoDimCapacityFactor : 1 < twoDimCapacityFactor := by
  rw [twoDimCapacityFactor_def]
  linarith [Real.log_pos one_lt_twoDimRoot]

/-- The improved individual Berezin–Li–Yau leading coefficient `c_2 = K_2⁻¹` in dimension two. -/
def twoDimCoeff : ℝ :=
  twoDimCapacityFactor⁻¹

/-- Unfolding equation for `twoDimCoeff`. -/
theorem twoDimCoeff_def : twoDimCoeff = twoDimCapacityFactor⁻¹ := by
  rfl

/-- Strict positivity `0 < twoDimCoeff`. -/
theorem twoDimCoeff_pos : 0 < twoDimCoeff := by
  rw [twoDimCoeff_def]
  exact inv_pos.mpr (lt_trans zero_lt_one one_lt_twoDimCapacityFactor)

/-- The two-dimensional leading coefficient `twoDimCoeff` lies strictly between the classical
Li–Yau value `1 / 2` and the Pólya value `1`. -/
theorem twoDimCoeff_mem_Ioo : 1 / 2 < twoDimCoeff ∧ twoDimCoeff < 1 := by
  have hcap_pos : 0 < twoDimCapacityFactor := lt_trans zero_lt_one one_lt_twoDimCapacityFactor
  constructor
  · have hexp1 : (5 : ℝ) / 2 < Real.exp 1 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
      have heval : (5 : ℝ) / 2 < ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / i.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      exact lt_of_lt_of_le heval hsum
    have hlog : Real.log (5 / 2) < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp1
    have hy_lt : twoDimRoot < 5 / 2 := by
      rw [← not_le, ← sub_log_le_iff_le_twoDimRoot (by norm_num)]
      linarith
    have hcap_lt : twoDimCapacityFactor < 2 := by
      rw [twoDimCapacityFactor_eq_sub_half]
      linarith
    rw [twoDimCoeff_def, one_div, inv_lt_inv₀ (by norm_num) hcap_pos]
    exact hcap_lt
  · rw [twoDimCoeff_def]
    exact inv_lt_one_of_one_lt₀ one_lt_twoDimCapacityFactor

/-! ### Unified coefficient, relative gain, closed-form `n = 4`, and rational enclosures -/

/-- The unified improved individual Berezin–Li–Yau leading coefficient `c_n` across all dimensions
`n ≥ 2` (`twoDimCoeff` for `n = 2` and `highDimCoeff n` for `n ≥ 3`). -/
def improvedLiYauCoeff (n : ℕ) : ℝ :=
  if n = 2 then twoDimCoeff else highDimCoeff n

/-- Unfolding equation for `improvedLiYauCoeff`. -/
theorem improvedLiYauCoeff_def (n : ℕ) :
    improvedLiYauCoeff n = if n = 2 then twoDimCoeff else highDimCoeff n := by
  rfl

/-- In dimension two, `improvedLiYauCoeff 2` simplifies to `twoDimCoeff`. -/
@[simp, grind =]
theorem improvedLiYauCoeff_two : improvedLiYauCoeff 2 = twoDimCoeff := by
  simp [improvedLiYauCoeff]

/-- For every `n ≥ 3`, `improvedLiYauCoeff n` agrees with `highDimCoeff n`. -/
theorem improvedLiYauCoeff_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    improvedLiYauCoeff n = highDimCoeff n := by
  rw [improvedLiYauCoeff_def]
  split_ifs with h
  · omega
  · rfl

/-- For every dimension `n ≥ 2`, `improvedLiYauCoeff n` is strictly positive. -/
theorem improvedLiYauCoeff_pos {n : ℕ} (hn : 2 ≤ n) : 0 < improvedLiYauCoeff n := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact improvedLiYauCoeff_two ▸ twoDimCoeff_pos
  · exact improvedLiYauCoeff_of_three_le hn3 ▸ highDimCoeff_pos hn3

/-- For every dimension `n ≥ 2`, `improvedLiYauCoeff n` strictly improves the classical individual
Li–Yau coefficient `n / (n + 2)` while remaining strictly below `1`. -/
theorem improvedLiYauCoeff_mem_Ioo {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / ((n : ℝ) + 2) < improvedLiYauCoeff n ∧ improvedLiYauCoeff n < 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [improvedLiYauCoeff_two]
    have h2 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 2) = 1 / 2 := by norm_num
    rw [h2]
    exact twoDimCoeff_mem_Ioo
  · rw [improvedLiYauCoeff_of_three_le hn3]
    exact highDimCoeff_mem_Ioo hn3

/-- The dimensionless relative gain `c_n / (n / (n + 2)) - 1` of `improvedLiYauCoeff n` over the
classical individual Berezin–Li–Yau coefficient `n / (n + 2)`. -/
def relativeLiYauGain (n : ℕ) : ℝ :=
  improvedLiYauCoeff n / ((n : ℝ) / ((n : ℝ) + 2)) - 1

/-- Unfolding equation for `relativeLiYauGain`. -/
theorem relativeLiYauGain_def (n : ℕ) :
    relativeLiYauGain n = improvedLiYauCoeff n / ((n : ℝ) / ((n : ℝ) + 2)) - 1 := by
  rfl

/-- Strict positivity of the relative Berezin–Li–Yau gain `relativeLiYauGain n` in every dimension
`n ≥ 2`. -/
theorem relativeLiYauGain_pos {n : ℕ} (hn : 2 ≤ n) : 0 < relativeLiYauGain n := by
  rw [relativeLiYauGain_def, sub_pos]
  have hbase_pos : 0 < (n : ℝ) / ((n : ℝ) + 2) := by
    have hn_pos : (0 : ℝ) < n := by
      have h2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    positivity
  exact (one_lt_div hbase_pos).mpr (improvedLiYauCoeff_mem_Ioo hn).1

/-- Closed-form biquadratic formula `x_4 = √(1 + 1 / √3)` in dimension four. -/
theorem highDimRoot_four : highDimRoot 4 = Real.sqrt (1 + 1 / Real.sqrt 3) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrad_gt : 1 < 1 + 1 / Real.sqrt 3 := by
    have hinv : 0 < 1 / Real.sqrt 3 := by positivity
    linarith
  have hx_gt : 1 < Real.sqrt (1 + 1 / Real.sqrt 3) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hx_sq : Real.sqrt (1 + 1 / Real.sqrt 3) ^ 2 = 1 + 1 / Real.sqrt 3 :=
    Real.sq_sqrt (by linarith)
  have hx_pow4 : Real.sqrt (1 + 1 / Real.sqrt 3) ^ 4 =
      (1 + 1 / Real.sqrt 3) ^ 2 := by
    calc
      Real.sqrt (1 + 1 / Real.sqrt 3) ^ 4
        = (Real.sqrt (1 + 1 / Real.sqrt 3) ^ 2) ^ 2 := by ring
      _ = (1 + 1 / Real.sqrt 3) ^ 2 := by rw [hx_sq]
  have hpoly : highDimPoly 4 (Real.sqrt (1 + 1 / Real.sqrt 3)) = 0 := by
    rw [highDimPoly_def, show (4 - 2 : ℕ) = 2 by rfl, hx_pow4, hx_sq]
    push_cast
    field_simp
    nlinarith [hs3_sq]
  exact (highDimRoot_unique (by decide : 3 ≤ 4) hx_gt hpoly).symm

/-- Closed-form evaluation `K_4 = 1 + 2 / √3` of the four-dimensional radial capacity factor. -/
theorem highDimCapacityFactor_four : highDimCapacityFactor 4 = 1 + 2 / Real.sqrt 3 := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrad_nonneg : 0 ≤ 1 + 1 / Real.sqrt 3 := by positivity
  rw [highDimCapacityFactor_def, show (4 - 2 : ℕ) = 2 by rfl, highDimRoot_four,
    Real.sq_sqrt hrad_nonneg]
  ring

/-- Closed-form evaluation `highDimCoeff 4 = (1 + 2 / √3)^{-1 / 2}`. -/
theorem highDimCoeff_four :
    highDimCoeff 4 = (1 + 2 / Real.sqrt 3) ^ (-(1 / 2 : ℝ)) := by
  rw [highDimCoeff_def, highDimCapacityFactor_four]
  congr 1
  norm_num

/-- Closed-form evaluation `c_4 = (1 + 2 / √3)^{-1 / 2}` of the improved individual
Berezin–Li–Yau coefficient in dimension four. -/
theorem improvedLiYauCoeff_four :
    improvedLiYauCoeff 4 = (1 + 2 / Real.sqrt 3) ^ (-(1 / 2 : ℝ)) := by
  rw [improvedLiYauCoeff_of_three_le (by decide), highDimCoeff_four]

/-- Rigorous 12-decimal enclosure `2.357676673945 < y_2 < 2.357676673947` for `twoDimRoot`. -/
theorem twoDimRoot_bounds :
    2357676673945 / 10 ^ 12 < twoDimRoot ∧ twoDimRoot < 2357676673947 / 10 ^ 12 := by
  constructor
  · let y_lo : ℝ := 2357676673945 / 10 ^ 12
    let z_lo : ℝ := y_lo - 3 / 2
    have hexp_le := Real.exp_bound' (x := z_lo) (by norm_num [z_lo, y_lo])
      (by norm_num [z_lo, y_lo]) (n := 15) (by decide)
    have hpoly_lt : (∑ m ∈ Finset.range 15, z_lo ^ m / (m.factorial : ℝ)) +
        z_lo ^ 15 * (15 + 1) / ((15 : ℕ).factorial * 15) < y_lo := by
      norm_num [z_lo, y_lo, Finset.sum_range_succ, Nat.factorial]
    have hexp_lt : Real.exp z_lo < y_lo := lt_of_le_of_lt hexp_le hpoly_lt
    have hlog_gt : z_lo < Real.log y_lo := by
      rw [← Real.log_exp z_lo]
      exact Real.log_lt_log (Real.exp_pos z_lo) hexp_lt
    have hsub_lt : y_lo - Real.log y_lo < 3 / 2 := by
      dsimp only [z_lo] at hlog_gt
      linarith
    rw [← twoDimRoot_sub_log] at hsub_lt
    exact (strictMonoOn_sub_log.lt_iff_lt (by norm_num [y_lo]) one_lt_twoDimRoot.le).mp hsub_lt
  · let y_hi : ℝ := 2357676673947 / 10 ^ 12
    let z_hi : ℝ := y_hi - 3 / 2
    have hsum_le := Real.sum_le_exp_of_nonneg (x := z_hi) (by norm_num [z_hi, y_hi]) 15
    have hlt_sum : y_hi < ∑ m ∈ Finset.range 15, z_hi ^ m / (m.factorial : ℝ) := by
      norm_num [z_hi, y_hi, Finset.sum_range_succ, Nat.factorial]
    have hlt_exp : y_hi < Real.exp z_hi := lt_of_lt_of_le hlt_sum hsum_le
    have hlog_lt : Real.log y_hi < z_hi := by
      rw [← Real.log_exp z_hi]
      exact Real.log_lt_log (by norm_num [y_hi]) hlt_exp
    have hsub_gt : 3 / 2 < y_hi - Real.log y_hi := by
      dsimp only [z_hi] at hlog_lt
      linarith
    rw [← not_le, ← sub_log_le_iff_le_twoDimRoot (by norm_num [y_hi])]
    exact not_le_of_gt hsub_gt

/-- Rigorous 11-decimal enclosure `0.53830680765 < c_2 < 0.53830680766` for `twoDimCoeff`. -/
theorem twoDimCoeff_bounds :
    53830680765 / 10 ^ 11 < twoDimCoeff ∧ twoDimCoeff < 53830680766 / 10 ^ 11 := by
  obtain ⟨hlo, hhi⟩ := twoDimRoot_bounds
  have hcap_lo : 1857676673945 / 10 ^ 12 < twoDimCapacityFactor := by
    rw [twoDimCapacityFactor_eq_sub_half]
    linarith
  have hcap_hi : twoDimCapacityFactor < 1857676673947 / 10 ^ 12 := by
    rw [twoDimCapacityFactor_eq_sub_half]
    linarith
  have hcap_pos : 0 < twoDimCapacityFactor := lt_trans zero_lt_one one_lt_twoDimCapacityFactor
  rw [twoDimCoeff_def]
  constructor
  · refine lt_trans ?_ (inv_strictAnti₀ hcap_pos hcap_hi)
    norm_num
  · refine lt_trans (inv_strictAnti₀ (by norm_num) hcap_lo) ?_
    norm_num

/-- Ten-decimal rounding bound `|c_2 - 0.5383068077| < 5 × 10⁻¹¹` for `twoDimCoeff`. -/
theorem abs_twoDimCoeff_sub_approx_lt :
    |twoDimCoeff - 5383068077 / 10 ^ 10| < 5 / 10 ^ 11 := by
  obtain ⟨hlo, hhi⟩ := twoDimCoeff_bounds
  rw [abs_lt]
  constructor <;> linarith

/-- Tight rational enclosure `0.0766 < relativeLiYauGain 2 < 0.0767` for the two-dimensional
relative gain over the classical Li–Yau coefficient `1 / 2`. -/
theorem relativeLiYauGain_two_bounds :
    766 / 10000 < relativeLiYauGain 2 ∧ relativeLiYauGain 2 < 767 / 10000 := by
  obtain ⟨hlo, hhi⟩ := twoDimCoeff_bounds
  rw [relativeLiYauGain_def, improvedLiYauCoeff_two]
  constructor <;> linarith

/-- Two-decimal percentage rounding bound `|relativeLiYauGain 2 * 100 - 7.66| < 0.005` in
dimension two. -/
theorem abs_relativeLiYauGain_two_pct_sub_lt :
    |relativeLiYauGain 2 * 100 - 766 / 100| < 5 / 1000 := by
  obtain ⟨hlo, hhi⟩ := twoDimCoeff_bounds
  rw [relativeLiYauGain_def, improvedLiYauCoeff_two, abs_lt]
  constructor <;> linarith

private lemma highDimCoeff_mem_Ioo_of_poly_bounds {n : ℕ} (hn : 3 ≤ n)
    {x_lo x_hi c_lo c_hi : ℝ} (hx_lo : 1 ≤ x_lo) (hx_hi : 1 ≤ x_hi)
    (hp_lo : highDimPoly n x_lo < 0) (hp_hi : 0 < highDimPoly n x_hi)
    (hc_lo_pos : 0 < c_lo) (hc_hi_nonneg : 0 ≤ c_hi)
    (h_lo : c_lo ^ n * (((n : ℝ) * x_hi ^ (n - 2) - 2) / ((n : ℝ) - 2)) ^ 2 < 1)
    (h_hi : 1 < c_hi ^ n * (((n : ℝ) * x_lo ^ (n - 2) - 2) / ((n : ℝ) - 2)) ^ 2) :
    c_lo < highDimCoeff n ∧ highDimCoeff n < c_hi := by
  have hx_lt_root : x_lo < highDimRoot n := lt_highDimRoot_of_neg hn hx_lo hp_lo
  have hroot_lt_x : highDimRoot n < x_hi := highDimRoot_lt_of_pos hn hx_hi hp_hi
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have h3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  let K_lo : ℝ := ((n : ℝ) * x_lo ^ (n - 2) - 2) / ((n : ℝ) - 2)
  let K_hi : ℝ := ((n : ℝ) * x_hi ^ (n - 2) - 2) / ((n : ℝ) - 2)
  have hK_lo_ge_one : 1 ≤ K_lo := by
    rw [one_le_div hn2_pos]
    have hpow : 1 ≤ x_lo ^ (n - 2) := one_le_pow₀ hx_lo
    nlinarith
  have hK_lo_lt : K_lo < highDimCapacityFactor n := by
    dsimp only [K_lo]
    rw [highDimCapacityFactor_def]
    refine div_lt_div_of_pos_right ?_ hn2_pos
    have hpow : x_lo ^ (n - 2) < (highDimRoot n) ^ (n - 2) :=
      pow_lt_pow_left₀ hx_lt_root (le_trans zero_le_one hx_lo) (by omega)
    nlinarith
  have hK_hi_gt : highDimCapacityFactor n < K_hi := by
    dsimp only [K_hi]
    rw [highDimCapacityFactor_def]
    refine div_lt_div_of_pos_right ?_ hn2_pos
    have hpow : (highDimRoot n) ^ (n - 2) < x_hi ^ (n - 2) :=
      pow_lt_pow_left₀ hroot_lt_x (le_trans zero_le_one (one_lt_highDimRoot hn).le) (by omega)
    nlinarith
  have hcap_pos : 0 < highDimCapacityFactor n :=
    lt_trans zero_lt_one (one_lt_highDimCapacityFactor hn)
  have hprod_eq_one : (highDimCoeff n) ^ n * (highDimCapacityFactor n) ^ 2 = 1 := by
    rw [highDimCoeff_def, ← Real.rpow_natCast _ n, ← Real.rpow_mul hcap_pos.le,
      div_mul_cancel₀ _ hn_pos.ne', ← Real.rpow_two (highDimCapacityFactor n),
      ← Real.rpow_add hcap_pos, neg_add_cancel, Real.rpow_zero]
  have hc_pos : 0 < highDimCoeff n := highDimCoeff_pos hn
  constructor
  · by_contra! hle
    have hpow_c : (highDimCoeff n) ^ n ≤ c_lo ^ n := pow_le_pow_left₀ hc_pos.le hle n
    have hpow_K : (highDimCapacityFactor n) ^ 2 < K_hi ^ 2 :=
      pow_lt_pow_left₀ hK_hi_gt hcap_pos.le (by decide)
    have h1 : (highDimCoeff n) ^ n * (highDimCapacityFactor n) ^ 2 ≤
        c_lo ^ n * (highDimCapacityFactor n) ^ 2 :=
      mul_le_mul_of_nonneg_right hpow_c (sq_nonneg _)
    have h2 : c_lo ^ n * (highDimCapacityFactor n) ^ 2 < c_lo ^ n * K_hi ^ 2 :=
      mul_lt_mul_of_pos_left hpow_K (pow_pos hc_lo_pos n)
    linarith
  · by_contra! hge
    have hpow_c : c_hi ^ n ≤ (highDimCoeff n) ^ n := pow_le_pow_left₀ hc_hi_nonneg hge n
    have hK_lo_pos : 0 < K_lo := lt_of_lt_of_le zero_lt_one hK_lo_ge_one
    have hpow_K : K_lo ^ 2 < (highDimCapacityFactor n) ^ 2 :=
      pow_lt_pow_left₀ hK_lo_lt hK_lo_pos.le (by decide)
    have h1 : c_hi ^ n * K_lo ^ 2 ≤ (highDimCoeff n) ^ n * K_lo ^ 2 :=
      mul_le_mul_of_nonneg_right hpow_c (sq_nonneg _)
    have h2 : (highDimCoeff n) ^ n * K_lo ^ 2 <
        (highDimCoeff n) ^ n * (highDimCapacityFactor n) ^ 2 :=
      mul_lt_mul_of_pos_left hpow_K (pow_pos hc_pos n)
    linarith

private lemma table_highDim_enclosure {n : ℕ} (hn : 3 ≤ n)
    {x_lo x_hi c_approx g_approx : ℝ} (hx_lo : 1 ≤ x_lo) (hx_hi : 1 ≤ x_hi)
    (hp_lo : highDimPoly n x_lo < 0) (hp_hi : 0 < highDimPoly n x_hi)
    (hc_pos : 0 < c_approx - 5 / 10 ^ 7)
    (h_lo : (c_approx - 5 / 10 ^ 7) ^ n *
      (((n : ℝ) * x_hi ^ (n - 2) - 2) / ((n : ℝ) - 2)) ^ 2 < 1)
    (h_hi : 1 < (c_approx + 5 / 10 ^ 7) ^ n *
      (((n : ℝ) * x_lo ^ (n - 2) - 2) / ((n : ℝ) - 2)) ^ 2)
    (hg_lo : g_approx - 5 / 1000 <
      ((c_approx - 5 / 10 ^ 7) / ((n : ℝ) / ((n : ℝ) + 2)) - 1) * 100)
    (hg_hi : ((c_approx + 5 / 10 ^ 7) / ((n : ℝ) / ((n : ℝ) + 2)) - 1) * 100 <
      g_approx + 5 / 1000) :
    |improvedLiYauCoeff n - c_approx| < 5 / 10 ^ 7 ∧
      |relativeLiYauGain n * 100 - g_approx| < 5 / 1000 := by
  have hc_hi_nonneg : 0 ≤ c_approx + 5 / 10 ^ 7 := by linarith
  obtain ⟨hc1, hc2⟩ := highDimCoeff_mem_Ioo_of_poly_bounds hn hx_lo hx_hi hp_lo hp_hi
    hc_pos hc_hi_nonneg h_lo h_hi
  rw [improvedLiYauCoeff_of_three_le hn]
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · rw [relativeLiYauGain_def, improvedLiYauCoeff_of_three_le hn, abs_lt]
    have hbase_pos : 0 < (n : ℝ) / ((n : ℝ) + 2) := by positivity
    have hdiv1 : (c_approx - 5 / 10 ^ 7) / ((n : ℝ) / ((n : ℝ) + 2)) <
        highDimCoeff n / ((n : ℝ) / ((n : ℝ) + 2)) :=
      div_lt_div_of_pos_right hc1 hbase_pos
    have hdiv2 : highDimCoeff n / ((n : ℝ) / ((n : ℝ) + 2)) <
        (c_approx + 5 / 10 ^ 7) / ((n : ℝ) / ((n : ℝ) + 2)) :=
      div_lt_div_of_pos_right hc2 hbase_pos
    constructor <;> linarith

/-- Six-decimal coefficient rounding `0.538307` and two-decimal percentage gain `7.66%` in
dimension `n = 2`. -/
theorem table_constants_two :
    |improvedLiYauCoeff 2 - 538307 / 10 ^ 6| < 5 / 10 ^ 7 ∧
      |relativeLiYauGain 2 * 100 - 766 / 100| < 5 / 1000 := by
  obtain ⟨hlo, hhi⟩ := twoDimCoeff_bounds
  rw [improvedLiYauCoeff_two, relativeLiYauGain_def, improvedLiYauCoeff_two, abs_lt, abs_lt]
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Six-decimal coefficient rounding `0.622248` and two-decimal percentage gain `3.71%` in
dimension `n = 3`. -/
theorem table_constants_three :
    |improvedLiYauCoeff 3 - 622248 / 10 ^ 6| < 5 / 10 ^ 7 ∧
      |relativeLiYauGain 3 * 100 - 371 / 100| < 5 / 1000 :=
  table_highDim_enclosure (by decide) (x_lo := 67288297 / 50000000)
    (x_hi := 26915319 / 20000000) (by norm_num) (by norm_num)
    (by norm_num [highDimPoly_def]) (by norm_num [highDimPoly_def])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Six-decimal coefficient rounding `0.681250` and two-decimal percentage gain `2.19%` in
dimension `n = 4`. -/
theorem table_constants_four :
    |improvedLiYauCoeff 4 - 681250 / 10 ^ 6| < 5 / 10 ^ 7 ∧
      |relativeLiYauGain 4 * 100 - 219 / 100| < 5 / 1000 :=
  table_highDim_enclosure (by decide) (x_lo := 62796303 / 50000000)
    (x_hi := 125592607 / 100000000) (by norm_num) (by norm_num)
    (by norm_num [highDimPoly_def]) (by norm_num [highDimPoly_def])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Six-decimal coefficient rounding `0.724595` and two-decimal percentage gain `1.44%` in
dimension `n = 5`. -/
theorem table_constants_five :
    |improvedLiYauCoeff 5 - 724595 / 10 ^ 6| < 5 / 10 ^ 7 ∧
      |relativeLiYauGain 5 * 100 - 144 / 100| < 5 / 1000 :=
  table_highDim_enclosure (by decide) (x_lo := 60167311 / 50000000)
    (x_hi := 120334623 / 100000000) (by norm_num) (by norm_num)
    (by norm_num [highDimPoly_def]) (by norm_num [highDimPoly_def])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Six-decimal coefficient rounding `0.757678` and two-decimal percentage gain `1.02%` in
dimension `n = 6`. -/
theorem table_constants_six :
    |improvedLiYauCoeff 6 - 757678 / 10 ^ 6| < 5 / 10 ^ 7 ∧
      |relativeLiYauGain 6 * 100 - 102 / 100| < 5 / 1000 :=
  table_highDim_enclosure (by decide) (x_lo := 116877089 / 100000000)
    (x_hi := 11687709 / 10000000) (by norm_num) (by norm_num)
    (by norm_num [highDimPoly_def]) (by norm_num [highDimPoly_def])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Six-decimal coefficient rounding `0.804735` and two-decimal percentage gain `0.59%` in
dimension `n = 8`. -/
theorem table_constants_eight :
    |improvedLiYauCoeff 8 - 804735 / 10 ^ 6| < 5 / 10 ^ 7 ∧
      |relativeLiYauGain 8 * 100 - 59 / 100| < 5 / 1000 :=
  table_highDim_enclosure (by decide) (x_lo := 56300989 / 50000000)
    (x_hi := 112601979 / 100000000) (by norm_num) (by norm_num)
    (by norm_num [highDimPoly_def]) (by norm_num [highDimPoly_def])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Six-decimal coefficient rounding `0.836544` and two-decimal percentage gain `0.39%` in
dimension `n = 10`. -/
theorem table_constants_ten :
    |improvedLiYauCoeff 10 - 836544 / 10 ^ 6| < 5 / 10 ^ 7 ∧
      |relativeLiYauGain 10 * 100 - 39 / 100| < 5 / 1000 :=
  table_highDim_enclosure (by decide) (x_lo := 55029303 / 50000000)
    (x_hi := 110058607 / 100000000) (by norm_num) (by norm_num)
    (by norm_num [highDimPoly_def]) (by norm_num [highDimPoly_def])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Combined numerical verification of all seven rows (`n ∈ {2, 3, 4, 5, 6, 8, 10}`), certifying
every 6-decimal `improvedLiYauCoeff` value and 2-decimal percentage `relativeLiYauGain` value. -/
theorem table_constants_enclosures :
    (|improvedLiYauCoeff 2 - 538307 / 10 ^ 6| < 5 / 10 ^ 7 ∧
        |relativeLiYauGain 2 * 100 - 766 / 100| < 5 / 1000) ∧
      (|improvedLiYauCoeff 3 - 622248 / 10 ^ 6| < 5 / 10 ^ 7 ∧
        |relativeLiYauGain 3 * 100 - 371 / 100| < 5 / 1000) ∧
      (|improvedLiYauCoeff 4 - 681250 / 10 ^ 6| < 5 / 10 ^ 7 ∧
        |relativeLiYauGain 4 * 100 - 219 / 100| < 5 / 1000) ∧
      (|improvedLiYauCoeff 5 - 724595 / 10 ^ 6| < 5 / 10 ^ 7 ∧
        |relativeLiYauGain 5 * 100 - 144 / 100| < 5 / 1000) ∧
      (|improvedLiYauCoeff 6 - 757678 / 10 ^ 6| < 5 / 10 ^ 7 ∧
        |relativeLiYauGain 6 * 100 - 102 / 100| < 5 / 1000) ∧
      (|improvedLiYauCoeff 8 - 804735 / 10 ^ 6| < 5 / 10 ^ 7 ∧
        |relativeLiYauGain 8 * 100 - 59 / 100| < 5 / 1000) ∧
      (|improvedLiYauCoeff 10 - 836544 / 10 ^ 6| < 5 / 10 ^ 7 ∧
        |relativeLiYauGain 10 * 100 - 39 / 100| < 5 / 1000) :=
  ⟨table_constants_two, table_constants_three, table_constants_four, table_constants_five,
    table_constants_six, table_constants_eight, table_constants_ten⟩

/-- Strict decrease of `relativeLiYauGain` across the sampled dimensions
`2 < 3 < 4 < 5 < 6 < 8 < 10`. -/
theorem sampled_relativeLiYauGain_strict_decreasing :
    relativeLiYauGain 10 < relativeLiYauGain 8 ∧
      relativeLiYauGain 8 < relativeLiYauGain 6 ∧
      relativeLiYauGain 6 < relativeLiYauGain 5 ∧
      relativeLiYauGain 5 < relativeLiYauGain 4 ∧
      relativeLiYauGain 4 < relativeLiYauGain 3 ∧
      relativeLiYauGain 3 < relativeLiYauGain 2 := by
  have h2 := abs_lt.mp table_constants_two.2
  have h3 := abs_lt.mp table_constants_three.2
  have h4 := abs_lt.mp table_constants_four.2
  have h5 := abs_lt.mp table_constants_five.2
  have h6 := abs_lt.mp table_constants_six.2
  have h8 := abs_lt.mp table_constants_eight.2
  have h10 := abs_lt.mp table_constants_ten.2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2609_23923

end
