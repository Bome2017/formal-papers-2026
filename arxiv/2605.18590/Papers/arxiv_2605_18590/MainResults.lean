module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamoru Nunokawa, Janusz Sokół, "On
   starlikeness of $p$-valent analytic functions", arXiv:2605.18590,
   https://arxiv.org/abs/2605.18590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2605.18590/README.md.
-/

public import Papers.arxiv_2605_18590.ArgSequence
public import Papers.arxiv_2605_18590.ValencyCriteria

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Main Argument Bounds and $p$-Valent Starlikeness Criteria

This module establishes the main argument-propagation, $p$-valency, and $p$-valent strong
starlikeness theorems for the $p$-normalized analytic class `IsPNormalizedAnalytic p` on the open
unit disc `Metric.ball (0 : ℂ) 1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.18590».theorem_t1_normDerivQuot`, `Papers.«arxiv-2605.18590».theorem_t1`:
  first-step argument bound for $f^{(p-1)}(z)/z$ from a bound on $|\arg f^{(p)}(z)|$.
- `Papers.«arxiv-2605.18590».corollary_c1`: the $\alpha_1 = 1$ specialization giving
  $|\arg\{f^{(p-1)}(z)/z\}| < \pi / 2$, positivity of $\mathrm{Re}\{f^{(p-k-1)}(z)/z^{k+1}\}$
  for all $k < p$, and $p$-valency for $p \ge 2$.
- `Papers.«arxiv-2605.18590».corollary_c2`: the $\gamma_0$-threshold criterion for $p$-valent
  starlikeness (`IsPStronglyStarlikeOfOrder p 1 f`).
- `Papers.«arxiv-2605.18590».theorem_t3_normDerivQuot`, `Papers.«arxiv-2605.18590».theorem_t3`:
  iterated argument bounds for $f^{(p-k)}(z)/z^k$ along the recursive sequence $\{\alpha_k\}$.
- `Papers.«arxiv-2605.18590».theorem_t4`, `Papers.«arxiv-2605.18590».theorem_t4_remark1`,
  `Papers.«arxiv-2605.18590».theorem_t4_remark2`: argument bounds for the logarithmic derivative
  ratios $z f^{(p-s+1)}(z)/f^{(p-s)}(z)$, $p$-valent strong starlikeness of order
  $\alpha_{p-1} + \alpha_p$, the $s = 1$ extension when $\alpha_0 + \alpha_1 < 2$, and the
  asymptotic existence of such an order for sufficiently large $p$.
- `Papers.«arxiv-2605.18590».mainResults_witness_pow`: joint intended-domain non-vacuity witness
  on the monomial `fun z : ℂ ↦ z ^ p`.

## Source correspondence

In `MN_JS96.tex` (`arXiv:2605.18590`, Section 2):

- Theorem 2.1 (`\label{t1}`, lines 180–195): `theorem_t1_normDerivQuot`, `theorem_t1`.
- Corollary 2.2 (`\label{c1}`, lines 270–290): `corollary_c1`.
- Corollary 2.3 (`\label{c2}`, lines 318–331): `corollary_c2`.
- Theorem 2.4 (`\label{t3}`, lines 400–418): `theorem_t3_normDerivQuot`, `theorem_t3`.
- Theorem 2.5 (`\label{t4}`, lines 546–573): `theorem_t4`.
- Remark 1 (lines 614–616): `theorem_t4_remark1`.
- Remark 2 (lines 633–635): `theorem_t4_remark2`.
-/

public section

open Metric
open scoped Nat

namespace Papers.arxiv_2605_18590

/-! ### Private normalization helpers -/

private lemma normDerivQuot_zero_eq {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f) (z : ℂ) :
    normDerivQuot p 0 f z = ((1 / (p ! : ℝ) : ℝ) : ℂ) * iteratedDeriv p f z := by
  obtain ⟨_, _, hfac, _⟩ := hf.normDerivQuot_spec (Nat.zero_le p)
  have hz := hfac z
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one] at hz
  have hp_fac : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  rw [hz, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
  field_simp [hp_fac]

private lemma arg_normDerivQuot_zero {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f) (z : ℂ) :
    Complex.arg (normDerivQuot p 0 f z) = Complex.arg (iteratedDeriv p f z) := by
  rw [normDerivQuot_zero_eq hf z]
  exact Complex.arg_real_mul _ (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos p)))

private lemma arg_normDerivQuot_eq_arg_div_pow {p k : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) (hk : k ≤ p) {z : ℂ} (hz0 : z ≠ 0) :
    Complex.arg (normDerivQuot p k f z) = Complex.arg (iteratedDeriv (p - k) f z / z ^ k) := by
  obtain ⟨_, _, _, hdiv⟩ := hf.normDerivQuot_spec hk
  rw [hdiv z hz0,
    show ((k ! : ℂ) / (p ! : ℂ)) = ((((k ! : ℝ) / (p ! : ℝ)) : ℝ) : ℂ) by simp]
  exact Complex.arg_real_mul _
    (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Nat.cast_pos.mpr (Nat.factorial_pos p)))

private lemma iteratedDeriv_ne_zero_of_normDerivQuot_ne_zero {p k : ℕ} {f : ℂ → ℂ}
    (hf : IsPNormalizedAnalytic p f) (hk : k ≤ p) {z : ℂ} (hz0 : z ≠ 0)
    (hq : normDerivQuot p k f z ≠ 0) : iteratedDeriv (p - k) f z ≠ 0 := by
  obtain ⟨_, _, hfac, _⟩ := hf.normDerivQuot_spec hk
  rw [hfac z]
  exact mul_ne_zero
    (mul_ne_zero
      (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (pow_ne_zero k hz0))
    hq

/-! ### First-step argument bound and its corollaries -/

section FirstStepAndCorollaries

/-- If `f ∈ IsPNormalizedAnalytic p` and `|Complex.arg (iteratedDeriv p f z)| < (π / 2) * (α₁ +
(2 / π) * arctan α₁)` on `Metric.ball 0 1` for `0 < α₁ ≤ 1`, then the normalized quotient
`normDerivQuot p 1 f` is nonvanishing and satisfies `|Complex.arg (normDerivQuot p 1 f z)| <
α₁ * π / 2` throughout `Metric.ball 0 1`. -/
theorem theorem_t1_normDerivQuot {p : ℕ} {f : ℂ → ℂ} {α₁ : ℝ}
    (hf : IsPNormalizedAnalytic p f) (hα₁0 : 0 < α₁) (hα₁1 : α₁ ≤ 1)
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv p f z)| <
        (Real.pi / 2) * (α₁ + (2 / Real.pi) * Real.arctan α₁)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      normDerivQuot p 1 f z ≠ 0 ∧
        |Complex.arg (normDerivQuot p 1 f z)| < α₁ * Real.pi / 2 := by
  obtain ⟨hq_diff, hq0, _, _⟩ := hf.normDerivQuot_spec hf.one_le
  refine differential_arg_bound_step le_rfl hq_diff hq0 hα₁0 hα₁1 fun z hz ↦ ?_
  have hid := hf.normDerivQuot_succ_identity le_rfl hf.one_le z hz
  rw [Nat.sub_self] at hid
  rw [hid, Nat.cast_one, one_mul, Nat.cast_one, div_one, arg_normDerivQuot_zero hf z]
  exact harg z hz

/-- If `f ∈ IsPNormalizedAnalytic p` and `|Complex.arg (iteratedDeriv p f z)| < (π / 2) * (α₁ +
(2 / π) * arctan α₁)` on `Metric.ball 0 1` for `0 < α₁ ≤ 1`, then for every nonzero
`z ∈ Metric.ball 0 1`, `iteratedDeriv (p - 1) f z ≠ 0` and
`|Complex.arg (iteratedDeriv (p - 1) f z / z)| < α₁ * π / 2`. -/
theorem theorem_t1 {p : ℕ} {f : ℂ → ℂ} {α₁ : ℝ}
    (hf : IsPNormalizedAnalytic p f) (hα₁0 : 0 < α₁) (hα₁1 : α₁ ≤ 1)
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv p f z)| <
        (Real.pi / 2) * (α₁ + (2 / Real.pi) * Real.arctan α₁)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (p - 1) f z ≠ 0 ∧
        |Complex.arg (iteratedDeriv (p - 1) f z / z)| < α₁ * Real.pi / 2 := by
  intro z hz hz0
  obtain ⟨hq_ne, hq_arg⟩ := theorem_t1_normDerivQuot hf hα₁0 hα₁1 harg z hz
  refine ⟨iteratedDeriv_ne_zero_of_normDerivQuot_ne_zero hf hf.one_le hz0 hq_ne, ?_⟩
  have harg_eq := arg_normDerivQuot_eq_arg_div_pow hf hf.one_le hz0
  rw [pow_one] at harg_eq
  rwa [← harg_eq]

/-- If `f ∈ IsPNormalizedAnalytic p` satisfies `|Complex.arg (iteratedDeriv p f z)| < 3 * π / 4`
on `Metric.ball 0 1`, then on the punctured unit disc `iteratedDeriv (p - 1) f z / z` has
principal argument in `(-π / 2, π / 2)`, all quotients `iteratedDeriv (p - k - 1) f z / z ^ (k + 1)`
for `k < p` have positive real part, and `f` is `p`-valent whenever `2 ≤ p`. -/
theorem corollary_c1 {p : ℕ} {f : ℂ → ℂ} (hf : IsPNormalizedAnalytic p f)
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv p f z)| < 3 * Real.pi / 4) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (p - 1) f z ≠ 0 ∧
        |Complex.arg (iteratedDeriv (p - 1) f z / z)| < Real.pi / 2) ∧
    (∀ k < p, ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      0 < (iteratedDeriv (p - k - 1) f z / z ^ (k + 1)).re) ∧
    (2 ≤ p → IsPValent p f) := by
  have hbound : (Real.pi / 2) * (1 + (2 / Real.pi) * Real.arctan 1) = 3 * Real.pi / 4 := by
    rw [Real.arctan_one]
    field_simp [Real.pi_pos.ne']
    ring
  have hpart1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (p - 1) f z ≠ 0 ∧
        |Complex.arg (iteratedDeriv (p - 1) f z / z)| < Real.pi / 2 := by
    intro z hz hz0
    simpa [one_mul] using theorem_t1 hf one_pos le_rfl (fun w hw ↦ hbound.symm ▸ harg w hw) z hz hz0
  have hre1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (iteratedDeriv (p - 1) f z / z).re := by
    intro z hz hz0
    obtain ⟨hne, hlt⟩ := hpart1 z hz hz0
    exact (abs_arg_lt_pi_div_two_iff_re_pos (div_ne_zero hne hz0)).mp hlt
  have hpart2 : ∀ k < p, ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      0 < (iteratedDeriv (p - k - 1) f z / z ^ (k + 1)).re :=
    re_iteratedDeriv_div_pow_pos_of_re_div_pos hf hre1
  refine ⟨hpart1, hpart2, fun hp2 ↦ nunokawa_tsukuba_thm8 hf fun z hz hz0 ↦ ?_⟩
  have hpos := hpart2 (p - 2) (by omega) z hz hz0
  rwa [show p - (p - 2) - 1 = 1 by omega, iteratedDeriv_one, show p - 2 + 1 = p - 1 by omega]
    at hpos

/-- If `f ∈ IsPNormalizedAnalytic p` satisfies
`|Complex.arg (iteratedDeriv p f z)| < (π / 2) * (γ₀ + (2 / π) * arctan γ₀)` on `Metric.ball 0 1`,
where `γ₀` is the unique root of `2 * γ₀ + (2 / π) * arctan γ₀ = 1`, then `f` is `p`-valently
starlike on the unit disc (`IsPStronglyStarlikeOfOrder p 1 f`). -/
theorem corollary_c2 {p : ℕ} {f : ℂ → ℂ} {γ₀ : ℝ}
    (hf : IsPNormalizedAnalytic p f)
    (hγ₀ : 2 * γ₀ + (2 / Real.pi) * Real.arctan γ₀ = 1)
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv p f z)| <
        (Real.pi / 2) * (γ₀ + (2 / Real.pi) * Real.arctan γ₀)) :
    IsPStronglyStarlikeOfOrder p 1 f := by
  have hγ₀_eq : γ₀ = gammaZero := gammaZero_eq_of_eq hγ₀
  subst hγ₀_eq
  have ht1 := theorem_t1 hf gammaZero_pos gammaZero_lt_one.le harg
  obtain ⟨hq0_diff, hq0_0, _, _⟩ := hf.normDerivQuot_spec (Nat.zero_le p)
  have hθ_lt : (Real.pi / 2) * (gammaZero + (2 / Real.pi) * Real.arctan gammaZero) < Real.pi := by
    rw [gammaZero_add_eq]
    nlinarith [Real.pi_pos, gammaZero_pos]
  have hq0_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, normDerivQuot p 0 f z ≠ 0 :=
    ne_zero_of_abs_arg_lt_pi hq0_diff (by rw [hq0_0]; exact one_ne_zero) hθ_lt
      fun z hz ↦ by rw [arg_normDerivQuot_zero hf z]; exact harg z hz
  have hfp_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, iteratedDeriv p f z ≠ 0 := by
    intro z hz
    have h := normDerivQuot_zero_eq hf z
    intro h0
    rw [h0, mul_zero] at h
    exact hq0_ne z hz h
  have hre_top : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      0 < (z * iteratedDeriv p f z / iteratedDeriv (p - 1) f z).re := by
    intro z hz hz0
    obtain ⟨hfp1_ne, harg1⟩ := ht1 z hz hz0
    have hdiv_ne : iteratedDeriv (p - 1) f z / z ≠ 0 := div_ne_zero hfp1_ne hz0
    have hsum_lt : |Complex.arg (iteratedDeriv p f z)| +
        |Complex.arg (iteratedDeriv (p - 1) f z / z)| < Real.pi / 2 := by
      have h1 := harg z hz
      have hspec := gammaZero_spec
      nlinarith [Real.pi_pos]
    have hrat_eq : z * iteratedDeriv p f z / iteratedDeriv (p - 1) f z =
        iteratedDeriv p f z / (iteratedDeriv (p - 1) f z / z) := by
      field_simp [hz0, hfp1_ne]
    have hrat_ne : z * iteratedDeriv p f z / iteratedDeriv (p - 1) f z ≠ 0 :=
      div_ne_zero (mul_ne_zero hz0 (hfp_ne z hz)) hfp1_ne
    have hrat_arg : |Complex.arg (z * iteratedDeriv p f z / iteratedDeriv (p - 1) f z)| <
        Real.pi / 2 := by
      rw [hrat_eq]
      exact (abs_arg_div_le (hfp_ne z hz) hdiv_ne
        (hsum_lt.trans (half_lt_self Real.pi_pos))).trans_lt hsum_lt
    exact (abs_arg_lt_pi_div_two_iff_re_pos hrat_ne).mp hrat_arg
  have hstar_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → f z ≠ 0 ∧ 0 < (jST f z).re := by
    intro z hz hz0
    have h1 := nunokawa_tsukuba_lemma5 hf (fun w hw hw0 ↦ (ht1 w hw hw0).1) hre_top 1 le_rfl
      hf.one_le z hz hz0
    simpa [jST_def] using h1
  have hpval : IsPValent p f := isPValent_of_re_jST_pos hf
    (fun z hz hz0 ↦ (hstar_re z hz hz0).1) (fun z hz hz0 ↦ (hstar_re z hz hz0).2)
  refine ⟨one_pos, le_rfl, hf, hpval, fun z hz hz0 ↦ ?_⟩
  have hjst_re := (hstar_re z hz hz0).2
  have hjst_ne : jST f z ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hjst_re; exact lt_irrefl 0 hjst_re
  exact ⟨(hstar_re z hz hz0).1, hjst_ne, by
    simpa [one_mul] using (abs_arg_lt_pi_div_two_iff_re_pos hjst_ne).mpr hjst_re⟩

end FirstStepAndCorollaries

/-! ### Iterated argument bounds along $\{\alpha_k\}$ -/

section IteratedBounds

/-- Iterated argument bound on normalized derivative quotients: if `f ∈ IsPNormalizedAnalytic p`,
`0 < α 0 ≤ 3 / 2`, `α` satisfies `α k + (2 / π) * arctan (α k / k) = α (k - 1)` for `1 ≤ k ≤ p`,
and `|Complex.arg (iteratedDeriv p f z)| < π * α 0 / 2` on `Metric.ball 0 1`, then for all
`k ≤ p` and `z ∈ Metric.ball 0 1`, `normDerivQuot p k f z ≠ 0` and
`|Complex.arg (normDerivQuot p k f z)| < π * α k / 2`. -/
theorem theorem_t3_normDerivQuot {p : ℕ} {f : ℂ → ℂ} {α : ℕ → ℝ}
    (hf : IsPNormalizedAnalytic p f)
    (hα0_pos : 0 < α 0) (hα0_le : α 0 ≤ 3 / 2)
    (hrec : ∀ k, 1 ≤ k → k ≤ p →
      α k + (2 / Real.pi) * Real.arctan (α k / (k : ℝ)) = α (k - 1))
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv p f z)| < Real.pi * α 0 / 2) :
    ∀ k, k ≤ p → ∀ z ∈ Metric.ball (0 : ℂ) 1,
      normDerivQuot p k f z ≠ 0 ∧
        |Complex.arg (normDerivQuot p k f z)| < Real.pi * α k / 2 := by
  have hα_eq : ∀ k ≤ p, α k = alphaSeq (α 0) k := alphaSeq_eq_of_rec hα0_pos rfl hrec
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨hq0_diff, hq0_0, _, _⟩ := hf.normDerivQuot_spec (Nat.zero_le p)
    have hθ_lt : Real.pi * α 0 / 2 < Real.pi := by nlinarith [Real.pi_pos]
    have hq0_arg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        |Complex.arg (normDerivQuot p 0 f z)| < Real.pi * α 0 / 2 := fun z hz ↦ by
      rw [arg_normDerivQuot_zero hf z]; exact harg z hz
    have hq0_ne := ne_zero_of_abs_arg_lt_pi hq0_diff (by rw [hq0_0]; exact one_ne_zero)
      hθ_lt hq0_arg
    exact fun z hz ↦ ⟨hq0_ne z hz, hq0_arg z hz⟩
  | succ m ih =>
    intro hmp
    have hprev := ih (Nat.le_of_succ_le hmp)
    obtain ⟨hq_diff, hq0, _, _⟩ := hf.normDerivQuot_spec hmp
    have hγ0 : 0 < α (m + 1) := by
      rw [hα_eq (m + 1) hmp]; exact alphaSeq_pos hα0_pos (m + 1)
    have hγ1 : α (m + 1) ≤ 1 := by
      rw [hα_eq (m + 1) hmp]; exact alphaSeq_le_one hα0_pos hα0_le (Nat.succ_pos m)
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hstep := differential_arg_bound_step hm1 hq_diff hq0 hγ0 hγ1 fun z hz ↦ by
      have hid := hf.normDerivQuot_succ_identity hm1 hmp z hz
      rw [Nat.add_sub_cancel] at hid
      rw [hid, ← Complex.ofReal_natCast,
        Complex.arg_real_mul _ (Nat.cast_pos.mpr hm1)]
      have hrec_m := hrec (m + 1) hm1 hmp
      rw [Nat.add_sub_cancel] at hrec_m
      rw [hrec_m]
      linarith [(hprev z hz).2]
    exact fun z hz ↦ ⟨(hstep z hz).1, by simpa [mul_comm] using (hstep z hz).2⟩

/-- Iterated argument bound for `iteratedDeriv (p - k) f z / z ^ k`: under the hypotheses of
`theorem_t3_normDerivQuot`, for all `1 ≤ k ≤ p` and nonzero `z ∈ Metric.ball 0 1`,
`iteratedDeriv (p - k) f z ≠ 0` and
`|Complex.arg (iteratedDeriv (p - k) f z / z ^ k)| < π * α k / 2`. -/
theorem theorem_t3 {p : ℕ} {f : ℂ → ℂ} {α : ℕ → ℝ}
    (hf : IsPNormalizedAnalytic p f)
    (hα0_pos : 0 < α 0) (hα0_le : α 0 ≤ 3 / 2)
    (hrec : ∀ k, 1 ≤ k → k ≤ p →
      α k + (2 / Real.pi) * Real.arctan (α k / (k : ℝ)) = α (k - 1))
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv p f z)| < Real.pi * α 0 / 2) :
    ∀ k, 1 ≤ k → k ≤ p → ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (p - k) f z ≠ 0 ∧
        |Complex.arg (iteratedDeriv (p - k) f z / z ^ k)| < Real.pi * α k / 2 := by
  intro k _ hkp z hz hz0
  obtain ⟨hq_ne, hq_arg⟩ := theorem_t3_normDerivQuot hf hα0_pos hα0_le hrec harg k hkp z hz
  refine ⟨iteratedDeriv_ne_zero_of_normDerivQuot_ne_zero hf hkp hz0 hq_ne, ?_⟩
  rwa [← arg_normDerivQuot_eq_arg_div_pow hf hkp hz0]

end IteratedBounds

/-! ### Logarithmic-derivative argument bounds and $p$-valent strong starlikeness -/

section StrongStarlikeness

/-- Logarithmic-derivative argument bounds and $p$-valent strong starlikeness from the recursive
sequence `α`: for `f ∈ IsPNormalizedAnalytic p`, `0 < α 0 ≤ 3 / 2`, and
`|Complex.arg (iteratedDeriv p f z)| < π * α 0 / 2` on `Metric.ball 0 1`, every ratio
`z * iteratedDeriv (p - s + 1) f z / iteratedDeriv (p - s) f z` (`2 ≤ s ≤ p`) has principal
argument strictly smaller in absolute value than `(π / 2) * (α s + α (s - 1))`; moreover, if
`α σ + α (σ - 1) ≤ 1` for some `2 ≤ σ ≤ p`, then `f` is `p`-valently strongly starlike of order
`α (p - 1) + α p`. -/
theorem theorem_t4 {p : ℕ} {f : ℂ → ℂ} {α : ℕ → ℝ}
    (hf : IsPNormalizedAnalytic p f)
    (hα0_pos : 0 < α 0) (hα0_le : α 0 ≤ 3 / 2)
    (hrec : ∀ k, 1 ≤ k → k ≤ p →
      α k + (2 / Real.pi) * Real.arctan (α k / (k : ℝ)) = α (k - 1))
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv p f z)| < Real.pi * α 0 / 2) :
    (∀ s, 2 ≤ s → s ≤ p → ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (p - s) f z ≠ 0 ∧
        |Complex.arg (z * iteratedDeriv (p - s + 1) f z / iteratedDeriv (p - s) f z)| <
          (Real.pi / 2) * (α s + α (s - 1))) ∧
    ((∃ σ, 2 ≤ σ ∧ σ ≤ p ∧ α σ + α (σ - 1) ≤ 1) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        f z ≠ 0 ∧ |Complex.arg (jST f z)| < Real.pi * (α (p - 1) + α p) / 2) ∧
      α (p - 1) + α p ≤ 1 ∧
      IsPStronglyStarlikeOfOrder p (α (p - 1) + α p) f) := by
  have hα_eq : ∀ k ≤ p, α k = alphaSeq (α 0) k := alphaSeq_eq_of_rec hα0_pos rfl hrec
  have ht3 := theorem_t3 hf hα0_pos hα0_le hrec harg
  have hpart1 : ∀ s, 2 ≤ s → s ≤ p → ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (p - s) f z ≠ 0 ∧
        |Complex.arg (z * iteratedDeriv (p - s + 1) f z / iteratedDeriv (p - s) f z)| <
          (Real.pi / 2) * (α s + α (s - 1)) := by
    intro s hs2 hsp z hz hz0
    obtain ⟨hfs_ne, hfs_arg⟩ := ht3 s (by omega) hsp z hz hz0
    obtain ⟨hfs1_ne, hfs1_arg⟩ := ht3 (s - 1) (by omega) (by omega) z hz hz0
    have hsub_eq : p - (s - 1) = p - s + 1 := by omega
    rw [hsub_eq] at hfs1_ne hfs1_arg
    have hsum_lt2 : α s + α (s - 1) < 2 := by
      rw [hα_eq s hsp, hα_eq (s - 1) (by omega)]
      exact alphaSeq_add_prev_lt_two hα0_pos hα0_le hs2
    set w₁ : ℂ := iteratedDeriv (p - s + 1) f z / z ^ (s - 1)
    set w₂ : ℂ := iteratedDeriv (p - s) f z / z ^ s
    have hw₁_ne : w₁ ≠ 0 := div_ne_zero hfs1_ne (pow_ne_zero (s - 1) hz0)
    have hw₂_ne : w₂ ≠ 0 := div_ne_zero hfs_ne (pow_ne_zero s hz0)
    have hrat_eq : z * iteratedDeriv (p - s + 1) f z / iteratedDeriv (p - s) f z = w₁ / w₂ := by
      dsimp only [w₁, w₂]
      have hz_pow : z ^ s = z * z ^ (s - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
      rw [hz_pow]
      field_simp [hz0, pow_ne_zero (s - 1) hz0, hfs_ne]
    have hsum_lt_pi : |Complex.arg w₁| + |Complex.arg w₂| < Real.pi := by
      nlinarith [Real.pi_pos, hfs_arg, hfs1_arg, hsum_lt2]
    refine ⟨hfs_ne, ?_⟩
    rw [hrat_eq]
    have hle := abs_arg_div_le hw₁_ne hw₂_ne hsum_lt_pi
    linarith [hfs_arg, hfs1_arg]
  refine ⟨hpart1, fun ⟨σ, hσ2, hσp, hσ_le⟩ ↦ ?_⟩
  have hp2 : 2 ≤ p := hσ2.trans hσp
  have hanti := (alphaSeq_strictAnti hα0_pos).antitone
  have hsum_p_le : α (p - 1) + α p ≤ 1 := by
    have h1 : α p ≤ α σ := by
      rw [hα_eq p le_rfl, hα_eq σ (hσp)]
      exact hanti hσp
    have h2 : α (p - 1) ≤ α (σ - 1) := by
      rw [hα_eq (p - 1) (Nat.sub_le p 1), hα_eq (σ - 1) (by omega)]
      exact hanti (by omega)
    linarith
  have hsum_p_pos : 0 < α (p - 1) + α p := by
    rw [hα_eq (p - 1) (Nat.sub_le p 1), hα_eq p le_rfl]
    exact add_pos (alphaSeq_pos hα0_pos (p - 1)) (alphaSeq_pos hα0_pos p)
  have hjst_bound : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      f z ≠ 0 ∧ |Complex.arg (jST f z)| < Real.pi * (α (p - 1) + α p) / 2 := by
    intro z hz hz0
    obtain ⟨hf0_ne, hf0_arg⟩ := hpart1 p hp2 le_rfl z hz hz0
    rw [Nat.sub_self, iteratedDeriv_zero] at hf0_ne
    rw [Nat.sub_self, zero_add, iteratedDeriv_zero, iteratedDeriv_one] at hf0_arg
    refine ⟨hf0_ne, ?_⟩
    rw [jST_def]
    linarith
  have hjst_re_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → 0 < (jST f z).re := by
    intro z hz hz0
    obtain ⟨hf_ne, harg_j⟩ := hjst_bound z hz hz0
    have hderiv_ne : deriv f z ≠ 0 := by
      have h1 := (ht3 (p - 1) (by omega) (Nat.sub_le p 1) z hz hz0).1
      rwa [show p - (p - 1) = 1 by omega, iteratedDeriv_one] at h1
    have hjst_ne : jST f z ≠ 0 := by
      rw [jST_def]; exact div_ne_zero (mul_ne_zero hz0 hderiv_ne) hf_ne
    have harg_half : |Complex.arg (jST f z)| < Real.pi / 2 := by
      nlinarith [Real.pi_pos, harg_j, hsum_p_le]
    exact (abs_arg_lt_pi_div_two_iff_re_pos hjst_ne).mp harg_half
  have hpval : IsPValent p f := isPValent_of_re_jST_pos hf
    (fun z hz hz0 ↦ (hjst_bound z hz hz0).1) hjst_re_pos
  refine ⟨hjst_bound, hsum_p_le, hsum_p_pos, hsum_p_le, hf, hpval, fun z hz hz0 ↦ ?_⟩
  obtain ⟨hf_ne, harg_j⟩ := hjst_bound z hz hz0
  have hjst_ne : jST f z ≠ 0 := fun h0 ↦ by
    have hr := hjst_re_pos z hz hz0
    rw [h0, Complex.zero_re] at hr
    exact lt_irrefl 0 hr
  exact ⟨hf_ne, hjst_ne, by linarith⟩

/-- Extension of the logarithmic-derivative argument bound to the top index `s = 1` under the
additional assumption `α 0 + α 1 < 2`. -/
theorem theorem_t4_remark1 {p : ℕ} {f : ℂ → ℂ} {α : ℕ → ℝ}
    (hf : IsPNormalizedAnalytic p f)
    (hα0_pos : 0 < α 0) (hα0_le : α 0 ≤ 3 / 2)
    (hrec : ∀ k, 1 ≤ k → k ≤ p →
      α k + (2 / Real.pi) * Real.arctan (α k / (k : ℝ)) = α (k - 1))
    (harg : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      |Complex.arg (iteratedDeriv p f z)| < Real.pi * α 0 / 2)
    (hsum1 : α 0 + α 1 < 2) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      iteratedDeriv (p - 1) f z ≠ 0 ∧
        |Complex.arg (z * iteratedDeriv p f z / iteratedDeriv (p - 1) f z)| <
          (Real.pi / 2) * (α 1 + α 0) := by
  intro z hz hz0
  obtain ⟨hq0_ne, _⟩ := theorem_t3_normDerivQuot hf hα0_pos hα0_le hrec harg 0 (Nat.zero_le p) z hz
  obtain ⟨hfp1_ne, hfp1_arg⟩ := theorem_t3 hf hα0_pos hα0_le hrec harg 1 le_rfl hf.one_le z hz hz0
  rw [pow_one] at hfp1_arg
  have hfp_ne : iteratedDeriv p f z ≠ 0 := by
    have h := normDerivQuot_zero_eq hf z
    intro h0; rw [h0, mul_zero] at h; exact hq0_ne h
  have hdiv_ne : iteratedDeriv (p - 1) f z / z ≠ 0 := div_ne_zero hfp1_ne hz0
  have hsum_lt_pi : |Complex.arg (iteratedDeriv p f z)| +
      |Complex.arg (iteratedDeriv (p - 1) f z / z)| < Real.pi := by
    nlinarith [Real.pi_pos, harg z hz, hfp1_arg, hsum1]
  have hrat_eq : z * iteratedDeriv p f z / iteratedDeriv (p - 1) f z =
      iteratedDeriv p f z / (iteratedDeriv (p - 1) f z / z) := by
    field_simp [hz0, hfp1_ne]
  refine ⟨hfp1_ne, ?_⟩
  rw [hrat_eq]
  have hle := abs_arg_div_le hfp_ne hdiv_ne hsum_lt_pi
  linarith [harg z hz, hfp1_arg]

/-- Asymptotic strong-starlikeness threshold: for every `α₀ ∈ (0, 3 / 2]`, there exists `P ≥ 2`
such that for all `p ≥ P`, every `f ∈ IsPNormalizedAnalytic p` satisfying
`|Complex.arg (iteratedDeriv p f z)| < π * α₀ / 2` on `Metric.ball 0 1` belongs to
`IsPStronglyStarlikeOfOrder p (alphaSeq α₀ (p - 1) + alphaSeq α₀ p)`. -/
theorem theorem_t4_remark2 {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 3 / 2) :
    ∃ P : ℕ, 2 ≤ P ∧ ∀ p, P ≤ p → ∀ f : ℂ → ℂ, IsPNormalizedAnalytic p f →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        |Complex.arg (iteratedDeriv p f z)| < Real.pi * α₀ / 2) →
      IsPStronglyStarlikeOfOrder p (alphaSeq α₀ (p - 1) + alphaSeq α₀ p) f := by
  obtain ⟨σ, hσ2, hσ_lt⟩ := exists_sigma_alphaSeq_add_lt_one hα₀_pos hα₀_le
  refine ⟨σ, hσ2, fun p hp f hf harg ↦ ?_⟩
  exact ((theorem_t4 hf (by simpa using hα₀_pos) (by simpa using hα₀_le)
    (fun k hk1 _ ↦ alphaSeq_rec hα₀_pos hk1) (by simpa using harg)).2
    ⟨σ, hσ2, hp, (hσ_lt σ le_rfl).le⟩).2.2

end StrongStarlikeness

/-! ### Joint non-vacuity witness on the monomial $z^p$ -/

section Witness

private lemma iteratedDeriv_pow_self :
    ∀ (p : ℕ) (z : ℂ), iteratedDeriv p (fun w : ℂ ↦ w ^ p) z = (p ! : ℂ)
  | 0, _ => by simp
  | p + 1, z => by
    have hd : deriv (fun w : ℂ ↦ w ^ (p + 1)) = fun w : ℂ ↦ ((p + 1 : ℕ) : ℂ) * w ^ p := by
      ext w; simp
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, iteratedDeriv_pow_self p z,
      Nat.factorial_succ]
    push_cast
    ring

/-- Intended-domain joint non-vacuity witness: for every `p ≥ 2`, the monomial
`fun z : ℂ ↦ z ^ p` satisfies the hypotheses of `theorem_t1`, `corollary_c1`, `corollary_c2`,
`theorem_t3`, and `theorem_t4` (with `α = alphaSeq (1 / 4)` and `σ = 2`). -/
theorem mainResults_witness_pow {p : ℕ} (hp : 2 ≤ p) :
    let f : ℂ → ℂ := fun z ↦ z ^ p
    let α : ℕ → ℝ := alphaSeq (1 / 4)
    IsPNormalizedAnalytic p f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        |Complex.arg (iteratedDeriv p f z)| <
          (Real.pi / 2) * ((1 : ℝ) + (2 / Real.pi) * Real.arctan 1)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        |Complex.arg (iteratedDeriv p f z)| < 3 * Real.pi / 4) ∧
      (2 * gammaZero + (2 / Real.pi) * Real.arctan gammaZero = 1 ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          |Complex.arg (iteratedDeriv p f z)| <
            (Real.pi / 2) * (gammaZero + (2 / Real.pi) * Real.arctan gammaZero)) ∧
      (0 < α 0 ∧ α 0 ≤ 3 / 2 ∧
        (∀ k, 1 ≤ k → k ≤ p →
          α k + (2 / Real.pi) * Real.arctan (α k / (k : ℝ)) = α (k - 1)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          |Complex.arg (iteratedDeriv p f z)| < Real.pi * α 0 / 2) ∧
        (2 ≤ p ∧ α 2 + α 1 ≤ 1)) := by
  dsimp only
  have harg0 : ∀ z : ℂ, |Complex.arg (iteratedDeriv p (fun w : ℂ ↦ w ^ p) z)| = 0 := fun z ↦ by
    rw [iteratedDeriv_pow_self p z, ← Complex.ofReal_natCast,
      Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _), abs_zero]
  have hα0_pos : (0 : ℝ) < alphaSeq (1 / 4) 0 := by rw [alphaSeq_zero]; norm_num
  have hα0_le : alphaSeq (1 / 4) 0 ≤ 3 / 2 := by rw [alphaSeq_zero]; norm_num
  have hanti := alphaSeq_strictAnti (by norm_num : (0 : ℝ) < 1 / 4)
  have hα1_lt : alphaSeq (1 / 4) 1 < 1 / 4 := by simpa using hanti (by omega : 0 < 1)
  have hα2_lt : alphaSeq (1 / 4) 2 < 1 / 4 := by simpa using hanti (by omega : 0 < 2)
  refine ⟨isPNormalizedAnalytic_pow (by omega),
    fun z _ ↦ by rw [harg0 z, Real.arctan_one]; positivity [Real.pi_pos],
    fun z _ ↦ by rw [harg0 z]; positivity [Real.pi_pos],
    ⟨gammaZero_spec, fun z _ ↦ by
      rw [harg0 z, gammaZero_add_eq]
      exact mul_pos (half_pos Real.pi_pos) (sub_pos.mpr gammaZero_lt_one)⟩,
    ⟨hα0_pos, hα0_le, fun k hk1 _ ↦ alphaSeq_rec (by norm_num) hk1,
      fun z _ ↦ by rw [harg0 z, alphaSeq_zero]; positivity [Real.pi_pos],
      ⟨hp, by linarith⟩⟩⟩

end Witness

end Papers.arxiv_2605_18590
