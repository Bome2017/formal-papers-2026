module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a conjecture of
   Goldmakher", arXiv:2605.29111, https://arxiv.org/abs/2605.29111. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29111.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Counterexample Function Construction and Pointwise Phase Inequality

Explicit construction of the unimodular completely multiplicative function $f_{\xi, \delta}$ from
Section 2 of Alexander P. Mangerel, *"On a conjecture of Goldmakher"* (`arXiv:2605.29111`),
together with its unimodularity, $1$-boundedness, and pointwise phase inequality:

* `Papers.arxiv_2605_29111.unimodularSign`: the $\{\pm 1\}$-valued sign function ensuring unit
  modulus at every prime.
* `Papers.arxiv_2605_29111.counterRealPart`, `Papers.arxiv_2605_29111.counterImagPart`,
  `Papers.arxiv_2605_29111.counterPrimeVal`, and `Papers.arxiv_2605_29111.counterFunc`: the
  real part $R_{\xi, \delta}(p)$, imaginary part $I_{\xi, \delta}(p)$, prime value
  $f_{\xi, \delta}(p) = R_{\xi, \delta}(p) + i I_{\xi, \delta}(p)$, and completely multiplicative
  extension $f_{\xi, \delta}$.
* `Papers.arxiv_2605_29111.abs_counterRealPart_le_one`,
  `Papers.arxiv_2605_29111.norm_counterPrimeVal_eq_one`, and
  `Papers.arxiv_2605_29111.isOneBoundedCompMult_counterFunc`: verification that
  $|R_{\xi, \delta}(p)| \le 1$, $\|f_{\xi, \delta}(p)\| = 1$, and $f_{\xi, \delta} \in \mathcal{F}$
  for $\delta \in (0, 1/2)$.
* `Papers.arxiv_2605_29111.re_one_sub_cpow_mul_one_add_counterPrimeVal_nonpos` and
  `Papers.arxiv_2605_29111.re_one_sub_cpow_mul_one_add_counterPrimeVal_eq_zero_iff`: proof that
  $\mathrm{Re}((1 - p^{-i\xi})(1 + f_{\xi, \delta}(p))) \le 0$ for every prime $p$, with equality
  if and only if $\cos(\xi \log p) \in \{0, 1\} \cup [-1, -1/(1 + \delta)]$.

## Main declarations

* `Papers.arxiv_2605_29111.unimodularSign`, `Papers.arxiv_2605_29111.unimodularSign_sq`,
  `Papers.arxiv_2605_29111.unimodularSign_mul_eq_abs`
* `Papers.arxiv_2605_29111.counterRealPart`, `Papers.arxiv_2605_29111.counterImagPart`,
  `Papers.arxiv_2605_29111.counterPrimeVal`, `Papers.arxiv_2605_29111.counterFunc`
* `Papers.arxiv_2605_29111.abs_counterRealPart_le_one`,
  `Papers.arxiv_2605_29111.norm_counterPrimeVal_eq_one`,
  `Papers.arxiv_2605_29111.isOneBoundedCompMult_counterFunc`
* `Papers.arxiv_2605_29111.re_one_sub_cpow_mul_one_add_counterPrimeVal_nonpos`,
  `Papers.arxiv_2605_29111.re_one_sub_cpow_mul_one_add_counterPrimeVal_eq_zero_iff`

## Source correspondence

Corresponds to Section 2 of `GoldConjV3.tex`:
* `eq:fDef`: `Papers.arxiv_2605_29111.counterRealPart`,
  `Papers.arxiv_2605_29111.counterImagPart`, `Papers.arxiv_2605_29111.counterPrimeVal`,
  `Papers.arxiv_2605_29111.counterFunc`
* `prop:consf`(1): `Papers.arxiv_2605_29111.norm_counterPrimeVal_eq_one`,
  `Papers.arxiv_2605_29111.isOneBoundedCompMult_counterFunc`
* `prop:consf`(2): `Papers.arxiv_2605_29111.re_one_sub_cpow_mul_one_add_counterPrimeVal_nonpos`,
  `Papers.arxiv_2605_29111.re_one_sub_cpow_mul_one_add_counterPrimeVal_eq_zero_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_29111

/-! ### Unimodular Sign and Counterexample Construction -/

/-- Unimodular sign function taking value `1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
noncomputable def unimodularSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Definitional unfolding of `unimodularSign`. -/
theorem unimodularSign_def (x : ℝ) : unimodularSign x = if 0 ≤ x then 1 else -1 :=
  rfl

/-- The square of `unimodularSign x` is identically `1`. -/
@[simp]
theorem unimodularSign_sq (x : ℝ) : unimodularSign x ^ 2 = 1 := by
  rw [unimodularSign_def]
  split_ifs <;> norm_num

/-- Multiplying `unimodularSign x` by `x` yields `|x|`. -/
theorem unimodularSign_mul_eq_abs (x : ℝ) : unimodularSign x * x = |x| := by
  rw [unimodularSign_def]
  split_ifs with hx
  · rw [one_mul, abs_of_nonneg hx]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hx)]

/-- Real part $R_{\xi, \delta}(p)$ of the counterexample function at $p$. -/
noncomputable def counterRealPart (ξ δ : ℝ) (p : ℕ) : ℝ :=
  let γ := Real.cos (ξ * Real.log (p : ℝ))
  if 0 ≤ γ then (1 - δ) * γ
  else if -1 / (1 + δ) < γ then (1 + δ) * γ
  else γ

/-- Definitional unfolding of `counterRealPart`. -/
theorem counterRealPart_def (ξ δ : ℝ) (p : ℕ) :
    counterRealPart ξ δ p =
      let γ := Real.cos (ξ * Real.log (p : ℝ))
      if 0 ≤ γ then (1 - δ) * γ
      else if -1 / (1 + δ) < γ then (1 + δ) * γ
      else γ :=
  rfl

/-- Imaginary part $I_{\xi, \delta}(p)$ of the counterexample function at $p$. -/
noncomputable def counterImagPart (ξ δ : ℝ) (p : ℕ) : ℝ :=
  unimodularSign (Real.sin (ξ * Real.log (p : ℝ))) *
    Real.sqrt (1 - counterRealPart ξ δ p ^ 2)

/-- Definitional unfolding of `counterImagPart`. -/
theorem counterImagPart_def (ξ δ : ℝ) (p : ℕ) :
    counterImagPart ξ δ p =
      unimodularSign (Real.sin (ξ * Real.log (p : ℝ))) *
        Real.sqrt (1 - counterRealPart ξ δ p ^ 2) :=
  rfl

/-- Complex value $f_{\xi, \delta}(p) = R_{\xi, \delta}(p) + i I_{\xi, \delta}(p)$ at $p$. -/
noncomputable def counterPrimeVal (ξ δ : ℝ) (p : ℕ) : ℂ :=
  ⟨counterRealPart ξ δ p, counterImagPart ξ δ p⟩

/-- Definitional unfolding of `counterPrimeVal`. -/
theorem counterPrimeVal_def (ξ δ : ℝ) (p : ℕ) :
    counterPrimeVal ξ δ p = ⟨counterRealPart ξ δ p, counterImagPart ξ δ p⟩ :=
  rfl

/-- Real part of `counterPrimeVal ξ δ p`. -/
@[simp]
theorem counterPrimeVal_re (ξ δ : ℝ) (p : ℕ) :
    (counterPrimeVal ξ δ p).re = counterRealPart ξ δ p :=
  rfl

/-- Imaginary part of `counterPrimeVal ξ δ p`. -/
@[simp]
theorem counterPrimeVal_im (ξ δ : ℝ) (p : ℕ) :
    (counterPrimeVal ξ δ p).im = counterImagPart ξ δ p :=
  rfl

/-- The completely multiplicative counterexample function $f_{\xi, \delta}$ defined on primes by
$f_{\xi, \delta}(p) = R_{\xi, \delta}(p) + i I_{\xi, \delta}(p)$. -/
noncomputable def counterFunc (ξ δ : ℝ) : ArithmeticFunction ℂ :=
  ofPrimes (counterPrimeVal ξ δ)

/-- Definitional unfolding of `counterFunc`. -/
theorem counterFunc_def (ξ δ : ℝ) :
    counterFunc ξ δ = ofPrimes (counterPrimeVal ξ δ) :=
  rfl

/-- At `1`, `counterFunc ξ δ` evaluates to `1`. -/
theorem counterFunc_one (ξ δ : ℝ) : counterFunc ξ δ 1 = 1 :=
  ofPrimes_one (counterPrimeVal ξ δ)

/-- At every prime `p`, `counterFunc ξ δ p` equals `counterPrimeVal ξ δ p`. -/
theorem counterFunc_prime (ξ δ : ℝ) {p : ℕ} (hp : p.Prime) :
    counterFunc ξ δ p = counterPrimeVal ξ δ p :=
  ofPrimes_prime (counterPrimeVal ξ δ) hp

/-! ### Unimodularity and Pointwise Phase Inequality -/

/-- For $\delta \in (0, 1/2)$, the real part $R_{\xi, \delta}(p)$ satisfies
$|R_{\xi, \delta}(p)| \le 1$. -/
theorem abs_counterRealPart_le_one (ξ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (p : ℕ) : |counterRealPart ξ δ p| ≤ 1 := by
  have hδ0 : 0 < δ := hδ.1
  have hδ12 : δ < 1 / 2 := hδ.2
  have h1δ_pos : 0 < 1 + δ := by linarith
  set γ := Real.cos (ξ * Real.log (p : ℝ))
  have hγ_ge : -1 ≤ γ := Real.neg_one_le_cos _
  have hγ_le : γ ≤ 1 := Real.cos_le_one _
  rw [counterRealPart_def]
  dsimp only
  split_ifs with h1 h2
  · have hnonneg : 0 ≤ (1 - δ) * γ := mul_nonneg (by linarith) h1
    rw [abs_of_nonneg hnonneg]
    nlinarith
  · have hlt : -1 < (1 + δ) * γ := by
      rw [neg_div, neg_lt, lt_div_iff₀ h1δ_pos] at h2
      linarith
    have hneg : (1 + δ) * γ < 0 := by nlinarith
    rw [abs_of_neg hneg]
    linarith
  · exact abs_le.mpr ⟨hγ_ge, hγ_le⟩

/-- For $\delta \in (0, 1/2)$, the prime value $f_{\xi, \delta}(p)$ has unit norm. -/
theorem norm_counterPrimeVal_eq_one (ξ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (p : ℕ) : ‖counterPrimeVal ξ δ p‖ = 1 := by
  have hR : |counterRealPart ξ δ p| ≤ 1 := abs_counterRealPart_le_one ξ hδ p
  have hR_ge : -1 ≤ counterRealPart ξ δ p := (abs_le.mp hR).1
  have hR_le : counterRealPart ξ δ p ≤ 1 := (abs_le.mp hR).2
  have h1R2 : 0 ≤ 1 - counterRealPart ξ δ p ^ 2 := by nlinarith
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [counterPrimeVal_re, counterPrimeVal_im]
  have him_sq : counterImagPart ξ δ p ^ 2 = 1 - counterRealPart ξ δ p ^ 2 := by
    rw [counterImagPart_def, mul_pow, unimodularSign_sq, one_mul, Real.sq_sqrt h1R2]
  rw [him_sq, add_sub_cancel, Real.sqrt_one]

/-- For $\delta \in (0, 1/2)$, `counterFunc ξ δ` is a $1$-bounded completely multiplicative
function. -/
theorem isOneBoundedCompMult_counterFunc (ξ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    IsOneBoundedCompMult (counterFunc ξ δ) :=
  isOneBoundedCompMult_ofPrimes fun p _ ↦ (norm_counterPrimeVal_eq_one ξ hδ p).le

/-- Expansion of $\mathrm{Re}((1 - p^{-i\xi})(1 + f_{\xi, \delta}(p)))$ at a prime $p$. -/
private lemma re_one_sub_cpow_mul_one_add_counterPrimeVal_eq (ξ δ : ℝ) {p : ℕ}
    (hp : p.Prime) :
    ((1 - (p : ℂ) ^ (-(Complex.I * ξ))) * (1 + counterFunc ξ δ p)).re =
      (1 - Real.cos (ξ * Real.log (p : ℝ))) * (1 + counterRealPart ξ δ p) -
        counterImagPart ξ δ p * Real.sin (ξ * Real.log (p : ℝ)) := by
  rw [counterFunc_prime ξ δ hp]
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcpow : (p : ℂ) ^ (-(Complex.I * (ξ : ℂ))) =
      (Real.cos (ξ * Real.log (p : ℝ)) : ℂ) -
        (Real.sin (ξ * Real.log (p : ℝ)) : ℂ) * Complex.I := by
    rw [Complex.cpow_def_of_ne_zero hp_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg p)]
    have hexp : ((Real.log (p : ℝ) : ℂ) * -(Complex.I * (ξ : ℂ))) =
        ((-(ξ * Real.log (p : ℝ)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hcpow]
  simp only [counterPrimeVal_def, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Nonnegativity and squared-difference identity for the two terms in
$\mathrm{Re}((1 - p^{-i\xi})(1 + f_{\xi, \delta}(p)))$. -/
private lemma counter_prod_nonneg_and_sq_diff (ξ : ℝ) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (p : ℕ) :
    let γ := Real.cos (ξ * Real.log (p : ℝ))
    let R := counterRealPart ξ δ p
    let A := (1 - γ) * (1 + R)
    let B := counterImagPart ξ δ p * Real.sin (ξ * Real.log (p : ℝ))
    0 ≤ A ∧ 0 ≤ B ∧ B ^ 2 - A ^ 2 = 2 * (1 - γ) * (1 + R) * (γ - R) ∧ 0 ≤ γ - R := by
  intro γ R A B
  have hδ0 : 0 < δ := hδ.1
  have hγ_ge : -1 ≤ γ := Real.neg_one_le_cos _
  have hγ_le : γ ≤ 1 := Real.cos_le_one _
  have hR_abs : |R| ≤ 1 := abs_counterRealPart_le_one ξ hδ p
  have hR_ge : -1 ≤ R := (abs_le.mp hR_abs).1
  have hR_le : R ≤ 1 := (abs_le.mp hR_abs).2
  have h1R2 : 0 ≤ 1 - R ^ 2 := by nlinarith
  have hA : 0 ≤ A := mul_nonneg (by linarith) (by linarith)
  set σ := Real.sin (ξ * Real.log (p : ℝ))
  have hB_eq : B = |σ| * Real.sqrt (1 - R ^ 2) := by
    dsimp only [B]
    rw [counterImagPart_def]
    calc
      unimodularSign σ * Real.sqrt (1 - R ^ 2) * σ
        = (unimodularSign σ * σ) * Real.sqrt (1 - R ^ 2) := by ring
      _ = |σ| * Real.sqrt (1 - R ^ 2) := by rw [unimodularSign_mul_eq_abs]
  have hB : 0 ≤ B := by
    rw [hB_eq]
    positivity
  have hB_sq : B ^ 2 = (1 - R ^ 2) * (1 - γ ^ 2) := by
    rw [hB_eq, mul_pow, sq_abs, Real.sq_sqrt h1R2, Real.sin_sq]
    ring
  have hdiff : B ^ 2 - A ^ 2 = 2 * (1 - γ) * (1 + R) * (γ - R) := by
    rw [hB_sq]
    dsimp only [A]
    ring
  have hγR : 0 ≤ γ - R := by
    dsimp only [R]
    rw [counterRealPart_def]
    dsimp only
    split_ifs with h1 h2
    · nlinarith
    · have hγ_neg : γ < 0 := lt_of_not_ge h1
      nlinarith
    · linarith
  exact ⟨hA, hB, hdiff, hγR⟩

/-- For $\delta \in (0, 1/2)$, $\xi \in \mathbb{R}$, and any prime $p$,
$\mathrm{Re}((1 - p^{-i\xi})(1 + f_{\xi, \delta}(p))) \le 0$. -/
theorem re_one_sub_cpow_mul_one_add_counterPrimeVal_nonpos
    (ξ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {p : ℕ} (hp : p.Prime) :
    ((1 - (p : ℂ) ^ (-(Complex.I * ξ))) * (1 + counterFunc ξ δ p)).re ≤ 0 := by
  rw [re_one_sub_cpow_mul_one_add_counterPrimeVal_eq ξ δ hp]
  set γ := Real.cos (ξ * Real.log (p : ℝ))
  set R := counterRealPart ξ δ p
  obtain ⟨hA, hB, hdiff, hγR⟩ := counter_prod_nonneg_and_sq_diff ξ hδ p
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr (Real.cos_le_one _)
  have h1R : 0 ≤ 1 + R := by linarith [(abs_le.mp (abs_counterRealPart_le_one ξ hδ p)).1]
  have hprod_nn : 0 ≤ 2 * (1 - γ) * (1 + R) * (γ - R) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1γ) h1R) hγR
  have hAB : (1 - γ) * (1 + R) ≤ counterImagPart ξ δ p * Real.sin (ξ * Real.log (p : ℝ)) := by
    nlinarith
  linarith

/-- For $\delta \in (0, 1/2)$, $\xi \in \mathbb{R}$, and any prime $p$, equality
$\mathrm{Re}((1 - p^{-i\xi})(1 + f_{\xi, \delta}(p))) = 0$ holds if and only if
$\cos(\xi \log p) \in \{0, 1\} \cup [-1, -1/(1 + \delta)]$. -/
theorem re_one_sub_cpow_mul_one_add_counterPrimeVal_eq_zero_iff
    (ξ : ℝ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) {p : ℕ} (hp : p.Prime) :
    ((1 - (p : ℂ) ^ (-(Complex.I * ξ))) * (1 + counterFunc ξ δ p)).re = 0 ↔
      Real.cos (ξ * Real.log (p : ℝ)) = 0 ∨ Real.cos (ξ * Real.log (p : ℝ)) = 1 ∨
        Real.cos (ξ * Real.log (p : ℝ)) ∈ Set.Icc (-1 : ℝ) (-1 / (1 + δ)) := by
  rw [re_one_sub_cpow_mul_one_add_counterPrimeVal_eq ξ δ hp]
  obtain ⟨hA, hB, hdiff, _⟩ := counter_prod_nonneg_and_sq_diff ξ hδ p
  have hδ0 : 0 < δ := hδ.1
  have hδ12 : δ < 1 / 2 := hδ.2
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hγ_ge : -1 ≤ Real.cos (ξ * Real.log (p : ℝ)) := Real.neg_one_le_cos _
  have h_eq_prod :
      (1 - Real.cos (ξ * Real.log (p : ℝ))) * (1 + counterRealPart ξ δ p) -
          counterImagPart ξ δ p * Real.sin (ξ * Real.log (p : ℝ)) = 0 ↔
        2 * (1 - Real.cos (ξ * Real.log (p : ℝ))) * (1 + counterRealPart ξ δ p) *
          (Real.cos (ξ * Real.log (p : ℝ)) - counterRealPart ξ δ p) = 0 := by
    constructor
    · intro h
      have hAB :
          counterImagPart ξ δ p * Real.sin (ξ * Real.log (p : ℝ)) =
            (1 - Real.cos (ξ * Real.log (p : ℝ))) * (1 + counterRealPart ξ δ p) := by
        linarith
      rw [← hdiff, hAB, sub_self]
    · intro h
      rw [h] at hdiff
      nlinarith
  rw [h_eq_prod, counterRealPart_def]
  dsimp only
  generalize Real.cos (ξ * Real.log (p : ℝ)) = γ at hγ_ge ⊢
  split_ifs with h1 h2
  · have hpos : 0 < 1 + (1 - δ) * γ := by
      have hmul : 0 ≤ (1 - δ) * γ := mul_nonneg (by linarith) h1
      linarith
    have hneg_lt : -1 / (1 + δ) < 0 := by
      rw [neg_div, neg_lt_zero]
      positivity
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl (by linarith))
      · linarith
      · left
        have hmul : δ * γ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hδ0.ne'
    · rintro (rfl | rfl | ⟨_, hle⟩)
      · right; ring
      · left; left; ring
      · linarith
  · have hγ_neg : γ < 0 := lt_of_not_ge h1
    have hlt : -1 < (1 + δ) * γ := by
      rw [neg_div, neg_lt, lt_div_iff₀ h1δ_pos] at h2
      linarith
    have hne0 : 2 * (1 - γ) * (1 + (1 + δ) * γ) * (γ - (1 + δ) * γ) ≠ 0 := by
      have h1_pos : 0 < 1 - γ := by linarith
      have h2_pos : 0 < 1 + (1 + δ) * γ := by linarith
      have h3_pos : 0 < γ - (1 + δ) * γ := by nlinarith
      positivity
    refine ⟨fun h ↦ False.elim (hne0 h), ?_⟩
    rintro (rfl | rfl | ⟨_, hle⟩)
    · exact False.elim (hγ_neg.false)
    · linarith
    · linarith
  · have hle : γ ≤ -1 / (1 + δ) := le_of_not_gt h2
    simp only [sub_self, mul_zero, true_iff]
    exact Or.inr (Or.inr ⟨hγ_ge, hle⟩)

end Papers.arxiv_2605_29111
