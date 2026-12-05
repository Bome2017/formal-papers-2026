module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał Cieszyński, "Nonexistence of universal Fourier summation formulas for the degree below the
Hölder threshold α=1/3", arXiv:2607.23598 (arXiv:2607.23598v1), https://arxiv.org/abs/2607.23598.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2607.23598/README.md. -/

public import Papers.arxiv_2607_23598.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Degree-Zero Blaschke Quotient Test Maps

Construction and quantitative Fourier-response estimates for the degree-zero Blaschke quotient
test maps of Michał Cieszyński, *Nonexistence of universal Fourier summation formulas for the
degree below the Hölder threshold $\alpha = 1/3$* (`main.tex`,
`arXiv:2607.23598v1`), Section 3, Lemma 3.1 (`\label{lem:test-map}`).

## Main declarations

* `Papers.«arxiv-2607.23598».oddFreqSup`: weighted odd-frequency seminorm
  $A(m) = \sup_{n \ge 1} |m_n| / n^{3\alpha}$.
* `Papers.«arxiv-2607.23598».blaschkeFactor`, `Papers.«arxiv-2607.23598».blaschkeQuotient`,
  `Papers.«arxiv-2607.23598».blaschkeRho`: Blaschke factors $B_a(z) = (z - a) / (1 - a z)$,
  degree-zero quotients $h_{a,b} = B_a / B_b$, and hyperbolic parameter $\rho = (a - b) / (1 - ab)$.
* `Papers.«arxiv-2607.23598».fourierCoeff_blaschkeQuotient_pos`,
  `Papers.«arxiv-2607.23598».fourierCoeff_blaschkeQuotient_neg`: exact Laurent / Fourier
  coefficients of $h_{a,b}$ on the unit circle.
* `Papers.«arxiv-2607.23598».blaschkeTestFun`,
  `Papers.«arxiv-2607.23598».blaschkeCircleHolder`: power-dilated test map $H(z) = h_{a,b}(z^K)$ in
  `CircleHolder α` with smooth lift and winding degree zero.
* `Papers.«arxiv-2607.23598».exists_circleHolder_testMap`: Lemma 3.1 (`\label{lem:test-map}`),
  producing smooth degree-zero maps $H$ close to $1$ in $C^{0,\alpha}(\mathbb{S}^1; \mathbb{S}^1)$
  with quadratic Fourier response $\ge c \eta^3 A(m)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.23598v1`), Section 3:
* Frequency selection (`\eqref{eq:choose-K}`--`\eqref{eq:subsequence-bound}`):
  `oddFreqSup`, `exists_pos_nat_mul_rpow_le_norm`.
* Blaschke quotient Fourier coefficients (`\eqref{eq:positive-coefficients}`--
  `\eqref{eq:negative-coefficients}`):
  `fourierCoeff_blaschkeQuotient_pos`, `fourierCoeff_blaschkeQuotient_neg`.
* Exact quadratic response and decay (`\eqref{eq:exact-response}`--`\eqref{eq:S-decay}`):
  `tsum_mul_norm_fourierCoeff_sq_blaschkeTestFun`, `norm_seqSeries_le`.
* Uniform and derivative bounds (`\eqref{eq:k-rho-uniform}`--`\eqref{eq:h-rho-estimate}`):
  `norm_blaschkeK_sub_one_le`, `norm_deriv_blaschkeK_le`, `norm_deriv_blaschkeFactor_exp_le`,
  `dist_blaschkeCircleHolder_one_le`.
* Main quantitative lemma (`\label{lem:test-map}`, `\eqref{eq:H-degree}`--`\eqref{eq:H-response}`):
  `exists_circleHolder_testMap`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_23598

open AddCircle Filter MeasureTheory Metric Set TauCeti.HolderSpace Topology
open scoped ComplexConjugate NNReal

/-! ### 1. Odd-Frequency Seminorm `oddFreqSup` -/

section OddFreqSup

/-- Weighted supremum seminorm $A(m) = \sup_{n \ge 1} \|m_n\| / n^{3\alpha}$ on odd sequences. -/
@[expose] def oddFreqSup (α : ℝ≥0) (m : ℤ → ℂ) : ℝ :=
  ⨆ n : ℕ, ‖m (n + 1 : ℤ)‖ / ((n + 1 : ℝ) ^ (3 * (α : ℝ)))

/-- Definitional unfolding of `oddFreqSup`. -/
theorem oddFreqSup_def (α : ℝ≥0) (m : ℤ → ℂ) :
    oddFreqSup α m = ⨆ n : ℕ, ‖m (n + 1 : ℤ)‖ / ((n + 1 : ℝ) ^ (3 * (α : ℝ))) := rfl

/-- `oddFreqSup α m` is always nonnegative. -/
theorem oddFreqSup_nonneg (α : ℝ≥0) (m : ℤ → ℂ) : 0 ≤ oddFreqSup α m :=
  Real.iSup_nonneg fun n ↦ div_nonneg (norm_nonneg _) (by positivity)

/-- For a bounded sequence `m`, the terms defining `oddFreqSup α m` are bounded above. -/
theorem bddAbove_range_oddFreqTerm {α : ℝ≥0} {m : ℤ → ℂ} {M₀ : ℝ}
    (hm : ∀ n : ℤ, ‖m n‖ ≤ M₀) :
    BddAbove (Set.range fun n : ℕ ↦ ‖m (n + 1 : ℤ)‖ / ((n + 1 : ℝ) ^ (3 * (α : ℝ)))) := by
  refine ⟨M₀, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpow : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (3 * (α : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  calc
    ‖m (n + 1 : ℤ)‖ / ((n + 1 : ℝ) ^ (3 * (α : ℝ))) ≤ ‖m (n + 1 : ℤ)‖ / 1 :=
      div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hpow
    _ = ‖m (n + 1 : ℤ)‖ := div_one _
    _ ≤ M₀ := hm _

/-- Each positive-index term `‖m n‖ / n^{3α}` (`n ≥ 1`) is bounded by `oddFreqSup α m`. -/
theorem div_rpow_le_oddFreqSup {α : ℝ≥0} {m : ℤ → ℂ} {M₀ : ℝ}
    (hm : ∀ n : ℤ, ‖m n‖ ≤ M₀) {n : ℕ} (hn : 1 ≤ n) :
    ‖m (n : ℤ)‖ / ((n : ℝ) ^ (3 * (α : ℝ))) ≤ oddFreqSup α m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa [oddFreqSup_def, Nat.cast_succ] using le_ciSup (bddAbove_range_oddFreqTerm (α := α) hm) k

/-- **Frequency selection (`\eqref{eq:choose-K}`--`\eqref{eq:subsequence-bound}`):** when
`0 < oddFreqSup α m`, there is `K ≥ 1` with `(1/2) A(m) K^{3α} ≤ ‖m K‖`, yielding
`‖m (K * ℓ)‖ ≤ 2 ‖m K‖ ℓ^{3α}` for every `ℓ ≥ 1`. -/
theorem exists_pos_nat_mul_rpow_le_norm {α : ℝ≥0} {m : ℤ → ℂ} {M₀ : ℝ}
    (hm : ∀ n : ℤ, ‖m n‖ ≤ M₀) (hA : 0 < oddFreqSup α m) :
    ∃ K : ℕ, 1 ≤ K ∧
      (1 / 2) * oddFreqSup α m * (K : ℝ) ^ (3 * (α : ℝ)) ≤ ‖m (K : ℤ)‖ ∧
      ∀ ℓ : ℕ, 1 ≤ ℓ → ‖m ((K : ℤ) * (ℓ : ℤ))‖ ≤ 2 * ‖m (K : ℤ)‖ * (ℓ : ℝ) ^ (3 * (α : ℝ)) := by
  have hlt : (1 / 2) * oddFreqSup α m < oddFreqSup α m := by linarith
  obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup hlt
  have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ (3 * (α : ℝ)) := by positivity
  have hk' : (1 / 2) * oddFreqSup α m * (((k + 1 : ℕ) : ℝ) ^ (3 * (α : ℝ))) ≤
      ‖m ((k + 1 : ℕ) : ℤ)‖ := ((lt_div_iff₀ hKpos).mp (by simpa [Nat.cast_succ] using hk)).le
  refine ⟨k + 1, Nat.succ_pos k, hk', fun ℓ hℓ ↦ ?_⟩
  have hsup := div_rpow_le_oddFreqSup (α := α) hm (Nat.mul_pos (Nat.succ_pos k) hℓ)
  have hden_pos : (0 : ℝ) < (((k + 1) * ℓ : ℕ) : ℝ) ^ (3 * (α : ℝ)) := by positivity
  have h1 : ‖m (((k + 1) * ℓ : ℕ) : ℤ)‖ ≤
      oddFreqSup α m * (((k + 1) * ℓ : ℕ) : ℝ) ^ (3 * (α : ℝ)) := (div_le_iff₀ hden_pos).mp hsup
  rw [Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at h1
  have hℓpow : 0 ≤ (ℓ : ℝ) ^ (3 * (α : ℝ)) := by positivity
  calc
    ‖m (((k + 1 : ℕ) : ℤ) * (ℓ : ℤ))‖ ≤
        oddFreqSup α m * (((k + 1 : ℕ) : ℝ) ^ (3 * (α : ℝ))) * ((ℓ : ℝ) ^ (3 * (α : ℝ))) := by
      linarith
    _ ≤ (2 * ‖m ((k + 1 : ℕ) : ℤ)‖) * ((ℓ : ℝ) ^ (3 * (α : ℝ))) := by nlinarith

end OddFreqSup

/-! ### 2. Blaschke Factors, Degree-Zero Quotients, and Fourier Coefficients -/

section BlaschkeAlgebra

/-- Blaschke factor $B_a(z) = (z - a) / (1 - a z)$ for $a \in \mathbb{R}$, $z \in \mathbb{C}$. -/
@[expose] def blaschkeFactor (a : ℝ) (z : ℂ) : ℂ := (z - (a : ℂ)) / (1 - (a : ℂ) * z)

/-- Degree-zero Blaschke quotient $h_{a,b}(z) = B_a(z) / B_b(z)$. -/
@[expose] def blaschkeQuotient (a b : ℝ) (z : ℂ) : ℂ := blaschkeFactor a z / blaschkeFactor b z

/-- Hyperbolic difference parameter $\rho(a, b) = (a - b) / (1 - ab)$. -/
@[expose] def blaschkeRho (a b : ℝ) : ℝ := (a - b) / (1 - a * b)

/-- Auxiliary rational kernel $k_\rho(z) = B_\rho(z) / z$. -/
@[expose] def blaschkeK (ρ : ℝ) (z : ℂ) : ℂ := blaschkeFactor ρ z / z

theorem blaschkeFactor_def (a : ℝ) (z : ℂ) :
    blaschkeFactor a z = (z - (a : ℂ)) / (1 - (a : ℂ) * z) := rfl

theorem blaschkeQuotient_def (a b : ℝ) (z : ℂ) :
    blaschkeQuotient a b z = blaschkeFactor a z / blaschkeFactor b z := rfl

theorem blaschkeRho_def (a b : ℝ) :
    blaschkeRho a b = (a - b) / (1 - a * b) := rfl

theorem blaschkeK_def (ρ : ℝ) (z : ℂ) :
    blaschkeK ρ z = blaschkeFactor ρ z / z := rfl

/-- Lower bound `1 - |a| ≤ ‖1 - a * z‖` for `‖z‖ = 1`. -/
theorem one_sub_abs_le_norm_one_sub_mul {a : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    1 - |a| ≤ ‖1 - (a : ℂ) * z‖ := by
  have h1 : ‖(1 : ℂ)‖ - ‖(a : ℂ) * z‖ ≤ ‖(1 : ℂ) - (a : ℂ) * z‖ := norm_sub_norm_le _ _
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one] at h1
  exact h1

/-- Denominator nonvanishing `1 - a * z ≠ 0` when `|a| < 1` and `‖z‖ = 1`. -/
theorem one_sub_mul_ne_zero {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    1 - (a : ℂ) * z ≠ 0 := by
  intro h0
  have hle := one_sub_abs_le_norm_one_sub_mul (a := a) hz
  rw [h0, norm_zero] at hle
  linarith

/-- On the unit circle `‖z‖ = 1`, `B_a(z)` has modulus `1` whenever `|a| < 1`. -/
theorem norm_blaschkeFactor_eq_one {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖blaschkeFactor a z‖ = 1 := by
  have hden : 1 - (a : ℂ) * z ≠ 0 := one_sub_mul_ne_zero ha hz
  have hsq : Complex.normSq (z - (a : ℂ)) = Complex.normSq (1 - (a : ℂ) * z) := by
    have hzsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im] at hzsq ⊢
    linear_combination (1 - a ^ 2) * hzsq
  have hnorm_eq : ‖z - (a : ℂ)‖ = ‖1 - (a : ℂ) * z‖ := by
    have h1 : ‖z - (a : ℂ)‖ ^ 2 = ‖1 - (a : ℂ) * z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
    nlinarith [norm_nonneg (z - (a : ℂ)), norm_nonneg (1 - (a : ℂ) * z)]
  rw [blaschkeFactor_def, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hden)]

/-- `blaschkeFactor a z ≠ 0` when `|a| < 1` and `‖z‖ = 1`. -/
theorem blaschkeFactor_ne_zero {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    blaschkeFactor a z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_blaschkeFactor_eq_one ha hz]; exact one_ne_zero)

/-- On the unit circle `‖z‖ = 1`, `h_{a,b}(z)` has modulus `1` whenever `|a|, |b| < 1`. -/
theorem norm_blaschkeQuotient_eq_one {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) {z : ℂ}
    (hz : ‖z‖ = 1) : ‖blaschkeQuotient a b z‖ = 1 := by
  rw [blaschkeQuotient_def, norm_div, norm_blaschkeFactor_eq_one ha hz,
    norm_blaschkeFactor_eq_one hb hz, div_one]

/-- If `a, b ∈ (-1, 1)`, then `blaschkeRho a b ∈ (-1, 1)`. -/
theorem blaschkeRho_mem_Ioo {a b : ℝ} (ha : a ∈ Set.Ioo (-1) 1) (hb : b ∈ Set.Ioo (-1) 1) :
    blaschkeRho a b ∈ Set.Ioo (-1) 1 :=
  Real.sub_div_one_sub_mul_mem_Ioo ha hb

private lemma blaschkeFactor_comp_alg (a b z : ℂ) (hab : 1 - a * b ≠ 0) (h1a : 1 - a * z ≠ 0)
    (h1b : 1 - b * z ≠ 0)
    (hden : 1 - (a - b) / (1 - a * b) * ((z - b) / (1 - b * z)) ≠ 0) :
    (z - a) / (1 - a * z) =
      ((z - b) / (1 - b * z) - (a - b) / (1 - a * b)) /
        (1 - (a - b) / (1 - a * b) * ((z - b) / (1 - b * z))) := by
  rw [eq_div_iff hden, div_mul_eq_mul_div, div_eq_iff h1a]
  apply mul_left_cancel₀ (mul_ne_zero hab h1b)
  calc
    (1 - a * b) * (1 - b * z) *
        ((z - a) * (1 - (a - b) / (1 - a * b) * ((z - b) / (1 - b * z))))
        = (z - a) * ((1 - a * b) * (1 - b * z) -
            ((a - b) / (1 - a * b) * (1 - a * b)) *
              ((z - b) / (1 - b * z) * (1 - b * z))) := by ring
    _ = (z - a) * ((1 - a * b) * (1 - b * z) - (a - b) * (z - b)) := by
          rw [div_mul_cancel₀ _ hab, div_mul_cancel₀ _ h1b]
    _ = (1 - a * z) * ((1 - a * b) * (z - b) - (a - b) * (1 - b * z)) := by ring
    _ = (1 - a * z) * ((1 - a * b) * ((z - b) / (1 - b * z) * (1 - b * z)) -
          ((a - b) / (1 - a * b) * (1 - a * b)) * (1 - b * z)) := by
          rw [div_mul_cancel₀ _ h1b, div_mul_cancel₀ _ hab]
    _ = (1 - a * b) * (1 - b * z) *
          (((z - b) / (1 - b * z) - (a - b) / (1 - a * b)) * (1 - a * z)) := by ring

/-- Composition identity $B_a(z) = B_\rho(B_b(z))$. -/
theorem blaschkeFactor_eq_comp_blaschkeFactor {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) {z : ℂ}
    (hz : ‖z‖ = 1) :
    blaschkeFactor a z = blaschkeFactor (blaschkeRho a b) (blaschkeFactor b z) := by
  have habC : (1 - (a : ℂ) * (b : ℂ)) ≠ 0 := by
    exact_mod_cast (show (1 - a * b : ℝ) ≠ 0 by nlinarith [abs_lt.mp ha, abs_lt.mp hb])
  have h1a : 1 - (a : ℂ) * z ≠ 0 := one_sub_mul_ne_zero ha hz
  have h1b : 1 - (b : ℂ) * z ≠ 0 := one_sub_mul_ne_zero hb hz
  have hρ : |blaschkeRho a b| < 1 :=
    abs_lt.mpr (blaschkeRho_mem_Ioo (abs_lt.mp ha) (abs_lt.mp hb))
  have h1ρ : 1 - (blaschkeRho a b : ℂ) * blaschkeFactor b z ≠ 0 :=
    one_sub_mul_ne_zero hρ (norm_blaschkeFactor_eq_one hb hz)
  simp only [blaschkeFactor_def, blaschkeRho_def, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul] at h1ρ ⊢
  exact blaschkeFactor_comp_alg (a : ℂ) (b : ℂ) z habC h1a h1b h1ρ

/-- Factorization $h_{a,b}(z) = k_\rho(B_b(z))$. -/
theorem blaschkeQuotient_eq_blaschkeK_comp {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) {z : ℂ}
    (hz : ‖z‖ = 1) :
    blaschkeQuotient a b z = blaschkeK (blaschkeRho a b) (blaschkeFactor b z) := by
  rw [blaschkeQuotient_def, blaschkeK_def, blaschkeFactor_eq_comp_blaschkeFactor ha hb hz]

/-- Algebraic identity $k_\rho(w) - 1 = \rho (w - w^{-1}) / (1 - \rho w)$ for $w \neq 0$. -/
theorem blaschkeK_sub_one {ρ : ℝ} {w : ℂ} (hw : w ≠ 0) (h1ρ : 1 - (ρ : ℂ) * w ≠ 0) :
    blaschkeK ρ w - 1 = (ρ : ℂ) * (w - w⁻¹) / (1 - (ρ : ℂ) * w) := by
  rw [blaschkeK_def, blaschkeFactor_def, div_div, div_sub_one (mul_ne_zero h1ρ hw),
    div_eq_div_iff (mul_ne_zero h1ρ hw) h1ρ]
  calc
    (w - (ρ : ℂ) - (1 - (ρ : ℂ) * w) * w) * (1 - (ρ : ℂ) * w)
        = (ρ : ℂ) * (w ^ 2 - w⁻¹ * w) * (1 - (ρ : ℂ) * w) := by
          rw [inv_mul_cancel₀ hw]; ring
    _ = (ρ : ℂ) * (w - w⁻¹) * ((1 - (ρ : ℂ) * w) * w) := by ring

/-! #### Fourier Coefficients of `h_{a,b}` -/

/-- Exact bilateral Fourier coefficients of $x \mapsto h_{a,b}(e^{ix})$. -/
@[expose] def blaschkeFourierCoeff (a b : ℝ) : ℤ → ℂ
  | (0 : ℤ) => 1 - ((blaschkeRho a b * (a - b) : ℝ) : ℂ)
  | ((ℓ + 1 : ℕ) : ℤ) => (blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2) * (a : ℂ) ^ ℓ
  | Int.negSucc ℓ => -(blaschkeRho a b : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ ℓ

theorem blaschkeFourierCoeff_ofNat_succ (a b : ℝ) (ℓ : ℕ) :
    blaschkeFourierCoeff a b ((ℓ + 1 : ℕ) : ℤ) =
      (blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2) * (a : ℂ) ^ ℓ := rfl

@[simp]
theorem blaschkeFourierCoeff_natCast_add_one (a b : ℝ) (ℓ : ℕ) :
    blaschkeFourierCoeff a b ((ℓ : ℤ) + 1) =
      (blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2) * (a : ℂ) ^ ℓ := rfl

@[simp]
theorem blaschkeFourierCoeff_negSucc (a b : ℝ) (ℓ : ℕ) :
    blaschkeFourierCoeff a b (Int.negSucc ℓ) =
      -(blaschkeRho a b : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ ℓ := rfl

theorem blaschkeFourierCoeff_pos_nat (a b : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    blaschkeFourierCoeff a b (ℓ : ℤ) =
      (blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2) * (a : ℂ) ^ (ℓ - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  rfl

theorem blaschkeFourierCoeff_neg_nat (a b : ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    blaschkeFourierCoeff a b (-(ℓ : ℤ)) =
      -(blaschkeRho a b : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (ℓ - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  rfl

private def posIntEquiv : ℕ ≃ {n : ℤ // 0 < n} where
  toFun n := ⟨((n + 1 : ℕ) : ℤ), by positivity⟩
  invFun y := (y.1 - 1).toNat
  left_inv n := by simp
  right_inv y := by
    obtain ⟨n, hn⟩ := y
    ext
    dsimp
    omega

private def negIntEquiv : ℕ ≃ {n : ℤ // n < 0} where
  toFun n := ⟨Int.negSucc n, Int.negSucc_lt_zero n⟩
  invFun y := (-y.1 - 1).toNat
  left_inv n := by simp [Int.negSucc_eq]
  right_inv y := by
    obtain ⟨n, hn⟩ := y
    ext
    cases n with
    | ofNat m => exact absurd hn (not_lt_of_ge (Int.natCast_nonneg m))
    | negSucc m => simp

private lemma hasSum_int_split {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : ℤ → G} {sPos sNeg : G}
    (hPos : HasSum (fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ)) sPos)
    (hNeg : HasSum (fun n : ℕ ↦ f (Int.negSucc n)) sNeg) :
    HasSum f (f 0 + (sPos + sNeg)) := by
  let f0 : ℤ → G := fun n ↦ if n = 0 then f 0 else 0
  let fPos : ℤ → G := fun n ↦ if 0 < n then f n else 0
  let fNeg : ℤ → G := fun n ↦ if n < 0 then f n else 0
  have h0 : HasSum f0 (f 0) := hasSum_ite_eq (0 : ℤ) (f 0)
  have hPos' : HasSum fPos sPos := by
    rw [← hasSum_subtype_iff_of_support_subset (s := {n : ℤ | 0 < n})]
    · refine (posIntEquiv.hasSum_iff (f := fun y : {n : ℤ // 0 < n} ↦ fPos y.1)).mp ?_
      refine hPos.congr_fun fun n ↦ ?_
      simp [fPos, posIntEquiv]
    · intro n hn
      simp only [fPos, Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
      exact hn.1
  have hNeg' : HasSum fNeg sNeg := by
    rw [← hasSum_subtype_iff_of_support_subset (s := {n : ℤ | n < 0})]
    · refine (negIntEquiv.hasSum_iff (f := fun y : {n : ℤ // n < 0} ↦ fNeg y.1)).mp ?_
      refine hNeg.congr_fun fun n ↦ ?_
      simp [fNeg, negIntEquiv]
    · intro n hn
      simp only [fNeg, Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hn
      exact hn.1
  refine (h0.add (hPos'.add hNeg')).congr_fun fun n ↦ ?_
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp [f0, fPos, fNeg, hn, hn.ne, not_lt_of_gt hn]
  · simp [f0, fPos, fNeg]
  · simp [f0, fPos, fNeg, hn, hn.ne', not_lt_of_gt hn]

private lemma summable_int_split {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : ℤ → G}
    (hPos : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ))
    (hNeg : Summable fun n : ℕ ↦ f (Int.negSucc n)) :
    Summable f :=
  (hasSum_int_split hPos.hasSum hNeg.hasSum).summable

private lemma tsum_int_split {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {f : ℤ → G}
    (hPos : Summable fun n : ℕ ↦ f ((n + 1 : ℕ) : ℤ))
    (hNeg : Summable fun n : ℕ ↦ f (Int.negSucc n)) :
    ∑' n : ℤ, f n = f 0 + ((∑' n : ℕ, f ((n + 1 : ℕ) : ℤ)) + ∑' n : ℕ, f (Int.negSucc n)) :=
  (hasSum_int_split hPos.hasSum hNeg.hasSum).tsum_eq

/-- Summability of `‖blaschkeFourierCoeff a b n‖` over `n : ℤ` for `0 ≤ a, b < 1`. -/
theorem summable_norm_blaschkeFourierCoeff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) : Summable fun n : ℤ ↦ ‖blaschkeFourierCoeff a b n‖ := by
  refine summable_int_split ?_ ?_
  · refine ((summable_geometric_of_lt_one ha0 ha1).mul_left
      ‖(blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2)‖).congr fun ℓ ↦ ?_
    simp only [blaschkeFourierCoeff_ofNat_succ, norm_mul, norm_pow, Complex.norm_of_nonneg ha0]
  · refine ((summable_geometric_of_lt_one hb0 hb1).mul_left
      ‖-(blaschkeRho a b : ℂ) * (1 - (b : ℂ) ^ 2)‖).congr fun ℓ ↦ ?_
    simp only [blaschkeFourierCoeff_negSucc, norm_mul, norm_pow, Complex.norm_of_nonneg hb0]

private lemma fourier_coe_eq_exp (n : ℤ) (t : ℝ) :
    _root_.fourier (T := 2 * Real.pi) n (t : AddCircle (2 * Real.pi)) =
      Complex.exp (Complex.I * (((n : ℝ) * t : ℝ) : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

private lemma fourier_nat_eq_pow (n : ℕ) (x : AddCircle (2 * Real.pi)) :
    _root_.fourier (T := 2 * Real.pi) (n : ℤ) x =
      (_root_.fourier (T := 2 * Real.pi) 1 x) ^ n := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [fourier_coe_eq_exp, fourier_coe_eq_exp, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring

private lemma fourier_neg_nat_eq_inv_pow (n : ℕ) (x : AddCircle (2 * Real.pi)) :
    _root_.fourier (T := 2 * Real.pi) (-(n : ℤ)) x =
      ((_root_.fourier (T := 2 * Real.pi) 1 x)⁻¹) ^ n := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [fourier_coe_eq_exp, fourier_coe_eq_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring

private lemma fourier_zpow_one (n : ℤ) (x : AddCircle (2 * Real.pi)) :
    (_root_.fourier (T := 2 * Real.pi) 1 x : ℂ) ^ n =
      _root_.fourier (T := 2 * Real.pi) n x := by
  cases n with
  | ofNat m => exact (fourier_nat_eq_pow m x).symm
  | negSucc m =>
    have hidx : (Int.negSucc m : ℤ) = -((m + 1 : ℕ) : ℤ) := rfl
    rw [zpow_negSucc, ← inv_pow, hidx, fourier_neg_nat_eq_inv_pow]

private lemma blaschke_partial_fraction_alg (a b z : ℂ) (hz0 : z ≠ 0) (hab : 1 - a * b ≠ 0)
    (h1a : 1 - a * z ≠ 0) (h1bi : 1 - b * z⁻¹ ≠ 0) (hzb : z - b ≠ 0) :
    (1 - (a - b) / (1 - a * b) * (a - b)) +
      ((a - b) / (1 - a * b) * (1 - a ^ 2) * z * (1 - a * z)⁻¹ +
        (-(a - b) / (1 - a * b) * (1 - b ^ 2) * z⁻¹ * (1 - b * z⁻¹)⁻¹)) =
    ((z - a) / (1 - a * z)) / ((z - b) / (1 - b * z)) := by
  have hbz : 1 - b * z⁻¹ = (z - b) * z⁻¹ := by
    calc
      1 - b * z⁻¹ = z * z⁻¹ - b * z⁻¹ := by rw [mul_inv_cancel₀ hz0]
      _ = (z - b) * z⁻¹ := by ring
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hab h1a) (mul_ne_zero hzb hz0))
  have ht0 :
      (1 - a * b) * (1 - a * z) * ((z - b) * z) *
        (1 - (a - b) / (1 - a * b) * (a - b)) =
      z * (1 - a * z) * (z - b) * ((1 - a * b) - (a - b) ^ 2) := by
    calc
      (1 - a * b) * (1 - a * z) * ((z - b) * z) *
          (1 - (a - b) / (1 - a * b) * (a - b))
          = z * (1 - a * z) * (z - b) *
              ((1 - a * b) - (a - b) / (1 - a * b) * (1 - a * b) * (a - b)) := by ring
      _ = z * (1 - a * z) * (z - b) * ((1 - a * b) - (a - b) ^ 2) := by
          rw [div_mul_cancel₀ _ hab]; ring
  have ht1 :
      (1 - a * b) * (1 - a * z) * ((z - b) * z) *
        ((a - b) / (1 - a * b) * (1 - a ^ 2) * z * (1 - a * z)⁻¹) =
      z * (z - b) * (a - b) * (1 - a ^ 2) * z := by
    calc
      (1 - a * b) * (1 - a * z) * ((z - b) * z) *
          ((a - b) / (1 - a * b) * (1 - a ^ 2) * z * (1 - a * z)⁻¹)
          = z * (z - b) * ((a - b) / (1 - a * b) * (1 - a * b)) * (1 - a ^ 2) * z *
              ((1 - a * z) * (1 - a * z)⁻¹) := by ring
      _ = z * (z - b) * (a - b) * (1 - a ^ 2) * z := by
          rw [div_mul_cancel₀ _ hab, mul_inv_cancel₀ h1a, mul_one]
  have ht2 :
      (1 - a * b) * (1 - a * z) * ((z - b) * z) *
        (-(a - b) / (1 - a * b) * (1 - b ^ 2) * z⁻¹ * (1 - b * z⁻¹)⁻¹) =
      -(1 - a * z) * (a - b) * (1 - b ^ 2) * z := by
    have hstep1 :
        (1 - a * b) * (1 - a * z) * ((z - b) * z) *
          (-(a - b) / (1 - a * b) * (1 - b ^ 2) * z⁻¹ * (1 - b * z⁻¹)⁻¹) =
        -(1 - a * z) * ((a - b) / (1 - a * b) * (1 - a * b)) * (1 - b ^ 2) *
          (((z - b) * z⁻¹) * (1 - b * z⁻¹)⁻¹) * z := by ring
    rw [hstep1, div_mul_cancel₀ _ hab, ← hbz, mul_inv_cancel₀ h1bi, mul_one]
  have htR :
      (1 - a * b) * (1 - a * z) * ((z - b) * z) *
        ((z - a) / (1 - a * z) / ((z - b) / (1 - b * z))) =
      (1 - a * b) * (z - a) * (1 - b * z) * z := by
    calc
      (1 - a * b) * (1 - a * z) * ((z - b) * z) *
          ((z - a) / (1 - a * z) / ((z - b) / (1 - b * z)))
          = (1 - a * b) * ((z - a) / (1 - a * z) * (1 - a * z)) *
              ((z - b) / ((z - b) / (1 - b * z))) * z := by ring
      _ = (1 - a * b) * (z - a) * (1 - b * z) * z := by
          rw [div_mul_cancel₀ _ h1a, div_div_eq_mul_div, mul_div_cancel_left₀ _ hzb]
  rw [mul_add, mul_add, ht0, ht1, ht2, htR]
  ring

private lemma hasSum_blaschkeFourierCoeff_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum
      (fun n : ℤ ↦ (z ^ n) • blaschkeFourierCoeff a b n)
      (blaschkeQuotient a b z) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hza : ‖(a : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0, hz, mul_one]; exact ha1
  have hzb : ‖(b : ℂ) * z⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0, hz, inv_one,
      mul_one]; exact hb1
  have hpos : HasSum
      (fun ℓ : ℕ ↦ (z ^ ((ℓ + 1 : ℕ) : ℤ)) • blaschkeFourierCoeff a b ((ℓ + 1 : ℕ) : ℤ))
      ((blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2) * z * (1 - (a : ℂ) * z)⁻¹) := by
    refine ((hasSum_geometric_of_norm_lt_one hza).mul_left
      ((blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2) * z)).congr_fun fun ℓ ↦ ?_
    rw [smul_eq_mul, zpow_natCast, blaschkeFourierCoeff_ofNat_succ, pow_succ', mul_pow]; ring
  have hneg : HasSum
      (fun ℓ : ℕ ↦ (z ^ (Int.negSucc ℓ)) • blaschkeFourierCoeff a b (Int.negSucc ℓ))
      (-(blaschkeRho a b : ℂ) * (1 - (b : ℂ) ^ 2) * z⁻¹ * (1 - (b : ℂ) * z⁻¹)⁻¹) := by
    refine ((hasSum_geometric_of_norm_lt_one hzb).mul_left
      (-(blaschkeRho a b : ℂ) * (1 - (b : ℂ) ^ 2) * z⁻¹)).congr_fun fun ℓ ↦ ?_
    rw [smul_eq_mul, zpow_negSucc, ← inv_pow, blaschkeFourierCoeff_negSucc, pow_succ', mul_pow]
    ring
  have htot : HasSum (fun n : ℤ ↦ (z ^ n) • blaschkeFourierCoeff a b n) _ :=
    hasSum_int_split (f := fun n : ℤ ↦ (z ^ n) • blaschkeFourierCoeff a b n) hpos hneg
  have hab : (1 - (a : ℂ) * (b : ℂ)) ≠ 0 := by
    exact_mod_cast (show (1 - a * b : ℝ) ≠ 0 by nlinarith)
  have h1a : 1 - (a : ℂ) * z ≠ 0 := one_sub_mul_ne_zero (by rwa [abs_of_nonneg ha0]) hz
  have h1bi : 1 - (b : ℂ) * z⁻¹ ≠ 0 := by
    refine one_sub_mul_ne_zero (by rwa [abs_of_nonneg hb0]) ?_; rw [norm_inv, hz, inv_one]
  have hzb_ne : z - (b : ℂ) ≠ 0 := by
    intro h0'; apply h1bi
    have hzb_eq : z = (b : ℂ) := sub_eq_zero.mp h0'
    have hb_ne : (b : ℂ) ≠ 0 := fun hb0' ↦ by
      rw [hzb_eq, hb0'] at hz0; exact hz0 rfl
    rw [hzb_eq, mul_inv_cancel₀ hb_ne, sub_self]
  have h0 : (z ^ (0 : ℤ)) • blaschkeFourierCoeff a b 0 =
      1 - ((blaschkeRho a b * (a - b) : ℝ) : ℂ) := by
    rw [zpow_zero, one_smul]; rfl
  have hsum_eq :
      ((z ^ (0 : ℤ)) • blaschkeFourierCoeff a b 0) +
        (((blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2) * z * (1 - (a : ℂ) * z)⁻¹) +
          (-(blaschkeRho a b : ℂ) * (1 - (b : ℂ) ^ 2) * z⁻¹ * (1 - (b : ℂ) * z⁻¹)⁻¹)) =
      blaschkeQuotient a b z := by
    rw [h0]
    simp only [blaschkeQuotient_def, blaschkeFactor_def, blaschkeRho_def, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, ← neg_div]
    exact blaschke_partial_fraction_alg (a : ℂ) (b : ℂ) z hz0 hab h1a h1bi hzb_ne
  rw [← hsum_eq]
  exact htot

/-- Pointwise bilateral Fourier series expansion of `blaschkeQuotient a b (_root_.fourier 1 x)`. -/
theorem hasSum_blaschkeFourierCoeff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) (x : AddCircle (2 * Real.pi)) :
    HasSum
      (fun n : ℤ ↦ _root_.fourier (T := 2 * Real.pi) n x • blaschkeFourierCoeff a b n)
      (blaschkeQuotient a b (_root_.fourier (T := 2 * Real.pi) 1 x)) := by
  have hz : ‖_root_.fourier (T := 2 * Real.pi) 1 x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
  refine (hasSum_blaschkeFourierCoeff_unit ha0 ha1 hb0 hb1 hz).congr_fun fun n ↦ ?_
  rw [fourier_zpow_one]

/-- **Positive Fourier coefficients (`\eqref{eq:positive-coefficients}`):**
$\widehat{h_{a,b}}(\ell) = \rho (1 - a^2) a^{\ell - 1}$ for $\ell \ge 1$. -/
theorem fourierCoeff_blaschkeQuotient_pos {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    fourierCoeff
        (fun x : AddCircle (2 * Real.pi) ↦
          blaschkeQuotient a b (_root_.fourier (T := 2 * Real.pi) 1 x))
        (ℓ : ℤ) =
      (blaschkeRho a b : ℂ) * (1 - (a : ℂ) ^ 2) * (a : ℂ) ^ (ℓ - 1) := by
  have hfc := fourierCoeff_eq_of_hasSum_of_summable_norm
    (hasSum_blaschkeFourierCoeff ha0 ha1 hb0 hb1)
    (summable_norm_blaschkeFourierCoeff ha0 ha1 hb0 hb1)
  rw [hfc, blaschkeFourierCoeff_pos_nat a b hℓ]

/-- **Negative Fourier coefficients (`\eqref{eq:negative-coefficients}`):**
$\widehat{h_{a,b}}(-\ell) = -\rho (1 - b^2) b^{\ell - 1}$ for $\ell \ge 1$ (valid for all
$0 \le b < 1$, including $b = 0$). -/
theorem fourierCoeff_blaschkeQuotient_neg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b)
    (hb1 : b < 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    fourierCoeff
        (fun x : AddCircle (2 * Real.pi) ↦
          blaschkeQuotient a b (_root_.fourier (T := 2 * Real.pi) 1 x))
        (-(ℓ : ℤ)) =
      -(blaschkeRho a b : ℂ) * (1 - (b : ℂ) ^ 2) * (b : ℂ) ^ (ℓ - 1) := by
  have hfc := fourierCoeff_eq_of_hasSum_of_summable_norm
    (hasSum_blaschkeFourierCoeff ha0 ha1 hb0 hb1)
    (summable_norm_blaschkeFourierCoeff ha0 ha1 hb0 hb1)
  rw [hfc, blaschkeFourierCoeff_neg_nat a b hℓ]

end BlaschkeAlgebra

/-! ### 3. Power-Dilated Test Map, Quadratic Response, and Decay Estimate -/

section TestMapResponse

/-- Power-dilated Blaschke quotient test map $H(x) = h_{a,b}(e^{i K x})$. -/
@[expose] def blaschkeTestFun (K : ℕ) (a b : ℝ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  blaschkeQuotient a b (_root_.fourier (T := 2 * Real.pi) (K : ℤ) x)

theorem blaschkeTestFun_def (K : ℕ) (a b : ℝ) (x : AddCircle (2 * Real.pi)) :
    blaschkeTestFun K a b x =
      blaschkeQuotient a b (_root_.fourier (T := 2 * Real.pi) (K : ℤ) x) := rfl

/-- `blaschkeTestFun K a b` takes values of modulus `1` everywhere. -/
theorem norm_blaschkeTestFun_eq_one (K : ℕ) {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1)
    (x : AddCircle (2 * Real.pi)) : ‖blaschkeTestFun K a b x‖ = 1 :=
  norm_blaschkeQuotient_eq_one ha hb (by rw [fourier_apply, Circle.norm_coe])

/-- `K`-dilated sequence placing `c ℓ` at `K * ℓ` and `0` off multiples of `K`. -/
@[expose] def dilatedFourierCoeff (K : ℕ) (c : ℤ → ℂ) (n : ℤ) : ℂ :=
  if (K : ℤ) ∣ n then c (n / (K : ℤ)) else 0

@[simp]
theorem dilatedFourierCoeff_mul {K : ℕ} (hK : 1 ≤ K) (c : ℤ → ℂ) (ℓ : ℤ) :
    dilatedFourierCoeff K c ((K : ℤ) * ℓ) = c ℓ := by
  have hKne : (K : ℤ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  simp [dilatedFourierCoeff, dvd_mul_right, Int.mul_ediv_cancel_left ℓ hKne]

theorem dilatedFourierCoeff_of_not_dvd (K : ℕ) (c : ℤ → ℂ) {n : ℤ} (hn : ¬ ((K : ℤ) ∣ n)) :
    dilatedFourierCoeff K c n = 0 := by
  simp [dilatedFourierCoeff, hn]

private lemma fourier_mul_eq (K : ℕ) (ℓ : ℤ) (x : AddCircle (2 * Real.pi)) :
    _root_.fourier (T := 2 * Real.pi) ((K : ℤ) * ℓ) x =
      _root_.fourier (T := 2 * Real.pi) ℓ ((K : ℤ) • x) := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [← QuotientAddGroup.mk_zsmul, fourier_coe_eq_exp, fourier_coe_eq_exp]
    congr 1
    simp only [Int.cast_mul, Int.cast_natCast, zsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    ring

private def mulKRange (K : ℕ) : Set ℤ := Set.range (fun ℓ : ℤ ↦ (K : ℤ) * ℓ)

private def mulKEquiv {K : ℕ} (hKne : (K : ℤ) ≠ 0) : ℤ ≃ mulKRange K where
  toFun ℓ := ⟨(K : ℤ) * ℓ, ⟨ℓ, rfl⟩⟩
  invFun y := y.1 / (K : ℤ)
  left_inv ℓ := Int.mul_ediv_cancel_left ℓ hKne
  right_inv := fun ⟨_, ℓ, rfl⟩ ↦ Subtype.ext (by simp [Int.mul_ediv_cancel_left ℓ hKne])

private lemma mulKEquiv_coe {K : ℕ} (hKne : (K : ℤ) ≠ 0) (ℓ : ℤ) :
    ((mulKEquiv hKne ℓ : mulKRange K) : ℤ) = (K : ℤ) * ℓ :=
  rfl

/-- The Fourier coefficients of `blaschkeTestFun K a b` are supported on multiples of `K`, where
they equal `blaschkeFourierCoeff a b ℓ`. -/
theorem fourierCoeff_blaschkeTestFun {K : ℕ} (hK : 1 ≤ K) {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb0 : 0 ≤ b) (hb1 : b < 1) :
    fourierCoeff (blaschkeTestFun K a b) = dilatedFourierCoeff K (blaschkeFourierCoeff a b) := by
  have hKne : (K : ℤ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hmem_sK (n : ℤ) : n ∈ mulKRange K ↔ (K : ℤ) ∣ n := by
    simp only [mulKRange, Set.mem_range, dvd_iff_exists_eq_mul_right, eq_comm]
  have hnorm_sum : Summable fun n : ℤ ↦ ‖dilatedFourierCoeff K (blaschkeFourierCoeff a b) n‖ := by
    rw [← summable_subtype_and_compl (s := mulKRange K)]
    refine ⟨?_, ?_⟩
    · refine ((mulKEquiv hKne).summable_iff
          (f := fun y : mulKRange K ↦
            ‖dilatedFourierCoeff K (blaschkeFourierCoeff a b) y.1‖)).mp ?_
      exact (summable_norm_blaschkeFourierCoeff ha0 ha1 hb0 hb1).congr fun ℓ ↦ by
        simp only [Function.comp_apply, mulKEquiv_coe, dilatedFourierCoeff_mul hK]
    · refine summable_of_ne_finset_zero (s := ∅) fun n _ ↦ ?_
      have hdvd : ¬ ((K : ℤ) ∣ n.1) := by
        have hn := n.2
        rwa [Set.mem_compl_iff, hmem_sK] at hn
      rw [dilatedFourierCoeff_of_not_dvd K _ hdvd, norm_zero]
  refine fourierCoeff_eq_of_hasSum_of_summable_norm (fun x ↦ ?_) hnorm_sum
  have hbase := hasSum_blaschkeFourierCoeff ha0 ha1 hb0 hb1 ((K : ℤ) • x)
  have hfourier_smul :
      _root_.fourier (T := 2 * Real.pi) 1 ((K : ℤ) • x) =
        _root_.fourier (T := 2 * Real.pi) (K : ℤ) x := by
    rw [← fourier_mul_eq K 1 x, mul_one]
  rw [hfourier_smul] at hbase
  rw [← hasSum_subtype_iff_of_support_subset (s := mulKRange K)]
  · refine ((mulKEquiv hKne).hasSum_iff
        (f := fun y : mulKRange K ↦ _root_.fourier (T := 2 * Real.pi) y.1 x •
          dilatedFourierCoeff K (blaschkeFourierCoeff a b) y.1)).mp ?_
    refine hbase.congr_fun fun ℓ ↦ ?_
    simp only [Function.comp_apply, mulKEquiv_coe, dilatedFourierCoeff_mul hK, fourier_mul_eq]
  · intro n hn
    simp only [Function.mem_support, ne_eq, hmem_sK] at hn ⊢
    by_contra hdvd
    apply hn
    rw [dilatedFourierCoeff_of_not_dvd K _ hdvd, smul_zero]

/-- Auxiliary series $S(t) = (1 - t^2)^2 \sum_{\ell \ge 1} m_{K\ell} t^{2\ell - 2}$. -/
@[expose] def seqSeries (m : ℤ → ℂ) (K : ℕ) (t : ℝ) : ℂ :=
  ((1 - t ^ 2) ^ 2 : ℝ) * ∑' ℓ : ℕ, m ((K : ℤ) * (ℓ + 1 : ℤ)) * ((t ^ (2 * ℓ) : ℝ) : ℂ)

theorem seqSeries_def (m : ℤ → ℂ) (K : ℕ) (t : ℝ) :
    seqSeries m K t =
      ((1 - t ^ 2) ^ 2 : ℝ) * ∑' ℓ : ℕ, m ((K : ℤ) * (ℓ + 1 : ℤ)) * ((t ^ (2 * ℓ) : ℝ) : ℂ) :=
  rfl

/-- At `t = 0`, `seqSeries m K 0 = m K`. -/
theorem seqSeries_zero (m : ℤ → ℂ) (K : ℕ) : seqSeries m K 0 = m (K : ℤ) := by
  rw [seqSeries_def, tsum_eq_single 0]
  · simp
  · intro ℓ hℓ
    have h2 : 2 * ℓ ≠ 0 := by omega
    simp [zero_pow h2]

private lemma summable_seqSeries_term {m : ℤ → ℂ} {M₀ : ℝ}
    (hm : ∀ n : ℤ, ‖m n‖ ≤ M₀) (K : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun ℓ : ℕ ↦ m ((K : ℤ) * (ℓ + 1 : ℤ)) * ((t ^ (2 * ℓ) : ℝ) : ℂ) := by
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_lt : t ^ 2 < 1 := by nlinarith
  refine Summable.of_norm_bounded (g := fun ℓ : ℕ ↦ M₀ * (t ^ 2) ^ ℓ)
    ((summable_geometric_of_lt_one ht2 ht2_lt).mul_left M₀) fun ℓ ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0 _), pow_mul]
  exact mul_le_mul_of_nonneg_right (hm _) (pow_nonneg ht2 _)

private lemma norm_sq_blaschkeFourierCoeff_pos {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (ℓ : ℕ) :
    (‖blaschkeFourierCoeff a b ((ℓ + 1 : ℕ) : ℤ)‖ ^ 2 : ℂ) =
      ((blaschkeRho a b ^ 2 * (1 - a ^ 2) ^ 2 : ℝ) : ℂ) * ((a ^ (2 * ℓ) : ℝ) : ℂ) := by
  have h1a2 : ‖(1 : ℂ) - (a : ℂ) ^ 2‖ = 1 - a ^ 2 := by
    have : (1 : ℂ) - (a : ℂ) ^ 2 = ((1 - a ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
  have hr : ‖blaschkeFourierCoeff a b ((ℓ + 1 : ℕ) : ℤ)‖ ^ 2 =
      blaschkeRho a b ^ 2 * (1 - a ^ 2) ^ 2 * a ^ (2 * ℓ) := by
    rw [blaschkeFourierCoeff_ofNat_succ, norm_mul, norm_pow, Complex.norm_of_nonneg ha0,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, h1a2, mul_pow, mul_pow, sq_abs, ← pow_mul]
    ring
  exact_mod_cast hr

private lemma norm_sq_blaschkeFourierCoeff_neg {a b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) (ℓ : ℕ) :
    (‖blaschkeFourierCoeff a b (Int.negSucc ℓ)‖ ^ 2 : ℂ) =
      ((blaschkeRho a b ^ 2 * (1 - b ^ 2) ^ 2 : ℝ) : ℂ) * ((b ^ (2 * ℓ) : ℝ) : ℂ) := by
  have h1b2 : ‖(1 : ℂ) - (b : ℂ) ^ 2‖ = 1 - b ^ 2 := by
    have : (1 : ℂ) - (b : ℂ) ^ 2 = ((1 - b ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
  have hr : ‖blaschkeFourierCoeff a b (Int.negSucc ℓ)‖ ^ 2 =
      blaschkeRho a b ^ 2 * (1 - b ^ 2) ^ 2 * b ^ (2 * ℓ) := by
    rw [blaschkeFourierCoeff_negSucc, norm_mul, norm_pow, Complex.norm_of_nonneg hb0,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, h1b2, mul_pow, mul_pow, sq_abs,
      ← pow_mul]
    ring
  exact_mod_cast hr

/-- **Exact quadratic Fourier response (`\eqref{eq:exact-response}`):** for odd bounded `m`,
$\sum_{n \in \mathbb{Z}} m_n |\widehat{H}(n)|^2 = \rho^2 (S(a) - S(b))$. -/
theorem tsum_mul_norm_fourierCoeff_sq_blaschkeTestFun {m : ℤ → ℂ} {M₀ : ℝ}
    (hm : ∀ n : ℤ, ‖m n‖ ≤ M₀) (hm_odd : ∀ n : ℤ, m (-n) = -m n) {K : ℕ} (hK : 1 ≤ K)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ∑' n : ℤ, m n * (‖fourierCoeff (blaschkeTestFun K a b) n‖ ^ 2 : ℂ) =
      ((blaschkeRho a b ^ 2 : ℝ) : ℂ) * (seqSeries m K a - seqSeries m K b) := by
  have hfc := fourierCoeff_blaschkeTestFun hK ha0 ha1 hb0 hb1
  have hm0 : m 0 = 0 := by
    have h := hm_odd 0; simp only [neg_zero] at h; exact CharZero.eq_neg_self_iff.mp h
  have hKne : (K : ℤ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hinj : Function.Injective fun ℓ : ℤ ↦ (K : ℤ) * ℓ := mul_right_injective₀ hKne
  let sK : Set ℤ := Set.range (fun ℓ : ℤ ↦ (K : ℤ) * ℓ)
  have hmem_sK (n : ℤ) : n ∈ sK ↔ (K : ℤ) ∣ n := by
    simp only [sK, Set.mem_range, dvd_iff_exists_eq_mul_right, eq_comm]
  rw [hfc]
  have hstep1 :
      ∑' n : ℤ, m n * (‖dilatedFourierCoeff K (blaschkeFourierCoeff a b) n‖ ^ 2 : ℂ) =
        ∑' ℓ : ℤ, m ((K : ℤ) * ℓ) * (‖blaschkeFourierCoeff a b ℓ‖ ^ 2 : ℂ) := by
    rw [← tsum_subtype_eq_of_support_subset (s := sK)]
    · rw [← (Equiv.ofInjective (fun ℓ : ℤ ↦ (K : ℤ) * ℓ) hinj).tsum_eq
          (fun y : sK ↦ m y.1 * (‖dilatedFourierCoeff K (blaschkeFourierCoeff a b) y.1‖ ^ 2 : ℂ))]
      refine tsum_congr fun ℓ ↦ ?_
      simp [Equiv.ofInjective_apply, dilatedFourierCoeff_mul hK]
    · intro n hn
      simp only [Function.mem_support, ne_eq, hmem_sK] at hn ⊢
      by_contra hdvd; apply hn; simp [dilatedFourierCoeff_of_not_dvd K _ hdvd]
  rw [hstep1]
  have hsum_pos : Summable fun ℓ : ℕ ↦
      m ((K : ℤ) * ((ℓ + 1 : ℕ) : ℤ)) *
        (‖blaschkeFourierCoeff a b ((ℓ + 1 : ℕ) : ℤ)‖ ^ 2 : ℂ) := by
    refine ((summable_seqSeries_term hm K ha0 ha1).mul_left
      (((blaschkeRho a b ^ 2 * (1 - a ^ 2) ^ 2 : ℝ) : ℂ))).congr fun ℓ ↦ ?_
    rw [norm_sq_blaschkeFourierCoeff_pos ha0 ha1]; push_cast; ring
  have hsum_neg : Summable fun ℓ : ℕ ↦
      m ((K : ℤ) * (Int.negSucc ℓ)) *
        (‖blaschkeFourierCoeff a b (Int.negSucc ℓ)‖ ^ 2 : ℂ) := by
    refine ((summable_seqSeries_term hm K hb0 hb1).mul_left
      (-((blaschkeRho a b ^ 2 * (1 - b ^ 2) ^ 2 : ℝ) : ℂ))).congr fun ℓ ↦ ?_
    have hidx : (Int.negSucc ℓ : ℤ) = -((ℓ + 1 : ℕ) : ℤ) := rfl
    rw [hidx, mul_neg, hm_odd, ← hidx, norm_sq_blaschkeFourierCoeff_neg hb0 hb1]; push_cast; ring
  rw [tsum_int_split hsum_pos hsum_neg]
  simp only [mul_zero, hm0, zero_mul, zero_add]
  have hpos_val :
      ∑' ℓ : ℕ, m ((K : ℤ) * ((ℓ + 1 : ℕ) : ℤ)) *
        (‖blaschkeFourierCoeff a b ((ℓ + 1 : ℕ) : ℤ)‖ ^ 2 : ℂ) =
      ((blaschkeRho a b ^ 2 : ℝ) : ℂ) * seqSeries m K a := by
    rw [seqSeries_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ ?_
    rw [norm_sq_blaschkeFourierCoeff_pos ha0 ha1]; push_cast; ring
  have hneg_val :
      ∑' ℓ : ℕ, m ((K : ℤ) * (Int.negSucc ℓ)) *
        (‖blaschkeFourierCoeff a b (Int.negSucc ℓ)‖ ^ 2 : ℂ) =
      -((blaschkeRho a b ^ 2 : ℝ) : ℂ) * seqSeries m K b := by
    rw [seqSeries_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun ℓ ↦ ?_
    have hidx : (Int.negSucc ℓ : ℤ) = -((ℓ + 1 : ℕ) : ℤ) := rfl
    rw [hidx, mul_neg, hm_odd, ← hidx, norm_sq_blaschkeFourierCoeff_neg hb0 hb1]; push_cast; ring
  rw [hpos_val, hneg_val]
  ring

private lemma tsum_succ_mul_geometric_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' ℓ : ℕ, (ℓ + 1 : ℝ) * r ^ ℓ = ((1 - r) ^ 2)⁻¹ := by
  have hrnorm : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have hs1 : Summable fun ℓ : ℕ ↦ (ℓ : ℝ) * r ^ ℓ :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hrnorm).summable
  have hs2 : Summable fun ℓ : ℕ ↦ r ^ ℓ := summable_geometric_of_lt_one hr0 hr1
  have hsplit : (fun ℓ : ℕ ↦ (ℓ + 1 : ℝ) * r ^ ℓ) =
      fun ℓ : ℕ ↦ (ℓ : ℝ) * r ^ ℓ + r ^ ℓ := by ext ℓ; ring
  rw [hsplit, hs1.tsum_add hs2, tsum_coe_mul_geometric_of_norm_lt_one hrnorm,
    tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 1 - r ≠ 0 := by linarith
  field_simp [h1r]
  ring

private lemma rpow_holder_split {x y β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (y * x) ^ β * x ^ (1 - β) = y ^ β * x := by
  have hsum : β + (1 - β) ≠ 0 := by norm_num
  rw [Real.mul_rpow hy hx, mul_assoc, ← Real.rpow_add' hx hsum, add_sub_cancel, Real.rpow_one]

private lemma tsum_rpow_mul_pow_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    ∑' ℓ : ℕ, (ℓ + 1 : ℝ) ^ β * t ^ (2 * ℓ) ≤ (1 - t ^ 2) ^ (-(1 + β)) := by
  set p : ℝ := β⁻¹
  set q : ℝ := (1 - β)⁻¹
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    exact ⟨one_lt_inv₀ hβ0 |>.mpr hβ1, by simp [p, q]⟩
  have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
  have ht2_1 : t ^ 2 < 1 := by nlinarith
  have h1t2_pos : 0 < 1 - t ^ 2 := by linarith
  set f : ℕ → ℝ := fun ℓ ↦ ((ℓ + 1 : ℝ) * t ^ (2 * ℓ)) ^ β
  set g : ℕ → ℝ := fun ℓ ↦ (t ^ (2 * ℓ)) ^ (1 - β)
  have hfp : (fun ℓ : ℕ ↦ f ℓ ^ p) = fun ℓ : ℕ ↦ (ℓ + 1 : ℝ) * (t ^ 2) ^ ℓ := by
    ext ℓ; dsimp [f]
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hβ0.ne', Real.rpow_one, pow_mul]
  have hgq : (fun ℓ : ℕ ↦ g ℓ ^ q) = fun ℓ : ℕ ↦ (t ^ 2) ^ ℓ := by
    ext ℓ; dsimp [g]
    rw [← Real.rpow_mul (pow_nonneg ht0 _), mul_inv_cancel₀ (sub_ne_zero.mpr hβ1.ne'),
      Real.rpow_one, pow_mul]
  have hfg : (fun ℓ : ℕ ↦ f ℓ * g ℓ) = fun ℓ : ℕ ↦ (ℓ + 1 : ℝ) ^ β * t ^ (2 * ℓ) := by
    ext ℓ; dsimp [f, g]; exact rpow_holder_split (pow_nonneg ht0 _) (by positivity)
  have hfp_sum : Summable fun ℓ : ℕ ↦ f ℓ ^ p := by
    rw [hfp]
    have hnorm : ‖t ^ 2‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ht2_0]
    have hsplit : (fun ℓ : ℕ ↦ (ℓ + 1 : ℝ) * (t ^ 2) ^ ℓ) =
        fun ℓ : ℕ ↦ (ℓ : ℝ) * (t ^ 2) ^ ℓ + (t ^ 2) ^ ℓ := by ext ℓ; ring
    rw [hsplit]
    exact ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable).add
      (summable_geometric_of_lt_one ht2_0 ht2_1)
  have hgq_sum : Summable fun ℓ : ℕ ↦ g ℓ ^ q := by
    rw [hgq]; exact summable_geometric_of_lt_one ht2_0 ht2_1
  have hholder := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun ℓ ↦ Real.rpow_nonneg (by positivity) _)
    (fun ℓ ↦ Real.rpow_nonneg (pow_nonneg ht0 _) _) hfp_sum hgq_sum
  rw [hfg, hfp, hgq, tsum_succ_mul_geometric_of_lt_one ht2_0 ht2_1,
    tsum_geometric_of_lt_one ht2_0 ht2_1] at hholder
  simp only [one_div, inv_inv, p, q] at hholder
  calc
    ∑' ℓ : ℕ, (ℓ + 1 : ℝ) ^ β * t ^ (2 * ℓ)
        ≤ (((1 - t ^ 2) ^ 2)⁻¹) ^ β * ((1 - t ^ 2)⁻¹) ^ (1 - β) := hholder
    _ = ((1 - t ^ 2)⁻¹) ^ (2 * β) * ((1 - t ^ 2)⁻¹) ^ (1 - β) := by
        rw [← inv_pow, ← Real.rpow_natCast ((1 - t ^ 2)⁻¹) 2,
          ← Real.rpow_mul (inv_nonneg.mpr h1t2_pos.le)]
        push_cast; ring_nf
    _ = ((1 - t ^ 2)⁻¹) ^ (2 * β + (1 - β)) := by
        rw [← Real.rpow_add (inv_pos.mpr h1t2_pos)]
    _ = (1 - t ^ 2) ^ (-(1 + β)) := by
        rw [Real.inv_rpow h1t2_pos.le, ← Real.rpow_neg h1t2_pos.le]; congr 1; ring

/-- **Decay estimate (`\eqref{eq:S-decay}`):** for `0 ≤ t < 1` and `0 < 3 * α < 1`,
`‖seqSeries m K t‖ ≤ 2 * ‖m K‖ * (1 - t ^ 2) ^ (1 - 3 * α)`. -/
theorem norm_seqSeries_le {α : ℝ≥0} (hα0 : 0 < α) (hα3 : (α : ℝ) < 1 / 3) {m : ℤ → ℂ}
    {M₀ : ℝ} (hm : ∀ n : ℤ, ‖m n‖ ≤ M₀) {K : ℕ}
    (hmK : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖m ((K : ℤ) * (ℓ : ℤ))‖ ≤ 2 * ‖m (K : ℤ)‖ * (ℓ : ℝ) ^ (3 * (α : ℝ)))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ‖seqSeries m K t‖ ≤ 2 * ‖m (K : ℤ)‖ * (1 - t ^ 2) ^ (1 - 3 * (α : ℝ)) := by
  have h3α0 : 0 < 3 * (α : ℝ) := by positivity
  have h3α1 : 3 * (α : ℝ) < 1 := by linarith
  have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith
  have hsumC := summable_seqSeries_term hm K ht0 ht1
  have hsumR :
      Summable fun ℓ : ℕ ↦ 2 * ‖m (K : ℤ)‖ * ((ℓ + 1 : ℝ) ^ (3 * (α : ℝ)) * t ^ (2 * ℓ)) := by
    have hp : (3 * (α : ℝ))⁻¹.HolderConjugate (1 - 3 * (α : ℝ))⁻¹ := by
      rw [Real.holderConjugate_iff]
      exact ⟨one_lt_inv₀ h3α0 |>.mpr h3α1, by simp⟩
    have ht2_0 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_1 : t ^ 2 < 1 := by nlinarith
    have hnorm : ‖t ^ 2‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg ht2_0]
    have h1 :
        Summable fun ℓ : ℕ ↦ (((ℓ + 1 : ℝ) * t ^ (2 * ℓ)) ^ (3 * (α : ℝ))) ^ (3 * (α : ℝ))⁻¹ := by
      have : (fun ℓ : ℕ ↦ (((ℓ + 1 : ℝ) * t ^ (2 * ℓ)) ^ (3 * (α : ℝ))) ^ (3 * (α : ℝ))⁻¹) =
          fun ℓ : ℕ ↦ (ℓ : ℝ) * (t ^ 2) ^ ℓ + (t ^ 2) ^ ℓ := by
        ext ℓ
        rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ h3α0.ne', Real.rpow_one, pow_mul]; ring
      rw [this]
      exact ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable).add
        (summable_geometric_of_lt_one ht2_0 ht2_1)
    have h2 : Summable fun ℓ : ℕ ↦ ((t ^ (2 * ℓ)) ^ (1 - 3 * (α : ℝ))) ^ (1 - 3 * (α : ℝ))⁻¹ := by
      have : (fun ℓ : ℕ ↦ ((t ^ (2 * ℓ)) ^ (1 - 3 * (α : ℝ))) ^ (1 - 3 * (α : ℝ))⁻¹) =
          fun ℓ : ℕ ↦ (t ^ 2) ^ ℓ := by
        ext ℓ
        rw [← Real.rpow_mul (pow_nonneg ht0 _), mul_inv_cancel₀ (sub_ne_zero.mpr h3α1.ne'),
          Real.rpow_one, pow_mul]
      rw [this]
      exact summable_geometric_of_lt_one ht2_0 ht2_1
    have hprod := (Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hp
      (fun ℓ ↦ Real.rpow_nonneg (by positivity) _)
      (fun ℓ ↦ Real.rpow_nonneg (pow_nonneg ht0 _) _) h1 h2).1
    refine (hprod.mul_left (2 * ‖m (K : ℤ)‖)).congr fun ℓ ↦ ?_
    rw [rpow_holder_split (pow_nonneg ht0 _) (by positivity)]
  rw [seqSeries_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htsum_le :
      ‖∑' ℓ : ℕ, m ((K : ℤ) * (ℓ + 1 : ℤ)) * ((t ^ (2 * ℓ) : ℝ) : ℂ)‖ ≤
        ∑' ℓ : ℕ, 2 * ‖m (K : ℤ)‖ * ((ℓ + 1 : ℝ) ^ (3 * (α : ℝ)) * t ^ (2 * ℓ)) := by
    refine (norm_tsum_le_tsum_norm hsumC.norm).trans
      (hsumC.norm.tsum_le_tsum (fun ℓ ↦ ?_) hsumR)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0 _)]
    have hℓ := hmK (ℓ + 1) (Nat.succ_pos ℓ)
    push_cast at hℓ
    calc
      ‖m ((K : ℤ) * ((ℓ : ℤ) + 1))‖ * t ^ (2 * ℓ)
          ≤ (2 * ‖m (K : ℤ)‖ * ((ℓ : ℝ) + 1) ^ (3 * (α : ℝ))) * t ^ (2 * ℓ) :=
        mul_le_mul_of_nonneg_right hℓ (pow_nonneg ht0 _)
      _ = 2 * ‖m (K : ℤ)‖ * (((ℓ : ℝ) + 1) ^ (3 * (α : ℝ)) * t ^ (2 * ℓ)) := by ring
  calc
    (1 - t ^ 2) ^ 2 * ‖∑' ℓ : ℕ, m ((K : ℤ) * (ℓ + 1 : ℤ)) * ((t ^ (2 * ℓ) : ℝ) : ℂ)‖
        ≤ (1 - t ^ 2) ^ 2 *
            (2 * ‖m (K : ℤ)‖ * ∑' ℓ : ℕ, (ℓ + 1 : ℝ) ^ (3 * (α : ℝ)) * t ^ (2 * ℓ)) := by
          rw [← tsum_mul_left]; exact mul_le_mul_of_nonneg_left htsum_le (sq_nonneg _)
    _ ≤ (1 - t ^ 2) ^ 2 * (2 * ‖m (K : ℤ)‖ * (1 - t ^ 2) ^ (-(1 + 3 * (α : ℝ)))) := by
          gcongr; exact tsum_rpow_mul_pow_le h3α0 h3α1 ht0 ht1
    _ = 2 * ‖m (K : ℤ)‖ * ((1 - t ^ 2) ^ (2 : ℝ) * (1 - t ^ 2) ^ (-(1 + 3 * (α : ℝ)))) := by
          rw [← Real.rpow_natCast (1 - t ^ 2) 2]; push_cast; ring
    _ = 2 * ‖m (K : ℤ)‖ * (1 - t ^ 2) ^ (1 - 3 * (α : ℝ)) := by
          rw [← Real.rpow_add h1t2_pos]; congr 2; ring

end TestMapResponse

/-! ### 4. Regularity, Derivative Bounds, Winding Degree, and Lemma 3.1 -/

section RegularityAndMainLemma

/-- **Uniform bound (`\eqref{eq:k-rho-uniform}`):** `‖k_ρ(z) - 1‖ ≤ 4 |ρ|` for `|ρ| ≤ 1/2`
and `‖z‖ = 1`. -/
theorem norm_blaschkeK_sub_one_le {ρ : ℝ} (hρ : |ρ| ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖blaschkeK ρ z - 1‖ ≤ 4 * |ρ| := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have h1ρ : 1 - (ρ : ℂ) * z ≠ 0 := one_sub_mul_ne_zero (by linarith) hz
  rw [blaschkeK_sub_one hz0 h1ρ, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnum : ‖z - z⁻¹‖ ≤ 2 := by
    calc
      ‖z - z⁻¹‖ ≤ ‖z‖ + ‖z⁻¹‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_inv, hz, inv_one]; norm_num
  have hden : 1 / 2 ≤ ‖1 - (ρ : ℂ) * z‖ := by
    linarith [one_sub_abs_le_norm_one_sub_mul (a := ρ) hz]
  calc
    |ρ| * ‖z - z⁻¹‖ / ‖1 - (ρ : ℂ) * z‖
        ≤ |ρ| * 2 / (1 / 2) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (abs_nonneg _))
        (by norm_num) hden
    _ = 4 * |ρ| := by ring

/-- Complex differentiability and derivative formula for `blaschkeK ρ` away from `0` and `ρ⁻¹`. -/
theorem hasDerivAt_blaschkeK {ρ : ℝ} {z : ℂ} (hz0 : z ≠ 0) (h1ρ : 1 - (ρ : ℂ) * z ≠ 0) :
    HasDerivAt (blaschkeK ρ)
      ((ρ : ℂ) * (1 - 2 * (ρ : ℂ) * z + z ^ 2) / (z * (1 - (ρ : ℂ) * z)) ^ 2) z := by
  have heq : blaschkeK ρ = fun w : ℂ ↦ (w - (ρ : ℂ)) / (w * (1 - (ρ : ℂ) * w)) := by
    ext w; rw [blaschkeK_def, blaschkeFactor_def, div_div, mul_comm w]
  rw [heq]
  have hnum : HasDerivAt (fun w : ℂ ↦ w - (ρ : ℂ)) 1 z := (hasDerivAt_id z).sub_const _
  have hlin : HasDerivAt (fun w : ℂ ↦ (1 : ℂ) - (ρ : ℂ) * w) (0 - (ρ : ℂ) * 1) z :=
    (hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul (ρ : ℂ))
  have hden : HasDerivAt (fun w : ℂ ↦ w * (1 - (ρ : ℂ) * w))
      (1 * (1 - (ρ : ℂ) * z) + z * (0 - (ρ : ℂ) * 1)) z :=
    (hasDerivAt_id z).mul hlin
  have hq := hnum.div hden (mul_ne_zero hz0 h1ρ)
  convert hq using 1; ring

/-- **Derivative bound (`\eqref{eq:k-rho-derivative}`):** `‖deriv (blaschkeK ρ) z‖ ≤ 12 |ρ|`
for `|ρ| ≤ 1/2` and `‖z‖ = 1`. -/
theorem norm_deriv_blaschkeK_le {ρ : ℝ} (hρ : |ρ| ≤ 1 / 2) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖deriv (blaschkeK ρ) z‖ ≤ 12 * |ρ| := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have h1ρ : 1 - (ρ : ℂ) * z ≠ 0 := one_sub_mul_ne_zero (by linarith) hz
  rw [(hasDerivAt_blaschkeK hz0 h1ρ).deriv, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, norm_pow, norm_mul, hz, one_mul]
  have hnum : ‖1 - 2 * (ρ : ℂ) * z + z ^ 2‖ ≤ 3 := by
    calc
      ‖1 - 2 * (ρ : ℂ) * z + z ^ 2‖
          ≤ ‖(1 : ℂ) - 2 * (ρ : ℂ) * z‖ + ‖z ^ 2‖ := norm_add_le _ _
      _ ≤ ‖(1 : ℂ)‖ + ‖2 * (ρ : ℂ) * z‖ + ‖z‖ ^ 2 := by
          rw [norm_pow]
          linarith [norm_sub_le (1 : ℂ) (2 * (ρ : ℂ) * z)]
      _ = 1 + 2 * |ρ| * 1 + 1 ^ 2 := by simp [Complex.norm_real, Real.norm_eq_abs, hz]
      _ ≤ 3 := by linarith
  have hden : 1 / 4 ≤ ‖1 - (ρ : ℂ) * z‖ ^ 2 := by
    have h1 : 1 / 2 ≤ ‖1 - (ρ : ℂ) * z‖ := by
      linarith [one_sub_abs_le_norm_one_sub_mul (a := ρ) hz]
    nlinarith
  calc
    |ρ| * ‖1 - 2 * (ρ : ℂ) * z + z ^ 2‖ / ‖1 - (ρ : ℂ) * z‖ ^ 2
        ≤ |ρ| * 3 / (1 / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (abs_nonneg _))
        (by norm_num) hden
    _ = 12 * |ρ| := by ring

/-- Derivative formula for `t ↦ blaschkeFactor b (Complex.exp (Complex.I * (c * t)))`. -/
theorem hasDerivAt_blaschkeFactor_exp {b c : ℝ} (hb : |b| < 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ blaschkeFactor b (Complex.exp (Complex.I * ((c * s : ℝ) : ℂ))))
      (Complex.I * (c : ℂ) * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ)) *
        ((1 - b ^ 2 : ℝ) : ℂ) /
        (1 - (b : ℂ) * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))) ^ 2) t := by
  set u : ℝ → ℂ := fun s ↦ Complex.exp (Complex.I * ((c * s : ℝ) : ℂ))
  have hu : HasDerivAt u (Complex.I * (c : ℂ) * u t) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * ((c * s : ℝ) : ℂ)) (Complex.I * (c : ℂ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ((c * s : ℝ) : ℂ)) (c : ℂ) t := by
        simpa using ((hasDerivAt_id t).const_mul c).ofReal_comp
      simpa [mul_assoc] using h1.const_mul Complex.I
    simpa [u, mul_comm (Complex.exp _)] using hlin.cexp
  have h1b : 1 - (b : ℂ) * u t ≠ 0 :=
    one_sub_mul_ne_zero hb (Complex.norm_exp_I_mul_ofReal _)
  have hnum : HasDerivAt (fun s ↦ u s - (b : ℂ)) (Complex.I * (c : ℂ) * u t) t :=
    hu.sub_const _
  have hden : HasDerivAt (fun s ↦ 1 - (b : ℂ) * u s)
      (0 - (b : ℂ) * (Complex.I * (c : ℂ) * u t)) t :=
    (hasDerivAt_const t (1 : ℂ)).sub (hu.const_mul (b : ℂ))
  have hq := hnum.div hden h1b
  convert hq using 1
  · ext s; dsimp only [Pi.div_apply, u]; rw [blaschkeFactor_def]
  · dsimp only [u]; push_cast; ring

/-- **Blaschke factor derivative bound:** for `0 ≤ b ≤ t_* < 1` and `0 ≤ c`,
`‖deriv (fun s ↦ blaschkeFactor b (exp (I * (c * s)))) t‖ ≤ c * ((1 + t_*) / (1 - t_*))`. -/
theorem norm_deriv_blaschkeFactor_exp_le {b tStar c : ℝ} (hb0 : 0 ≤ b) (hbt : b ≤ tStar)
    (ht1 : tStar < 1) (hc : 0 ≤ c) (t : ℝ) :
    ‖deriv (fun s : ℝ ↦ blaschkeFactor b (Complex.exp (Complex.I * ((c * s : ℝ) : ℂ)))) t‖ ≤
      c * ((1 + tStar) / (1 - tStar)) := by
  have hb1 : b < 1 := lt_of_le_of_lt hbt ht1
  have hbabs : |b| < 1 := by rwa [abs_of_nonneg hb0]
  have h1b2 : 0 ≤ 1 - b ^ 2 := by nlinarith
  rw [(hasDerivAt_blaschkeFactor_exp hbabs t).deriv, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
    Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg h1b2, norm_pow]
  have hden : (1 - b) ^ 2 ≤ ‖1 - (b : ℂ) * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))‖ ^ 2 := by
    have h1 : 1 - b ≤ ‖1 - (b : ℂ) * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))‖ := by
      have := one_sub_abs_le_norm_one_sub_mul (a := b) (Complex.norm_exp_I_mul_ofReal (c * t))
      rwa [abs_of_nonneg hb0] at this
    nlinarith
  have h1b_pos : 0 < 1 - b := by linarith
  have h1t_pos : 0 < 1 - tStar := by linarith
  have hfrac : (1 - b ^ 2) / (1 - b) ^ 2 ≤ (1 + tStar) / (1 - tStar) := by
    have heq : (1 - b ^ 2) / (1 - b) ^ 2 = (1 + b) / (1 - b) := by
      have : 1 - b ≠ 0 := h1b_pos.ne'; field_simp [this]; ring
    rw [heq, div_le_div_iff₀ h1b_pos h1t_pos]; nlinarith
  calc
    c * (1 - b ^ 2) / ‖1 - (b : ℂ) * Complex.exp (Complex.I * ((c * t : ℝ) : ℂ))‖ ^ 2
        ≤ c * (1 - b ^ 2) / (1 - b) ^ 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hc h1b2) (sq_pos_of_pos h1b_pos) hden
    _ = c * ((1 - b ^ 2) / (1 - b) ^ 2) := mul_div_assoc _ _ _
    _ ≤ c * ((1 + tStar) / (1 - tStar)) := mul_le_mul_of_nonneg_left hfrac hc

/-- Smoothness (`ContDiff ℝ ⊤`) of `t ↦ blaschkeTestFun K a b (t : AddCircle (2 * π))`. -/
theorem contDiff_blaschkeTestFun (K : ℕ) {a b : ℝ} (ha : |a| < 1) (hb : |b| < 1) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ blaschkeTestFun K a b (t : AddCircle (2 * Real.pi))) := by
  have hexp : ContDiff ℝ ⊤ (fun t : ℝ ↦ Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ))) := by
    refine Complex.contDiff_exp.comp ((contDiff_const (𝕜 := ℝ)).mul ?_)
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_const (𝕜 := ℝ)).mul contDiff_id)
  have hfac (c : ℝ) (hc : |c| < 1) :
      ContDiff ℝ ⊤ (fun t : ℝ ↦
        blaschkeFactor c (Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ)))) := by
    have heq1 : (fun t : ℝ ↦
          blaschkeFactor c (Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ)))) =
        fun t : ℝ ↦
          (Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ)) - (c : ℂ)) *
            ((1 : ℂ) - (c : ℂ) * Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ)))⁻¹ := by
      ext t; rw [blaschkeFactor_def, div_eq_mul_inv]
    have hnum : ContDiff ℝ ⊤ (fun t : ℝ ↦
        Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ)) - (c : ℂ)) :=
      hexp.sub (contDiff_const (𝕜 := ℝ))
    have hden : ContDiff ℝ ⊤ (fun t : ℝ ↦
        (1 : ℂ) - (c : ℂ) * Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ))) :=
      (contDiff_const (𝕜 := ℝ)).sub ((contDiff_const (𝕜 := ℝ)).mul hexp)
    rw [heq1]
    exact hnum.mul (hden.inv fun t ↦
      one_sub_mul_ne_zero hc (Complex.norm_exp_I_mul_ofReal ((K : ℝ) * t)))
  have heq : (fun t : ℝ ↦ blaschkeTestFun K a b (t : AddCircle (2 * Real.pi))) =
      fun t : ℝ ↦
        blaschkeFactor a (Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ))) *
          (blaschkeFactor b (Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ))))⁻¹ := by
    ext t; rw [blaschkeTestFun_def, blaschkeQuotient_def, fourier_coe_eq_exp, div_eq_mul_inv]; simp
  rw [heq]
  exact (hfac a ha).mul ((hfac b hb).inv fun t ↦
    blaschkeFactor_ne_zero hb (Complex.norm_exp_I_mul_ofReal ((K : ℝ) * t)))

/-- Lipschitz constant on `AddCircle (2 * π)` for `blaschkeTestFun K a b` when `0 ≤ a, b ≤ t_* < 1`
and `|ρ| ≤ 1/2`. -/
theorem lipschitzWith_blaschkeTestFun (K : ℕ) {a b tStar : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ tStar)
    (hb0 : 0 ≤ b) (hbt : b ≤ tStar) (ht1 : tStar < 1) (hρ : |blaschkeRho a b| ≤ 1 / 2) :
    LipschitzWith
      ⟨12 * |blaschkeRho a b| * ((K : ℝ) * ((1 + tStar) / (1 - tStar))), by
        have h1t : 0 < 1 - tStar := by linarith
        exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (mul_nonneg (Nat.cast_nonneg K) (div_nonneg (by linarith) h1t.le))⟩
      (blaschkeTestFun K a b) := by
  have ha1 : |a| < 1 := by rw [abs_of_nonneg ha0]; exact lt_of_le_of_lt hat ht1
  have hb1 : |b| < 1 := by rw [abs_of_nonneg hb0]; exact lt_of_le_of_lt hbt ht1
  have h1t : 0 < 1 - tStar := by linarith
  set g : ℝ → ℂ := fun t ↦ blaschkeTestFun K a b (t : AddCircle (2 * Real.pi))
  have hg_smooth : ContDiff ℝ ⊤ g := contDiff_blaschkeTestFun K ha1 hb1
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun t ↦ by
    simp only [g, AddCircle.coe_add_period]
  have hg_lift : hg_per.lift = blaschkeTestFun K a b := by
    ext x; induction x using QuotientAddGroup.induction_on with | H t => rfl
  rw [← hg_lift]
  refine lipschitzWith_lift_of_periodic hg_per ?_
  refine lipschitzWith_of_nnNorm_deriv_le hg_diff fun t ↦ ?_
  change ‖deriv g t‖ ≤ 12 * |blaschkeRho a b| * ((K : ℝ) * ((1 + tStar) / (1 - tStar)))
  set u : ℝ → ℂ := fun s ↦ blaschkeFactor b (Complex.exp (Complex.I * (((K : ℝ) * s : ℝ) : ℂ)))
  have hg_eq : g = fun s ↦ blaschkeK (blaschkeRho a b) (u s) := by
    ext s; dsimp [g, u]
    rw [blaschkeTestFun_def, fourier_coe_eq_exp,
      blaschkeQuotient_eq_blaschkeK_comp ha1 hb1 (Complex.norm_exp_I_mul_ofReal _)]
    simp
  have hu_norm : ‖u t‖ = 1 := norm_blaschkeFactor_eq_one hb1 (Complex.norm_exp_I_mul_ofReal _)
  have hu0 : u t ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have h1ρ : 1 - (blaschkeRho a b : ℂ) * u t ≠ 0 := one_sub_mul_ne_zero (by linarith) hu_norm
  have hK_deriv : HasDerivAt (blaschkeK (blaschkeRho a b))
      ((blaschkeRho a b : ℂ) * (1 - 2 * (blaschkeRho a b : ℂ) * u t + u t ^ 2) /
        (u t * (1 - (blaschkeRho a b : ℂ) * u t)) ^ 2) (u t) :=
    hasDerivAt_blaschkeK hu0 h1ρ
  have hu_deriv : HasDerivAt u
      (Complex.I * ((K : ℝ) : ℂ) * Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ)) *
        ((1 - b ^ 2 : ℝ) : ℂ) /
        (1 - (b : ℂ) * Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ))) ^ 2) t :=
    hasDerivAt_blaschkeFactor_exp (c := (K : ℝ)) hb1 t
  have hcomp : HasDerivAt (fun s ↦ blaschkeK (blaschkeRho a b) (u s))
      (((blaschkeRho a b : ℂ) * (1 - 2 * (blaschkeRho a b : ℂ) * u t + u t ^ 2) /
        (u t * (1 - (blaschkeRho a b : ℂ) * u t)) ^ 2) *
       (Complex.I * ((K : ℝ) : ℂ) * Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ)) *
        ((1 - b ^ 2 : ℝ) : ℂ) /
        (1 - (b : ℂ) * Complex.exp (Complex.I * (((K : ℝ) * t : ℝ) : ℂ))) ^ 2)) t :=
    HasDerivAt.comp t hK_deriv hu_deriv
  rw [hg_eq, hcomp.deriv, norm_mul, ← hK_deriv.deriv, ← hu_deriv.deriv]
  exact mul_le_mul (norm_deriv_blaschkeK_le hρ hu_norm)
    (norm_deriv_blaschkeFactor_exp_le hb0 hbt ht1 (Nat.cast_nonneg K) t)
    (norm_nonneg _) (by positivity)

/-- Bundled element `blaschkeCircleHolder K a b hα : CircleHolder α` for `0 ≤ a, b ≤ t_* < 1`
and `|ρ| ≤ 1/2`. -/
@[expose] def blaschkeCircleHolder {α : ℝ≥0} (hα : α ≤ 1) (K : ℕ) {a b tStar : ℝ} (ha0 : 0 ≤ a)
    (hat : a ≤ tStar) (hb0 : 0 ≤ b) (hbt : b ≤ tStar) (ht1 : tStar < 1)
    (hρ : |blaschkeRho a b| ≤ 1 / 2) : CircleHolder α :=
  have ha1 : |a| < 1 := by rw [abs_of_nonneg ha0]; exact lt_of_le_of_lt hat ht1
  have hb1 : |b| < 1 := by rw [abs_of_nonneg hb0]; exact lt_of_le_of_lt hbt ht1
  have hlip := lipschitzWith_blaschkeTestFun K ha0 hat hb0 hbt ht1 hρ
  CircleHolder.mk
    (ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (blaschkeTestFun K a b)
        hlip.continuous 1 fun x ↦ (norm_blaschkeTestFun_eq_one K ha1 hb1 x).le)
      (by
        have h := TauCeti.holderWith_of_lipschitzWith hα zero_le_one
          (fun x ↦ (norm_blaschkeTestFun_eq_one K ha1 hb1 x).le) hlip
        simpa using h.memHolder))
    (fun x ↦ by
      rw [ofBoundedContinuousFunction_apply]
      exact norm_blaschkeTestFun_eq_one K ha1 hb1 x)

@[simp]
theorem blaschkeCircleHolder_apply {α : ℝ≥0} (hα : α ≤ 1) (K : ℕ) {a b tStar : ℝ} (ha0 : 0 ≤ a)
    (hat : a ≤ tStar) (hb0 : 0 ≤ b) (hbt : b ≤ tStar) (ht1 : tStar < 1)
    (hρ : |blaschkeRho a b| ≤ 1 / 2) (x : AddCircle (2 * Real.pi)) :
    blaschkeCircleHolder hα K ha0 hat hb0 hbt ht1 hρ x = blaschkeTestFun K a b x := by
  change (ofBoundedContinuousFunction _ _ : AddCircle (2 * Real.pi) → ℂ) x =
    blaschkeTestFun K a b x
  rw [ofBoundedContinuousFunction_apply]; rfl

/-- `blaschkeCircleHolder` has topological winding degree `0` (`\eqref{eq:H-degree}`). -/
theorem deg_blaschkeCircleHolder {α : ℝ≥0} (hα : α ≤ 1) (K : ℕ) {a b tStar : ℝ} (ha0 : 0 ≤ a)
    (hat : a ≤ tStar) (hb0 : 0 ≤ b) (hbt : b ≤ tStar) (ht1 : tStar < 1)
    (hρ : |blaschkeRho a b| ≤ 1 / 2) :
    (blaschkeCircleHolder hα K ha0 hat hb0 hbt ht1 hρ).deg = 0 := by
  have ha1 : a < 1 := lt_of_le_of_lt hat ht1
  have hb1 : b < 1 := lt_of_le_of_lt hbt ht1
  have hsa (s : unitInterval) : |(s : ℝ) * a| < 1 := by
    rw [abs_of_nonneg (mul_nonneg s.2.1 ha0)]; nlinarith [s.2.2]
  have hsb (s : unitInterval) : |(s : ℝ) * b| < 1 := by
    rw [abs_of_nonneg (mul_nonneg s.2.1 hb0)]; nlinarith [s.2.2]
  have hz_norm (x : AddCircle (2 * Real.pi)) :
      ‖_root_.fourier (T := 2 * Real.pi) (K : ℤ) x‖ = 1 := by
    rw [fourier_apply, Circle.norm_coe]
  have hcont_fun : Continuous fun p : unitInterval × AddCircle (2 * Real.pi) ↦
      blaschkeTestFun K ((p.1 : ℝ) * a) ((p.1 : ℝ) * b) p.2 := by
    have hz_cont : Continuous fun p : unitInterval × AddCircle (2 * Real.pi) ↦
        _root_.fourier (T := 2 * Real.pi) (K : ℤ) p.2 :=
      (_root_.fourier (T := 2 * Real.pi) (K : ℤ)).continuous.comp continuous_snd
    have hsa_cont : Continuous fun p : unitInterval × AddCircle (2 * Real.pi) ↦
        (((p.1 : ℝ) * a : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    have hsb_cont : Continuous fun p : unitInterval × AddCircle (2 * Real.pi) ↦
        (((p.1 : ℝ) * b : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    simp only [blaschkeTestFun_def, blaschkeQuotient_def, blaschkeFactor_def]
    refine ((hz_cont.sub hsa_cont).div (continuous_const.sub (hsa_cont.mul hz_cont))
      fun p ↦ one_sub_mul_ne_zero (hsa p.1) (hz_norm p.2)).div
      ((hz_cont.sub hsb_cont).div (continuous_const.sub (hsb_cont.mul hz_cont))
      fun p ↦ one_sub_mul_ne_zero (hsb p.1) (hz_norm p.2))
      fun p ↦ blaschkeFactor_ne_zero (hsb p.1) (hz_norm p.2)
  let Φ : C(unitInterval × AddCircle (2 * Real.pi), Circle) :=
    ⟨fun p ↦ ⟨blaschkeTestFun K ((p.1 : ℝ) * a) ((p.1 : ℝ) * b) p.2,
      mem_sphere_zero_iff_norm.mpr
        (norm_blaschkeTestFun_eq_one K (hsa p.1) (hsb p.1) p.2)⟩,
      hcont_fun.subtype_mk _⟩
  rw [CircleHolder.deg_def, ← circleMapDegree_one (T := 2 * Real.pi)]
  symm
  refine circleMapDegree_eq_of_homotopic ⟨⟨Φ, ?_, ?_⟩⟩
  · intro x
    ext
    change blaschkeTestFun K (0 * a) (0 * b) x = 1
    rw [blaschkeTestFun_def, blaschkeQuotient_def, blaschkeFactor_def, blaschkeFactor_def]
    simp only [zero_mul, Complex.ofReal_zero, sub_zero, div_one]
    exact div_self (norm_ne_zero_iff.mp (by rw [hz_norm x]; exact one_ne_zero))
  · intro x
    ext
    simp only [Φ, Set.Icc.coe_one, one_mul,
      CircleHolder.coe_toCircleMap_apply, blaschkeCircleHolder_apply]

/-- **`C^{0,α}` distance bound to `1` (`\eqref{eq:H-small}`):**
`dist H 1 ≤ (4 + 2^(1 - α) * 4^(1 - α) * (12 * ((1 + t_*) / (1 - t_*)))^α) * K^α * |ρ|`. -/
theorem dist_blaschkeCircleHolder_one_le {α : ℝ≥0} (hα : α ≤ 1) {K : ℕ} (hK : 1 ≤ K)
    {a b tStar : ℝ} (ha0 : 0 ≤ a) (hat : a ≤ tStar) (hb0 : 0 ≤ b) (hbt : b ≤ tStar)
    (ht1 : tStar < 1) (hρ : |blaschkeRho a b| ≤ 1 / 2) :
    dist (blaschkeCircleHolder hα K ha0 hat hb0 hbt ht1 hρ) 1 ≤
      (4 + 2 ^ (1 - (α : ℝ)) * 4 ^ (1 - (α : ℝ)) *
        (12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ)) *
        (K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| := by
  set H := blaschkeCircleHolder hα K ha0 hat hb0 hbt ht1 hρ
  have hb1 : |b| < 1 := by rw [abs_of_nonneg hb0]; exact lt_of_le_of_lt hbt ht1
  have h1t : 0 < 1 - tStar := by linarith
  have hratio_nn : 0 ≤ (1 + tStar) / (1 - tStar) := div_nonneg (by linarith) h1t.le
  have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pow_ge1 : (1 : ℝ) ≤ (K : ℝ) ^ (α : ℝ) := Real.one_le_rpow hK_ge1 (NNReal.coe_nonneg α)
  have hunif : ∀ x : AddCircle (2 * Real.pi), ‖(H.toHolder - 1) x‖ ≤ 4 * |blaschkeRho a b| := by
    intro x
    rw [TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.one_apply, CircleHolder.coe_toHolder,
      blaschkeCircleHolder_apply, blaschkeTestFun_def,
      blaschkeQuotient_eq_blaschkeK_comp
        (by rw [abs_of_nonneg ha0]; exact lt_of_le_of_lt hat ht1) hb1
        (by rw [fourier_apply, Circle.norm_coe])]
    exact norm_blaschkeK_sub_one_le hρ
      (norm_blaschkeFactor_eq_one hb1 (by rw [fourier_apply, Circle.norm_coe]))
  have hsup : ‖(H.toHolder - 1).toBoundedContinuousFunction‖ ≤ 4 * |blaschkeRho a b| := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦ ?_
    simpa [toBoundedContinuousFunction_apply] using hunif x
  have hlip : LipschitzWith
      ⟨12 * |blaschkeRho a b| * ((K : ℝ) * ((1 + tStar) / (1 - tStar))),
        mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
          (mul_nonneg (Nat.cast_nonneg K) hratio_nn)⟩
      ((H.toHolder - 1 : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) :
        AddCircle (2 * Real.pi) → ℂ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hxy : dist ((H.toHolder - 1) x) ((H.toHolder - 1) y) =
        dist (blaschkeTestFun K a b x) (blaschkeTestFun K a b y) := by
      simp only [dist_eq_norm, TauCeti.HolderSpace.sub_apply, TauCeti.HolderSpace.one_apply,
        CircleHolder.coe_toHolder, sub_sub_sub_cancel_right]
      rw [blaschkeCircleHolder_apply, blaschkeCircleHolder_apply]
    rw [hxy]
    exact (lipschitzWith_blaschkeTestFun K ha0 hat hb0 hbt ht1 hρ).dist_le_mul x y
  have hsemi := nnHolderNorm_le_two_rpow_mul_lipschitz hα (by positivity) hunif hlip
  have hsemi' :
      (nnHolderNorm α ((H.toHolder - 1 : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) :
        AddCircle (2 * Real.pi) → ℂ) : ℝ) ≤
      2 ^ (1 - (α : ℝ)) * 4 ^ (1 - (α : ℝ)) * (12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ) *
        (K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| := by
    calc
      (nnHolderNorm α ((H.toHolder - 1 : TauCeti.HolderSpace α (AddCircle (2 * Real.pi)) ℂ) :
          AddCircle (2 * Real.pi) → ℂ) : ℝ)
          ≤ 2 ^ (1 - (α : ℝ)) * (4 * |blaschkeRho a b|) ^ (1 - (α : ℝ)) *
              (12 * |blaschkeRho a b| * ((K : ℝ) * ((1 + tStar) / (1 - tStar)))) ^ (α : ℝ) := hsemi
      _ = 2 ^ (1 - (α : ℝ)) * (4 ^ (1 - (α : ℝ)) * |blaschkeRho a b| ^ (1 - (α : ℝ))) *
            ((12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ) *
              ((K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| ^ (α : ℝ))) := by
          rw [Real.mul_rpow (by norm_num) (abs_nonneg _),
            show 12 * |blaschkeRho a b| * ((K : ℝ) * ((1 + tStar) / (1 - tStar))) =
              (12 * ((1 + tStar) / (1 - tStar))) * ((K : ℝ) * |blaschkeRho a b|) by ring,
            Real.mul_rpow (mul_nonneg (by norm_num) hratio_nn)
              (mul_nonneg (Nat.cast_nonneg K) (abs_nonneg _)),
            Real.mul_rpow (Nat.cast_nonneg K) (abs_nonneg _)]
      _ = 2 ^ (1 - (α : ℝ)) * 4 ^ (1 - (α : ℝ)) * (12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ) *
            (K : ℝ) ^ (α : ℝ) *
            (|blaschkeRho a b| ^ (1 - (α : ℝ)) * |blaschkeRho a b| ^ (α : ℝ)) := by ring
      _ = 2 ^ (1 - (α : ℝ)) * 4 ^ (1 - (α : ℝ)) * (12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ) *
            (K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| := by
          rw [← Real.rpow_add' (abs_nonneg _) (by norm_num), sub_add_cancel, Real.rpow_one]
  rw [CircleHolder.dist_eq_norm, CircleHolder.toHolder_one, norm_def]
  calc
    ‖(H.toHolder - 1).toBoundedContinuousFunction‖ +
        (nnHolderNorm α ((H.toHolder - 1).toBoundedContinuousFunction :
          AddCircle (2 * Real.pi) → ℂ) : ℝ)
        ≤ 4 * |blaschkeRho a b| +
            2 ^ (1 - (α : ℝ)) * 4 ^ (1 - (α : ℝ)) *
              (12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ) *
              (K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| := by
          rw [coe_toBoundedContinuousFunction]; exact add_le_add hsup hsemi'
    _ ≤ 4 * ((K : ℝ) ^ (α : ℝ) * |blaschkeRho a b|) +
          2 ^ (1 - (α : ℝ)) * 4 ^ (1 - (α : ℝ)) *
            (12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ) *
            (K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| := by
          have : |blaschkeRho a b| ≤ (K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| :=
            le_mul_of_one_le_left (abs_nonneg _) hK_pow_ge1
          linarith
    _ = (4 + 2 ^ (1 - (α : ℝ)) * 4 ^ (1 - (α : ℝ)) *
          (12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ)) *
          (K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| := by ring

/-- **Lemma 3.1 (`\label{lem:test-map}`, `\eqref{eq:H-degree}`--`\eqref{eq:H-response}`):**
For `0 < α < 1/3`, there exist `c, C, η₀ > 0` depending only on `α` such that for every bounded
odd sequence `m : ℤ → ℂ` and every `0 < η < η₀`, there exists `H : CircleHolder α` which is
smooth (`ContDiff ℝ ⊤`), has winding degree `0`, satisfies `dist H 1 ≤ C * η`, and achieves
`‖∑' n : ℤ, m n * ‖fourierCoeff H n‖ ^ 2‖ ≥ c * η ^ 3 * oddFreqSup α m`. -/
theorem exists_circleHolder_testMap {α : ℝ≥0} (hα0 : 0 < α) (hα3 : (α : ℝ) < 1 / 3) :
    ∃ c C η₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < η₀ ∧
      ∀ (m : ℤ → ℂ), (∃ M₀ : ℝ, ∀ n : ℤ, ‖m n‖ ≤ M₀) → (∀ n : ℤ, m (-n) = -m n) →
        ∀ (η : ℝ), 0 < η → η < η₀ →
        ∃ H : CircleHolder α,
          ContDiff ℝ ⊤ (fun t : ℝ ↦ (H (t : AddCircle (2 * Real.pi)) : ℂ)) ∧
          H.deg = 0 ∧
          dist H 1 ≤ C * η ∧
          c * η ^ 3 * oddFreqSup α m ≤
            ‖∑' n : ℤ, m n * (‖fourierCoeff (H : AddCircle (2 * Real.pi) → ℂ) n‖ ^ 2 : ℂ)‖ := by
  have hα_le1 : α ≤ 1 := by
    exact_mod_cast (show (α : ℝ) ≤ 1 by linarith [show (0 : ℝ) < α from hα0])
  set β : ℝ := 1 - 3 * (α : ℝ)
  have hβ0 : 0 < β := by dsimp [β]; linarith [show (0 : ℝ) < α from hα0]
  have hβ1 : β < 1 := by dsimp [β]; linarith [show (0 : ℝ) < α from hα0]
  set rStar : ℝ := (1 / 8 : ℝ) ^ (1 / β)
  have hrStar_pos : 0 < rStar := Real.rpow_pos_of_pos (by norm_num) _
  have hrStar_lt1 : rStar < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hβ0)
  set tStar : ℝ := Real.sqrt (1 - rStar)
  have htStar_pos : 0 < tStar := Real.sqrt_pos.mpr (by linarith)
  have htStar_lt1 : tStar < 1 := Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  have htStar_sq : 1 - tStar ^ 2 = rStar := by dsimp [tStar]; rw [Real.sq_sqrt (by linarith)]; ring
  have htStar_rpow : (1 - tStar ^ 2) ^ β = 1 / 8 := by
    rw [htStar_sq]; dsimp [rStar]
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ0.ne', Real.rpow_one]
  set L : ℝ := Real.artanh tStar
  have hL_pos : 0 < L := Real.artanh_pos ⟨htStar_pos, htStar_lt1⟩
  set η₀ : ℝ := min L (1 / 2)
  have hη₀_pos : 0 < η₀ := lt_min hL_pos (by norm_num)
  set C : ℝ :=
    4 + 2 ^ (1 - (α : ℝ)) * 4 ^ (1 - (α : ℝ)) * (12 * ((1 + tStar) / (1 - tStar))) ^ (α : ℝ)
  have h1tStar : 0 < 1 - tStar := by linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity
  set c : ℝ := 3 / (256 * L)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, C, η₀, hc_pos, hC_pos, hη₀_pos, ?_⟩
  intro m ⟨M₀, hm⟩ hm_odd η hη_pos hη_lt
  rcases eq_or_lt_of_le (oddFreqSup_nonneg α m) with hA0 | hA_pos
  · refine ⟨1, ?_, CircleHolder.deg_one, ?_, ?_⟩
    · simp only [CircleHolder.one_apply]; exact contDiff_const
    · rw [dist_self]; positivity
    · rw [← hA0, mul_zero]; exact norm_nonneg _
  · obtain ⟨K, hK1, hMK, hmK⟩ := exists_pos_nat_mul_rpow_le_norm (α := α) hm hA_pos
    have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    set δ : ℝ := η * (K : ℝ) ^ (-(α : ℝ))
    have hK_neg_le1 : (K : ℝ) ^ (-(α : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hK_ge1 (neg_nonpos.mpr (NNReal.coe_nonneg α))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_η : δ ≤ η := mul_le_of_le_one_right hη_pos.le hK_neg_le1
    have hδ_le_L : δ ≤ L := (hδ_le_η.trans hη_lt.le).trans (min_le_left _ _)
    have hδ_le_half : δ ≤ 1 / 2 := (hδ_le_η.trans hη_lt.le).trans (min_le_right _ _)
    set J : ℕ := Nat.ceil (L / δ)
    have hJ_pos : 1 ≤ J := Nat.ceil_pos.mpr (div_pos hL_pos hδ_pos)
    have hJ_ge : L / δ ≤ (J : ℝ) := Nat.le_ceil _
    have hJ_lt : (J : ℝ) < L / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hL_pos.le hδ_pos.le)
    have hJδ2 : (J : ℝ) * δ ≤ 2 * L := by
      rw [div_add_one hδ_pos.ne'] at hJ_lt
      have : (J : ℝ) * δ < L + δ := (lt_div_iff₀ hδ_pos).mp hJ_lt
      linarith
    have hJ_le_two : (J : ℝ) ≤ (2 * L) / δ := (le_div_iff₀ hδ_pos).mpr hJδ2
    set Δ : ℝ := L / (J : ℝ)
    have hΔ_pos : 0 < Δ := div_pos hL_pos (by positivity)
    have hJδ : L ≤ (J : ℝ) * δ := (div_le_iff₀ hδ_pos).mp hJ_ge
    have hΔ_le_δ : Δ ≤ δ := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hδ_le_2Δ : δ / 2 ≤ Δ := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    set tGrid : ℕ → ℝ := fun j ↦ Real.tanh ((j : ℝ) * Δ)
    have htGrid0 : tGrid 0 = 0 := by simp [tGrid]
    have htGridJ : tGrid J = tStar := by
      dsimp [tGrid, Δ]
      rw [mul_div_cancel₀ _ (by positivity), Real.tanh_artanh ⟨by linarith, htStar_lt1⟩]
    have htGrid_lt (j : ℕ) (hj : j ≤ J) : tGrid j ≤ tStar := by
      rw [← htGridJ]
      exact Real.tanh_strictMono.monotone
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hΔ_pos.le)
    have htGrid_nonneg (j : ℕ) : 0 ≤ tGrid j :=
      Real.tanh_nonneg (mul_nonneg (Nat.cast_nonneg j) hΔ_pos.le)
    have hρ_eq (j : ℕ) : blaschkeRho (tGrid (j + 1)) (tGrid j) = Real.tanh Δ := by
      have h1 : tGrid (j + 1) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      have h2 : tGrid j ∈ Set.Ioo (-1 : ℝ) 1 := ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
      have hsub := Real.artanh_sub h1 h2
      dsimp [tGrid] at hsub
      rw [Real.artanh_tanh, Real.artanh_tanh] at hsub
      have harg : ((j + 1 : ℕ) : ℝ) * Δ - (j : ℝ) * Δ = Δ := by push_cast; ring
      rw [harg] at hsub
      have htan := congrArg Real.tanh hsub
      rw [Real.tanh_artanh (Real.sub_div_one_sub_mul_mem_Ioo h1 h2)] at htan
      exact htan.symm
    have htanh_le_δ : Real.tanh Δ ≤ δ := (Real.tanh_le_self hΔ_pos.le).trans hΔ_le_δ
    have hδ_le_tanh : δ / 4 ≤ Real.tanh Δ := by
      have htΔ_nn : 0 ≤ Real.tanh Δ := Real.tanh_nonneg hΔ_pos.le
      have htΔ_half : Real.tanh Δ ≤ 1 / 2 :=
        (Real.tanh_le_self hΔ_pos.le).trans (hΔ_le_δ.trans hδ_le_half)
      have hart := Real.artanh_le_self_div_one_sub_sq htΔ_nn (by linarith)
      rw [Real.artanh_tanh] at hart
      have hden_pos : 0 < 1 - (Real.tanh Δ) ^ 2 := by nlinarith
      have h1 : Δ * (1 - (Real.tanh Δ) ^ 2) ≤ Real.tanh Δ := (le_div_iff₀ hden_pos).mp hart
      have h2 : (3 / 4 : ℝ) ≤ 1 - (Real.tanh Δ) ^ 2 := by nlinarith
      nlinarith
    have hS_drop : (3 / 4) * ‖m (K : ℤ)‖ ≤ ‖seqSeries m K tStar - seqSeries m K 0‖ := by
      have hSt : ‖seqSeries m K tStar‖ ≤ (1 / 4) * ‖m (K : ℤ)‖ := by
        calc
          ‖seqSeries m K tStar‖ ≤ 2 * ‖m (K : ℤ)‖ * (1 - tStar ^ 2) ^ (1 - 3 * (α : ℝ)) :=
            norm_seqSeries_le hα0 hα3 hm hmK htStar_pos.le htStar_lt1
          _ = 2 * ‖m (K : ℤ)‖ * (1 / 8) := by rw [htStar_rpow]
          _ = (1 / 4) * ‖m (K : ℤ)‖ := by ring
      have h0 : ‖seqSeries m K 0‖ - ‖seqSeries m K tStar‖ ≤
          ‖seqSeries m K 0 - seqSeries m K tStar‖ := norm_sub_norm_le _ _
      rw [seqSeries_zero] at h0 ⊢; rw [norm_sub_rev] at h0; linarith
    have htel : seqSeries m K tStar - seqSeries m K 0 =
        ∑ j ∈ Finset.range J, (seqSeries m K (tGrid (j + 1)) - seqSeries m K (tGrid j)) := by
      rw [Finset.sum_range_sub (fun j ↦ seqSeries m K (tGrid j)), htGridJ, htGrid0]
    have hex_step : ∃ j ∈ Finset.range J,
        (3 / 4) * ‖m (K : ℤ)‖ / (J : ℝ) ≤
          ‖seqSeries m K (tGrid (j + 1)) - seqSeries m K (tGrid j)‖ := by
      by_contra hall; push Not at hall
      have hsum_lt :
          ∑ j ∈ Finset.range J, ‖seqSeries m K (tGrid (j + 1)) - seqSeries m K (tGrid j)‖ <
            ∑ _j ∈ Finset.range J, ((3 / 4) * ‖m (K : ℤ)‖ / (J : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity)] at hsum_lt
      rw [htel] at hS_drop
      exact not_lt_of_ge (hS_drop.trans (norm_sum_le _ _)) hsum_lt
    obtain ⟨j, hj_mem, hj_step⟩ := hex_step
    have hj_lt : j < J := Finset.mem_range.mp hj_mem
    set a : ℝ := tGrid (j + 1)
    set b : ℝ := tGrid j
    have ha0 : 0 ≤ a := htGrid_nonneg (j + 1)
    have hat : a ≤ tStar := htGrid_lt (j + 1) (Nat.succ_le_of_lt hj_lt)
    have hb0 : 0 ≤ b := htGrid_nonneg j
    have hbt : b ≤ tStar := htGrid_lt j hj_lt.le
    have hρ_val : blaschkeRho a b = Real.tanh Δ := hρ_eq j
    have hρ_abs : |blaschkeRho a b| ≤ 1 / 2 := by
      rw [hρ_val, abs_of_nonneg (Real.tanh_nonneg hΔ_pos.le)]; exact htanh_le_δ.trans hδ_le_half
    set H := blaschkeCircleHolder hα_le1 K ha0 hat hb0 hbt htStar_lt1 hρ_abs
    have hH_smooth : ContDiff ℝ ⊤ (fun t : ℝ ↦ (H (t : AddCircle (2 * Real.pi)) : ℂ)) := by
      have heq : (fun t : ℝ ↦ (H (t : AddCircle (2 * Real.pi)) : ℂ)) =
          fun t : ℝ ↦ blaschkeTestFun K a b (t : AddCircle (2 * Real.pi)) :=
        funext fun t ↦ blaschkeCircleHolder_apply hα_le1 K ha0 hat hb0 hbt htStar_lt1 hρ_abs _
      rw [heq]
      exact contDiff_blaschkeTestFun K
        (by rw [abs_of_nonneg ha0]; exact lt_of_le_of_lt hat htStar_lt1)
        (by rw [abs_of_nonneg hb0]; exact lt_of_le_of_lt hbt htStar_lt1)
    refine ⟨H, hH_smooth, deg_blaschkeCircleHolder hα_le1 K ha0 hat hb0 hbt htStar_lt1 hρ_abs,
      ?_, ?_⟩
    · calc
        dist H 1 ≤ C * (K : ℝ) ^ (α : ℝ) * |blaschkeRho a b| :=
          dist_blaschkeCircleHolder_one_le hα_le1 hK1 ha0 hat hb0 hbt htStar_lt1 hρ_abs
        _ ≤ C * (K : ℝ) ^ (α : ℝ) * δ := by
          rw [hρ_val, abs_of_nonneg (Real.tanh_nonneg hΔ_pos.le)]
          exact mul_le_mul_of_nonneg_left htanh_le_δ (by positivity)
        _ = C * η := by
          dsimp [δ]
          rw [show C * (K : ℝ) ^ (α : ℝ) * (η * (K : ℝ) ^ (-(α : ℝ))) =
              C * η * ((K : ℝ) ^ (α : ℝ) * (K : ℝ) ^ (-(α : ℝ))) by ring,
            ← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    · have hresp := tsum_mul_norm_fourierCoeff_sq_blaschkeTestFun hm hm_odd hK1
        ha0 (lt_of_le_of_lt hat htStar_lt1) hb0 (lt_of_le_of_lt hbt htStar_lt1)
      have hcoe : (H : AddCircle (2 * Real.pi) → ℂ) = blaschkeTestFun K a b :=
        funext fun x ↦ blaschkeCircleHolder_apply hα_le1 K ha0 hat hb0 hbt htStar_lt1 hρ_abs x
      rw [hcoe, hresp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        hρ_val]
      have hstep_low : (3 * δ) / (8 * L) * ‖m (K : ℤ)‖ ≤ ‖seqSeries m K a - seqSeries m K b‖ := by
        calc
          (3 * δ) / (8 * L) * ‖m (K : ℤ)‖ = (3 / 4) * ‖m (K : ℤ)‖ / ((2 * L) / δ) := by
            field_simp [hL_pos.ne', hδ_pos.ne']; ring
          _ ≤ (3 / 4) * ‖m (K : ℤ)‖ / (J : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hJ_le_two
          _ ≤ ‖seqSeries m K a - seqSeries m K b‖ := hj_step
      have hη3 : η ^ 3 = δ ^ 3 * (K : ℝ) ^ (3 * (α : ℝ)) := by
        dsimp [δ]
        rw [mul_pow, mul_assoc, ← Real.rpow_natCast ((K : ℝ) ^ (-(α : ℝ))),
          ← Real.rpow_mul (Nat.cast_nonneg K), ← Real.rpow_add hK_pos,
          show (-(α : ℝ) * ((3 : ℕ) : ℝ) + 3 * (α : ℝ)) = 0 by push_cast; ring,
          Real.rpow_zero, mul_one]
      calc
        c * η ^ 3 * oddFreqSup α m
            = (3 / (256 * L)) * (δ ^ 3 * (K : ℝ) ^ (3 * (α : ℝ))) * oddFreqSup α m := by rw [hη3]
        _ = (3 / (128 * L)) * δ ^ 3 *
              ((1 / 2) * oddFreqSup α m * (K : ℝ) ^ (3 * (α : ℝ))) := by ring
        _ ≤ (3 / (128 * L)) * δ ^ 3 * ‖m (K : ℤ)‖ := by gcongr
        _ = (δ / 4) ^ 2 * ((3 * δ) / (8 * L) * ‖m (K : ℤ)‖) := by ring
        _ ≤ Real.tanh Δ ^ 2 * ‖seqSeries m K a - seqSeries m K b‖ := by gcongr

end RegularityAndMainLemma

end Papers.arxiv_2607_23598

end
