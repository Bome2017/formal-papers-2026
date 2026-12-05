module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20006.Quantization
public import Papers.arxiv_2610_20006.ConnectedCoeff
public import Papers.arxiv_2610_20006.PathIntegralQZI
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local Weber Normalization, QZI Matching, and Picard--Lefschetz Stokes Intertwining

Formalizes Section 6 of Behtash and Kamata (`arXiv:2610.20006v1`):
1. **Local Weber oscillations and normalization uniqueness** (Sec. 6.1): $A_v$, parity independence
   of $u_v^\pm$, $r_v$, $\Sigma_v^\pm$, repulsive-only uniqueness of $\mathcal N_v(\Lambda)$,
   derived attractive and unit Hankel periods, and off-shell/one-loop QZI/spectral matching.
2. **Single-pair Picard--Lefschetz lattice** (Sec. 6.2): rank-$2$ integer cycle lattice
   $(H, \mathsf c_+)$, $\mathbb Z$-linear period map reproducing $u^+ + u^- = 1$, and unipotent
   Picard--Lefschetz map $S_{\mathcal I\bar{\mathcal I}} =
   1 + \mathsf N_{\mathcal I\bar{\mathcal I}}$.
3. **Two-outer-well tensor intertwining and lateral ambiguity** (Sec. 6.3): orientation-sign
   cancellation, four-term expansion of $(S_{\mathcal I\bar{\mathcal I}} \otimes
   S_{\mathcal I\bar{\mathcal I}})(\mathsf c_+ \otimes \mathsf c_+)$, intertwining reproducing
   $C_I^-$, and real/imaginary lateral decomposition for real level functions.

## Main declarations

* `weberA`, `weberMu`, `weberU`, `weberR`, `weberConnectionMatrix`, `localOsc_weberA_eq_weberU`,
  `weberR_sq_eq_weberU_mul`, `weberU_split`.
* `weberNormFactor`, `normRepFactor`, `normAttFactor`, `weberNormFactor_unique_of_rep`,
  `normalizedQZIIntervalCoeff`, `normalizedQZIIntervalCoeff_eq_connectedIntervalCoeff`,
  `normalizedQZIIntervalCoeff_oneLoop`.
* `AttCycleLattice`, `hankelCycle`, `upperRayCycle`, `lowerRayCycle`, `orientedLowerRayCycle`,
  `attPeriodMap`, `plMatrix`, `plNilpotent`, `plMap`, `outerPLMap`, `outerPLMap_upper_fourTerms`,
  `intervalPeriodMap`, `intervalPeriodMap_outerPLMap`, `connectedIntervalCoeff_weberU_sub`,
  `connectedIntervalCoeff_weberU_avg`.

## Source correspondence

Corresponds to `arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`:
- Section 6.1 (`subsec:weberMatching`), Eqs. `eq:AWeber`--`eq:connectedCoefficientToTracePhysics`;
- Section 6.2 (`subsec:singlePair`), Eqs. `eq:HankelAsRays`--`eq:PLmatrix`;
- Section 6.3 (`subsec:bothPairs`), Eqs. `eq:internalCycle`--`eq:intervalLateralDifference`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_20006

open Finset
open scoped TensorProduct

/-! ### Part 1: Local Weber Voros Symbols, Oscillations, and Normalization Uniqueness -/

section WeberOscillations

/-- Local Weber perturbative Voros symbol $A_v = e^{2\pi i (-1)^v \mathsf n_v}$ (`eq:AWeber`). -/
noncomputable def weberA {N : ℕ} (n : Fin N → ℂ) (v : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (wellParitySign v : ℂ) * n v)

theorem weberA_def {N : ℕ} (n : Fin N → ℂ) (v : Fin N) :
    weberA n v = Complex.exp (2 * Real.pi * Complex.I * (wellParitySign v : ℂ) * n v) := rfl

/-- Local Weber Gamma exponent $\mu_v = \tfrac{1}{2} - \mathsf n_v$
(`eq:muWeberIdentification`). -/
noncomputable def weberMu (nv : ℂ) : ℂ := 1 / 2 - nv

theorem weberMu_def (nv : ℂ) : weberMu nv = 1 / 2 - nv := rfl

/-- Local Weber perturbative oscillation
$u_v^\pm = e^{\mp i\pi \mathsf n_v} / (2\cos\pi \mathsf n_v)$ (`eq:uWeber`). -/
noncomputable def weberU (σ : Lateral) (nv : ℂ) : ℂ :=
  match σ with
  | .plus => Complex.exp (-Complex.I * Real.pi * nv) / (2 * Complex.cos (Real.pi * nv))
  | .minus => Complex.exp (Complex.I * Real.pi * nv) / (2 * Complex.cos (Real.pi * nv))

theorem weberU_def (σ : Lateral) (nv : ℂ) :
    weberU σ nv = match σ with
      | .plus => Complex.exp (-Complex.I * Real.pi * nv) / (2 * Complex.cos (Real.pi * nv))
      | .minus => Complex.exp (Complex.I * Real.pi * nv) / (2 * Complex.cos (Real.pi * nv)) := rfl

@[simp]
theorem weberU_plus (nv : ℂ) :
    weberU .plus nv = Complex.exp (-Complex.I * Real.pi * nv) / (2 * Complex.cos (Real.pi * nv)) :=
  rfl

@[simp]
theorem weberU_minus (nv : ℂ) :
    weberU .minus nv = Complex.exp (Complex.I * Real.pi * nv) / (2 * Complex.cos (Real.pi * nv)) :=
  rfl

/-- Local Weber repulsive amplitude $r_v = (2\cos\pi \mathsf n_v)^{-1}$
(`eq:weberConnectionMatrix`). -/
noncomputable def weberR (nv : ℂ) : ℂ := (2 * Complex.cos (Real.pi * nv))⁻¹

theorem weberR_def (nv : ℂ) : weberR nv = (2 * Complex.cos (Real.pi * nv))⁻¹ := rfl

/-- Local Weber connection matrix
$\Sigma_v^\pm = \begin{pmatrix} i u_v^\pm & r_v \\ r_v & i u_v^\pm \end{pmatrix}$
(`eq:weberConnectionMatrix`). -/
noncomputable def weberConnectionMatrix (σ : Lateral) (nv : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then Complex.I * weberU σ nv else weberR nv

theorem weberConnectionMatrix_def (σ : Lateral) (nv : ℂ) :
    weberConnectionMatrix σ nv =
      Matrix.of fun i j ↦ if i = j then Complex.I * weberU σ nv else weberR nv := rfl

@[simp]
theorem weberConnectionMatrix_apply (σ : Lateral) (nv : ℂ) (i j : Fin 2) :
    weberConnectionMatrix σ nv i j = if i = j then Complex.I * weberU σ nv else weberR nv := rfl

private theorem two_mul_cos_eq_exp_add (z : ℂ) :
    2 * Complex.cos z = Complex.exp (Complex.I * z) + Complex.exp (-Complex.I * z) := by
  rw [Complex.cos, mul_comm z Complex.I, show -z * Complex.I = -Complex.I * z by ring]; ring

/-- Factorization $1 + A_v = e^{(-1)^v i\pi \mathsf n_v} \cdot 2\cos(\pi \mathsf n_v)$
(`eq:AWeber`). -/
theorem one_add_weberA_eq {N : ℕ} (n : Fin N → ℂ) (v : Fin N) :
    1 + weberA n v =
      Complex.exp ((wellParitySign v : ℂ) * Complex.I * Real.pi * n v) *
        (2 * Complex.cos (Real.pi * n v)) := by
  rw [weberA_def, two_mul_cos_eq_exp_add, mul_add, ← Complex.exp_add, ← Complex.exp_add]
  by_cases hv : Odd (v.val + 1)
  · rw [wellParitySign_of_odd hv]; simp only [Int.cast_neg, Int.cast_one]
    rw [show -1 * Complex.I * (Real.pi : ℂ) * n v + Complex.I * ((Real.pi : ℂ) * n v) = 0 by ring,
      show -1 * Complex.I * (Real.pi : ℂ) * n v + -Complex.I * ((Real.pi : ℂ) * n v) =
        2 * (Real.pi : ℂ) * Complex.I * (-1) * n v by ring, Complex.exp_zero]
  · rw [wellParitySign_of_even (Nat.not_odd_iff_even.mp hv)]; simp only [Int.cast_one]
    rw [show 1 * Complex.I * (Real.pi : ℂ) * n v + Complex.I * ((Real.pi : ℂ) * n v) =
        2 * (Real.pi : ℂ) * Complex.I * 1 * n v by ring,
      show 1 * Complex.I * (Real.pi : ℂ) * n v + -Complex.I * ((Real.pi : ℂ) * n v) = 0 by ring,
      Complex.exp_zero, add_comm]

/-- Away from perturbative levels ($\cos(\pi \mathsf n_v) \ne 0$), $1 + A_v \ne 0$ (`eq:AWeber`). -/
theorem one_add_weberA_ne_zero {N : ℕ} {n : Fin N → ℂ} {v : Fin N}
    (hcos : Complex.cos (Real.pi * n v) ≠ 0) : 1 + weberA n v ≠ 0 := by
  rw [one_add_weberA_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero two_ne_zero hcos)

/-- Perturbative level characterization: $1 + A_v = 0 \iff \cos(\pi \mathsf n_v) = 0$
(`eq:AWeber`). -/
theorem one_add_weberA_eq_zero_iff {N : ℕ} (n : Fin N → ℂ) (v : Fin N) :
    1 + weberA n v = 0 ↔ Complex.cos (Real.pi * n v) = 0 := by
  rw [one_add_weberA_eq, mul_eq_zero, mul_eq_zero]; simp [Complex.exp_ne_zero]

/-- **Parity independence of local oscillations** (`eq:uWeber`): substituting $A_v$ from
`eq:AWeber` into $u_v^\pm$ eliminates the alternating well parity for both odd and even wells and
both lateral choices. -/
theorem localOsc_weberA_eq_weberU {N : ℕ} (σ : Lateral) (n : Fin N → ℂ) (v : Fin N)
    (hcos : Complex.cos (Real.pi * n v) ≠ 0) :
    localOsc σ (weberA n) v = weberU σ (n v) := by
  have h2cos : 2 * Complex.cos (Real.pi * n v) ≠ 0 := mul_ne_zero two_ne_zero hcos
  have hcancel : ∀ a b : ℂ, Complex.exp a / (Complex.exp b * (2 * Complex.cos (Real.pi * n v))) =
      Complex.exp (a - b) / (2 * Complex.cos (Real.pi * n v)) := fun a b ↦ by
    conv_lhs => rw [show a = b + (a - b) by ring, Complex.exp_add]
    field_simp [h2cos, Complex.exp_ne_zero]
  have hcancel1 : ∀ b : ℂ, (1 : ℂ) / (Complex.exp b * (2 * Complex.cos (Real.pi * n v))) =
      Complex.exp (-b) / (2 * Complex.cos (Real.pi * n v)) := fun b ↦ by
    simpa [Complex.exp_zero] using hcancel 0 b
  rw [localOsc_def, lateralWellFactor_def, one_add_weberA_eq]
  by_cases hv : Odd (v.val + 1)
  · have hev : ¬ Even (v.val + 1) := Nat.not_even_iff_odd.mpr hv
    rw [wellParitySign_of_odd hv]; simp only [Int.cast_neg, Int.cast_one]
    cases σ with
    | plus =>
      simp only [lateralParityMatch_plus, hv, ↓reduceIte, weberA_def, wellParitySign_of_odd hv,
        Int.cast_neg, Int.cast_one, weberU_plus, hcancel]; congr 2; ring
    | minus =>
      simp only [lateralParityMatch_minus, hev, ↓reduceIte, weberU_minus, hcancel1]; congr 2; ring
  · have hev : Even (v.val + 1) := Nat.not_odd_iff_even.mp hv
    rw [wellParitySign_of_even hev]; simp only [Int.cast_one]
    cases σ with
    | plus =>
      simp only [lateralParityMatch_plus, hv, ↓reduceIte, weberU_plus, hcancel1]; congr 2; ring
    | minus =>
      simp only [lateralParityMatch_minus, hev, ↓reduceIte, weberA_def, wellParitySign_of_even hev,
        Int.cast_one, weberU_minus, hcancel]; congr 2; ring

/-- Complementary sum rule $u_v^+ + u_v^- = 1$ for local Weber oscillations (`eq:uWeber`). -/
theorem weberU_plus_add_minus {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberU .plus nv + weberU .minus nv = 1 := by
  rw [weberU_plus, weberU_minus, ← add_div,
    show Complex.exp (-Complex.I * Real.pi * nv) + Complex.exp (Complex.I * Real.pi * nv) =
      2 * Complex.cos (Real.pi * nv) by rw [two_mul_cos_eq_exp_add, add_comm]; congr 2 <;> ring,
    div_self (mul_ne_zero two_ne_zero hcos)]

/-- Subtraction form $u_v^- = 1 - u_v^+$ of the local Weber complement rule (`eq:uWeber`). -/
theorem weberU_minus_eq_one_sub_plus {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberU .minus nv = 1 - weberU .plus nv := by
  linear_combination weberU_plus_add_minus hcos

/-- Product relation $r_v^2 = u_v^+ u_v^-$ (`eq:rSquared`). -/
theorem weberR_sq_eq_weberU_mul {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    (weberR nv) ^ 2 = weberU .plus nv * weberU .minus nv := by
  rw [weberR_def, weberU_plus, weberU_minus,
    show -Complex.I * (Real.pi : ℂ) * nv = -(Complex.I * (Real.pi : ℂ) * nv) by ring,
    Complex.exp_neg]
  field_simp [hcos, Complex.exp_ne_zero]

/-- Lateral-independent internal factor identity $u_v^\pm (1 - u_v^\pm) = r_v^2$ (`eq:rSquared`). -/
theorem weberU_mul_one_sub (σ : Lateral) {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberU σ nv * (1 - weberU σ nv) = (weberR nv) ^ 2 := by
  have hsum := weberU_plus_add_minus hcos
  rw [weberR_sq_eq_weberU_mul hcos]
  cases σ with
  | plus => rw [show 1 - weberU .plus nv = weberU .minus nv by linear_combination -hsum]
  | minus => rw [show 1 - weberU .minus nv = weberU .plus nv by linear_combination -hsum, mul_comm]

/-- Tangent form $u_v^+ = \tfrac{1}{2} - \tfrac{i}{2}\tan(\pi \mathsf n_v)$ (`eq:uSplit`). -/
theorem weberU_plus_eq_tan {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberU .plus nv = 1 / 2 - (Complex.I / 2) * Complex.tan (Real.pi * nv) := by
  rw [weberU_plus, Complex.tan_eq_sin_div_cos,
    show Complex.exp (-Complex.I * Real.pi * nv) =
        Complex.cos (Real.pi * nv) - Complex.I * Complex.sin (Real.pi * nv) by
      have h := Complex.exp_mul_I (-(Real.pi * nv))
      rw [Complex.cos_neg, Complex.sin_neg] at h; convert h using 1 <;> [congr 1; skip] <;> ring]
  field_simp [hcos]

/-- Tangent form $u_v^- = \tfrac{1}{2} + \tfrac{i}{2}\tan(\pi \mathsf n_v)$ (`eq:uSplit`). -/
theorem weberU_minus_eq_tan {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberU .minus nv = 1 / 2 + (Complex.I / 2) * Complex.tan (Real.pi * nv) := by
  rw [weberU_minus, Complex.tan_eq_sin_div_cos,
    show Complex.exp (Complex.I * Real.pi * nv) =
        Complex.cos (Real.pi * nv) + Complex.I * Complex.sin (Real.pi * nv) by
      have h := Complex.exp_mul_I (Real.pi * nv); convert h using 1 <;> [congr 1; skip] <;> ring]
  field_simp [hcos]

/-- Lateral difference $u_v^+ - u_v^- = -i \tan(\pi \mathsf n_v)$ (`eq:uSplit`). -/
theorem weberU_plus_sub_minus {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberU .plus nv - weberU .minus nv = -Complex.I * Complex.tan (Real.pi * nv) := by
  rw [weberU_plus_eq_tan hcos, weberU_minus_eq_tan hcos]; ring

/-- Combined lateral-invariant / lateral-odd tangent split (`eq:uSplit`). -/
theorem weberU_split {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberU .plus nv = 1 / 2 - (Complex.I / 2) * Complex.tan (Real.pi * nv) ∧
      weberU .minus nv = 1 / 2 + (Complex.I / 2) * Complex.tan (Real.pi * nv) ∧
      weberU .plus nv - weberU .minus nv = -Complex.I * Complex.tan (Real.pi * nv) :=
  ⟨weberU_plus_eq_tan hcos, weberU_minus_eq_tan hcos, weberU_plus_sub_minus hcos⟩

end WeberOscillations

section WeberNormalization

/-- Local Weber normalization factor
$\mathcal N_v(\Lambda) = \frac{\omega_v \Lambda^{\mu_v}}{2\pi} \Gamma(1 - \mu_v)$
(`eq:RTWeberInput`). -/
noncomputable def weberNormFactor (ω Λ μ : ℂ) : ℂ :=
  (ω * Λ ^ μ) / (2 * Real.pi) * Complex.Gamma (1 - μ)

theorem weberNormFactor_def (ω Λ μ : ℂ) :
    weberNormFactor ω Λ μ = (ω * Λ ^ μ) / (2 * Real.pi) * Complex.Gamma (1 - μ) := rfl

/-- Repulsive normalization factor $\mathcal R_v^{\mathrm{rep}} = \mathcal N_v(\Lambda)$
(`eq:RNfromHankel`). -/
noncomputable def normRepFactor (ω Λ μ : ℂ) : ℂ := weberNormFactor ω Λ μ

theorem normRepFactor_def (ω Λ μ : ℂ) : normRepFactor ω Λ μ = weberNormFactor ω Λ μ := rfl

/-- Attractive normalization factor $\mathcal R_v^{\mathrm{att}} = -i\,\mathcal N_v(\Lambda)$
(`eq:RNfromHankel`). -/
noncomputable def normAttFactor (ω Λ μ : ℂ) : ℂ := -Complex.I * weberNormFactor ω Λ μ

theorem normAttFactor_def (ω Λ μ : ℂ) :
    normAttFactor ω Λ μ = -Complex.I * weberNormFactor ω Λ μ := rfl

/-- Reflection-angle identity $\sin(\pi \mu_v) = \cos(\pi \mathsf n_v)$ (`eq:EulerReflection`). -/
theorem sin_pi_weberMu (nv : ℂ) :
    Complex.sin (Real.pi * weberMu nv) = Complex.cos (Real.pi * nv) := by
  rw [weberMu_def, show (Real.pi : ℂ) * (1 / 2 - nv) = Real.pi / 2 - Real.pi * nv by ring,
    Complex.sin_sub, Complex.sin_pi_div_two, Complex.cos_pi_div_two]; ring

/-- Away from perturbative levels ($\cos(\pi \mathsf n_v) \ne 0$), $\mu_v \notin \mathbb Z$. -/
theorem weberMu_ne_int {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) (m : ℤ) :
    weberMu nv ≠ (m : ℂ) := fun hm ↦
  hcos (sin_pi_weberMu nv ▸ by rw [hm, mul_comm, Complex.sin_int_mul_pi])

/-- Euler reflection formula $\Gamma(\mu_v)\Gamma(1 - \mu_v) = \pi / \cos(\pi \mathsf n_v)$
(`eq:EulerReflection`). -/
theorem gamma_weberMu_mul_one_sub {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    Complex.Gamma (weberMu nv) * Complex.Gamma (1 - weberMu nv) =
      Real.pi / Complex.cos (Real.pi * nv) := by
  rw [eq_div_iff hcos, ← sin_pi_weberMu, mul_comm _ (Complex.sin _),
    Complex.Gamma_mul_Gamma_one_sub, mul_div_cancel₀ _ (sin_pi_weberMu nv ▸ hcos)]

/-- **Uniqueness of local Weber normalization on the repulsive separation alone**
(`eq:NvAnsatz`, `eq:repNormalizationCondition`, `eq:RTWeberInput`):
matching $J_v^{\mathrm{rep}}$ to $r_v$ uniquely fixes $f = \Gamma(1 - \mu_v)$. -/
theorem weberNormFactor_unique_of_rep {ω Λ nv f : ℂ} (hω : ω ≠ 0) (hΛ : Λ ≠ 0)
    (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    ((ω * Λ ^ weberMu nv) / (2 * Real.pi) * f) * rawRepPeriod ω Λ (weberMu nv) = weberR nv ↔
      f = Complex.Gamma (1 - weberMu nv) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΛpow : Λ ^ weberMu nv ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hΛ]; exact Complex.exp_ne_zero _
  have hG : Complex.Gamma (weberMu nv) ≠ 0 :=
    left_ne_zero_of_mul (by rw [gamma_weberMu_mul_one_sub hcos]; exact div_ne_zero hpi hcos)
  have hsimp : ((ω * Λ ^ weberMu nv) / (2 * Real.pi) * f) * rawRepPeriod ω Λ (weberMu nv) =
      f * Complex.Gamma (weberMu nv) / (2 * Real.pi) := by
    rw [rawRepPeriod_def, Complex.cpow_neg]; field_simp [hω, hΛpow, hpi]
  have hrefl : Complex.Gamma (weberMu nv) * Complex.Gamma (1 - weberMu nv) *
      Complex.cos (Real.pi * nv) = Real.pi := by
    rw [gamma_weberMu_mul_one_sub hcos, div_mul_cancel₀ _ hcos]
  rw [hsimp, weberR_def, ← one_div,
    div_eq_div_iff (mul_ne_zero two_ne_zero hpi) (mul_ne_zero two_ne_zero hcos)]
  refine ⟨fun h ↦ sub_eq_zero.mp ((mul_eq_zero.mp (show (f - Complex.Gamma (1 - weberMu nv)) *
      (Complex.Gamma (weberMu nv) * (2 * Complex.cos (Real.pi * nv))) = 0 by
      linear_combination h - 2 * hrefl)).resolve_right
      (mul_ne_zero hG (mul_ne_zero two_ne_zero hcos))), ?_⟩
  rintro rfl; linear_combination 2 * hrefl

/-- Normalized repulsive period $\mathcal N_v(\Lambda) J_v^{\mathrm{rep}} = r_v$
(`eq:repNormalizationCondition`, `eq:rFactor`). -/
theorem weberNormFactor_mul_rawRepPeriod {ω Λ nv : ℂ} (hω : ω ≠ 0) (hΛ : Λ ≠ 0)
    (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberNormFactor ω Λ (weberMu nv) * rawRepPeriod ω Λ (weberMu nv) = weberR nv :=
  (weberNormFactor_unique_of_rep hω hΛ hcos).mpr rfl

/-- Repulsive period identity $\mathcal R_v^{\mathrm{rep}} J_v^{\mathrm{rep}} = r_v$
(`eq:rFactor`). -/
theorem normRepFactor_mul_rawRepPeriod {ω Λ nv : ℂ} (hω : ω ≠ 0) (hΛ : Λ ≠ 0)
    (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    normRepFactor ω Λ (weberMu nv) * rawRepPeriod ω Λ (weberMu nv) = weberR nv :=
  weberNormFactor_mul_rawRepPeriod hω hΛ hcos

/-- Derived attractive periods from the repulsive-fixed normalization alone:
$\mathcal N_v(\Lambda) J_{v,\pm}^{\mathrm{att}} = i u_v^\pm$ (`eq:attFromN`). -/
theorem weberNormFactor_mul_rawAttPeriod (σ : Lateral) {ω Λ nv : ℂ} (hω : ω ≠ 0) (hΛ : Λ ≠ 0)
    (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberNormFactor ω Λ (weberMu nv) * rawAttPeriod σ ω Λ (weberMu nv) =
      Complex.I * weberU σ nv := by
  have hrep := weberNormFactor_mul_rawRepPeriod hω hΛ hcos
  rw [rawRepPeriod_def, weberR_def] at hrep
  cases σ with
  | plus =>
    have hph : Complex.exp (Complex.I * Real.pi * weberMu nv) =
        Complex.I * Complex.exp (-Complex.I * Real.pi * nv) := by
      rw [weberMu_def, show Complex.I * Real.pi * (1 / 2 - nv) =
        (Real.pi / 2 : ℂ) * Complex.I + (-Complex.I * Real.pi * nv) by ring,
        Complex.exp_add, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
    rw [rawAttPeriod_plus, hph, weberU_plus, div_eq_mul_inv, ← hrep]; ring
  | minus =>
    have hph : Complex.exp (-Complex.I * Real.pi * weberMu nv) =
        -Complex.I * Complex.exp (Complex.I * Real.pi * nv) := by
      rw [weberMu_def, show -Complex.I * Real.pi * (1 / 2 - nv) =
        (-(Real.pi / 2) : ℂ) * Complex.I + (Complex.I * Real.pi * nv) by ring,
        Complex.exp_add, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
        Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring
    rw [rawAttPeriod_minus, hph, weberU_minus, div_eq_mul_inv, ← hrep]; ring

/-- Derived Hankel loop period $\mathcal N_v(\Lambda) J_{H,v} = i$ (`eq:HankelFromN`). -/
theorem weberNormFactor_mul_rawHankelPeriod {ω Λ nv : ℂ} (hω : ω ≠ 0) (hΛ : Λ ≠ 0)
    (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    weberNormFactor ω Λ (weberMu nv) * rawHankelPeriod ω Λ (weberMu nv) = Complex.I := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hΛpow : Λ ^ weberMu nv ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hΛ]; exact Complex.exp_ne_zero _
  have hG1 : Complex.Gamma (1 - weberMu nv) ≠ 0 :=
    right_ne_zero_of_mul (by rw [gamma_weberMu_mul_one_sub hcos]; exact div_ne_zero hpi hcos)
  have hne : ∀ k : ℕ, weberMu nv ≠ -(k : ℂ) := fun k ↦ by
    simpa using weberMu_ne_int hcos (-(k : ℤ))
  rw [weberNormFactor_def, rawHankelPeriod_eq hω hΛ hne]
  field_simp [hω, hΛpow, hpi, hG1]

/-- Normalized attractive ray periods
$\mathcal R_v^{\mathrm{att}} J_{v,\pm}^{\mathrm{att}} = u_v^\pm$
(`eq:uPlusFromGamma`, `eq:uMinusFromGamma`). -/
theorem normAttFactor_mul_rawAttPeriod (σ : Lateral) {ω Λ nv : ℂ} (hω : ω ≠ 0) (hΛ : Λ ≠ 0)
    (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    normAttFactor ω Λ (weberMu nv) * rawAttPeriod σ ω Λ (weberMu nv) = weberU σ nv := by
  rw [normAttFactor_def, mul_assoc, weberNormFactor_mul_rawAttPeriod σ hω hΛ hcos, ← mul_assoc,
    neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- Derived unit period of the Hankel loop $\mathcal R_v^{\mathrm{att}} J_{H,v} = 1$
(`eq:unitHankelPeriod`). -/
theorem normAttFactor_mul_rawHankelPeriod {ω Λ nv : ℂ} (hω : ω ≠ 0) (hΛ : Λ ≠ 0)
    (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    normAttFactor ω Λ (weberMu nv) * rawHankelPeriod ω Λ (weberMu nv) = 1 := by
  rw [normAttFactor_def, mul_assoc, weberNormFactor_mul_rawHankelPeriod hω hΛ hcos,
    neg_mul, Complex.I_mul_I, neg_neg]

end WeberNormalization

section QZISpectralMatching

/-- On local Weber oscillations, $\mathsf K_I = \prod_{v \in \mathrm{int}(I)} r_v^2$, independent
of the lateral choice (`eq:QZIMatch`). -/
theorem intervalInternalFactor_weberU {N : ℕ} (σ : Lateral) {n : Fin N → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    intervalInternalFactor (fun v ↦ weberU σ (n v)) I =
      ∏ v ∈ I.internalWells, (weberR (n v)) ^ 2 := by
  rw [intervalInternalFactor_def]
  exact Finset.prod_congr rfl fun v _ ↦ weberU_mul_one_sub σ (hcos v)

/-- Lateral independence of the local Weber internal factor $\mathsf K_I$ (`eq:QZIMatch`). -/
theorem intervalInternalFactor_weberU_lateral_indep {N : ℕ} {n : Fin N → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    intervalInternalFactor (fun v ↦ weberU .minus (n v)) I =
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I := by
  rw [intervalInternalFactor_weberU .minus hcos I, intervalInternalFactor_weberU .plus hcos I]

/-- Normalized minimal-sequence QZI interval coefficient $\widehat C_{I,\pm}^{\mathrm{QZI}}$
(`eq:QZIMatch`). -/
noncomputable def normalizedQZIIntervalCoeff {N : ℕ} (σ : Lateral)
    (ω Λ_att Λ_rep n : Fin N → ℂ) (I : BarrierInterval N) : ℂ :=
  (normAttFactor (ω I.leftWell) (Λ_att I.leftWell) (weberMu (n I.leftWell)) *
    rawAttPeriod σ (ω I.leftWell) (Λ_att I.leftWell) (weberMu (n I.leftWell))) *
  (normAttFactor (ω I.rightWell) (Λ_att I.rightWell) (weberMu (n I.rightWell)) *
    rawAttPeriod σ (ω I.rightWell) (Λ_att I.rightWell) (weberMu (n I.rightWell))) *
  ∏ v ∈ I.internalWells,
    (normRepFactor (ω v) (Λ_rep v) (weberMu (n v)) *
      rawRepPeriod (ω v) (Λ_rep v) (weberMu (n v))) ^ 2

theorem normalizedQZIIntervalCoeff_def {N : ℕ} (σ : Lateral)
    (ω Λ_att Λ_rep n : Fin N → ℂ) (I : BarrierInterval N) :
    normalizedQZIIntervalCoeff σ ω Λ_att Λ_rep n I =
      (normAttFactor (ω I.leftWell) (Λ_att I.leftWell) (weberMu (n I.leftWell)) *
        rawAttPeriod σ (ω I.leftWell) (Λ_att I.leftWell) (weberMu (n I.leftWell))) *
      (normAttFactor (ω I.rightWell) (Λ_att I.rightWell) (weberMu (n I.rightWell)) *
        rawAttPeriod σ (ω I.rightWell) (Λ_att I.rightWell) (weberMu (n I.rightWell))) *
      ∏ v ∈ I.internalWells,
        (normRepFactor (ω v) (Λ_rep v) (weberMu (n v)) *
          rawRepPeriod (ω v) (Λ_rep v) (weberMu (n v))) ^ 2 := rfl

/-- **Off-shell QZI/spectral matching** (`eq:QZIMatch`, `eq:QZIequalsSpectral`):
$\widehat C_{I,\pm}^{\mathrm{QZI}} = C_I^\pm$ evaluated on `weberU σ (n v)`, independent of the
interaction scales $\Lambda_{\mathrm{att}}, \Lambda_{\mathrm{rep}}$. -/
theorem normalizedQZIIntervalCoeff_eq_connectedIntervalCoeff {N : ℕ} (σ : Lateral)
    {ω Λ_att Λ_rep n : Fin N → ℂ} (hω : ∀ v, ω v ≠ 0) (hΛ_att : ∀ v, Λ_att v ≠ 0)
    (hΛ_rep : ∀ v, Λ_rep v ≠ 0) (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0)
    (I : BarrierInterval N) :
    normalizedQZIIntervalCoeff σ ω Λ_att Λ_rep n I =
      connectedIntervalCoeff (fun v ↦ weberU σ (n v)) I := by
  rw [normalizedQZIIntervalCoeff_def,
    normAttFactor_mul_rawAttPeriod σ (hω I.leftWell) (hΛ_att I.leftWell) (hcos I.leftWell),
    normAttFactor_mul_rawAttPeriod σ (hω I.rightWell) (hΛ_att I.rightWell) (hcos I.rightWell),
    connectedIntervalCoeff_def, intervalInternalFactor_weberU σ hcos I,
    Finset.prod_congr rfl fun v _ ↦ by
      rw [normRepFactor_mul_rawRepPeriod (hω v) (hΛ_rep v) (hcos v)]]
  ring

/-- Off-shell QZI/spectral matching directly on `localOsc σ (weberA n)`
(`eq:QZIequalsSpectral`). -/
theorem normalizedQZIIntervalCoeff_eq_connectedIntervalCoeff_localOsc {N : ℕ} (σ : Lateral)
    {ω Λ_att Λ_rep n : Fin N → ℂ} (hω : ∀ v, ω v ≠ 0) (hΛ_att : ∀ v, Λ_att v ≠ 0)
    (hΛ_rep : ∀ v, Λ_rep v ≠ 0) (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0)
    (I : BarrierInterval N) :
    normalizedQZIIntervalCoeff σ ω Λ_att Λ_rep n I =
      connectedIntervalCoeff (localOsc σ (weberA n)) I := by
  rw [normalizedQZIIntervalCoeff_eq_connectedIntervalCoeff σ hω hΛ_att hΛ_rep hcos I,
    show (fun v : Fin N ↦ weberU σ (n v)) = localOsc σ (weberA n) from
      funext fun v ↦ (localOsc_weberA_eq_weberU σ n v (hcos v)).symm]

/-- Identification of the harmonic one-loop QZI exponent at the spectral pole with
`weberMu (ε / ω)` (`eq:muHarmonicDerivation`, `eq:muWeberIdentification`). -/
theorem qziMu_at_spectralPole_eq_weberMu {ω : ℂ} (hω : ω ≠ 0) (ω_ref ε : ℂ) :
    qziMu ω (spectralLaplaceVar ω_ref ε) ((ω - ω_ref) / 2) = weberMu (ε / ω) := by
  rw [qziMu_at_spectralPole hω ω_ref ε, weberMu_def]

/-- **One-loop QZI/spectral matching** (`eq:oneLoopMatch`): at
$\mathsf n_v = \varepsilon / \omega_v$, the one-loop QZI coefficient equals
$C_I^\pm|_{\mathsf n_v \to \varepsilon/\omega_v}$. -/
theorem normalizedQZIIntervalCoeff_oneLoop {N : ℕ} (σ : Lateral)
    {ω Λ_att Λ_rep : Fin N → ℂ} {ε : ℂ} (hω : ∀ v, ω v ≠ 0) (hΛ_att : ∀ v, Λ_att v ≠ 0)
    (hΛ_rep : ∀ v, Λ_rep v ≠ 0) (hcos : ∀ v, Complex.cos (Real.pi * (ε / ω v)) ≠ 0)
    (I : BarrierInterval N) :
    normalizedQZIIntervalCoeff σ ω Λ_att Λ_rep (fun v ↦ ε / ω v) I =
      connectedIntervalCoeff (fun v ↦ weberU σ (ε / ω v)) I :=
  normalizedQZIIntervalCoeff_eq_connectedIntervalCoeff σ hω hΛ_att hΛ_rep hcos I

/-- One-loop QZI/spectral matching directly on `localOsc σ (weberA (fun v ↦ ε / ω v))`
(`eq:oneLoopMatch`). -/
theorem normalizedQZIIntervalCoeff_oneLoop_localOsc {N : ℕ} (σ : Lateral)
    {ω Λ_att Λ_rep : Fin N → ℂ} {ε : ℂ} (hω : ∀ v, ω v ≠ 0) (hΛ_att : ∀ v, Λ_att v ≠ 0)
    (hΛ_rep : ∀ v, Λ_rep v ≠ 0) (hcos : ∀ v, Complex.cos (Real.pi * (ε / ω v)) ≠ 0)
    (I : BarrierInterval N) :
    normalizedQZIIntervalCoeff σ ω Λ_att Λ_rep (fun v ↦ ε / ω v) I =
      connectedIntervalCoeff (localOsc σ (weberA (fun v ↦ ε / ω v))) I :=
  normalizedQZIIntervalCoeff_eq_connectedIntervalCoeff_localOsc σ hω hΛ_att hΛ_rep hcos I

end QZISpectralMatching

/-! ### Part 2: Single-Pair Picard--Lefschetz Lattice and Two-Outer-Well Tensor Intertwining -/

section SinglePairLattice

/-- Rank-$2$ integer homology lattice of single-pair attractive QZI cycles in the ordered basis
$(H, \mathsf c_+)$. -/
abbrev AttCycleLattice : Type := Fin 2 → ℤ

/-- Hankel loop cycle $H = (1, 0)$ (`eq:HankelAsRays`). -/
def hankelCycle : AttCycleLattice := ![1, 0]

theorem hankelCycle_def : hankelCycle = ![1, 0] := rfl

/-- Upper lateral attractive ray $\mathsf c_+ = (0, 1)$ (`eq:HankelAsRays`). -/
def upperRayCycle : AttCycleLattice := ![0, 1]

theorem upperRayCycle_def : upperRayCycle = ![0, 1] := rfl

/-- Lower lateral attractive ray $\mathsf c_- = (1, -1)$ (`eq:HankelAsRays`). -/
def lowerRayCycle : AttCycleLattice := ![1, -1]

theorem lowerRayCycle_def : lowerRayCycle = ![1, -1] := rfl

/-- Orientation-reversed lower attractive ray $\widetilde{\mathsf c}_- = -\mathsf c_-$
(`eq:orientedLowerRay`). -/
def orientedLowerRayCycle : AttCycleLattice := -lowerRayCycle

theorem orientedLowerRayCycle_def : orientedLowerRayCycle = -lowerRayCycle := rfl

/-- Integer contour decomposition $H = \mathsf c_+ + \mathsf c_-$ (`eq:HankelAsRays`). -/
theorem hankelCycle_eq_upper_add_lower : hankelCycle = upperRayCycle + lowerRayCycle := by
  ext i; fin_cases i <;> simp [hankelCycle_def, upperRayCycle_def, lowerRayCycle_def]

/-- Single-pair Picard--Lefschetz cycle relation $\widetilde{\mathsf c}_- = \mathsf c_+ - H$
(`eq:PLone`). -/
theorem orientedLowerRayCycle_eq : orientedLowerRayCycle = upperRayCycle - hankelCycle := by
  ext i; fin_cases i <;>
    simp [orientedLowerRayCycle_def, hankelCycle_def, upperRayCycle_def, lowerRayCycle_def]

/-- Normalized $\mathbb Z$-linear attractive period map $\mathcal P_v^{\mathrm{QZI}}$ sending
$H \mapsto 1$ and $\mathsf c_+ \mapsto u_v^+$ (`eq:normalizedRayPeriods`). -/
noncomputable def attPeriodMap (nv : ℂ) : AttCycleLattice →ₗ[ℤ] ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * weberU .plus nv
  map_add' x y := by simp only [Pi.add_apply, Int.cast_add]; ring
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul]; ring

theorem attPeriodMap_def (nv : ℂ) (x : AttCycleLattice) :
    attPeriodMap nv x = (x 0 : ℂ) + (x 1 : ℂ) * weberU .plus nv := rfl

@[simp]
theorem attPeriodMap_hankel (nv : ℂ) : attPeriodMap nv hankelCycle = 1 := by
  simp [attPeriodMap_def, hankelCycle_def]

@[simp]
theorem attPeriodMap_upper (nv : ℂ) : attPeriodMap nv upperRayCycle = weberU .plus nv := by
  simp [attPeriodMap_def, upperRayCycle_def]

/-- Normalized period $\mathcal P^{\mathrm{QZI}}(\mathsf c_-) = u^-$ derived from
$H = \mathsf c_+ + \mathsf c_-$ and $u^+ + u^- = 1$
(`eq:normalizedRayPeriods`, `eq:periodImageComplement`). -/
theorem attPeriodMap_lower {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    attPeriodMap nv lowerRayCycle = weberU .minus nv := by
  have hadd : (1 : ℂ) = weberU .plus nv + attPeriodMap nv lowerRayCycle := by
    rw [← attPeriodMap_hankel nv, ← attPeriodMap_upper nv, hankelCycle_eq_upper_add_lower, map_add]
  linear_combination -hadd - weberU_plus_add_minus hcos

/-- Normalized period $\mathcal P^{\mathrm{QZI}}(\widetilde{\mathsf c}_-) = -u^-$
(`eq:orientedLowerRay`). -/
theorem attPeriodMap_orientedLower {nv : ℂ} (hcos : Complex.cos (Real.pi * nv) ≠ 0) :
    attPeriodMap nv orientedLowerRayCycle = -weberU .minus nv := by
  rw [orientedLowerRayCycle_def, map_neg, attPeriodMap_lower hcos]

/-- Local Picard--Lefschetz matrix
$S_{\mathcal I\bar{\mathcal I}} = \begin{pmatrix} 1 & 0 \\ -1 & 1 \end{pmatrix}$ (`eq:PLmatrix`). -/
def plMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then -1 else 0

theorem plMatrix_def :
    plMatrix = Matrix.of fun i j ↦ if i = j then 1 else if i = 1 then -1 else 0 := rfl

/-- Rank-one nilpotent part
$\mathsf N_{\mathcal I\bar{\mathcal I}} = \begin{pmatrix} 0 & 0 \\ -1 & 0 \end{pmatrix}$
(`eq:PLmatrix`). -/
def plNilpotent : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 0

theorem plNilpotent_def :
    plNilpotent = Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then -1 else 0 := rfl

/-- Unipotent decomposition
$S_{\mathcal I\bar{\mathcal I}} = 1 + \mathsf N_{\mathcal I\bar{\mathcal I}}$ (`eq:PLmatrix`). -/
theorem plMatrix_eq_one_add_plNilpotent : plMatrix = 1 + plNilpotent := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [plMatrix_def, plNilpotent_def]

/-- Nilpotency $\mathsf N_{\mathcal I\bar{\mathcal I}}^2 = 0$ (`eq:PLmatrix`). -/
theorem plNilpotent_sq : plNilpotent ^ 2 = 0 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [plNilpotent_def, Matrix.mul_apply]

/-- Unit determinant $\det S_{\mathcal I\bar{\mathcal I}} = 1$ (`eq:PLmatrix`). -/
theorem det_plMatrix : Matrix.det plMatrix = 1 := by
  rw [Matrix.det_fin_two]; simp [plMatrix_def]

/-- Local Picard--Lefschetz $\mathbb Z$-linear endomorphism on `AttCycleLattice` acting via
`Matrix.vecMul v plMatrix`: $H \mapsto H$ and $\mathsf c_+ \mapsto \mathsf c_+ - H$
(`eq:PLmatrix`). -/
def plMap : AttCycleLattice →ₗ[ℤ] AttCycleLattice where
  toFun v := Matrix.vecMul v plMatrix
  map_add' _ _ := by
    ext; simp only [Pi.add_apply, Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.vecMul, dotProduct,
      mul_assoc, Finset.mul_sum]

theorem plMap_def (v : AttCycleLattice) : plMap v = Matrix.vecMul v plMatrix := rfl

@[simp]
theorem plMap_hankel : plMap hankelCycle = hankelCycle := by
  ext j; fin_cases j <;>
    simp [plMap_def, hankelCycle_def, plMatrix_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Action of `plMap` on the upper ray:
$S_{\mathcal I\bar{\mathcal I}}(\mathsf c_+) = \mathsf c_+ - H$ (`eq:PLmatrix`). -/
theorem plMap_upper : plMap upperRayCycle = upperRayCycle - hankelCycle := by
  ext j; fin_cases j <;> simp [plMap_def, upperRayCycle_def, hankelCycle_def, plMatrix_def,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- The local Picard--Lefschetz map carries $\mathsf c_+$ to $\widetilde{\mathsf c}_-$
(`eq:PLone`, `eq:PLmatrix`). -/
theorem plMap_upper_eq_orientedLower : plMap upperRayCycle = orientedLowerRayCycle :=
  plMap_upper.trans orientedLowerRayCycle_eq.symm

/-- Unipotency $(S_{\mathcal I\bar{\mathcal I}} - 1)^2 = 0$ on `AttCycleLattice` (`eq:PLmatrix`). -/
theorem plMap_sub_id_comp_self : (plMap - LinearMap.id).comp (plMap - LinearMap.id) = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  ext j; simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.zero_apply, Pi.zero_apply, plMap_def]
  fin_cases j <;> simp [plMatrix_def, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end SinglePairLattice

section TwoOuterWellIntertwining

/-- Orientation-sign cancellation $\mathsf c_{a,-} \otimes \mathsf c_{c,-} =
\widetilde{\mathsf c}_{a,-} \otimes \widetilde{\mathsf c}_{c,-}$ (`eq:physicalProduct`). -/
theorem oriented_lower_tmul_cancel :
    lowerRayCycle ⊗ₜ[ℤ] lowerRayCycle =
      orientedLowerRayCycle ⊗ₜ[ℤ] orientedLowerRayCycle := by
  rw [orientedLowerRayCycle_def, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

/-- Simultaneous outer-well Picard--Lefschetz transformation
$S_{\mathcal I\bar{\mathcal I}, a} \otimes S_{\mathcal I\bar{\mathcal I}, c}$
(`eq:fourContours`). -/
def outerPLMap :
    (AttCycleLattice ⊗[ℤ] AttCycleLattice) →ₗ[ℤ] (AttCycleLattice ⊗[ℤ] AttCycleLattice) :=
  TensorProduct.map plMap plMap

theorem outerPLMap_def : outerPLMap = TensorProduct.map plMap plMap := rfl

@[simp]
theorem outerPLMap_tmul (x y : AttCycleLattice) :
    outerPLMap (x ⊗ₜ[ℤ] y) = plMap x ⊗ₜ[ℤ] plMap y := rfl

/-- The outer-well Picard--Lefschetz map carries $\mathsf c_+ \otimes \mathsf c_+$ to
$\mathsf c_- \otimes \mathsf c_-$ (`eq:physicalProduct`, `eq:fourContours`). -/
theorem outerPLMap_upper_eq_lower :
    outerPLMap (upperRayCycle ⊗ₜ[ℤ] upperRayCycle) = lowerRayCycle ⊗ₜ[ℤ] lowerRayCycle := by
  rw [outerPLMap_tmul, plMap_upper_eq_orientedLower, ← oriented_lower_tmul_cancel]

/-- **Four-term Picard--Lefschetz expansion** (`eq:fourContours`):
$(S_{\mathcal I\bar{\mathcal I}} \otimes S_{\mathcal I\bar{\mathcal I}})
(\mathsf c_+ \otimes \mathsf c_+) =
\mathsf c_+ \otimes \mathsf c_+ - H \otimes \mathsf c_+ - \mathsf c_+ \otimes H + H \otimes H$. -/
theorem outerPLMap_upper_fourTerms :
    outerPLMap (upperRayCycle ⊗ₜ[ℤ] upperRayCycle) =
      upperRayCycle ⊗ₜ[ℤ] upperRayCycle - hankelCycle ⊗ₜ[ℤ] upperRayCycle -
        upperRayCycle ⊗ₜ[ℤ] hankelCycle + hankelCycle ⊗ₜ[ℤ] hankelCycle := by
  rw [outerPLMap_tmul, plMap_upper, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    TensorProduct.tmul_sub]; abel

/-- Barrier-weighted connected spectral term $\mathcal F_I(B, u) =
(\prod_{e \in I} B_e) C_I(u)$ (`eq:fullConnectedIntervalTermPhysics`). -/
def connectedIntervalTerm {N : ℕ} {R : Type*} [CommRing R]
    (B : Fin (N - 1) → R) (u : Fin N → R) (I : BarrierInterval N) : R :=
  (∏ e ∈ I.barriers, B e) * connectedIntervalCoeff u I

theorem connectedIntervalTerm_def {N : ℕ} {R : Type*} [CommRing R]
    (B : Fin (N - 1) → R) (u : Fin N → R) (I : BarrierInterval N) :
    connectedIntervalTerm B u I = (∏ e ∈ I.barriers, B e) * connectedIntervalCoeff u I := rfl

/-- Normalization identity restoring the barrier-weight factor on the matched QZI interval
coefficient (`eq:fullConnectedIntervalTermPhysics`, `eq:QZIequalsSpectral`). -/
theorem connectedIntervalTerm_weberU_eq_prod_normalizedQZI {N : ℕ} (σ : Lateral)
    (B : Fin (N - 1) → ℂ) {ω Λ_att Λ_rep n : Fin N → ℂ} (hω : ∀ v, ω v ≠ 0)
    (hΛ_att : ∀ v, Λ_att v ≠ 0) (hΛ_rep : ∀ v, Λ_rep v ≠ 0)
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    connectedIntervalTerm B (fun v ↦ weberU σ (n v)) I =
      (∏ e ∈ I.barriers, B e) * normalizedQZIIntervalCoeff σ ω Λ_att Λ_rep n I := by
  rw [connectedIntervalTerm_def, normalizedQZIIntervalCoeff_eq_connectedIntervalCoeff σ hω
    hΛ_att hΛ_rep hcos I]

/-- Cycle difference $\mathsf c_+ \otimes \mathsf c_+ - \mathsf c_- \otimes \mathsf c_- =
H \otimes \mathsf c_+ + \mathsf c_+ \otimes H - H \otimes H$ (`eq:fourContours`). -/
theorem upper_tmul_sub_outerPLMap_upper :
    upperRayCycle ⊗ₜ[ℤ] upperRayCycle - outerPLMap (upperRayCycle ⊗ₜ[ℤ] upperRayCycle) =
      hankelCycle ⊗ₜ[ℤ] upperRayCycle + upperRayCycle ⊗ₜ[ℤ] hankelCycle -
        hankelCycle ⊗ₜ[ℤ] hankelCycle := by
  rw [outerPLMap_upper_fourTerms]; abel

/-- Underlying $\mathbb Z$-bilinear outer-well period pairing weighted by $\mathsf K_I$
(`eq:intervalCycles`). -/
noncomputable def intervalPeriodBilin {N : ℕ} (n : Fin N → ℂ) (I : BarrierInterval N) :
    AttCycleLattice →ₗ[ℤ] AttCycleLattice →ₗ[ℤ] ℂ :=
  LinearMap.mk₂ ℤ
    (fun x y ↦ intervalInternalFactor (fun v ↦ weberU .plus (n v)) I *
      attPeriodMap (n I.leftWell) x * attPeriodMap (n I.rightWell) y)
    (fun _ _ _ ↦ by rw [map_add]; ring)
    (fun _ _ _ ↦ by rw [map_smul, zsmul_eq_mul, zsmul_eq_mul]; ring)
    (fun _ _ _ ↦ by rw [map_add]; ring)
    (fun _ _ _ ↦ by rw [map_smul, zsmul_eq_mul, zsmul_eq_mul]; ring)

theorem intervalPeriodBilin_def {N : ℕ} (n : Fin N → ℂ) (I : BarrierInterval N)
    (x y : AttCycleLattice) :
    intervalPeriodBilin n I x y =
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I *
        attPeriodMap (n I.leftWell) x * attPeriodMap (n I.rightWell) y := rfl

/-- Normalized $\mathbb Z$-linear interval period map weighting $x \otimes y$ by $\mathsf K_I$ and
the outer-well periods $\mathcal P_a^{\mathrm{QZI}}(x)\mathcal P_c^{\mathrm{QZI}}(y)$
(`eq:intervalCycles`, `eq:fourSourcePeriods`). -/
noncomputable def intervalPeriodMap {N : ℕ} (n : Fin N → ℂ) (I : BarrierInterval N) :
    (AttCycleLattice ⊗[ℤ] AttCycleLattice) →ₗ[ℤ] ℂ :=
  TensorProduct.lift (intervalPeriodBilin n I)

theorem intervalPeriodMap_def {N : ℕ} (n : Fin N → ℂ) (I : BarrierInterval N) :
    intervalPeriodMap n I = TensorProduct.lift (intervalPeriodBilin n I) := rfl

@[simp]
theorem intervalPeriodMap_tmul {N : ℕ} (n : Fin N → ℂ) (I : BarrierInterval N)
    (x y : AttCycleLattice) :
    intervalPeriodMap n I (x ⊗ₜ[ℤ] y) =
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I *
        attPeriodMap (n I.leftWell) x * attPeriodMap (n I.rightWell) y :=
  TensorProduct.lift.tmul (f' := intervalPeriodBilin n I) x y

/-- Evaluation of `intervalPeriodMap` on $\mathsf c_+ \otimes \mathsf c_+$ reproduces $C_I^+$
(`eq:intervalCycles`, `eq:QZIequalsSpectral`). -/
theorem intervalPeriodMap_upper {N : ℕ} (n : Fin N → ℂ) (I : BarrierInterval N) :
    intervalPeriodMap n I (upperRayCycle ⊗ₜ[ℤ] upperRayCycle) =
      connectedIntervalCoeff (fun v ↦ weberU .plus (n v)) I := by
  rw [intervalPeriodMap_tmul, attPeriodMap_upper, attPeriodMap_upper, connectedIntervalCoeff_def]

/-- Four-term period expansion of $\mathcal P^{\mathrm{QZI}}(\Gamma_{I,-})$
(`eq:fourSourcePeriods`). -/
theorem intervalPeriodMap_outerPLMap_fourTerms {N : ℕ} (n : Fin N → ℂ) (I : BarrierInterval N) :
    intervalPeriodMap n I (outerPLMap (upperRayCycle ⊗ₜ[ℤ] upperRayCycle)) =
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I *
        weberU .plus (n I.leftWell) * weberU .plus (n I.rightWell) -
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I * weberU .plus (n I.rightWell) -
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I * weberU .plus (n I.leftWell) +
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I := by
  rw [outerPLMap_upper_fourTerms, map_add, map_sub, map_sub]
  simp only [intervalPeriodMap_tmul, attPeriodMap_upper, attPeriodMap_hankel, mul_one]

/-- Exact-WKB finite-difference expansion $C_I^- = \mathsf K_I (1 - u_a^+)(1 - u_c^+)$
(`eq:DDPFiniteDifference`). -/
theorem connectedIntervalCoeff_weberU_minus_expand {N : ℕ} {n : Fin N → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    connectedIntervalCoeff (fun v ↦ weberU .minus (n v)) I =
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I -
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I * weberU .plus (n I.leftWell) -
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I * weberU .plus (n I.rightWell) +
      intervalInternalFactor (fun v ↦ weberU .plus (n v)) I *
        weberU .plus (n I.leftWell) * weberU .plus (n I.rightWell) := by
  rw [connectedIntervalCoeff_def, intervalInternalFactor_weberU_lateral_indep hcos I,
    weberU_minus_eq_one_sub_plus (hcos I.leftWell),
    weberU_minus_eq_one_sub_plus (hcos I.rightWell)]; ring

/-- **Main Picard--Lefschetz / DDP Intertwining Theorem** (`eq:primitiveIntertwining`):
evaluating `intervalPeriodMap` on the Picard--Lefschetz image of $\mathsf c_+ \otimes \mathsf c_+$
reproduces $C_I^-$. -/
theorem intervalPeriodMap_outerPLMap {N : ℕ} {n : Fin N → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    intervalPeriodMap n I (outerPLMap (upperRayCycle ⊗ₜ[ℤ] upperRayCycle)) =
      connectedIntervalCoeff (fun v ↦ weberU .minus (n v)) I := by
  rw [intervalPeriodMap_outerPLMap_fourTerms, connectedIntervalCoeff_weberU_minus_expand hcos I]
  ring

/-- Evaluation of `intervalPeriodMap` on $\mathsf c_- \otimes \mathsf c_-$ equals $C_I^-$
(`eq:intervalCycles`). -/
theorem intervalPeriodMap_lower {N : ℕ} {n : Fin N → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    intervalPeriodMap n I (lowerRayCycle ⊗ₜ[ℤ] lowerRayCycle) =
      connectedIntervalCoeff (fun v ↦ weberU .minus (n v)) I := by
  rw [← outerPLMap_upper_eq_lower, intervalPeriodMap_outerPLMap hcos I]

/-- Intertwining theorem expressed directly on `localOsc .minus (weberA n)`
(`eq:primitiveIntertwining`). -/
theorem intervalPeriodMap_outerPLMap_localOsc {N : ℕ} {n : Fin N → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    intervalPeriodMap n I (outerPLMap (upperRayCycle ⊗ₜ[ℤ] upperRayCycle)) =
      connectedIntervalCoeff (localOsc .minus (weberA n)) I := by
  rw [intervalPeriodMap_outerPLMap hcos I,
    show (fun v : Fin N ↦ weberU .minus (n v)) = localOsc .minus (weberA n) from
      funext fun v ↦ (localOsc_weberA_eq_weberU .minus n v (hcos v)).symm]

/-- **Tangent formula for the lateral ambiguity** (`eq:intervalLateralDifference`):
$C_I^+ - C_I^- = -\frac{i}{2}\mathsf K_I (\tan\pi \mathsf n_a + \tan\pi \mathsf n_c)$. -/
theorem connectedIntervalCoeff_weberU_sub {N : ℕ} {n : Fin N → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    connectedIntervalCoeff (fun v ↦ weberU .plus (n v)) I -
      connectedIntervalCoeff (fun v ↦ weberU .minus (n v)) I =
      -(Complex.I / 2) * intervalInternalFactor (fun v ↦ weberU .plus (n v)) I *
        (Complex.tan (Real.pi * n I.leftWell) + Complex.tan (Real.pi * n I.rightWell)) := by
  rw [connectedIntervalCoeff_def, connectedIntervalCoeff_weberU_minus_expand hcos I,
    weberU_plus_eq_tan (hcos I.leftWell), weberU_plus_eq_tan (hcos I.rightWell)]; ring

/-- **Tangent formula for the lateral average** (after `eq:intervalLateralDifference`):
$\tfrac{1}{2}(C_I^+ + C_I^-) =
\tfrac{1}{4}\mathsf K_I (1 - \tan\pi \mathsf n_a \tan\pi \mathsf n_c)$. -/
theorem connectedIntervalCoeff_weberU_avg {N : ℕ} {n : Fin N → ℂ}
    (hcos : ∀ v, Complex.cos (Real.pi * n v) ≠ 0) (I : BarrierInterval N) :
    (1 / 2 : ℂ) *
      (connectedIntervalCoeff (fun v ↦ weberU .plus (n v)) I +
        connectedIntervalCoeff (fun v ↦ weberU .minus (n v)) I) =
      (1 / 4 : ℂ) * intervalInternalFactor (fun v ↦ weberU .plus (n v)) I *
        (1 - Complex.tan (Real.pi * n I.leftWell) * Complex.tan (Real.pi * n I.rightWell)) := by
  rw [connectedIntervalCoeff_def, connectedIntervalCoeff_def,
    intervalInternalFactor_weberU_lateral_indep hcos I,
    weberU_plus_eq_tan (hcos I.leftWell), weberU_plus_eq_tan (hcos I.rightWell),
    weberU_minus_eq_tan (hcos I.leftWell), weberU_minus_eq_tan (hcos I.rightWell)]
  linear_combination
    (1 / 4 : ℂ) * intervalInternalFactor (fun v ↦ weberU .plus (n v)) I *
      Complex.tan (Real.pi * n I.leftWell) * Complex.tan (Real.pi * n I.rightWell) * Complex.I_sq

private theorem cos_pi_ofReal_ne_zero {x : ℝ} (hx : Real.cos (Real.pi * x) ≠ 0) :
    Complex.cos (Real.pi * (x : ℂ)) ≠ 0 := by
  rw [show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos]
  exact Complex.ofReal_ne_zero.mpr hx

private theorem tan_pi_ofReal (x : ℝ) :
    Complex.tan (Real.pi * (x : ℂ)) = (Real.tan (Real.pi * x) : ℂ) := by
  rw [show (Real.pi : ℂ) * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_tan]

/-- For real level functions $\mathsf n_v \in \mathbb R$, the internal factor equals the real
product $\mathsf K_I = \prod_{v \in \mathrm{int}(I)} (4\cos^2\pi \mathsf n_v)^{-1}$. -/
theorem intervalInternalFactor_weberU_ofReal {N : ℕ} {n_real : Fin N → ℝ}
    (hcos : ∀ v, Real.cos (Real.pi * n_real v) ≠ 0) (I : BarrierInterval N) :
    intervalInternalFactor (fun v ↦ weberU .plus (n_real v : ℂ)) I =
      ((∏ v ∈ I.internalWells, (4 * Real.cos (Real.pi * n_real v) ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [intervalInternalFactor_weberU .plus (fun v ↦ cos_pi_ofReal_ne_zero (hcos v)) I,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [weberR_def, show (Real.pi : ℂ) * (n_real v : ℂ) = ((Real.pi * n_real v : ℝ) : ℂ) by
    push_cast; rfl, ← Complex.ofReal_cos]
  push_cast; rw [inv_pow, mul_pow]; norm_num

/-- For real level functions, the internal factor $\mathsf K_I$ is real. -/
theorem intervalInternalFactor_weberU_ofReal_im {N : ℕ} {n_real : Fin N → ℝ}
    (hcos : ∀ v, Real.cos (Real.pi * n_real v) ≠ 0) (I : BarrierInterval N) :
    (intervalInternalFactor (fun v ↦ weberU .plus (n_real v : ℂ)) I).im = 0 := by
  rw [intervalInternalFactor_weberU_ofReal hcos I, Complex.ofReal_im]

/-- For real level functions, the lateral difference $C_I^+ - C_I^-$ is purely imaginary. -/
theorem connectedIntervalCoeff_weberU_sub_ofReal_re {N : ℕ} {n_real : Fin N → ℝ}
    (hcos : ∀ v, Real.cos (Real.pi * n_real v) ≠ 0) (I : BarrierInterval N) :
    (connectedIntervalCoeff (fun v ↦ weberU .plus (n_real v : ℂ)) I -
      connectedIntervalCoeff (fun v ↦ weberU .minus (n_real v : ℂ)) I).re = 0 := by
  rw [connectedIntervalCoeff_weberU_sub (fun v ↦ cos_pi_ofReal_ne_zero (hcos v)) I,
    intervalInternalFactor_weberU_ofReal hcos I, tan_pi_ofReal, tan_pi_ofReal, ← Complex.ofReal_add]
  set K : ℝ := ∏ v ∈ I.internalWells, (4 * Real.cos (Real.pi * n_real v) ^ 2)⁻¹
  set T : ℝ := Real.tan (Real.pi * n_real I.leftWell) + Real.tan (Real.pi * n_real I.rightWell)
  rw [show (-(Complex.I / 2) * (K : ℂ) * (T : ℂ)) =
      Complex.I * ((-(1 / 2 : ℝ) * K * T : ℝ) : ℂ) by push_cast; ring,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  ring

/-- For real level functions, the lateral average $\tfrac{1}{2}(C_I^+ + C_I^-)$ is real. -/
theorem connectedIntervalCoeff_weberU_avg_ofReal_im {N : ℕ} {n_real : Fin N → ℝ}
    (hcos : ∀ v, Real.cos (Real.pi * n_real v) ≠ 0) (I : BarrierInterval N) :
    ((1 / 2 : ℂ) *
      (connectedIntervalCoeff (fun v ↦ weberU .plus (n_real v : ℂ)) I +
        connectedIntervalCoeff (fun v ↦ weberU .minus (n_real v : ℂ)) I)).im = 0 := by
  rw [connectedIntervalCoeff_weberU_avg (fun v ↦ cos_pi_ofReal_ne_zero (hcos v)) I,
    intervalInternalFactor_weberU_ofReal hcos I, tan_pi_ofReal, tan_pi_ofReal]
  set K : ℝ := ∏ v ∈ I.internalWells, (4 * Real.cos (Real.pi * n_real v) ^ 2)⁻¹
  set tL : ℝ := Real.tan (Real.pi * n_real I.leftWell)
  set tR : ℝ := Real.tan (Real.pi * n_real I.rightWell)
  rw [show (1 / 4 : ℂ) * (K : ℂ) * (1 - (tL : ℂ) * (tR : ℂ)) =
      (((1 / 4 : ℝ) * K * (1 - tL * tR) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_im]

/-- Energy-derivative Leibniz expansion $-\partial_E \mathcal F_I(E)$ of the barrier-weighted
connected spectral term across the barrier weights and normalized coefficient
(`eq:connectedCoefficientToTracePhysics`). -/
theorem neg_deriv_connectedIntervalTerm {N : ℕ} (B : Fin (N - 1) → ℂ → ℂ) (u : Fin N → ℂ → ℂ)
    (I : BarrierInterval N) {E : ℂ}
    (hB : ∀ e ∈ I.barriers, DifferentiableAt ℂ (B e) E)
    (hC : DifferentiableAt ℂ (fun E' ↦ connectedIntervalCoeff (fun v ↦ u v E') I) E) :
    -deriv (fun E' ↦ connectedIntervalTerm (fun e ↦ B e E') (fun v ↦ u v E') I) E =
      -(∑ e ∈ I.barriers, deriv (B e) E * ∏ e' ∈ I.barriers.erase e, B e' E) *
          connectedIntervalCoeff (fun v ↦ u v E) I -
        (∏ e ∈ I.barriers, B e E) *
          deriv (fun E' ↦ connectedIntervalCoeff (fun v ↦ u v E') I) E := by
  have hprod_aux : ∀ s : Finset (Fin (N - 1)), (∀ e ∈ s, DifferentiableAt ℂ (B e) E) →
      HasDerivAt (fun E' ↦ ∏ e ∈ s, B e E')
        (∑ e ∈ s, deriv (B e) E * ∏ e' ∈ s.erase e, B e' E) E := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _; simpa using hasDerivAt_const E (1 : ℂ)
    | insert a s ha ih =>
      intro hs
      have ha_d := (hs a (Finset.mem_insert_self a s)).hasDerivAt
      have hs_d := ih fun e he ↦ hs e (Finset.mem_insert_of_mem he)
      refine ((ha_d.mul hs_d).congr_of_eventuallyEq (Filter.Eventually.of_forall fun E' ↦ ?_))
        |>.congr_deriv ?_
      · dsimp only [Pi.mul_apply]; rw [Finset.prod_insert ha]
      · rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        refine congrArg (deriv (B a) E * ∏ e' ∈ s, B e' E + ·) (Finset.sum_congr rfl fun e he ↦ ?_)
        have hea : e ≠ a := fun h ↦ ha (h ▸ he)
        rw [Finset.erase_insert_of_ne hea.symm, Finset.prod_insert (by simp [ha]),
          mul_left_comm]
  have hprod := hprod_aux I.barriers hB
  simp_rw [connectedIntervalTerm_def]
  change -deriv (fun E' ↦ (∏ e ∈ I.barriers, B e E') *
    connectedIntervalCoeff (fun v ↦ u v E') I) E = _
  rw [deriv_fun_mul hprod.differentiableAt hC, hprod.deriv]; ring

end TwoOuterWellIntertwining

end Papers.arxiv_2610_20006
