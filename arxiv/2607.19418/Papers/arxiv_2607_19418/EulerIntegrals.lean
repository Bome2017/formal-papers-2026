module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Lerner, "The Irrationality of $e$ and
   $π$", arXiv:2607.19418 (v1), https://arxiv.org/abs/2607.19418v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Papers.arxiv_2607_19418.ContinuedFractionRecurrence

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Improper Integral Representations for Continued-Fraction Convergents of $e$

Formalization of the improper integral representations, second-order integration-by-parts
recurrences, normalized integral sequences, convergent ratio formulas, and unshifted-index
erratum counterexample from Section 2 (part 2) of L. Lerner, "The Irrationality of $e$ and
$\pi$" (`arXiv:2607.19418v1`), under standard Lean axioms.

## Main declarations

- **Gamma warmup integral**: `gammaFactorialIntegral`, `gammaFactorialIntegral_def`,
  `gammaFactorialIntegral_zero`, `gammaFactorialIntegral_succ`,
  `gammaFactorialIntegral_eq_factorial`.
- **Euler-type improper integrals & integrability**: `integrableOn_eulerIntegrand`,
  `upperEulerIntegral`, `upperEulerIntegral_def`, `fullEulerIntegral`, `fullEulerIntegral_def`,
  `upperEulerIntegral_rec`, `fullEulerIntegral_rec`.
- **Normalized sequences $S_n$ and $S_n'$**: `seqS`, `seqS_def`, `seqS_eq_upperEulerIntegral`,
  `seqS_zero`, `seqS_one`, `seqS_rec`, `seqS'`, `seqS'_def`, `seqS'_eq_fullEulerIntegral`,
  `seqS'_zero`, `seqS'_one`, `seqS'_rec`.
- **Convergent integral representations**: `seqA_eq_mul_seqS`, `seqS'_eq_exp_mul_seqA'`,
  `pSeq_three_mul_add_one_eq_integral`, `pSeq_three_mul_sub_two_eq_integral`,
  `qSeq_three_mul_add_one_eq_integral`, `qSeq_three_mul_sub_two_eq_integral`,
  `convergent_three_mul_add_one_eq_ratio`.
- **Source erratum counterexample**: `errata_unshifted_integral_counterexample`.

## Source correspondence

In `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`,
Section 2):
- Warmup Gamma integral $a_n = \int_0^\infty u^n e^{-u}\,du = n!$: `gammaFactorialIntegral`,
  `gammaFactorialIntegral_succ`, `gammaFactorialIntegral_eq_factorial`.
- Improper integrals $T_n(a) = \int_1^\infty (1 - u^2)^n e^{-u/a}\,du$ and
  $\int_{-1}^\infty (1 - u^2)^n e^{-u/a}\,du$ and their second-order recurrence via double
  integration by parts: `upperEulerIntegral`, `fullEulerIntegral`, `upperEulerIntegral_rec`,
  `fullEulerIntegral_rec`.
- Normalized sequences $S_n$ and $S_n'$ with $(S_0, S_1) = (2 e^{-1/2}, 6 e^{-1/2})$,
  $(S_0', S_1') = (e, e)$, and $S_{n+1} = 2(2n + 1) S_n + S_{n-1}$: `seqS`, `seqS_zero`,
  `seqS_one`, `seqS_rec`, `seqS'`, `seqS'_zero`, `seqS'_one`, `seqS'_rec`.
- Identification $A_n = 2^{-1} e^{1/2} S_n$, $S_n' = e A_n'$, and closed-form integral formulas
  for $p_{3n+1} = p_{3(n+1)-2}$, $q_{3n+1} = q_{3(n+1)-2}$, and $p_{3n+1}/q_{3n+1}$:
  `seqA_eq_mul_seqS`, `seqS'_eq_exp_mul_seqA'`, `pSeq_three_mul_add_one_eq_integral`,
  `pSeq_three_mul_sub_two_eq_integral`, `qSeq_three_mul_add_one_eq_integral`,
  `qSeq_three_mul_sub_two_eq_integral`, `convergent_three_mul_add_one_eq_ratio`.

## Formalization Notes

In Section 2 of `Irrationality_of_e_Math_Mag.tex` (`arXiv:2607.19418v1`), propagating the
one-block shift $(p_{3i-1}, p_{3i}, p_{3i+1}) \equiv (B_i, C_i, A_i)$ into the integral
identities $A_n = 2^{-1} e^{1/2} S_n$ and $S_n' = e A_n'$ yields unshifted displays for
$p_{3n+1}$ and $q_{3n+1}$ with exponent $n$ instead of $n + 1$ on the right-hand side. For
$n = 0$ in the $p_{3n+1}$ formula ($p_1 = 3 \ne 1$) and $n = 1$ in the $q_{3n+1}$ formula
($q_4 = 7 \ne 1$), both displays fail (`errata_unshifted_integral_counterexample`). With the
corrected indexing $A_n = p_{3n-2}$ and $A_n' = q_{3n-2}$ ($n \ge 1$), the exponent $n$ gives
$p_{3n-2}$ and $q_{3n-2}$, while $p_{3n+1}$ and $q_{3n+1}$ ($n \ge 0$) take exponent $n + 1$.
-/

public section

open Filter MeasureTheory Topology
open scoped Nat

namespace Papers.arxiv_2607_19418

/-! ### Asymptotic Decay and Integrability Helpers -/

private lemma tendsto_poly_mul_exp_atTop {f : ℝ → ℝ}
    (hf : ∃ (C : ℝ) (k : ℕ), ∀ᶠ u in atTop, |f u| ≤ C * u ^ k)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ ↦ f u * Real.exp (-u / a)) atTop (𝓝 0) := by
  obtain ⟨C, k, hfk⟩ := hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (g := fun u : ℝ ↦ C * (u ^ (k : ℝ) * Real.exp (-(1 / a) * u)))
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [hfk, eventually_ge_atTop (0 : ℝ)] with u hu hu0
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast,
      show -u / a = -(1 / a) * u by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
  · simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (1 / a)
      (by positivity)).const_mul C

private lemma integrableOn_poly_mul_exp (c : ℝ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf : ∃ (C : ℝ) (k : ℕ), ∀ᶠ u in atTop, |f u| ≤ C * u ^ k)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ f u * Real.exp (-u / a)) (Set.Ioi c) := by
  refine integrable_of_isBigO_exp_neg (b := 1 / (2 * a)) (by positivity)
    (by fun_prop) (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  have hf_abs : ∃ (C : ℝ) (k : ℕ), ∀ᶠ u in atTop, |‖f u‖| ≤ C * u ^ k := by
    simpa [Real.norm_eq_abs] using hf
  have hlim := tendsto_poly_mul_exp_atTop hf_abs (by positivity : 0 < 2 * a)
  filter_upwards [(tendsto_order.1 hlim).2 1 zero_lt_one] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-u / a) =
      Real.exp (-u / (2 * a)) * Real.exp (-(1 / (2 * a)) * u) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [hexp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu.le (Real.exp_pos _).le

private lemma abs_pow_le_atTop (n : ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ᶠ u in atTop, |u ^ n| ≤ C * u ^ k := by
  refine ⟨1, n, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  rw [abs_of_nonneg (pow_nonneg hu n), one_mul]

private lemma abs_one_sub_sq_pow_le_atTop (n : ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ᶠ u in atTop, |(1 - u ^ 2) ^ n| ≤ C * u ^ k := by
  refine ⟨1, 2 * n, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have habs : |1 - u ^ 2| ≤ u ^ 2 := by
    rw [abs_of_nonpos (by linarith)]
    linarith
  calc
    |(1 - u ^ 2) ^ n| = |1 - u ^ 2| ^ n := abs_pow _ n
    _ ≤ (u ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg _) habs n
    _ = 1 * u ^ (2 * n) := by ring

private lemma abs_mul_one_sub_sq_pow_le_atTop (n : ℕ) :
    ∃ (C : ℝ) (k : ℕ), ∀ᶠ u in atTop, |u * (1 - u ^ 2) ^ n| ≤ C * u ^ k := by
  obtain ⟨C, k, hk⟩ := abs_one_sub_sq_pow_le_atTop n
  refine ⟨C, k + 1, ?_⟩
  filter_upwards [hk, eventually_ge_atTop (0 : ℝ)] with u hu hu0
  rw [abs_mul, abs_of_nonneg hu0]
  calc
    u * |(1 - u ^ 2) ^ n| ≤ u * (C * u ^ k) := mul_le_mul_of_nonneg_left hu hu0
    _ = C * u ^ (k + 1) := by ring

private lemma tendsto_nhdsWithin_Ioi_of_eq_zero {g : ℝ → ℝ} (c : ℝ) (hg : Continuous g)
    (hgc : g c = 0) : Tendsto g (𝓝[>] c) (𝓝 0) := by
  simpa [hgc] using (hg.continuousWithinAt (s := Set.Ioi c) (x := c)).tendsto

private lemma sub_one_sq_pow_mul_exp (n : ℕ) :
    (fun u : ℝ ↦ (u ^ 2 - 1) ^ n * Real.exp (-u / 2)) =
      fun u : ℝ ↦ (-1 : ℝ) ^ n * ((1 - u ^ 2) ^ n * Real.exp (-u / 2)) := by
  ext u
  have hpow : (u ^ 2 - 1) ^ n = (-1 : ℝ) ^ n * (1 - u ^ 2) ^ n := by
    rw [← mul_pow]
    ring_nf
  rw [hpow, mul_assoc]

/-! ### Gamma Warmup Integral -/

/-- Gamma warmup integral `∫ u in Set.Ioi 0, u ^ n * Real.exp (-u)`. -/
@[expose] noncomputable def gammaFactorialIntegral (n : ℕ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-u)

/-- Definitional unfolding of `gammaFactorialIntegral`. -/
theorem gammaFactorialIntegral_def (n : ℕ) :
    gammaFactorialIntegral n = ∫ u in Set.Ioi (0 : ℝ), u ^ n * Real.exp (-u) :=
  rfl

/-- Base value `gammaFactorialIntegral 0 = 1`. -/
@[simp, grind =] theorem gammaFactorialIntegral_zero : gammaFactorialIntegral 0 = 1 := by
  rw [gammaFactorialIntegral_def]
  simpa using integral_exp_neg_Ioi_zero

/-- First-order recurrence `gammaFactorialIntegral (n + 1) = (n + 1) * gammaFactorialIntegral n`. -/
theorem gammaFactorialIntegral_succ (n : ℕ) :
    gammaFactorialIntegral (n + 1) = (n + 1) * gammaFactorialIntegral n := by
  rw [gammaFactorialIntegral_def, gammaFactorialIntegral_def]
  have hu : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    exact (hx.pow (n + 1)).congr_deriv (by push_cast; ring)
  have hv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    exact ((Real.hasDerivAt_exp (-x)).comp x hx.fun_neg).fun_neg.congr_deriv (by ring)
  have huv' : IntegrableOn (fun x : ℝ ↦ x ^ (n + 1) * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
    simpa [div_one] using integrableOn_poly_mul_exp 0 (by fun_prop)
      (abs_pow_le_atTop (n + 1)) zero_lt_one
  have hu'v : IntegrableOn
      (fun x : ℝ ↦ (((n : ℝ) + 1) * x ^ n) * (-Real.exp (-x))) (Set.Ioi (0 : ℝ)) := by
    have h0 : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-x)) (Set.Ioi (0 : ℝ)) := by
      simpa [div_one] using integrableOn_poly_mul_exp 0 (by fun_prop)
        (abs_pow_le_atTop n) zero_lt_one
    have h1 : (fun x : ℝ ↦ (((n : ℝ) + 1) * x ^ n) * (-Real.exp (-x))) =
        fun x : ℝ ↦ -(((n : ℝ) + 1) * (x ^ n * Real.exp (-x))) := by
      ext x
      ring
    rw [h1]
    exact (h0.const_mul _).neg
  have h_zero : Tendsto (fun x : ℝ ↦ x ^ (n + 1) * (-Real.exp (-x))) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_Ioi_of_eq_zero 0 (by fun_prop) (by simp)
  have h_infty : Tendsto (fun x : ℝ ↦ x ^ (n + 1) * (-Real.exp (-x))) atTop (𝓝 0) := by
    have h1 : (fun x : ℝ ↦ x ^ (n + 1) * (-Real.exp (-x))) =
        fun x : ℝ ↦ -(x ^ (n + 1) * Real.exp (-x / 1)) := by
      ext x
      simp [div_one]
    rw [h1]
    simpa using (tendsto_poly_mul_exp_atTop (abs_pow_le_atTop (n + 1)) zero_lt_one).neg
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  simp only [sub_zero, zero_sub] at hibp
  rw [hibp, ← integral_neg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  ring

/-- Evaluation `gammaFactorialIntegral n = (n ! : ℝ)` for all `n : ℕ`. -/
theorem gammaFactorialIntegral_eq_factorial (n : ℕ) :
    gammaFactorialIntegral n = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [gammaFactorialIntegral_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-! ### Euler-Type Improper Integrals and Second-Order Recurrence -/

/-- Integrability of `(1 - u ^ 2) ^ n * Real.exp (-u / a)` on `Set.Ioi c` for `0 < a`. -/
theorem integrableOn_eulerIntegrand (c : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ (1 - u ^ 2) ^ n * Real.exp (-u / a)) (Set.Ioi c) :=
  integrableOn_poly_mul_exp c (by fun_prop) (abs_one_sub_sq_pow_le_atTop n) ha

/-- Upper Euler-type integral `T_n(a) = ∫ u in Set.Ioi 1, (1 - u ^ 2) ^ n * exp (-u / a)`. -/
@[expose] noncomputable def upperEulerIntegral (n : ℕ) (a : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), (1 - u ^ 2) ^ n * Real.exp (-u / a)

/-- Definitional unfolding of `upperEulerIntegral`. -/
theorem upperEulerIntegral_def (n : ℕ) (a : ℝ) :
    upperEulerIntegral n a = ∫ u in Set.Ioi (1 : ℝ), (1 - u ^ 2) ^ n * Real.exp (-u / a) :=
  rfl

/-- Full Euler-type improper integral `∫ u in Set.Ioi (-1), (1 - u ^ 2) ^ n * exp (-u / a)`. -/
@[expose] noncomputable def fullEulerIntegral (n : ℕ) (a : ℝ) : ℝ :=
  ∫ u in Set.Ioi (-1 : ℝ), (1 - u ^ 2) ^ n * Real.exp (-u / a)

/-- Definitional unfolding of `fullEulerIntegral`. -/
theorem fullEulerIntegral_def (n : ℕ) (a : ℝ) :
    fullEulerIntegral n a = ∫ u in Set.Ioi (-1 : ℝ), (1 - u ^ 2) ^ n * Real.exp (-u / a) :=
  rfl

private lemma hasDerivAt_neg_mul_exp_neg_div (a : ℝ) (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -a * Real.exp (-t / a)) (Real.exp (-x / a)) x := by
  have hx : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / a)) (Real.exp (-x / a) * (-1 / a)) x :=
    (hx.fun_neg.div_const a).exp
  refine ((hasDerivAt_const x (-a)).fun_mul hexp).congr_deriv ?_
  field_simp [ha]
  ring

private lemma hasDerivAt_one_sub_sq_pow (m : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) ^ m)
      ((m : ℝ) * (1 - x ^ 2) ^ (m - 1) * (-2 * x)) x := by
  have hx : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  exact (((hasDerivAt_const x 1).fun_sub (hx.fun_pow 2)).fun_pow m).congr_deriv (by ring)

private lemma eulerIntegral_rec {c : ℝ} (hc : 1 - c ^ 2 = 0) {n : ℕ} (hn : 1 ≤ n)
    {a : ℝ} (ha : 0 < a) :
    (∫ u in Set.Ioi c, (1 - u ^ 2) ^ (n + 1) * Real.exp (-u / a)) =
      -2 * a ^ 2 * (n + 1) * (2 * n + 1) *
        (∫ u in Set.Ioi c, (1 - u ^ 2) ^ n * Real.exp (-u / a)) +
      4 * a ^ 2 * n * (n + 1) *
        (∫ u in Set.Ioi c, (1 - u ^ 2) ^ (n - 1) * Real.exp (-u / a)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  let v : ℝ → ℝ := fun t ↦ -a * Real.exp (-t / a)
  let v' : ℝ → ℝ := fun t ↦ Real.exp (-t / a)
  have hv : ∀ x ∈ Set.Ioi c, HasDerivAt v (v' x) x :=
    fun x _ ↦ hasDerivAt_neg_mul_exp_neg_div a ha.ne' x
  have hint_mul : ∀ m : ℕ, IntegrableOn
      (fun x : ℝ ↦ x * (1 - x ^ 2) ^ m * Real.exp (-x / a)) (Set.Ioi c) :=
    fun m ↦ integrableOn_poly_mul_exp c (by fun_prop) (abs_mul_one_sub_sq_pow_le_atTop m) ha
  have hstep1 :
      (∫ u in Set.Ioi c, (1 - u ^ 2) ^ (k + 2) * Real.exp (-u / a)) =
        -2 * a * ((k : ℝ) + 2) *
          ∫ u in Set.Ioi c, u * (1 - u ^ 2) ^ (k + 1) * Real.exp (-u / a) := by
    let u₁ : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (k + 2)
    let u₁' : ℝ → ℝ := fun t ↦ -2 * ((k : ℝ) + 2) * t * (1 - t ^ 2) ^ (k + 1)
    have hu₁ : ∀ x ∈ Set.Ioi c, HasDerivAt u₁ (u₁' x) x := by
      intro x _
      refine (hasDerivAt_one_sub_sq_pow (k + 2) x).congr_deriv ?_
      simp only [u₁']
      push_cast
      ring
    have hu₁'v : IntegrableOn (u₁' * v) (Set.Ioi c) := by
      have heq : u₁' * v = fun x : ℝ ↦
          (2 * a * ((k : ℝ) + 2)) * (x * (1 - x ^ 2) ^ (k + 1) * Real.exp (-x / a)) := by
        ext x
        simp only [Pi.mul_apply, u₁', v]
        ring
      rw [heq]
      exact (hint_mul (k + 1)).const_mul _
    have h_zero : Tendsto (u₁ * v) (𝓝[>] c) (𝓝 0) :=
      tendsto_nhdsWithin_Ioi_of_eq_zero c (by fun_prop) (by simp [u₁, v, hc])
    have h_infty : Tendsto (u₁ * v) atTop (𝓝 0) := by
      have heq : u₁ * v = fun x : ℝ ↦ -a * ((1 - x ^ 2) ^ (k + 2) * Real.exp (-x / a)) := by
        ext x
        simp only [Pi.mul_apply, u₁, v]
        ring
      rw [heq]
      simpa using (tendsto_poly_mul_exp_atTop (abs_one_sub_sq_pow_le_atTop (k + 2)) ha).const_mul
        (-a)
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu₁ hv
      (integrableOn_eulerIntegrand c (k + 2) ha) hu₁'v h_zero h_infty
    simp only [sub_zero, zero_sub] at hibp
    rw [hibp, ← integral_neg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [u₁', v]
    ring
  have hstep2 :
      (∫ u in Set.Ioi c, u * (1 - u ^ 2) ^ (k + 1) * Real.exp (-u / a)) =
        a * (2 * ((k : ℝ) + 1) + 1) *
          (∫ u in Set.Ioi c, (1 - u ^ 2) ^ (k + 1) * Real.exp (-u / a)) -
        2 * a * ((k : ℝ) + 1) *
          (∫ u in Set.Ioi c, (1 - u ^ 2) ^ k * Real.exp (-u / a)) := by
    let u₂ : ℝ → ℝ := fun t ↦ t * (1 - t ^ 2) ^ (k + 1)
    let u₂' : ℝ → ℝ := fun t ↦
      (2 * ((k : ℝ) + 1) + 1) * (1 - t ^ 2) ^ (k + 1) -
        2 * ((k : ℝ) + 1) * (1 - t ^ 2) ^ k
    have hu₂ : ∀ x ∈ Set.Ioi c, HasDerivAt u₂ (u₂' x) x := by
      intro x _
      have hx : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
      refine (hx.fun_mul (hasDerivAt_one_sub_sq_pow (k + 1) x)).congr_deriv ?_
      simp only [u₂', Nat.add_sub_cancel]
      have hpow : (1 - x ^ 2) ^ (k + 1) = (1 - x ^ 2) ^ k * (1 - x ^ 2) := by ring
      rw [hpow]
      push_cast
      ring
    have hu₂'v : IntegrableOn (u₂' * v) (Set.Ioi c) := by
      have heq : u₂' * v = fun x : ℝ ↦
          (-a * (2 * ((k : ℝ) + 1) + 1)) * ((1 - x ^ 2) ^ (k + 1) * Real.exp (-x / a)) +
          (2 * a * ((k : ℝ) + 1)) * ((1 - x ^ 2) ^ k * Real.exp (-x / a)) := by
        ext x
        simp only [Pi.mul_apply, u₂', v]
        ring
      rw [heq]
      exact ((integrableOn_eulerIntegrand c (k + 1) ha).const_mul _).add
        ((integrableOn_eulerIntegrand c k ha).const_mul _)
    have h_zero : Tendsto (u₂ * v) (𝓝[>] c) (𝓝 0) :=
      tendsto_nhdsWithin_Ioi_of_eq_zero c (by fun_prop) (by simp [u₂, v, hc])
    have h_infty : Tendsto (u₂ * v) atTop (𝓝 0) := by
      have heq : u₂ * v = fun x : ℝ ↦
          -a * (x * (1 - x ^ 2) ^ (k + 1) * Real.exp (-x / a)) := by
        ext x
        simp only [Pi.mul_apply, u₂, v]
        ring
      rw [heq]
      simpa using
        (tendsto_poly_mul_exp_atTop (abs_mul_one_sub_sq_pow_le_atTop (k + 1)) ha).const_mul (-a)
    have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu₂ hv (hint_mul (k + 1)) hu₂'v h_zero h_infty
    simp only [sub_zero, zero_sub] at hibp
    have hsplit : ∫ x in Set.Ioi c, u₂' x * v x =
        (-a * (2 * ((k : ℝ) + 1) + 1)) *
          (∫ x in Set.Ioi c, (1 - x ^ 2) ^ (k + 1) * Real.exp (-x / a)) +
        (2 * a * ((k : ℝ) + 1)) *
          (∫ x in Set.Ioi c, (1 - x ^ 2) ^ k * Real.exp (-x / a)) := by
      have heq : (fun x : ℝ ↦ u₂' x * v x) = fun x : ℝ ↦
          (-a * (2 * ((k : ℝ) + 1) + 1)) * ((1 - x ^ 2) ^ (k + 1) * Real.exp (-x / a)) +
          (2 * a * ((k : ℝ) + 1)) * ((1 - x ^ 2) ^ k * Real.exp (-x / a)) := by
        ext x
        simp only [u₂', v]
        ring
      rw [heq, integral_add ((integrableOn_eulerIntegrand c (k + 1) ha).const_mul _)
        ((integrableOn_eulerIntegrand c k ha).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [hibp, hsplit]
    ring
  rw [hstep1, hstep2]
  push_cast
  ring

/-- Second-order recurrence for `upperEulerIntegral` when `1 ≤ n` and `0 < a`. -/
theorem upperEulerIntegral_rec {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    upperEulerIntegral (n + 1) a =
      -2 * a ^ 2 * (n + 1) * (2 * n + 1) * upperEulerIntegral n a +
        4 * a ^ 2 * n * (n + 1) * upperEulerIntegral (n - 1) a := by
  simp only [upperEulerIntegral_def]
  exact eulerIntegral_rec (by norm_num) hn ha

/-- Second-order recurrence for `fullEulerIntegral` when `1 ≤ n` and `0 < a`. -/
theorem fullEulerIntegral_rec {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    fullEulerIntegral (n + 1) a =
      -2 * a ^ 2 * (n + 1) * (2 * n + 1) * fullEulerIntegral n a +
        4 * a ^ 2 * n * (n + 1) * fullEulerIntegral (n - 1) a := by
  simp only [fullEulerIntegral_def]
  exact eulerIntegral_rec (by norm_num) hn ha

/-! ### Normalized Integral Sequences $S_n$ and $S_n'$ -/

/-- Normalized integral sequence `S_n = (1 / (4^n * n!)) * ∫_1^∞ (u^2 - 1)^n * exp(-u/2) du`. -/
@[expose] noncomputable def seqS (n : ℕ) : ℝ :=
  (1 / (4 ^ n * (n ! : ℝ))) * ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2)

/-- Definitional unfolding of `seqS`. -/
theorem seqS_def (n : ℕ) :
    seqS n =
      (1 / (4 ^ n * (n ! : ℝ))) * ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2) :=
  rfl

/-- Relation between `seqS n` and `upperEulerIntegral n 2`. -/
theorem seqS_eq_upperEulerIntegral (n : ℕ) :
    seqS n = ((-1 : ℝ) ^ n / (4 ^ n * (n ! : ℝ))) * upperEulerIntegral n 2 := by
  rw [seqS_def, upperEulerIntegral_def, sub_one_sq_pow_mul_exp, integral_const_mul]
  ring

/-- Normalized integral sequence
`S'_n = (exp(1/2) / (2^(2n+1) * n!)) * ∫_{-1}^∞ (u^2 - 1)^n * exp(-u/2) du`. -/
@[expose] noncomputable def seqS' (n : ℕ) : ℝ :=
  (Real.exp (1 / 2) / (2 ^ (2 * n + 1) * (n ! : ℝ))) *
    ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2)

/-- Definitional unfolding of `seqS'`. -/
theorem seqS'_def (n : ℕ) :
    seqS' n =
      (Real.exp (1 / 2) / (2 ^ (2 * n + 1) * (n ! : ℝ))) *
        ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2) :=
  rfl

/-- Relation between `seqS' n` and `fullEulerIntegral n 2`. -/
theorem seqS'_eq_fullEulerIntegral (n : ℕ) :
    seqS' n =
      ((-1 : ℝ) ^ n * Real.exp (1 / 2) / (2 ^ (2 * n + 1) * (n ! : ℝ))) *
        fullEulerIntegral n 2 := by
  rw [seqS'_def, fullEulerIntegral_def, sub_one_sq_pow_mul_exp, integral_const_mul]
  ring

private lemma integral_Ioi_one_sub_sq_zero (c : ℝ) :
    (∫ u in Set.Ioi c, (1 - u ^ 2) ^ 0 * Real.exp (-u / 2)) = 2 * Real.exp (-c / 2) := by
  have heq : (fun u : ℝ ↦ (1 - u ^ 2) ^ 0 * Real.exp (-u / 2)) =
      fun u : ℝ ↦ Real.exp ((-1 / 2) * u) := by
    ext u
    simp [div_eq_mul_inv, mul_comm]
  rw [heq, integral_exp_mul_Ioi (by norm_num) c]
  ring_nf

private lemma integral_Ioi_one_sub_sq_one (c : ℝ) :
    (∫ u in Set.Ioi c, (1 - u ^ 2) ^ 1 * Real.exp (-u / 2)) =
      -(2 * c ^ 2 + 8 * c + 14) * Real.exp (-c / 2) := by
  let F : ℝ → ℝ := fun t ↦ (2 * t ^ 2 + 8 * t + 14) * Real.exp (-t / 2)
  have hderiv : ∀ x ∈ Set.Ici c,
      HasDerivAt F ((1 - x ^ 2) ^ 1 * Real.exp (-x / 2)) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
    have hpoly : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2 + 8 * t + 14) (4 * x + 8) x :=
      ((((hasDerivAt_const x 2).fun_mul (hx.fun_pow 2)).fun_add
        ((hasDerivAt_const x 8).fun_mul hx)).fun_add (hasDerivAt_const x 14)).congr_deriv
        (by ring)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / 2))
        (Real.exp (-x / 2) * (-1 / 2)) x :=
      (hx.fun_neg.div_const 2).exp
    exact (hpoly.fun_mul hexp).congr_deriv (by ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    refine tendsto_poly_mul_exp_atTop ⟨24, 2, ?_⟩ (by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hpos : 0 ≤ 2 * u ^ 2 + 8 * u + 14 := by positivity
    rw [abs_of_nonneg hpos]
    nlinarith
  have hint := integrableOn_eulerIntegrand c 1 (by norm_num : (0 : ℝ) < 2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [F, zero_sub]
  ring

/-- Initial value `seqS 0 = 2 * Real.exp (-1 / 2)`. -/
@[simp, grind =] theorem seqS_zero : seqS 0 = 2 * Real.exp (-1 / 2) := by
  rw [seqS_eq_upperEulerIntegral 0, upperEulerIntegral_def, integral_Ioi_one_sub_sq_zero 1]
  simp

/-- Initial value `seqS 1 = 6 * Real.exp (-1 / 2)`. -/
@[simp, grind =] theorem seqS_one : seqS 1 = 6 * Real.exp (-1 / 2) := by
  rw [seqS_eq_upperEulerIntegral 1, upperEulerIntegral_def, integral_Ioi_one_sub_sq_one 1]
  norm_num
  ring

/-- Initial value `seqS' 0 = Real.exp 1`. -/
@[simp, grind =] theorem seqS'_zero : seqS' 0 = Real.exp 1 := by
  rw [seqS'_eq_fullEulerIntegral 0, fullEulerIntegral_def, integral_Ioi_one_sub_sq_zero (-1)]
  simp only [pow_zero, one_mul, mul_zero, zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
    mul_one, neg_neg]
  rw [show Real.exp (1 / 2) / 2 * (2 * Real.exp (1 / 2)) =
      Real.exp (1 / 2) * Real.exp (1 / 2) by ring, ← Real.exp_add]
  norm_num

/-- Initial value `seqS' 1 = Real.exp 1`. -/
@[simp, grind =] theorem seqS'_one : seqS' 1 = Real.exp 1 := by
  rw [seqS'_eq_fullEulerIntegral 1, fullEulerIntegral_def, integral_Ioi_one_sub_sq_one (-1)]
  have hnum : -(2 * (-1 : ℝ) ^ 2 + 8 * (-1 : ℝ) + 14) = -8 := by norm_num
  rw [hnum]
  simp only [pow_one, neg_mul, one_mul, Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, mul_one,
    neg_neg]
  rw [show -Real.exp (1 / 2) / 2 ^ 3 * -(8 * Real.exp (1 / 2)) =
      Real.exp (1 / 2) * Real.exp (1 / 2) by ring, ← Real.exp_add]
  norm_num

private lemma normalized_seq_rec (T : ℕ → ℝ)
    (hT : ∀ n : ℕ, 1 ≤ n →
      T (n + 1) = -2 * 2 ^ 2 * (n + 1) * (2 * n + 1) * T n + 4 * 2 ^ 2 * n * (n + 1) * T (n - 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ((-1 : ℝ) ^ (n + 1) / (4 ^ (n + 1) * ((n + 1)! : ℝ))) * T (n + 1) =
      2 * (2 * (n : ℝ) + 1) * (((-1 : ℝ) ^ n / (4 ^ n * (n ! : ℝ))) * T n) +
        ((-1 : ℝ) ^ (n - 1) / (4 ^ (n - 1) * ((n - 1)! : ℝ))) * T (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel]
  have hrec := hT (k + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hrec
  rw [hrec]
  have hfac1 : (((k + 1)! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac2 : (((k + 1 + 1)! : ℕ) : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k ! : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hpow1 : (4 : ℝ) ^ (k + 1) = 4 * 4 ^ k := by ring
  have hpow2 : (4 : ℝ) ^ (k + 1 + 1) = 16 * 4 ^ k := by ring
  have hneg1 : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by ring
  have hneg2 : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by ring
  have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [hfac2, hfac1, hpow2, hpow1, hneg2, hneg1]
  push_cast
  field_simp
  ring

/-- Second-order recurrence `seqS (n + 1) = 2 * (2 * n + 1) * seqS n + seqS (n - 1)` for `1 ≤ n`. -/
theorem seqS_rec {n : ℕ} (hn : 1 ≤ n) :
    seqS (n + 1) = 2 * (2 * (n : ℝ) + 1) * seqS n + seqS (n - 1) := by
  simp only [seqS_eq_upperEulerIntegral]
  exact normalized_seq_rec (fun m ↦ upperEulerIntegral m 2)
    (fun m hm ↦ upperEulerIntegral_rec hm (by norm_num)) hn

/-- Second-order recurrence
`seqS' (n + 1) = 2 * (2 * n + 1) * seqS' n + seqS' (n - 1)` for `1 ≤ n`. -/
theorem seqS'_rec {n : ℕ} (hn : 1 ≤ n) :
    seqS' (n + 1) = 2 * (2 * (n : ℝ) + 1) * seqS' n + seqS' (n - 1) := by
  have hscale : ∀ m : ℕ, seqS' m = (Real.exp (1 / 2) / 2) *
      (((-1 : ℝ) ^ m / (4 ^ m * (m ! : ℝ))) * fullEulerIntegral m 2) := by
    intro m
    rw [seqS'_eq_fullEulerIntegral]
    have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
      rw [pow_add, pow_mul]
      ring
    rw [hpow]
    ring
  rw [hscale (n + 1), hscale n, hscale (n - 1)]
  have hnorm := normalized_seq_rec (fun m ↦ fullEulerIntegral m 2)
    (fun m hm ↦ fullEulerIntegral_rec hm (by norm_num)) hn
  rw [hnorm]
  ring

/-! ### Closed-Form Integral Representations for Convergents -/

private lemma eq_of_second_order_rec {f g : ℕ → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ n : ℕ, 1 ≤ n → f (n + 1) = 2 * (2 * (n : ℝ) + 1) * f n + f (n - 1))
    (hg : ∀ n : ℕ, 1 ≤ n → g (n + 1) = 2 * (2 * (n : ℝ) + 1) * g n + g (n - 1)) :
    ∀ n : ℕ, f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact h0
    · exact h1
    · have ih1 := ih (k + 1) (Nat.lt_succ_self (k + 1))
      have ih0 := ih k (by omega)
      have hfn := hf (k + 1) (by omega)
      have hgn := hg (k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hfn hgn
      rw [hfn, hgn, ih1, ih0]

/-- Relation `(seqA n : ℝ) = (1 / 2) * Real.exp (1 / 2) * seqS n` for all `n : ℕ`. -/
theorem seqA_eq_mul_seqS (n : ℕ) :
    (seqA n : ℝ) = (1 / 2) * Real.exp (1 / 2) * seqS n := by
  refine eq_of_second_order_rec
    (f := fun m ↦ (seqA m : ℝ))
    (g := fun m ↦ (1 / 2) * Real.exp (1 / 2) * seqS m) ?_ ?_ ?_ ?_ n
  · rw [seqA_zero, seqS_zero]
    simp only [Int.cast_one]
    rw [show (1 / 2 : ℝ) * Real.exp (1 / 2) * (2 * Real.exp (-1 / 2)) =
        Real.exp (1 / 2) * Real.exp (-1 / 2) by ring, ← Real.exp_add]
    norm_num
  · rw [seqA_one, seqS_one]
    simp only [Int.cast_ofNat]
    rw [show (1 / 2 : ℝ) * Real.exp (1 / 2) * (6 * Real.exp (-1 / 2)) =
        3 * (Real.exp (1 / 2) * Real.exp (-1 / 2)) by ring, ← Real.exp_add]
    norm_num
  · intro k hk
    exact_mod_cast seqA_rec hk
  · intro k hk
    rw [seqS_rec hk]
    ring

/-- Relation `seqS' n = Real.exp 1 * (seqA' n : ℝ)` for all `n : ℕ`. -/
theorem seqS'_eq_exp_mul_seqA' (n : ℕ) :
    seqS' n = Real.exp 1 * (seqA' n : ℝ) := by
  refine eq_of_second_order_rec
    (f := seqS')
    (g := fun m ↦ Real.exp 1 * (seqA' m : ℝ)) ?_ ?_ ?_ ?_ n
  · rw [seqS'_zero, seqA'_zero]
    simp
  · rw [seqS'_one, seqA'_one]
    simp
  · intro k hk
    exact seqS'_rec hk
  · intro k hk
    have hrec : (seqA' (k + 1) : ℝ) =
        2 * (2 * (k : ℝ) + 1) * (seqA' k : ℝ) + (seqA' (k - 1) : ℝ) := by
      exact_mod_cast seqA'_rec hk
    rw [hrec]
    ring

/-- Closed-form integral representation for `pSeq (3 * n + 1)`. -/
theorem pSeq_three_mul_add_one_eq_integral (n : ℕ) :
    (pSeq (3 * (n : ℤ) + 1) : ℝ) =
      (Real.exp (1 / 2) / (2 ^ (2 * (n + 1) + 1) * ((n + 1)! : ℝ))) *
        ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ (n + 1) * Real.exp (-u / 2) := by
  rw [← seqA_succ n, seqA_eq_mul_seqS (n + 1), seqS_def]
  have hpow : (2 : ℝ) ^ (2 * (n + 1) + 1) = 2 * 4 ^ (n + 1) := by
    rw [pow_add, pow_mul]
    ring
  rw [hpow]
  ring

/-- Closed-form integral representation for `pSeq (3 * n - 2)` when `1 ≤ n`. -/
theorem pSeq_three_mul_sub_two_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    (pSeq (3 * (n : ℤ) - 2) : ℝ) =
      (Real.exp (1 / 2) / (2 ^ (2 * n + 1) * (n ! : ℝ))) *
        ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hidx : 3 * ((k + 1 : ℕ) : ℤ) - 2 = 3 * (k : ℤ) + 1 := by omega
  rw [hidx, pSeq_three_mul_add_one_eq_integral k]

/-- Closed-form integral representation for `qSeq (3 * n + 1)`. -/
theorem qSeq_three_mul_add_one_eq_integral (n : ℕ) :
    (qSeq (3 * (n : ℤ) + 1) : ℝ) =
      (Real.exp (-1 / 2) / (2 ^ (2 * (n + 1) + 1) * ((n + 1)! : ℝ))) *
        ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ (n + 1) * Real.exp (-u / 2) := by
  have hmul := seqS'_eq_exp_mul_seqA' (n + 1)
  rw [seqA'_succ n] at hmul
  have hq : (qSeq (3 * (n : ℤ) + 1) : ℝ) = Real.exp (-1) * seqS' (n + 1) := by
    rw [hmul, ← mul_assoc, ← Real.exp_add]
    norm_num
  rw [hq, seqS'_def, ← mul_assoc]
  congr 1
  have hexp : Real.exp (-1) * Real.exp (1 / 2) = Real.exp (-1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  rw [mul_div_assoc', hexp]

/-- Closed-form integral representation for `qSeq (3 * n - 2)` when `1 ≤ n`. -/
theorem qSeq_three_mul_sub_two_eq_integral {n : ℕ} (hn : 1 ≤ n) :
    (qSeq (3 * (n : ℤ) - 2) : ℝ) =
      (Real.exp (-1 / 2) / (2 ^ (2 * n + 1) * (n ! : ℝ))) *
        ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ n * Real.exp (-u / 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hidx : 3 * ((k + 1 : ℕ) : ℤ) - 2 = 3 * (k : ℤ) + 1 := by omega
  rw [hidx, qSeq_three_mul_add_one_eq_integral k]

/-- Ratio formula for `(pSeq (3 * n + 1) : ℝ) / (qSeq (3 * n + 1) : ℝ)`. -/
theorem convergent_three_mul_add_one_eq_ratio (n : ℕ) :
    (pSeq (3 * (n : ℤ) + 1) : ℝ) / (qSeq (3 * (n : ℤ) + 1) : ℝ) =
      Real.exp 1 *
        (∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ (n + 1) * Real.exp (-u / 2)) /
        (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ (n + 1) * Real.exp (-u / 2)) := by
  rw [pSeq_three_mul_add_one_eq_integral n, qSeq_three_mul_add_one_eq_integral n]
  have hden_ne : (2 : ℝ) ^ (2 * (n + 1) + 1) * ((n + 1)! : ℝ) ≠ 0 := by positivity
  have hexp_ne : Real.exp (-1 / 2) ≠ 0 := Real.exp_ne_zero _
  have hexp : Real.exp (1 / 2) = Real.exp 1 * Real.exp (-1 / 2) := by
    rw [← Real.exp_add]
    norm_num
  rw [hexp]
  field_simp [hden_ne, hexp_ne]

/-! ### Source Erratum Counterexample -/

/-- Counterexample showing that the unshifted integral displays for `p_{3n+1}` and `q_{3n+1}` fail
at `n = 0` (`p_1 = 3 ≠ 1`) and `n = 1` (`q_4 = 7 ≠ 1`). -/
theorem errata_unshifted_integral_counterexample :
    (pSeq 1 : ℝ) ≠
      (Real.exp (1 / 2) / (2 ^ (2 * 0 + 1) * (0 ! : ℝ))) *
        ∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ 0 * Real.exp (-u / 2) ∧
    (qSeq 4 : ℝ) ≠
      (Real.exp (-1 / 2) / (2 ^ (2 * 1 + 1) * (1 ! : ℝ))) *
        ∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ 1 * Real.exp (-u / 2) := by
  constructor
  · have hp1 : (pSeq 1 : ℝ) = 3 := by
      have h0 : pSeq 1 = seqA 1 := by simp
      rw [h0, seqA_one]
      norm_num
    have hrhs :
        (Real.exp (1 / 2) / (2 ^ (2 * 0 + 1) * (0 ! : ℝ))) *
          (∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ 0 * Real.exp (-u / 2)) = 1 := by
      have hint0 :
          (∫ u in Set.Ioi (1 : ℝ), (u ^ 2 - 1) ^ 0 * Real.exp (-u / 2)) =
            2 * Real.exp (-1 / 2) := by
        simpa [seqS_def] using seqS_zero
      have hden : (2 : ℝ) ^ (2 * 0 + 1) * (0 ! : ℝ) = 2 := by norm_num
      rw [hint0, hden, show Real.exp (1 / 2) / 2 * (2 * Real.exp (-1 / 2)) =
          Real.exp (1 / 2) * Real.exp (-1 / 2) by ring, ← Real.exp_add]
      norm_num
    rw [hp1, hrhs]
    norm_num
  · have hq4 : (qSeq 4 : ℝ) = 7 := by
      have h1 : qSeq 4 = seqA' 2 := by simp
      have hrec := seqA'_rec (n := 1) le_rfl
      simp only [Nat.cast_one, seqA'_one] at hrec
      rw [show (1 - 1 : ℕ) = 0 from rfl, seqA'_zero] at hrec
      rw [h1, hrec]
      norm_num
    have hrhs :
        (Real.exp (-1 / 2) / (2 ^ (2 * 1 + 1) * (1 ! : ℝ))) *
          (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ 1 * Real.exp (-u / 2)) = 1 := by
      have hrew :
          (Real.exp (-1 / 2) / (2 ^ (2 * 1 + 1) * (1 ! : ℝ))) *
            (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ 1 * Real.exp (-u / 2)) =
          Real.exp (-1) *
            ((Real.exp (1 / 2) / (2 ^ (2 * 1 + 1) * (1 ! : ℝ))) *
              (∫ u in Set.Ioi (-1 : ℝ), (u ^ 2 - 1) ^ 1 * Real.exp (-u / 2))) := by
        have hfac : Real.exp (-1 / 2) = Real.exp (-1) * Real.exp (1 / 2) := by
          rw [← Real.exp_add]
          norm_num
        rw [hfac]
        ring
      rw [hrew, ← seqS'_def, seqS'_one, ← Real.exp_add]
      norm_num
    rw [hq4, hrhs]
    norm_num

end Papers.arxiv_2607_19418

end
