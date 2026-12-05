module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony A. Ruffa and Bourama Toni,
   "A Finitely Generated Module Representation of the Bickley-Naylor Functions",
   arXiv:2606.26415v1, https://arxiv.org/abs/2606.26415v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Bickley–Naylor Functions: Integral Representations, Recurrence, and Decay

Analytic foundations of the Bickley–Naylor functions `Ki_n(x)`
(`Papers.arxiv_2606_26415.bickleyNaylor n x`) for `n : ℕ` and `x : ℝ`, formalizing the
introductory identities and decay properties in Anthony A. Ruffa and Bourama Toni, *A Finitely
Generated Module Representation of the Bickley-Naylor Functions* (`arXiv:2606.26415v1`,
`sn-article.tex`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2606_26415`.

* `bickleyNaylor`, `bickleyNaylor_def`, `BickleyNaylorIntegrable`, `bickleyNaylorIntegrable_def`,
  `bickleyNaylorIntegrable_zero_iff`, `bickleyNaylorIntegrable_succ_iff`,
  `bickleyNaylorIntegrable_iff`, `bickleyNaylorIntegrable_of_pos`,
  `exists_bickleyNaylorIntegrable`, `exists_not_bickleyNaylorIntegrable`: hyperbolic integral
  definition of `Ki_n(x)` on `(0, ∞)` and sharp integrability characterization (`0 < x` for
  `n = 0`; `0 ≤ x` for `1 ≤ n`).
* `bickleyNaylor_zero`, `bickleyNaylor_pos`, `bickleyNaylor_succ_pos_zero`,
  `bickleyNaylor_one_zero`, `bickleyNaylor_anti_right`, `bickleyNaylor_anti_left`,
  `bickleyNaylor_le_besselK_zero`, `bickleyNaylor_le_sqrt_pi_div_two_mul_exp_neg`,
  `bickleyNaylor_succ_le_pi_div_two_mul_exp_neg`, `tendsto_bickleyNaylor_atTop`,
  `tendsto_pow_mul_bickleyNaylor_atTop`: zero-order bridge `Ki_0 = K_0`, positivity,
  value `Ki_1(0) = π / 2`, monotonicity in argument and order, Gaussian and uniform exponential
  upper bounds, and rapid decay `x^k * Ki_n(x) → 0` as `x → ∞`.
* `bickleyNaylor_eq_trig_integral`, `bickleyNaylor_succ_eq_trig_integral`,
  `bickleyNaylor_eq_intervalIntegral_trig`, `bickleyNaylor_succ_eq_intervalIntegral_trig`:
  secant–cosine trigonometric integral representations of `Ki_n(x)` on `(0, π / 2)` and
  `0..(π / 2)` via the Gudermannian substitution `θ = arctan (sinh t)`.
* `hasDerivAt_bickleyNaylor_succ`, `deriv_bickleyNaylor_succ`, `contDiffOn_bickleyNaylor_Ioi`,
  `integrableOn_bickleyNaylor_Ioi`, `bickleyNaylor_succ_eq_integral_Ioi`,
  `bickleyNaylor_one_eq_integral_Ioi_besselK_zero`: differentiation `Ki_{n+1}' = -Ki_n`, `C^∞`
  smoothness on `(0, ∞)`, and repeated-integral representation `Ki_{n+1}(x) = ∫ t in Ioi x,
  Ki_n(t)`.
* `add_two_mul_bickleyNaylor_add_three`, `mul_bickleyNaylor_succ`: three-term recurrence
  relation `n * Ki_{n+1}(x) = -x * Ki_n(x) + (n - 1) * Ki_{n-1}(x) + x * Ki_{n-2}(x)` for
  `2 ≤ n` and `0 < x`.
* `integrableOn_sub_pow_mul_besselK_zero_Ioi`, `bickleyNaylor_succ_eq_cauchy_integral_besselK_zero`,
  `bickleyNaylor_eq_cauchy_integral_besselK_zero`: Cauchy single-integral representation of
  `Ki_n(x)` in terms of `K_0` on `(x, ∞)`.

## Source correspondence

* `sn-article.tex` (`arXiv:2606.26415v1`):
  - Section 1, Eq. (1) (`lines 86–96`, hyperbolic and secant–cosine integrals):
    `bickleyNaylor`, `bickleyNaylor_def`, `BickleyNaylorIntegrable`, `bickleyNaylorIntegrable_def`,
    `bickleyNaylorIntegrable_zero_iff`, `bickleyNaylorIntegrable_succ_iff`,
    `bickleyNaylorIntegrable_iff`, `bickleyNaylorIntegrable_of_pos`,
    `exists_bickleyNaylorIntegrable`, `exists_not_bickleyNaylorIntegrable`,
    `bickleyNaylor_eq_trig_integral`, `bickleyNaylor_succ_eq_trig_integral`,
    `bickleyNaylor_eq_intervalIntegral_trig`, `bickleyNaylor_succ_eq_intervalIntegral_trig`.
  - Section 1, Eq. (2) (`lines 97–101`, repeated-integral representation and `Ki_0 = K_0`):
    `bickleyNaylor_zero`, `hasDerivAt_bickleyNaylor_succ`, `deriv_bickleyNaylor_succ`,
    `contDiffOn_bickleyNaylor_Ioi`, `integrableOn_bickleyNaylor_Ioi`,
    `bickleyNaylor_succ_eq_integral_Ioi`, `bickleyNaylor_one_eq_integral_Ioi_besselK_zero`.
  - Section 1, Eq. (3) (`lines 103–109`, three-term recurrence relation):
    `bickleyNaylor_zero`, `add_two_mul_bickleyNaylor_add_three`, `mul_bickleyNaylor_succ`.
  - Section 1, Eq. (4) (`lines 113–117`, Cauchy integral in terms of `K_0`):
    `integrableOn_sub_pow_mul_besselK_zero_Ioi`,
    `bickleyNaylor_succ_eq_cauchy_integral_besselK_zero`,
    `bickleyNaylor_eq_cauchy_integral_besselK_zero`.
  - Section 2–3 (`lines 354–365`, exponential decay of `Ki_n(x)` as `x → ∞`):
    `bickleyNaylor_pos`, `bickleyNaylor_succ_pos_zero`, `bickleyNaylor_one_zero`,
    `bickleyNaylor_anti_right`, `bickleyNaylor_anti_left`, `bickleyNaylor_le_besselK_zero`,
    `bickleyNaylor_le_sqrt_pi_div_two_mul_exp_neg`, `bickleyNaylor_succ_le_pi_div_two_mul_exp_neg`,
    `tendsto_bickleyNaylor_atTop`, `tendsto_pow_mul_bickleyNaylor_atTop`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology ContDiff

namespace Papers.arxiv_2606_26415

/-! ### Hyperbolic integral definition and sharp integrability domain -/

/-- The Bickley–Naylor function of order `n : ℕ`, defined via the hyperbolic integral
`Ki_n(x) = ∫ t in Ioi 0, exp (-x * cosh t) / (cosh t) ^ n`. -/
@[pp_nodot]
def bickleyNaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) / (cosh t) ^ n

/-- Unfolds `bickleyNaylor` to its hyperbolic integral on `(0, ∞)`. -/
theorem bickleyNaylor_def (n : ℕ) (x : ℝ) :
    bickleyNaylor n x = ∫ t in Ioi (0 : ℝ), exp (-x * cosh t) / (cosh t) ^ n := by
  rfl

/-- Integrability predicate for the hyperbolic integral defining `bickleyNaylor n x` on
`(0, ∞)`. -/
def BickleyNaylorIntegrable (n : ℕ) (x : ℝ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) / (cosh t) ^ n) (Ioi 0)

/-- Unfolds `BickleyNaylorIntegrable` to `IntegrableOn` on `(0, ∞)`. -/
theorem bickleyNaylorIntegrable_def (n : ℕ) (x : ℝ) :
    BickleyNaylorIntegrable n x ↔
      IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) / (cosh t) ^ n) (Ioi 0) := by
  rfl

private lemma inv_cosh_le_two_mul_exp_neg (t : ℝ) : (cosh t)⁻¹ ≤ 2 * exp (-t) := by
  have hexp : exp t / 2 ≤ cosh t := by
    rw [cosh_eq]
    linarith [exp_pos (-t)]
  rw [inv_le_iff_one_le_mul₀' (cosh_pos t)]
  have h1 : 2 * exp (-t) * (exp t / 2) = 1 := by
    rw [← mul_div_assoc, mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
    norm_num
  nlinarith [exp_pos (-t)]

private lemma cosh_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : cosh t ≤ exp t := by
  rw [cosh_eq]
  have h : exp (-t) ≤ exp t := exp_le_exp.mpr (by linarith)
  linarith

/-- Sharp integrability characterization at order `0`: `BickleyNaylorIntegrable 0 x` holds if
and only if `0 < x`. -/
theorem bickleyNaylorIntegrable_zero_iff {x : ℝ} :
    BickleyNaylorIntegrable 0 x ↔ 0 < x := by
  rw [bickleyNaylorIntegrable_def, ← besselKIntegrable_iff (ν := 0), besselKIntegrable_def]
  simp

/-- Sharp integrability characterization at positive orders `n + 1`:
`BickleyNaylorIntegrable (n + 1) x` holds if and only if `0 ≤ x`. -/
theorem bickleyNaylorIntegrable_succ_iff (n : ℕ) {x : ℝ} :
    BickleyNaylorIntegrable (n + 1) x ↔ 0 ≤ x := by
  constructor
  · intro hint
    by_contra hx_not
    have hx : x < 0 := lt_of_not_ge hx_not
    set a : ℝ := -x
    have ha : 0 < a := neg_pos.mpr hx
    set L : ℝ := log (4 * ((n : ℝ) + 1) / a)
    set M : ℝ := max 0 (2 * L)
    have hM0 : 0 ≤ M := le_max_left 0 (2 * L)
    have hintM :
        IntegrableOn (fun t : ℝ ↦ exp (-x * cosh t) / (cosh t) ^ (n + 1)) (Ioi M) :=
      hint.mono_set (Ioi_subset_Ioi hM0)
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi M) := by
      refine hintM.mono' aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : M < t)
      have ht0 : 0 ≤ t := hM0.trans ht.le
      have htL : 2 * L ≤ t := (le_max_right 0 (2 * L)).trans ht.le
      have hexpL : exp L = 4 * ((n : ℝ) + 1) / a := exp_log (by positivity)
      have hc_le : (cosh t) ^ (n + 1) ≤ exp (((n : ℝ) + 1) * t) := by
        calc (cosh t) ^ (n + 1)
            ≤ (exp t) ^ (n + 1) := pow_le_pow_left₀ (cosh_pos t).le (cosh_le_exp_of_nonneg ht0) _
          _ = exp (((n : ℝ) + 1) * t) := by rw [← exp_nat_mul]; push_cast; rfl
      have hc_ge : exp t / 2 ≤ cosh t := by
        rw [cosh_eq]; linarith [exp_pos (-t)]
      have hlin : ((n : ℝ) + 1) * t ≤ -x * cosh t := by
        have h1 : 1 + (t - L) ≤ exp (t - L) := by linarith [add_one_le_exp (t - L)]
        have h2 : 2 * ((n : ℝ) + 1) * exp (t - L) = (a / 2) * exp t := by
          rw [exp_sub, hexpL]
          field_simp [ha.ne']
          ring
        have h3 : (a / 2) * exp t ≤ a * cosh t := by nlinarith
        have h4 : 2 * ((n : ℝ) + 1) * (1 + (t - L)) ≤ 2 * ((n : ℝ) + 1) * exp (t - L) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h5 : ((n : ℝ) + 1) * t ≤ 2 * ((n : ℝ) + 1) * (1 + (t - L)) := by nlinarith
        dsimp [a] at h3
        linarith
      have hdiv : 1 ≤ exp (-x * cosh t) / (cosh t) ^ (n + 1) :=
        (one_le_div (pow_pos (cosh_pos t) _)).mpr (hc_le.trans (exp_le_exp.mpr hlin))
      rw [norm_eq_abs, abs_one]
      exact hdiv
    have hfin : volume (Ioi M) < ⊤ :=
      (integrableOn_const_iff (C := (1 : ℝ))).mp hconst |>.resolve_left (by simp)
    simp at hfin
  · intro hx
    rw [bickleyNaylorIntegrable_def]
    have hexp_int : IntegrableOn (fun t : ℝ ↦ 2 * exp (-t)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul 2
    have hcont : Continuous fun t : ℝ ↦ exp (-x * cosh t) / (cosh t) ^ (n + 1) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun t ↦ ?_
      positivity
    refine hexp_int.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [norm_eq_abs, abs_of_pos (div_pos (exp_pos _) (by positivity))]
    have hexp1 : exp (-x * cosh t) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [cosh_pos t])
    have hpow : cosh t ≤ (cosh t) ^ (n + 1) :=
      le_self_pow₀ (one_le_cosh t) (Nat.succ_ne_zero n)
    calc exp (-x * cosh t) / (cosh t) ^ (n + 1)
        ≤ 1 / cosh t := div_le_div₀ zero_le_one hexp1 (cosh_pos t) hpow
      _ = (cosh t)⁻¹ := one_div _
      _ ≤ 2 * exp (-t) := inv_cosh_le_two_mul_exp_neg t

/-- Complete sharp integrability characterization for `BickleyNaylorIntegrable n x`:
integrable on `(0, ∞)` if and only if `(n = 0 ∧ 0 < x) ∨ (1 ≤ n ∧ 0 ≤ x)`. -/
@[simp, grind =]
theorem bickleyNaylorIntegrable_iff {n : ℕ} {x : ℝ} :
    BickleyNaylorIntegrable n x ↔ (n = 0 ∧ 0 < x) ∨ (1 ≤ n ∧ 0 ≤ x) := by
  cases n with
  | zero => simp [bickleyNaylorIntegrable_zero_iff]
  | succ k => simp [bickleyNaylorIntegrable_succ_iff]

/-- Positive arguments `0 < x` lie in the integrability domain of `bickleyNaylor n` for every
`n : ℕ`. -/
theorem bickleyNaylorIntegrable_of_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    BickleyNaylorIntegrable n x := by
  cases n with
  | zero => exact bickleyNaylorIntegrable_zero_iff.mpr hx
  | succ k => exact (bickleyNaylorIntegrable_succ_iff k).mpr hx.le

/-- Non-vacuity witness: for every `n : ℕ`, there exists `x : ℝ` satisfying
`BickleyNaylorIntegrable n x`. -/
theorem exists_bickleyNaylorIntegrable (n : ℕ) : ∃ x : ℝ, BickleyNaylorIntegrable n x :=
  ⟨1, bickleyNaylorIntegrable_of_pos n zero_lt_one⟩

/-- Non-tautology witness: for every `n : ℕ`, there exists `x : ℝ` failing
`BickleyNaylorIntegrable n x`. -/
theorem exists_not_bickleyNaylorIntegrable (n : ℕ) : ∃ x : ℝ, ¬ BickleyNaylorIntegrable n x :=
  ⟨-1, by simp⟩

/-! ### Zero-order bridge, positivity, monotonicity, and exponential decay -/

/-- Zero-order bridge `Ki_0(x) = K_0(x)` identifying the `0`th Bickley–Naylor function with
Macdonald's modified Bessel function of order `0`. -/
@[simp, grind =]
theorem bickleyNaylor_zero (x : ℝ) : bickleyNaylor 0 x = besselK 0 x := by
  rw [bickleyNaylor_def, besselK_def]
  simp

/-- Strict positivity `0 < Ki_n(x)` for all `n : ℕ` and `0 < x`. -/
theorem bickleyNaylor_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < bickleyNaylor n x := by
  rw [bickleyNaylor_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : (Function.support fun t : ℝ ↦ exp (-x * cosh t) / (cosh t) ^ n) = univ :=
      eq_univ_iff_forall.mpr fun t ↦ (div_pos (exp_pos _) (pow_pos (cosh_pos t) n)).ne'
    rw [hsupp, univ_inter]
    simp
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t _ ↦
      (div_pos (exp_pos _) (pow_pos (cosh_pos t) n)).le
  · exact bickleyNaylorIntegrable_of_pos n hx

/-- Strict positivity at the origin `0 < Ki_{n + 1}(0)` for all `n : ℕ`. -/
theorem bickleyNaylor_succ_pos_zero (n : ℕ) : 0 < bickleyNaylor (n + 1) 0 := by
  rw [bickleyNaylor_def, setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsupp : (Function.support fun t : ℝ ↦ exp (-0 * cosh t) / (cosh t) ^ (n + 1)) = univ :=
      eq_univ_iff_forall.mpr fun t ↦ (div_pos (exp_pos _) (pow_pos (cosh_pos t) _)).ne'
    rw [hsupp, univ_inter]
    simp
  · exact eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t _ ↦
      (div_pos (exp_pos _) (pow_pos (cosh_pos t) _)).le
  · exact (bickleyNaylorIntegrable_succ_iff n).mpr le_rfl

private lemma one_add_sinh_sq (t : ℝ) : 1 + sinh t ^ 2 = cosh t ^ 2 := by
  linarith [cosh_sq_sub_sinh_sq t]

private lemma hasDerivAt_arctan_sinh (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ arctan (sinh u)) (cosh t)⁻¹ t := by
  have hd := (hasDerivAt_arctan (sinh t)).comp t (hasDerivAt_sinh t)
  refine hd.congr_deriv ?_
  rw [one_add_sinh_sq t]
  field_simp [(cosh_pos t).ne']

private lemma tendsto_arctan_sinh_atTop :
    Tendsto (fun t : ℝ ↦ arctan (sinh t)) atTop (𝓝 (π / 2)) := by
  have hsinh : Tendsto sinh atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const zero_lt_two)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [sinh_eq]
    dsimp only [id_eq]
    have h1 : t + 1 ≤ exp t := add_one_le_exp t
    have h2 : exp (-t) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    linarith
  exact (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hsinh

/-- Exact value at the origin `Ki_1(0) = π / 2`. -/
@[simp, grind =]
theorem bickleyNaylor_one_zero : bickleyNaylor 1 0 = π / 2 := by
  have hInt : IntegrableOn (fun t : ℝ ↦ (cosh t)⁻¹) (Ioi 0) := by
    have h0 := (bickleyNaylorIntegrable_succ_iff 0 (x := 0)).mpr le_rfl
    rw [bickleyNaylorIntegrable_def] at h0
    exact h0.congr_fun (fun t _ ↦ by simp [one_div]) measurableSet_Ioi
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ hasDerivAt_arctan_sinh t) hInt tendsto_arctan_sinh_atTop
  rw [sinh_zero, arctan_zero, sub_zero] at hftc
  rw [bickleyNaylor_def]
  refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hftc
  simp [one_div]

/-- Argument antitonicity: for `n : ℕ` and `0 < x ≤ y`, `Ki_n(y) ≤ Ki_n(x)`. -/
theorem bickleyNaylor_anti_right (n : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    bickleyNaylor n y ≤ bickleyNaylor n x := by
  have hy : 0 < y := hx.trans_le hxy
  rw [bickleyNaylor_def, bickleyNaylor_def]
  refine setIntegral_mono_on (bickleyNaylorIntegrable_of_pos n hy)
    (bickleyNaylorIntegrable_of_pos n hx) measurableSet_Ioi fun t _ ↦ ?_
  refine div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) (pow_pos (cosh_pos t) n).le
  nlinarith [cosh_pos t]

/-- Order antitonicity: for `m ≤ n` and `0 < x`, `Ki_n(x) ≤ Ki_m(x)`. -/
theorem bickleyNaylor_anti_left {m n : ℕ} (hmn : m ≤ n) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor n x ≤ bickleyNaylor m x := by
  rw [bickleyNaylor_def, bickleyNaylor_def]
  refine setIntegral_mono_on (bickleyNaylorIntegrable_of_pos n hx)
    (bickleyNaylorIntegrable_of_pos m hx) measurableSet_Ioi fun t _ ↦ ?_
  exact div_le_div_of_nonneg_left (exp_pos _).le (pow_pos (cosh_pos t) m)
    (pow_le_pow_right₀ (one_le_cosh t) hmn)

/-- Uniform upper bound by `K_0`: for all `n : ℕ` and `0 < x`, `Ki_n(x) ≤ K_0(x)`. -/
theorem bickleyNaylor_le_besselK_zero (n : ℕ) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor n x ≤ besselK 0 x :=
  (bickleyNaylor_anti_left (Nat.zero_le n) hx).trans_eq (bickleyNaylor_zero x)

/-- Gaussian exponential decay bound on `(0, ∞)`: for all `n : ℕ` and `0 < x`,
`Ki_n(x) ≤ √(π / (2 * x)) * exp (-x)`. -/
theorem bickleyNaylor_le_sqrt_pi_div_two_mul_exp_neg (n : ℕ) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor n x ≤ √(π / (2 * x)) * exp (-x) :=
  (bickleyNaylor_le_besselK_zero n hx).trans (besselK_zero_le_sqrt_pi_div_two_mul_exp_neg hx)

/-- Uniform exponential upper bound on `[0, ∞)` for positive orders: for all `n : ℕ` and `0 ≤ x`,
`Ki_{n + 1}(x) ≤ (π / 2) * exp (-x)`. -/
theorem bickleyNaylor_succ_le_pi_div_two_mul_exp_neg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    bickleyNaylor (n + 1) x ≤ (π / 2) * exp (-x) := by
  have h10 : IntegrableOn (fun t : ℝ ↦ exp (-x) * (exp (-0 * cosh t) / (cosh t) ^ 1)) (Ioi 0) :=
    ((bickleyNaylorIntegrable_succ_iff 0 (x := 0)).mpr le_rfl).const_mul (exp (-x))
  have hmono : bickleyNaylor (n + 1) x ≤
      ∫ t in Ioi (0 : ℝ), exp (-x) * (exp (-0 * cosh t) / (cosh t) ^ 1) := by
    rw [bickleyNaylor_def]
    refine setIntegral_mono_on ((bickleyNaylorIntegrable_succ_iff n).mpr hx) h10 measurableSet_Ioi
      fun t _ ↦ ?_
    simp only [neg_zero, zero_mul, exp_zero, pow_one, mul_one_div]
    refine div_le_div₀ (exp_pos _).le (exp_le_exp.mpr ?_) (cosh_pos t)
      (le_self_pow₀ (one_le_cosh t) (Nat.succ_ne_zero n))
    nlinarith [one_le_cosh t]
  have heval : (∫ t in Ioi (0 : ℝ), exp (-x) * (exp (-0 * cosh t) / (cosh t) ^ 1)) =
      (π / 2) * exp (-x) := by
    rw [integral_const_mul, ← bickleyNaylor_def 1 0, bickleyNaylor_one_zero, mul_comm]
  exact hmono.trans_eq heval

/-- Super-polynomial decay at infinity: for all `k, n : ℕ`, `x^k * Ki_n(x) → 0` as `x → ∞`. -/
theorem tendsto_pow_mul_bickleyNaylor_atTop (k n : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * bickleyNaylor n x) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ ↦ √(π / 2) * (x ^ k * exp (-x))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul √(π / 2)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    exact mul_nonneg (pow_nonneg hx0.le k) (bickleyNaylor_pos n hx0).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    have hsq : √(π / (2 * x)) ≤ √(π / 2) := by
      refine sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [pi_pos]
    calc x ^ k * bickleyNaylor n x
        ≤ x ^ k * (√(π / (2 * x)) * exp (-x)) :=
          mul_le_mul_of_nonneg_left (bickleyNaylor_le_sqrt_pi_div_two_mul_exp_neg n hx0)
            (pow_nonneg hx0.le k)
      _ ≤ x ^ k * (√(π / 2) * exp (-x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (exp_pos _).le)
            (pow_nonneg hx0.le k)
      _ = √(π / 2) * (x ^ k * exp (-x)) := by ring

/-- Decay to zero at infinity: for every `n : ℕ`, `Ki_n(x) → 0` as `x → ∞`. -/
theorem tendsto_bickleyNaylor_atTop (n : ℕ) : Tendsto (bickleyNaylor n) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_bickleyNaylor_atTop 0 n

/-! ### Secant–cosine trigonometric integral representations via Gudermannian substitution -/

private lemma cos_arctan_sinh (t : ℝ) : cos (arctan (sinh t)) = (cosh t)⁻¹ := by
  rw [cos_arctan, one_add_sinh_sq t, sqrt_sq (cosh_pos t).le, one_div]

private lemma image_arctan_sinh_Ioi :
    (fun t : ℝ ↦ arctan (sinh t)) '' Ioi (0 : ℝ) = Ioo 0 (π / 2) := by
  ext θ
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, arctan_lt_pi_div_two (sinh t)⟩
    rw [← arctan_zero]
    exact arctan_strictMono (sinh_pos_iff.mpr ht)
  · rintro ⟨hθ0, hθpi⟩
    set u : ℝ := tan θ
    have hu : 0 < u := tan_pos_of_pos_of_lt_pi_div_two hθ0 hθpi
    have hsq_gt : 1 < u + √(1 + u ^ 2) := by
      have h1 : 1 ≤ √(1 + u ^ 2) := by
        rw [le_sqrt zero_le_one (by positivity)]
        nlinarith
      linarith
    refine ⟨log (u + √(1 + u ^ 2)), log_pos hsq_gt, ?_⟩
    have hexp : exp (log (u + √(1 + u ^ 2))) = u + √(1 + u ^ 2) := exp_log (by positivity)
    have hprod : (u + √(1 + u ^ 2)) * (√(1 + u ^ 2) - u) = 1 := by
      calc (u + √(1 + u ^ 2)) * (√(1 + u ^ 2) - u)
          = √(1 + u ^ 2) ^ 2 - u ^ 2 := by ring
        _ = (1 + u ^ 2) - u ^ 2 := by rw [sq_sqrt (by positivity)]
        _ = 1 := by ring
    have hsinh : sinh (log (u + √(1 + u ^ 2))) = u := by
      rw [sinh_eq, exp_neg, hexp]
      have hinv : (u + √(1 + u ^ 2))⁻¹ = √(1 + u ^ 2) - u :=
        inv_eq_of_mul_eq_one_right hprod
      rw [hinv]
      ring
    rw [hsinh]
    exact arctan_tan (by linarith [pi_pos]) hθpi

private lemma injOn_arctan_sinh : InjOn (fun t : ℝ ↦ arctan (sinh t)) (Ioi 0) :=
  (arctan_strictMono.comp sinh_strictMono).injective.injOn

private lemma trig_integrand_comp_arctan_sinh (n : ℕ) (x t : ℝ) :
    |(cosh t)⁻¹| •
        (exp (-x / cos (arctan (sinh t))) * (cos (arctan (sinh t))) ^ ((n : ℤ) - 1)) =
      exp (-x * cosh t) / (cosh t) ^ n := by
  have hc : (cosh t)⁻¹ ≠ 0 := inv_ne_zero (cosh_pos t).ne'
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (cosh_pos t)), cos_arctan_sinh, div_inv_eq_mul]
  calc (cosh t)⁻¹ * (exp (-x * cosh t) * ((cosh t)⁻¹) ^ ((n : ℤ) - 1))
      = exp (-x * cosh t) * (((cosh t)⁻¹) ^ ((n : ℤ) - 1) * (cosh t)⁻¹) := by ring
    _ = exp (-x * cosh t) * ((cosh t)⁻¹) ^ ((n : ℤ) - 1 + 1) := by rw [← zpow_add_one₀ hc]
    _ = exp (-x * cosh t) / (cosh t) ^ n := by
        rw [sub_add_cancel, zpow_natCast, inv_pow, div_eq_mul_inv]

private lemma bickleyNaylor_eq_intervalIntegral_trig_of_integrable {n : ℕ} {x : ℝ}
    (h : BickleyNaylorIntegrable n x) :
    bickleyNaylor n x = ∫ θ in 0..(π / 2), exp (-x / cos θ) * (cos θ) ^ ((n : ℤ) - 1) := by
  let F : ℝ → ℝ := fun θ ↦ exp (-x / cos θ) * (cos θ) ^ ((n : ℤ) - 1)
  have hIntTrig : IntegrableOn F (Ioo 0 (π / 2)) := by
    rw [← image_arctan_sinh_Ioi, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (fun t _ ↦ (hasDerivAt_arctan_sinh t).hasDerivWithinAt)
      injOn_arctan_sinh]
    exact h.congr_fun (fun t _ ↦ (trig_integrand_comp_arctan_sinh n x t).symm) measurableSet_Ioi
  have hIntU : IntegrableOn F (uIcc 0 (π / 2)) := by
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
    exact hIntTrig.congr_set_ae Ioo_ae_eq_Icc.symm
  have hlimL : Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, exp (-x * cosh t) / (cosh t) ^ n)
      atTop (𝓝 (bickleyNaylor n x)) := by
    rw [bickleyNaylor_def]
    exact intervalIntegral_tendsto_integral_Ioi 0 h tendsto_id
  have hprim : ContinuousOn (fun u : ℝ ↦ ∫ θ in (0 : ℝ)..u, F θ) (Icc 0 (π / 2)) := by
    rw [← uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
    exact intervalIntegral.continuousOn_primitive_interval hIntU
  have hmem : ∀ᶠ R : ℝ in atTop, arctan (sinh R) ∈ Icc 0 (π / 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    refine ⟨?_, (arctan_lt_pi_div_two _).le⟩
    rw [← arctan_zero]
    exact arctan_strictMono.monotone (sinh_nonneg_iff.mpr hR)
  have hlimR : Tendsto (fun R : ℝ ↦ ∫ θ in (0 : ℝ)..arctan (sinh R), F θ)
      atTop (𝓝 (∫ θ in (0 : ℝ)..(π / 2), F θ)) :=
    (hprim.continuousWithinAt ⟨by positivity, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_arctan_sinh_atTop hmem)
  refine tendsto_nhds_unique hlimL (hlimR.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hFcont : ContinuousOn F ((fun t ↦ arctan (sinh t)) '' uIcc 0 R) := by
    rintro _ ⟨t, _, rfl⟩
    have hcos_pos : 0 < cos (arctan (sinh t)) := by
      rw [cos_arctan_sinh]
      exact inv_pos.mpr (cosh_pos t)
    have h1 : ContinuousAt (fun u : ℝ ↦ exp (-x / cos u)) (arctan (sinh t)) :=
      continuous_exp.continuousAt.comp
        (continuousAt_const.div continuous_cos.continuousAt hcos_pos.ne')
    have h2 : ContinuousAt (fun u : ℝ ↦ (cos u) ^ ((n : ℤ) - 1)) (arctan (sinh t)) :=
      continuous_cos.continuousAt.zpow₀ _ (Or.inl hcos_pos.ne')
    exact (h1.mul h2).continuousWithinAt
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := fun t ↦ arctan (sinh t)) (f' := fun t ↦ (cosh t)⁻¹) (g := F) (a := 0) (b := R)
    (fun t _ ↦ hasDerivAt_arctan_sinh t)
    (continuous_cosh.inv₀ fun t ↦ (cosh_pos t).ne').continuousOn
    hFcont
  rw [sinh_zero, arctan_zero] at hsub
  refine hsub.symm.trans (intervalIntegral.integral_congr fun t _ ↦ ?_)
  have hpt := trig_integrand_comp_arctan_sinh n x t
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr (cosh_pos t)), mul_comm] at hpt
  exact hpt

/-- Trigonometric interval-integral representation on `0..(π / 2)`: for `n : ℕ` and `0 < x`,
`Ki_n(x) = ∫ θ in 0..(π / 2), exp (-x / cos θ) * (cos θ) ^ ((n : ℤ) - 1)`. -/
theorem bickleyNaylor_eq_intervalIntegral_trig (n : ℕ) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor n x = ∫ θ in 0..(π / 2), exp (-x / cos θ) * (cos θ) ^ ((n : ℤ) - 1) :=
  bickleyNaylor_eq_intervalIntegral_trig_of_integrable (bickleyNaylorIntegrable_of_pos n hx)

/-- Trigonometric set-integral representation on `(0, π / 2)`: for `n : ℕ` and `0 < x`,
`Ki_n(x) = ∫ θ in Ioo 0 (π / 2), exp (-x / cos θ) * (cos θ) ^ ((n : ℤ) - 1)`. -/
theorem bickleyNaylor_eq_trig_integral (n : ℕ) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor n x = ∫ θ in Ioo 0 (π / 2), exp (-x / cos θ) * (cos θ) ^ ((n : ℤ) - 1) := by
  rw [bickleyNaylor_eq_intervalIntegral_trig n hx,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]

/-- Trigonometric interval-integral representation for positive orders `n + 1` on `0..(π / 2)`:
for `0 ≤ x`, `Ki_{n + 1}(x) = ∫ θ in 0..(π / 2), exp (-x / cos θ) * (cos θ) ^ n`. -/
theorem bickleyNaylor_succ_eq_intervalIntegral_trig (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    bickleyNaylor (n + 1) x = ∫ θ in 0..(π / 2), exp (-x / cos θ) * (cos θ) ^ n := by
  rw [bickleyNaylor_eq_intervalIntegral_trig_of_integrable
    ((bickleyNaylorIntegrable_succ_iff n).mpr hx)]
  simp

/-- Trigonometric set-integral representation for positive orders `n + 1` on `(0, π / 2)`:
for `0 ≤ x`, `Ki_{n + 1}(x) = ∫ θ in Ioo 0 (π / 2), exp (-x / cos θ) * (cos θ) ^ n`. -/
theorem bickleyNaylor_succ_eq_trig_integral (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    bickleyNaylor (n + 1) x = ∫ θ in Ioo 0 (π / 2), exp (-x / cos θ) * (cos θ) ^ n := by
  rw [bickleyNaylor_succ_eq_intervalIntegral_trig n hx,
    intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]

/-! ### Differentiation, smoothness, and repeated-integral representation -/

/-- Derivative formula `Ki_{n + 1}'(x) = -Ki_n(x)` for `n : ℕ` and `0 < x`. -/
theorem hasDerivAt_bickleyNaylor_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (bickleyNaylor (n + 1)) (-bickleyNaylor n x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  let F : ℝ → ℝ → ℝ := fun y t ↦ exp (-y * cosh t) / (cosh t) ^ (n + 1)
  let F' : ℝ → ℝ → ℝ := fun y t ↦ -(exp (-y * cosh t) / (cosh t) ^ n)
  let bound : ℝ → ℝ := fun t ↦ exp (-(x / 2) * cosh t) / (cosh t) ^ n
  have hcontF : ∀ y : ℝ, Continuous (F y) := fun y ↦
    Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity
  have hcontF' : Continuous (F' x) :=
    (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity).neg
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi (x / 2)) (F := F) (F' := F') (bound := bound)
    (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall fun y ↦ (hcontF y).aestronglyMeasurable)
    (bickleyNaylorIntegrable_of_pos (n + 1) hx)
    hcontF'.aestronglyMeasurable
    (Eventually.of_forall fun t y (hy : x / 2 < y) ↦ ?_)
    (bickleyNaylorIntegrable_of_pos n hx2)
    (Eventually.of_forall fun t y _ ↦ ?_)).2
  · refine hd.congr_deriv ?_
    simp only [F', integral_neg, bickleyNaylor_def]
  · dsimp only [F', bound]
    rw [norm_eq_abs, abs_neg, abs_of_pos (div_pos (exp_pos _) (pow_pos (cosh_pos t) n))]
    refine div_le_div_of_nonneg_right (exp_le_exp.mpr ?_) (pow_pos (cosh_pos t) n).le
    nlinarith [cosh_pos t]
  · dsimp only [F, F']
    have h1 : HasDerivAt (fun y : ℝ ↦ -y * cosh t) (-cosh t) y :=
      ((hasDerivAt_id y).neg.mul_const (cosh t)).congr_deriv (by ring)
    refine (h1.exp.div_const ((cosh t) ^ (n + 1))).congr_deriv ?_
    rw [pow_succ]
    field_simp [(cosh_pos t).ne']

/-- Pointwise `deriv` formula `deriv (bickleyNaylor (n + 1)) x = -bickleyNaylor n x` for `n : ℕ`
and `0 < x`. -/
theorem deriv_bickleyNaylor_succ (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (bickleyNaylor (n + 1)) x = -bickleyNaylor n x :=
  (hasDerivAt_bickleyNaylor_succ n hx).deriv

/-- `bickleyNaylor n` is `C^∞`-smooth on `(0, ∞)` for every `n : ℕ`. -/
@[fun_prop]
theorem contDiffOn_bickleyNaylor_Ioi (n : ℕ) : ContDiffOn ℝ ∞ (bickleyNaylor n) (Ioi 0) := by
  induction n with
  | zero =>
    have heq : bickleyNaylor 0 = besselK 0 := funext bickleyNaylor_zero
    rw [heq]
    exact contDiffOn_besselK_Ioi 0
  | succ n ih =>
    refine contDiffOn_infty.mpr fun k ↦ ?_
    cases k with
    | zero =>
      exact contDiffOn_zero.mpr fun x hx ↦
        (hasDerivAt_bickleyNaylor_succ n hx).continuousAt.continuousWithinAt
    | succ k =>
      intro x (hx : 0 < x)
      refine (contDiffAt_succ_iff_hasFDerivAt.mpr ?_).contDiffWithinAt
      let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
      have hg : ContDiffAt ℝ k (fun y ↦ -bickleyNaylor n y) x :=
        ((ih.contDiffAt (isOpen_Ioi.mem_nhds hx)).neg).of_le (by exact_mod_cast le_top)
      refine ⟨fun y ↦ L (-bickleyNaylor n y), ⟨Ioi 0, isOpen_Ioi.mem_nhds hx, fun y hy ↦ ?_⟩,
        L.contDiff.contDiffAt.comp x hg⟩
      exact (hasDerivAt_bickleyNaylor_succ n hy).hasFDerivAt

/-- For every `n : ℕ` and `0 < x`, `bickleyNaylor n` is integrable on `(x, ∞)`. -/
theorem integrableOn_bickleyNaylor_Ioi (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (bickleyNaylor n) (Ioi x) := by
  have hcont : ContinuousOn (bickleyNaylor n) (Ioi x) :=
    (contDiffOn_bickleyNaylor_Ioi n).continuousOn.mono (Ioi_subset_Ioi hx.le)
  refine ((integrableOn_exp_neg_Ioi x).const_mul √(π / (2 * x))).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht0 : 0 < t := hx.trans ht
  rw [norm_eq_abs, abs_of_pos (bickleyNaylor_pos n ht0)]
  refine (bickleyNaylor_le_sqrt_pi_div_two_mul_exp_neg n ht0).trans ?_
  refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (exp_pos _).le
  exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)

/-- Repeated-integral representation `Ki_{n + 1}(x) = ∫ t in Ioi x, Ki_n(t)` for `n : ℕ` and
`0 < x`. -/
theorem bickleyNaylor_succ_eq_integral_Ioi (n : ℕ) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor (n + 1) x = ∫ t in Ioi x, bickleyNaylor n t := by
  have hderiv : ∀ t ∈ Ici x,
      HasDerivAt (fun u ↦ -bickleyNaylor (n + 1) u) (bickleyNaylor n t) t := by
    intro t (ht : x ≤ t)
    exact ((hasDerivAt_bickleyNaylor_succ n (hx.trans_le ht)).neg).congr_deriv (neg_neg _)
  have htop : Tendsto (fun u ↦ -bickleyNaylor (n + 1) u) atTop (𝓝 0) := by
    simpa using (tendsto_bickleyNaylor_atTop (n + 1)).neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_bickleyNaylor_Ioi n hx) htop
  linarith

/-- Specialization of the repeated-integral identity at `n = 0`: for `0 < x`,
`Ki_1(x) = ∫ t in Ioi x, K_0(t)`. -/
theorem bickleyNaylor_one_eq_integral_Ioi_besselK_zero {x : ℝ} (hx : 0 < x) :
    bickleyNaylor 1 x = ∫ t in Ioi x, besselK 0 t := by
  simpa [bickleyNaylor_zero] using bickleyNaylor_succ_eq_integral_Ioi 0 hx

/-! ### Three-term recurrence relation -/

/-- Shifted-index three-term recurrence relation for Bickley–Naylor functions: for all `k : ℕ` and
`0 < x`, `(k + 2) * Ki_{k + 3}(x) = -x * Ki_{k + 2}(x) + (k + 1) * Ki_{k + 1}(x) + x * Ki_k(x)`. -/
theorem add_two_mul_bickleyNaylor_add_three (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ((k : ℝ) + 2) * bickleyNaylor (k + 3) x =
      -x * bickleyNaylor (k + 2) x + ((k : ℝ) + 1) * bickleyNaylor (k + 1) x +
        x * bickleyNaylor k x := by
  let f : ℕ → ℝ → ℝ := fun m t ↦ exp (-x * cosh t) / (cosh t) ^ m
  let g : ℝ → ℝ := fun t ↦ exp (-x * cosh t) * sinh t / (cosh t) ^ (k + 2)
  let g' : ℝ → ℝ := fun t ↦
    (((k : ℝ) + 2) * f (k + 3) t + x * f (k + 2) t) -
      (((k : ℝ) + 1) * f (k + 1) t + x * f k t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun u ↦ exp (-x * cosh u)) ((-x * sinh t) * exp (-x * cosh t)) t := by
      have hc : HasDerivAt (fun u ↦ -x * cosh u) (-x * sinh t) t :=
        ((hasDerivAt_cosh t).const_mul (-x)).congr_deriv (by ring)
      exact hc.exp.congr_deriv (by ring)
    have hnum : HasDerivAt (fun u ↦ exp (-x * cosh u) * sinh u)
        ((-x * sinh t) * exp (-x * cosh t) * sinh t + exp (-x * cosh t) * cosh t) t :=
      h1.mul (hasDerivAt_sinh t)
    have hden : HasDerivAt (fun u ↦ (cosh u) ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * (cosh t) ^ (k + 1) * sinh t) t := by
      exact ((hasDerivAt_cosh t).pow (k + 2)).congr_deriv (by rfl)
    refine (hnum.div hden (pow_ne_zero _ (cosh_pos t).ne')).congr_deriv ?_
    dsimp only [g', f]
    have hsq : sinh t * sinh t = cosh t ^ 2 - 1 := by
      simpa [sq] using eq_sub_of_add_eq' (by linarith [cosh_sq_sub_sinh_sq t] :
        1 + sinh t ^ 2 = cosh t ^ 2)
    have hnum_eq :
        ((-x * sinh t * exp (-x * cosh t) * sinh t + exp (-x * cosh t) * cosh t) *
          (cosh t) ^ (k + 2) -
          exp (-x * cosh t) * sinh t * (((k + 2 : ℕ) : ℝ) * (cosh t) ^ (k + 1) * sinh t)) =
        exp (-x * cosh t) * (cosh t) ^ (k + 1) *
          (((k : ℝ) + 2) + x * cosh t - ((k : ℝ) + 1) * cosh t ^ 2 - x * cosh t ^ 3) := by
      push_cast
      rw [pow_add (cosh t) k 2, pow_add (cosh t) k 1, pow_one]
      linear_combination
        exp (-x * cosh t) * (cosh t) ^ k * cosh t * (-x * cosh t - ((k : ℝ) + 2)) * hsq
    rw [hnum_eq, pow_add (cosh t) k 3, pow_add (cosh t) k 2, pow_add (cosh t) k 1, pow_one]
    field_simp [(cosh_pos t).ne']
    ring
  have hi_pos : IntegrableOn (fun t ↦ ((k : ℝ) + 2) * f (k + 3) t + x * f (k + 2) t) (Ioi 0) :=
    ((bickleyNaylorIntegrable_of_pos (k + 3) hx).const_mul ((k : ℝ) + 2)).add
      ((bickleyNaylorIntegrable_of_pos (k + 2) hx).const_mul x)
  have hi_neg : IntegrableOn (fun t ↦ ((k : ℝ) + 1) * f (k + 1) t + x * f k t) (Ioi 0) :=
    ((bickleyNaylorIntegrable_of_pos (k + 1) hx).const_mul ((k : ℝ) + 1)).add
      ((bickleyNaylorIntegrable_of_pos k hx).const_mul x)
  have hg'_int : IntegrableOn g' (Ioi 0) := hi_pos.sub hi_neg
  have htop : Tendsto g atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ 2 * exp (-t)) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul 2
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact div_nonneg (mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr ht))
        (pow_pos (cosh_pos t) _).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hsinh_le : sinh t ≤ cosh t := by
        rw [sinh_eq, cosh_eq]
        linarith [exp_pos (-t)]
      have hexp1 : exp (-x * cosh t) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [cosh_pos t])
      have hpow : cosh t ^ 2 ≤ (cosh t) ^ (k + 2) :=
        pow_le_pow_right₀ (one_le_cosh t) (by omega)
      calc g t = exp (-x * cosh t) * sinh t / (cosh t) ^ (k + 2) := rfl
        _ ≤ 1 * cosh t / cosh t ^ 2 :=
            div_le_div₀ (by positivity)
              (mul_le_mul hexp1 hsinh_le (sinh_nonneg_iff.mpr ht) zero_le_one)
              (sq_pos_of_pos (cosh_pos t)) hpow
        _ = (cosh t)⁻¹ := by rw [one_mul, sq, div_mul_cancel_left₀ (cosh_pos t).ne']
        _ ≤ 2 * exp (-t) := inv_cosh_le_two_mul_exp_neg t
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htop
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have heval : ∫ t in Ioi (0 : ℝ), g' t =
      (((k : ℝ) + 2) * bickleyNaylor (k + 3) x + x * bickleyNaylor (k + 2) x) -
        (((k : ℝ) + 1) * bickleyNaylor (k + 1) x + x * bickleyNaylor k x) := by
    dsimp only [g']
    rw [integral_sub hi_pos hi_neg,
      integral_add ((bickleyNaylorIntegrable_of_pos (k + 3) hx).const_mul _)
        ((bickleyNaylorIntegrable_of_pos (k + 2) hx).const_mul _),
      integral_add ((bickleyNaylorIntegrable_of_pos (k + 1) hx).const_mul _)
        ((bickleyNaylorIntegrable_of_pos k hx).const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rfl
  rw [heval] at hftc
  linarith

/-- Three-term recurrence relation for Bickley–Naylor functions: for `2 ≤ n` and `0 < x`,
`n * Ki_{n + 1}(x) = -x * Ki_n(x) + (n - 1) * Ki_{n - 1}(x) + x * Ki_{n - 2}(x)`. -/
theorem mul_bickleyNaylor_succ {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : 0 < x) :
    (n : ℝ) * bickleyNaylor (n + 1) x =
      -x * bickleyNaylor n x + ((n : ℝ) - 1) * bickleyNaylor (n - 1) x +
        x * bickleyNaylor (n - 2) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := add_two_mul_bickleyNaylor_add_three k hx
  push_cast at h ⊢
  convert h using 2
  ring_nf

/-! ### Cauchy single-integral representation in terms of `K_0` -/

private lemma integrableOn_sub_pow_mul_bickleyNaylor_Ioi (m k : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (t - x) ^ m * bickleyNaylor k t) (Ioi x) := by
  have hgamma : IntegrableOn (fun t : ℝ ↦ √(π / (2 * x)) * (exp (-t) * t ^ m)) (Ioi x) := by
    have h0 : IntegrableOn (fun t : ℝ ↦ exp (-t) * t ^ m) (Ioi 0) := by
      refine (GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)).congr_fun
        (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [add_sub_cancel_right, rpow_natCast]
    exact (h0.mono_set (Ioi_subset_Ioi hx.le)).const_mul √(π / (2 * x))
  have hcont : ContinuousOn (fun t : ℝ ↦ (t - x) ^ m * bickleyNaylor k t) (Ioi x) :=
    (Continuous.continuousOn (by fun_prop)).mul
      ((contDiffOn_bickleyNaylor_Ioi k).continuousOn.mono (Ioi_subset_Ioi hx.le))
  refine hgamma.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : x < t)
  have ht0 : 0 < t := hx.trans ht
  have htx : 0 ≤ t - x := sub_nonneg.mpr ht.le
  rw [norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg htx m) (bickleyNaylor_pos k ht0).le)]
  have hpow : (t - x) ^ m ≤ t ^ m := pow_le_pow_left₀ htx (by linarith) m
  have hbk : bickleyNaylor k t ≤ √(π / (2 * x)) * exp (-t) := by
    refine (bickleyNaylor_le_sqrt_pi_div_two_mul_exp_neg k ht0).trans ?_
    refine mul_le_mul_of_nonneg_right (sqrt_le_sqrt ?_) (exp_pos _).le
    exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)
  calc (t - x) ^ m * bickleyNaylor k t
      ≤ t ^ m * (√(π / (2 * x)) * exp (-t)) :=
        mul_le_mul hpow hbk (bickleyNaylor_pos k ht0).le (pow_nonneg ht0.le m)
    _ = √(π / (2 * x)) * (exp (-t) * t ^ m) := by ring

/-- Integrability of the Cauchy kernel `t ↦ (t - x)^n * K_0(t)` on `(x, ∞)` for `n : ℕ` and
`0 < x`. -/
theorem integrableOn_sub_pow_mul_besselK_zero_Ioi (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (t - x) ^ n * besselK 0 t) (Ioi x) := by
  simpa [bickleyNaylor_zero] using integrableOn_sub_pow_mul_bickleyNaylor_Ioi n 0 hx

private lemma integral_sub_pow_succ_mul_bickleyNaylor_Ioi (m k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi x, (t - x) ^ (m + 1) * bickleyNaylor k t =
      ((m : ℝ) + 1) * ∫ t in Ioi x, (t - x) ^ m * bickleyNaylor (k + 1) t := by
  let u : ℝ → ℝ := fun t ↦ (t - x) ^ (m + 1) * bickleyNaylor (k + 1) t
  let u' : ℝ → ℝ := fun t ↦
    ((m : ℝ) + 1) * ((t - x) ^ m * bickleyNaylor (k + 1) t) -
      (t - x) ^ (m + 1) * bickleyNaylor k t
  have hderiv : ∀ t ∈ Ici x, HasDerivAt u (u' t) t := by
    intro t (ht : x ≤ t)
    have hp : HasDerivAt (fun s : ℝ ↦ (s - x) ^ (m + 1)) (((m : ℝ) + 1) * (t - x) ^ m) t := by
      have h1 := ((hasDerivAt_id t).sub_const x).pow (m + 1)
      exact h1.congr_deriv (by dsimp only [id_eq]; push_cast; ring)
    exact (hp.mul (hasDerivAt_bickleyNaylor_succ k (hx.trans_le ht))).congr_deriv
      (by dsimp [u']; ring)
  have hi1 : IntegrableOn (fun t ↦ ((m : ℝ) + 1) * ((t - x) ^ m * bickleyNaylor (k + 1) t))
      (Ioi x) :=
    (integrableOn_sub_pow_mul_bickleyNaylor_Ioi m (k + 1) hx).const_mul ((m : ℝ) + 1)
  have hi2 : IntegrableOn (fun t ↦ (t - x) ^ (m + 1) * bickleyNaylor k t) (Ioi x) :=
    integrableOn_sub_pow_mul_bickleyNaylor_Ioi (m + 1) k hx
  have htop : Tendsto u atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_pow_mul_bickleyNaylor_atTop (m + 1) (k + 1))
    · filter_upwards [eventually_ge_atTop x] with t (ht : x ≤ t)
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ht) _)
        (bickleyNaylor_pos (k + 1) (hx.trans_le ht)).le
    · filter_upwards [eventually_ge_atTop x] with t (ht : x ≤ t)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr ht) (by linarith) (m + 1))
        (bickleyNaylor_pos (k + 1) (hx.trans_le ht)).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hi1.sub hi2) htop
  have hux : u x = 0 := by simp [u, zero_pow (Nat.succ_ne_zero m)]
  rw [hux, sub_zero] at hftc
  have heval : ∫ t in Ioi x, u' t =
      ((m : ℝ) + 1) * (∫ t in Ioi x, (t - x) ^ m * bickleyNaylor (k + 1) t) -
        ∫ t in Ioi x, (t - x) ^ (m + 1) * bickleyNaylor k t := by
    dsimp only [u']
    rw [integral_sub hi1 hi2, integral_const_mul]
  rw [heval] at hftc
  linarith

private lemma integral_sub_pow_mul_bickleyNaylor_Ioi_eq (m : ℕ) :
    ∀ k : ℕ, ∀ {x : ℝ}, 0 < x →
      ∫ t in Ioi x, (t - x) ^ m * bickleyNaylor k t =
        (m.factorial : ℝ) * bickleyNaylor (m + k + 1) x := by
  induction m with
  | zero =>
    intro k x hx
    simpa [Nat.factorial_zero] using (bickleyNaylor_succ_eq_integral_Ioi k hx).symm
  | succ m ih =>
    intro k x hx
    rw [integral_sub_pow_succ_mul_bickleyNaylor_Ioi m k hx, ih (k + 1) hx, Nat.factorial_succ]
    push_cast
    rw [show m + (k + 1) + 1 = m + 1 + k + 1 by omega]
    ring

/-- Cauchy single-integral representation of `Ki_{n + 1}(x)` in terms of `K_0`: for all `n : ℕ`
and `0 < x`, `Ki_{n + 1}(x) = (n!)⁻¹ * ∫ t in Ioi x, (t - x)^n * K_0(t)`. -/
theorem bickleyNaylor_succ_eq_cauchy_integral_besselK_zero (n : ℕ) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor (n + 1) x =
      ((n.factorial : ℝ))⁻¹ * ∫ t in Ioi x, (t - x) ^ n * besselK 0 t := by
  have h := integral_sub_pow_mul_bickleyNaylor_Ioi_eq n 0 hx
  simp only [add_zero, bickleyNaylor_zero] at h
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [h, inv_mul_cancel_left₀ hfac]

/-- Cauchy single-integral representation of `Ki_n(x)` in terms of `K_0` for `1 ≤ n` and `0 < x`:
`Ki_n(x) = ((n - 1)!)⁻¹ * ∫ t in Ioi x, (t - x)^(n - 1) * K_0(t)`. -/
theorem bickleyNaylor_eq_cauchy_integral_besselK_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    bickleyNaylor n x =
      (((n - 1).factorial : ℝ))⁻¹ * ∫ t in Ioi x, (t - x) ^ (n - 1) * besselK 0 t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using bickleyNaylor_succ_eq_cauchy_integral_besselK_zero m hx

end Papers.arxiv_2606_26415

end
