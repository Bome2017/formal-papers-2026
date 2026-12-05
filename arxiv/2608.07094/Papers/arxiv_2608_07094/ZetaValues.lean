module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, Bibekananda Maji, "An
   extension of Ramanujan-Guinand identity for the Dedekind zeta function and a new formula for
   $\zeta_\mathbb{F}(2)$ and $\zeta_\mathbb{F}(2m+1)$", arXiv:2608.07094,
   https://arxiv.org/abs/2608.07094. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07094.Defs
public import Papers.arxiv_2608_07094.SteenKernel
public import Papers.arxiv_2608_07094.MainIdentity
public import Papers.arxiv_2608_07094.SpecialCases
public import Mathlib.NumberTheory.Cyclotomic.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.NumberField.Cyclotomic.Embeddings
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Special Values $\zeta_{\mathbb{F}}(2)$ and $\zeta_{\mathbb{F}}(2m + 1)$

Formalization of Theorems 2.8 and 2.9 and Remarks 3 and 4 from Sections 2 and 4 of Bansal and Maji
(`arXiv:2608.07094v1`), proved under standard Lean axioms:

* Theorem 2.8 (`zetaTwoSeriesLog`, `zetaTwoSeries`, `dedekindZetaC_two_mul_sinh_eq`,
  `dedekindZetaC_two_mul_sub_inv`) and Remark 3 (`dedekindZetaC_two_eq` at $x = 2$): new formula
  for $\zeta_{\mathbb{F}}(2)$ obtained from the repaired `+` sign in Theorem 2.6.
* Theorem 2.9 (`oddZetaSteenSeriesLog`, `oddZetaSteenSeries`,
  `dedekindZetaC_two_mul_add_one_eq_log`, `dedekindZetaC_two_mul_add_one_eq`) and Remark 4
  (`dedekindZetaC_two_mul_add_one_eq_of_root`, `dedekindZetaC_five_eq`): series identity for
  $\zeta_{\mathbb{F}}(2m + 1)$ ($m \ge 1$), vanishing of the $\zeta_{\mathbb{F}}(2m + 2)$ term at
  primitive $2(m + 1)$-th roots of unity, and the formula for $\zeta_{\mathbb{F}}(5)$ at
  $x = e^{i\pi / 3}$.
* Non-degenerate witnesses on $\mathbb{Q}$, $\mathbb{Q}(i)$, and $\mathbb{Q}(\zeta_5)$
  (`CyclotomicField 4 ℚ` and `CyclotomicField 5 ℚ`).

## Main declarations

* `Papers.arxiv_2608_07094.zetaTwoSeriesLog`, `zetaTwoSeries`,
  `zetaTwoSeries_eq_zetaTwoSeriesLog`, `summable_zetaTwoSeriesLog`,
  `dedekindZetaC_two_mul_sinh_eq`, `dedekindZetaC_two_mul_sub_inv`, `dedekindZetaC_two_eq`.
* `Papers.arxiv_2608_07094.oddZetaSteenSeriesLog`, `oddZetaSteenSeries`,
  `oddZetaSteenSeries_eq_oddZetaSteenSeriesLog`, `summable_oddZetaSteenSeriesLog`,
  `dedekindZetaC_two_mul_add_one_eq_log`, `dedekindZetaC_two_mul_add_one_eq`.
* `Papers.arxiv_2608_07094.dedekindZetaC_two_mul_add_one_eq_log_of_root`,
  `dedekindZetaC_two_mul_add_one_eq_of_root`, `isPrimitiveRoot_exp_pi_div_succ`,
  `dedekindZetaC_five_eq`.

## Source correspondence

* Section 2 (`arXiv:2608.07094v1`): Theorem 2.8, Remark 3, Theorem 2.9,
  and Remark 4.
* Section 4 (`arXiv:2608.07094v1`): derivations of Theorems 2.8 and 2.9 and
  `\label{Zeta_F(2m+1)(x -1/x)}`.

## Formalization Notes

* Theorems 2.8 and 2.9 hold on $\mathrm{Re}(x) > 0$ (`dedekindZetaC_two_mul_sub_inv`,
  `dedekindZetaC_two_mul_add_one_eq`) and on the full universal cover
  $|\mathrm{Im}(u)| < \pi d / 2$ (`dedekindZetaC_two_mul_sinh_eq`,
  `dedekindZetaC_two_mul_add_one_eq_log`); for $d \ge 2$ and $\mathrm{Re}(x) \le 0$,
  principal-branch powers in $S_{\mathbb{F}}$ and $K_{\mathbb{F}, m}$ cross the branch cut
  (refuted in `Errata`).
* Theorem 2.8's `-` sign matches the repaired `+` sign in Theorem 2.6.
-/

public section

open Complex Filter MeasureTheory NumberField NumberField.InfinitePlace Set TauCeti
  TauCeti.LFunctions
open scoped Nat Topology

namespace Papers.arxiv_2608_07094

private lemma ne_zero_of_re_pos' {x : ℂ} (hx : 0 < x.re) : x ≠ 0 := fun h ↦ by simp [h] at hx

private lemma inv_re_pos' {x : ℂ} (hx : 0 < x.re) : 0 < x⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hx (Complex.normSq_pos.mpr (ne_zero_of_re_pos' hx))

private lemma arg_ne_pi_of_re_pos' {x : ℂ} (hx : 0 < x.re) : x.arg ≠ Real.pi := by
  have hlt := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)
  intro hpi; rw [hpi, abs_of_pos Real.pi_pos] at hlt; linarith [Real.pi_pos]

private lemma abs_im_log_lt_half_pi_d' (F : Type*) [Field F] [NumberField F] {x : ℂ}
    (hx : 0 < x.re) : |(Complex.log x).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by
  have hd1 : (1 : ℝ) ≤ Module.finrank ℚ F :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := F)).ne')
  rw [Complex.log_im]
  exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx)).trans_le (by nlinarith [Real.pi_pos])

/-! ### Part 1: Theorem 2.8 and Remark 3 — Formula for $\zeta_{\mathbb{F}}(2)$ -/

section Theorem28

variable (F : Type*) [Field F] [NumberField F]

/-- Logarithmic-chart series $S_{\mathbb{F}}(e^u)$ from Theorem 2.8. -/
noncomputable def zetaTwoSeriesLog (u : ℂ) : ℂ :=
  ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
      ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
    ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
      Complex.steenLog (etaSteenParamsF F)
        ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u)

/-- Function-level unfolding equation for `zetaTwoSeriesLog`. -/
theorem zetaTwoSeriesLog_def :
    zetaTwoSeriesLog F = fun u ↦
      ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
          ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
          Complex.steenLog (etaSteenParamsF F)
            ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
              u) := by rfl

/-- Pointwise evaluation equation for `zetaTwoSeriesLog`. -/
@[simp]
theorem zetaTwoSeriesLog_apply (u : ℂ) :
    zetaTwoSeriesLog F u =
      ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
          ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
          Complex.steenLog (etaSteenParamsF F)
            ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
              u) := by rfl

/-- Principal-branch series $S_{\mathbb{F}}(x)$ from Theorem 2.8. -/
noncomputable def zetaTwoSeries (x : ℂ) : ℂ :=
  ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
      ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
    ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
      Complex.steenV (etaSteenParamsF F)
        ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ))

/-- Function-level unfolding equation for `zetaTwoSeries`. -/
theorem zetaTwoSeries_def :
    zetaTwoSeries F = fun x ↦
      ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
          ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
          Complex.steenV (etaSteenParamsF F)
            ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ)) := by rfl

/-- Pointwise evaluation equation for `zetaTwoSeries`. -/
@[simp]
theorem zetaTwoSeries_apply (x : ℂ) :
    zetaTwoSeries F x =
      ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
          ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
          Complex.steenV (etaSteenParamsF F)
            ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ)) := by rfl

/-- Absolute convergence of the series defining `zetaTwoSeriesLog F u` on
$|\mathrm{Im}(u)| < \pi d / 2$. -/
theorem summable_zetaTwoSeriesLog {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
      Complex.steenLog (etaSteenParamsF F)
        ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) +
          u)) :=
  summable_guinandEtaSeriesLog F hu

/-- On $\mathrm{Re}(x) > 0$, `zetaTwoSeries F x = zetaTwoSeriesLog F (Complex.log x)`. -/
theorem zetaTwoSeries_eq_zetaTwoSeriesLog {x : ℂ} (hx : 0 < x.re) :
    zetaTwoSeries F x = zetaTwoSeriesLog F (Complex.log x) := by
  have hx0 := ne_zero_of_re_pos' hx
  rw [zetaTwoSeries_apply, zetaTwoSeriesLog_apply]
  congr 1; refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hc_pos : 0 < (2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) :=
      div_pos (mul_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
        (Nat.cast_pos.mpr (absDiscr_pos F))
    have harg_eq : (2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ) =
        (((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) : ℝ) : ℂ) * x := by
      push_cast; ring
    have hne : (((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) : ℝ) : ℂ) *
        x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne') hx0
    rw [harg_eq, Complex.steenV_of_ne_zero _ hne, Complex.log_ofReal_mul hc_pos hx0]

/-- **Theorem 2.8 (Universal cover,
Eq. `\label{Dedekind zeta at 2}`)**: for $|\mathrm{Im}(u)| < \pi d / 2$,
$\zeta_{\mathbb{F}}(2)(e^u - e^{-u}) =
S_{\mathbb{F}}(e^u) - S_{\mathbb{F}}(e^{-u}) - \frac{(2\pi)^d C_{\mathbb{F}}}{D} u$. -/
theorem dedekindZetaC_two_mul_sinh_eq {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    dedekindZetaC F 2 * (Complex.exp u - Complex.exp (-u)) =
      zetaTwoSeriesLog F u - zetaTwoSeriesLog F (-u) -
        ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (laurentLeadZero F : ℂ) / (absDiscr F : ℂ)) *
          u := by
  have h := guinandEtaSeriesLog_eq F hu
  let M : ℂ := (2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) /
    (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (laurentLeadZero F : ℂ)
  have hD_pos : (0 : ℝ) < (absDiscr F : ℝ) := Nat.cast_pos.mpr (absDiscr_pos F)
  have hD_ne : (absDiscr F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
  have hsqrt_ne : (Real.sqrt (absDiscr F : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD_pos).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hC_ne : (laurentLeadZero F : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (laurentLeadZero_ne_zero F)
  have hM_ne : M ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hD_ne)
    (pow_ne_zero _ hpi_ne)) hC_ne
  have hrank : nrRealPlaces F + 2 * nrComplexPlaces F = Module.finrank ℚ F :=
    card_add_two_mul_card_eq_rank F
  have hsqrt_sq : (Real.sqrt (absDiscr F : ℝ) : ℂ) * (Real.sqrt (absDiscr F : ℝ) : ℂ) =
      (absDiscr F : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD_pos.le]; push_cast; rfl
  let A : ℂ := (2 : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (Real.sqrt (absDiscr F : ℝ) : ℂ)
  let B : ℂ :=
    (2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
      ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))
  have hMB : M * B = A := by
    dsimp only [M, B, A]; rw [pow_add (2 : ℂ) (nrRealPlaces F) (nrComplexPlaces F)]
    calc
      (2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) /
          (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (laurentLeadZero F : ℂ) *
          ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
            ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ)))
        = ((2 : ℂ) ^ nrRealPlaces F * (2 : ℂ) ^ nrComplexPlaces F) *
            ((Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
              (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
            ((laurentLeadZero F : ℂ) / (laurentLeadZero F : ℂ)) *
            ((absDiscr F : ℂ) / (Real.sqrt (absDiscr F : ℝ) : ℂ)) := by ring
      _ = ((2 : ℂ) ^ nrRealPlaces F * (2 : ℂ) ^ nrComplexPlaces F) * 1 * 1 *
            (Real.sqrt (absDiscr F : ℝ) : ℂ) := by
          rw [div_self (pow_ne_zero _ hpi_ne), div_self hC_ne, ← hsqrt_sq,
            mul_div_cancel_right₀ _ hsqrt_ne]
      _ = (2 : ℂ) ^ nrRealPlaces F * (2 : ℂ) ^ nrComplexPlaces F *
            (Real.sqrt (absDiscr F : ℝ) : ℂ) := by ring
  have hMlog : M * ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (laurentLeadZero F : ℂ) /
        (absDiscr F : ℂ)) =
      (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) * (Real.pi : ℂ) ^ nrComplexPlaces F *
        (laurentLeadZero F : ℂ) ^ 2 := by
    have h2pow : (2 : ℂ) ^ nrRealPlaces F * (2 : ℂ) ^ Module.finrank ℚ F =
        (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) := by
      rw [← pow_add]; congr 1; omega
    have hpipow : (Real.pi : ℂ) ^ Module.finrank ℚ F =
        (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) *
          (Real.pi : ℂ) ^ nrComplexPlaces F := by
      rw [← pow_add]; congr 1; omega
    dsimp only [M]; rw [mul_pow, hpipow]
    calc
      (2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) /
          (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) * (laurentLeadZero F : ℂ) *
          ((2 : ℂ) ^ Module.finrank ℚ F *
            ((Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) *
              (Real.pi : ℂ) ^ nrComplexPlaces F) *
            (laurentLeadZero F : ℂ) / (absDiscr F : ℂ))
        = ((2 : ℂ) ^ nrRealPlaces F * (2 : ℂ) ^ Module.finrank ℚ F) *
            ((Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
              (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
            ((absDiscr F : ℂ) / (absDiscr F : ℂ)) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 := by ring
      _ = (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) * 1 * 1 *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 := by
          rw [h2pow, div_self (pow_ne_zero _ hpi_ne), div_self hD_ne]
      _ = (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 := by ring
  let S₁ : ℂ := ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
    Complex.steenLog (etaSteenParamsF F)
      ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + u)
  let S₂ : ℂ := ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
    Complex.steenLog (etaSteenParamsF F)
      ((Real.log ((2 * Real.pi) ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + -u)
  have hmul : M * (dedekindZetaC F 2 * (Complex.exp u - Complex.exp (-u))) =
      M * (zetaTwoSeriesLog F u - zetaTwoSeriesLog F (-u) -
        ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (laurentLeadZero F : ℂ) /
          (absDiscr F : ℂ)) * u) := by
    rw [zetaTwoSeriesLog_apply, zetaTwoSeriesLog_apply]
    change M * (dedekindZetaC F 2 * (Complex.exp u - Complex.exp (-u))) =
      M * (B * S₁ - B * S₂ -
        ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (laurentLeadZero F : ℂ) /
          (absDiscr F : ℂ)) * u)
    simp only [mul_sub, ← mul_assoc, hMB, hMlog]
    rw [guinandEtaSeriesLog_apply, guinandEtaSeriesLog_apply] at h
    change A * S₁ - ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * Complex.exp u /
          (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
        (laurentLeadZero F : ℂ) * dedekindZetaC F 2 =
      A * S₂ - ((2 : ℂ) ^ nrRealPlaces F * (absDiscr F : ℂ) * Complex.exp (-u) /
          (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F)) *
        (laurentLeadZero F : ℂ) * dedekindZetaC F 2 +
      (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
        (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * u at h
    dsimp only [M]
    linear_combination -h
  exact mul_left_cancel₀ hM_ne hmul

/-- **Theorem 2.8 (Principal branch,
Eq. `\label{Dedekind zeta at 2}`)**: for $\mathrm{Re}(x) > 0$,
$\zeta_{\mathbb{F}}(2)(x - x^{-1}) =
S_{\mathbb{F}}(x) - S_{\mathbb{F}}(x^{-1}) - \frac{(2\pi)^d C_{\mathbb{F}}}{D}\log(x)$. -/
theorem dedekindZetaC_two_mul_sub_inv {x : ℂ} (hx : 0 < x.re) :
    dedekindZetaC F 2 * (x - x⁻¹) =
      zetaTwoSeries F x - zetaTwoSeries F x⁻¹ -
        ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (laurentLeadZero F : ℂ) / (absDiscr F : ℂ)) *
          Complex.log x := by
  have hx0 := ne_zero_of_re_pos' hx
  rw [zetaTwoSeries_eq_zetaTwoSeriesLog F hx,
    zetaTwoSeries_eq_zetaTwoSeriesLog F (inv_re_pos' hx),
    Complex.log_inv x (arg_ne_pi_of_re_pos' hx)]
  have h := dedekindZetaC_two_mul_sinh_eq F (abs_im_log_lt_half_pi_d' F hx)
  rwa [Complex.exp_log hx0, Complex.exp_neg, Complex.exp_log hx0] at h

/-- **Remark 3**: specializing Theorem 2.8 to $x = 2$ gives an explicit series formula for
$\zeta_{\mathbb{F}}(2)$. -/
theorem dedekindZetaC_two_eq :
    dedekindZetaC F 2 = (2 / 3 : ℂ) *
      (zetaTwoSeries F 2 - zetaTwoSeries F (1 / 2) -
        ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (laurentLeadZero F : ℂ) / (absDiscr F : ℂ)) *
          (Real.log 2 : ℂ)) := by
  have h := dedekindZetaC_two_mul_sub_inv F (by norm_num : (0 : ℝ) < (2 : ℂ).re)
  rw [show ((2 : ℂ)⁻¹) = (1 / 2 : ℂ) by norm_num,
    show Complex.log (2 : ℂ) = (Real.log 2 : ℂ) from
      (Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)).symm] at h
  linear_combination (2 / 3 : ℂ) * h

end Theorem28

/-! ### Part 2: Theorem 2.9 and Remark 4 — Formula for $\zeta_{\mathbb{F}}(2m + 1)$ -/

section Theorem29

variable (F : Type*) [Field F] [NumberField F]

/-- Logarithmic-chart series $K_{\mathbb{F}, m}(e^u)$ from Theorem 2.9. -/
noncomputable def oddZetaSteenSeriesLog (m : ℕ) (u : ℂ) : ℂ :=
  (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
      (Complex.exp ((m : ℂ) * u) / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
        (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
    ∑' n : ℕ, if n = 0 then 0 else fieldDivisorSum F (-2 * (m : ℂ) - 1) n *
      steenVFLog F (2 * (m : ℂ) + 1)
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) - u))

/-- Function-level unfolding equation for `oddZetaSteenSeriesLog`. -/
theorem oddZetaSteenSeriesLog_def :
    oddZetaSteenSeriesLog F = fun (m : ℕ) u ↦
      (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
          (Complex.exp ((m : ℂ) * u) / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else fieldDivisorSum F (-2 * (m : ℂ) - 1) n *
          steenVFLog F (2 * (m : ℂ) + 1)
            (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) -
              u)) := by rfl

/-- Pointwise evaluation equation for `oddZetaSteenSeriesLog`. -/
@[simp]
theorem oddZetaSteenSeriesLog_apply (m : ℕ) (u : ℂ) :
    oddZetaSteenSeriesLog F m u =
      (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
          (Complex.exp ((m : ℂ) * u) / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else fieldDivisorSum F (-2 * (m : ℂ) - 1) n *
          steenVFLog F (2 * (m : ℂ) + 1)
            (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) -
              u)) := by rfl

/-- Principal-branch series $K_{\mathbb{F}, m}(x)$ from Theorem 2.9. -/
noncomputable def oddZetaSteenSeries (m : ℕ) (x : ℂ) : ℂ :=
  (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
      (x ^ m / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
        (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
    ∑' n : ℕ, if n = 0 then 0 else fieldDivisorSum F (-2 * (m : ℂ) - 1) n *
      steenVF F (2 * (m : ℂ) + 1)
        (((Real.pi ^ Module.finrank ℚ F * (n : ℂ) / ((absDiscr F : ℂ) * x)) ^ 2))

/-- Function-level unfolding equation for `oddZetaSteenSeries`. -/
theorem oddZetaSteenSeries_def :
    oddZetaSteenSeries F = fun (m : ℕ) x ↦
      (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
          (x ^ m / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else fieldDivisorSum F (-2 * (m : ℂ) - 1) n *
          steenVF F (2 * (m : ℂ) + 1)
            (((Real.pi ^ Module.finrank ℚ F * (n : ℂ) / ((absDiscr F : ℂ) * x)) ^ 2)) := by rfl

/-- Pointwise evaluation equation for `oddZetaSteenSeries`. -/
@[simp]
theorem oddZetaSteenSeries_apply (m : ℕ) (x : ℂ) :
    oddZetaSteenSeries F m x =
      (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
          (x ^ m / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else fieldDivisorSum F (-2 * (m : ℂ) - 1) n *
          steenVF F (2 * (m : ℂ) + 1)
            (((Real.pi ^ Module.finrank ℚ F * (n : ℂ) / ((absDiscr F : ℂ) * x)) ^ 2)) := by rfl

/-- Expressing `oddZetaSteenSeriesLog F m u` via `fieldSteenSeriesLog F (2 * m + 1) (-u)`. -/
theorem oddZetaSteenSeriesLog_eq_mul_fieldSteenSeriesLog (m : ℕ) (u : ℂ) :
    oddZetaSteenSeriesLog F m u =
      (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
          (Complex.exp ((m : ℂ) * u) / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
        fieldSteenSeriesLog F (2 * (m : ℂ) + 1) (-u) := by
  rw [oddZetaSteenSeriesLog_apply, fieldSteenSeriesLog_apply]
  congr 1; refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, show -(2 * (m : ℂ) + 1) = -2 * (m : ℂ) - 1 by ring,
      show (Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + -u =
        (Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) - u by ring]

/-- Expressing `oddZetaSteenSeries F m x` via `fieldSteenSeries F (2 * m + 1) x⁻¹`. -/
theorem oddZetaSteenSeries_eq_mul_fieldSteenSeries (m : ℕ) {x : ℂ} (hx0 : x ≠ 0) :
    oddZetaSteenSeries F m x =
      (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
          (x ^ m / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
        fieldSteenSeries F (2 * (m : ℂ) + 1) x⁻¹ := by
  rw [oddZetaSteenSeries_apply, fieldSteenSeries_apply]
  congr 1; refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, show -(2 * (m : ℂ) + 1) = -2 * (m : ℂ) - 1 by ring]
    congr 2; field_simp [hx0]

/-- Absolute convergence of the series in `oddZetaSteenSeriesLog F m u` on
$|\mathrm{Im}(u)| < \pi d / 2$. -/
theorem summable_oddZetaSteenSeriesLog (m : ℕ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    Summable (fun n : ℕ ↦ if n = 0 then 0 else fieldDivisorSum F (-2 * (m : ℂ) - 1) n *
      steenVFLog F (2 * (m : ℂ) + 1)
        (2 * ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) -
          u))) := by
  have hu' : |(-u).im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by simpa using hu
  refine (summable_fieldSteenSeriesLog F (2 * (m : ℂ) + 1) hu').congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, show -(2 * (m : ℂ) + 1) = -2 * (m : ℂ) - 1 by ring,
      show (Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + -u =
        (Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) - u by ring]

/-- On $\mathrm{Re}(x) > 0$,
`oddZetaSteenSeries F m x = oddZetaSteenSeriesLog F m (Complex.log x)`. -/
theorem oddZetaSteenSeries_eq_oddZetaSteenSeriesLog (m : ℕ) {x : ℂ} (hx : 0 < x.re) :
    oddZetaSteenSeries F m x = oddZetaSteenSeriesLog F m (Complex.log x) := by
  have hx0 := ne_zero_of_re_pos' hx
  rw [oddZetaSteenSeries_eq_mul_fieldSteenSeries F m hx0,
    oddZetaSteenSeriesLog_eq_mul_fieldSteenSeriesLog,
    fieldSteenSeries_eq_fieldSteenSeriesLog F (2 * (m : ℂ) + 1) (inv_re_pos' hx),
    Complex.log_inv x (arg_ne_pi_of_re_pos' hx), Complex.exp_nat_mul, Complex.exp_log hx0]

private lemma fieldSteenSeriesLog_neg_eq (z : ℂ) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    fieldSteenSeriesLog F (-z) (-u) =
      ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z) *
        Complex.exp (z * u) * fieldSteenSeriesLog F z (-u) := by
  rw [fieldSteenSeriesLog_apply, fieldSteenSeriesLog_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, neg_neg]
    have ha_pos : 0 < Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) :=
      div_pos (pow_pos Real.pi_pos _) (Nat.cast_pos.mpr (absDiscr_pos F))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let v : ℂ :=
      (Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + -u
    have hv : |v.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by
      simpa [v] using hu
    have hsteen :
        steenVFLog F (-z) (2 * v) = Complex.exp ((-z) * v) * steenVFLog F z (2 * v) := by
      simpa only [neg_neg] using steenVFLog_two_mul_eq F (-z) hv
    have hdiv := fieldDivisorSum_eq_cpow_mul_neg F z hn
    have hlog_mul : Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) =
        Real.log (Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ)) + Real.log (n : ℝ) := by
      rw [show Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ) =
        (Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ)) * (n : ℝ) by ring]
      exact Real.log_mul ha_pos.ne' hn_pos.ne'
    have hcpow :
        ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z) *
          Complex.exp (z * u) =
        (n : ℂ) ^ z * Complex.exp ((-z) * v) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha_pos.ne'),
        Complex.cpow_def_of_ne_zero hn_ne, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.ofReal_log ha_pos.le, ← Complex.ofReal_natCast n,
        ← Complex.ofReal_log hn_pos.le]
      congr 1; dsimp [v]; rw [hlog_mul]; push_cast; ring
    have hv_eq :
        (Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + -u = v :=
      rfl
    calc
      fieldDivisorSum F z n * steenVFLog F (-z) (2 *
          ((Real.log (Real.pi ^ Module.finrank ℚ F * (n : ℝ) / (absDiscr F : ℝ)) : ℂ) + -u))
        = ((n : ℂ) ^ z * Complex.exp ((-z) * v)) *
            (fieldDivisorSum F (-z) n * steenVFLog F z (2 * v)) := by
          rw [hdiv, hv_eq, hsteen]; ring
      _ = ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ (-z) *
            Complex.exp (z * u) *
            (fieldDivisorSum F (-z) n * steenVFLog F z (2 * v)) := by rw [← hcpow]

/-- **Theorem 2.9 (Universal cover)**: for $m \ge 1$ and
$|\mathrm{Im}(u)| < \pi d / 2$, explicit series relation expressing $\zeta_{\mathbb{F}}(2m + 1)$
via $K_{\mathbb{F}, m}(e^u) - K_{\mathbb{F}, m}(e^{-u})$ and $\zeta_{\mathbb{F}}(2m + 2)$. -/
theorem dedekindZetaC_two_mul_add_one_eq_log (m : ℕ) (hm : 1 ≤ m) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2) :
    dedekindZetaC F (2 * (m : ℂ) + 1) * (Complex.exp ((m : ℂ) * u) - Complex.exp (-(m : ℂ) * u)) =
      ((((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
          (absDiscr F : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
        (((Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ))) ^ nrRealPlaces F) *
        ((1 / (Nat.factorial (2 * m) : ℂ)) ^ nrComplexPlaces F) *
        (oddZetaSteenSeriesLog F m u - oddZetaSteenSeriesLog F m (-u))) +
      ((Real.sqrt ((absDiscr F : ℝ) /
          ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ) *
        ((((Nat.factorial m : ℂ) * (Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ))) ^ nrRealPlaces F)) *
        ((2 * (m : ℂ) + 1) ^ nrComplexPlaces F) *
        dedekindZetaC F (2 * (m : ℂ) + 2) *
        (Complex.exp (((m : ℂ) + 1) * u) - Complex.exp (-((m : ℂ) + 1) * u))) := by
  have hm_re : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  let z : ℂ := 2 * (m : ℂ) + 1
  have hz_re : (3 : ℝ) ≤ z.re := by simp only [z]; norm_num; linarith
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hz_re; norm_num at hz_re
  have hz1 : z ≠ 1 := fun h ↦ by rw [h] at hz_re; norm_num at hz_re
  have hzm1 : z ≠ -1 := fun h ↦ by rw [h] at hz_re; norm_num at hz_re
  have hguinand := guinandIotaLog_eq F hz0 hz1 hzm1 hu
  let K : ℂ := (2 : ℂ) ^ Module.finrank ℚ F * (Real.pi : ℂ) ^ nrComplexPlaces F *
    (laurentLeadZero F : ℂ)
  have hD_pos : (0 : ℝ) < (absDiscr F : ℝ) := Nat.cast_pos.mpr (absDiscr_pos F)
  let α₀ : ℝ := Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ)
  have hα₀_pos : 0 < α₀ := div_pos (pow_pos Real.pi_pos _) hD_pos
  have hα₀_cne : (α₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα₀_pos.ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hC_ne : (laurentLeadZero F : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (laurentLeadZero_ne_zero F)
  have h2d_ne : (2 : ℂ) ^ (Module.finrank ℚ F - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpir2_ne : (Real.pi : ℂ) ^ nrComplexPlaces F ≠ 0 := pow_ne_zero _ hpi_ne
  have hK_ne : K ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hpir2_ne) hC_ne
  have hd_pos : 1 ≤ Module.finrank ℚ F := Module.finrank_pos (R := ℚ) (M := F)
  have h2pow : (2 : ℂ) ^ Module.finrank ℚ F = (2 : ℂ) ^ (Module.finrank ℚ F - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hd_pos]
  have hα_neg : (α₀ : ℂ) ^ (-((m : ℂ) + 1 / 2)) =
      (((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) := by
    rw [Complex.cpow_neg,
      ← Complex.inv_cpow _ _ (arg_ne_pi_of_re_pos' (by simpa using hα₀_pos)),
      ← Complex.ofReal_inv, inv_div]
  have hseries_lhs :
      (α₀ : ℂ) ^ (-z / 2) * 2 * Complex.exp (((1 - z) / 2) * u) * fieldSteenSeriesLog F z u =
        K * oddZetaSteenSeriesLog F m (-u) := by
    dsimp only [z]
    rw [oddZetaSteenSeriesLog_eq_mul_fieldSteenSeriesLog F m (-u), neg_neg,
      show -(2 * (m : ℂ) + 1) / 2 = -((m : ℂ) + 1 / 2) by ring,
      show ((1 - (2 * (m : ℂ) + 1)) / 2) * u = (m : ℂ) * (-u) by ring, hα_neg]
    dsimp [K]; rw [h2pow]; field_simp [h2d_ne, hpir2_ne, hC_ne]
  have hseries_rhs :
      (α₀ : ℂ) ^ (-(-z) / 2) * 2 * Complex.exp (((1 - (-z)) / 2) * (-u)) *
          fieldSteenSeriesLog F (-z) (-u) =
        K * oddZetaSteenSeriesLog F m u := by
    rw [fieldSteenSeriesLog_neg_eq F z hu, oddZetaSteenSeriesLog_eq_mul_fieldSteenSeriesLog F m u]
    have hα_split : (α₀ : ℂ) ^ (-(-z) / 2) * (α₀ : ℂ) ^ (-z) =
        (α₀ : ℂ) ^ (-((m : ℂ) + 1 / 2)) := by
      rw [← Complex.cpow_add _ _ hα₀_cne]; congr 1; dsimp [z]; ring
    have hexp_split :
        Complex.exp (((1 - (-z)) / 2) * (-u)) * Complex.exp (z * u) =
          Complex.exp ((m : ℂ) * u) := by
      rw [← Complex.exp_add]; congr 1; dsimp [z]; ring
    calc
      (α₀ : ℂ) ^ (-(-z) / 2) * 2 * Complex.exp (((1 - (-z)) / 2) * (-u)) *
          ((α₀ : ℂ) ^ (-z) * Complex.exp (z * u) * fieldSteenSeriesLog F z (-u))
        = ((α₀ : ℂ) ^ (-(-z) / 2) * (α₀ : ℂ) ^ (-z)) * 2 *
            (Complex.exp (((1 - (-z)) / 2) * (-u)) * Complex.exp (z * u)) *
            fieldSteenSeriesLog F z (-u) := by ring
      _ = (α₀ : ℂ) ^ (-((m : ℂ) + 1 / 2)) * 2 * Complex.exp ((m : ℂ) * u) *
            fieldSteenSeriesLog F z (-u) := by rw [hα_split, hexp_split]
      _ = K * ((((absDiscr F : ℝ) / Real.pi ^ Module.finrank ℚ F : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
            (Complex.exp ((m : ℂ) * u) / ((2 : ℂ) ^ (Module.finrank ℚ F - 1) *
              (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ))) *
            fieldSteenSeriesLog F (2 * (m : ℂ) + 1) (-u)) := by
          rw [hα_neg]; dsimp [K, z]; rw [h2pow]; field_simp [h2d_ne, hpir2_ne, hC_ne]
  have homega :
      completedZetaOmega F (2 * (m : ℂ) + 1) *
          (Complex.exp ((m : ℂ) * u) - Complex.exp (-(m : ℂ) * u)) =
        (oddZetaSteenSeriesLog F m u - oddZetaSteenSeriesLog F m (-u)) +
          completedZetaOmega F (2 * (m : ℂ) + 2) *
            (Complex.exp (((m : ℂ) + 1) * u) - Complex.exp (-((m : ℂ) + 1) * u)) := by
    apply mul_left_cancel₀ hK_ne
    rw [guinandIotaLog_apply, guinandIotaLog_apply] at hguinand
    change (α₀ : ℂ) ^ (-z / 2) * 2 * Complex.exp (((1 - z) / 2) * u) * fieldSteenSeriesLog F z u +
        K * completedZetaOmega F z *
          (Complex.exp (((z - 1) / 2) * u) - Complex.exp (((1 - z) / 2) * u)) =
      (α₀ : ℂ) ^ (-(-z) / 2) * 2 * Complex.exp (((1 - (-z)) / 2) * (-u)) *
          fieldSteenSeriesLog F (-z) (-u) +
        K * completedZetaOmega F (-z) *
          (Complex.exp (((-z - 1) / 2) * (-u)) -
            Complex.exp (((1 - (-z)) / 2) * (-u))) at hguinand
    rw [hseries_lhs, hseries_rhs,
      show completedZetaOmega F (-z) = completedZetaOmega F (2 * (m : ℂ) + 2) by
        rw [show -z = 1 - (2 * (m : ℂ) + 2) by dsimp [z]; ring, completedZetaOmega_one_sub],
      show ((z - 1) / 2) * u = (m : ℂ) * u by dsimp [z]; ring,
      show ((1 - z) / 2) * u = -(m : ℂ) * u by dsimp [z]; ring,
      show ((-z - 1) / 2) * (-u) = ((m : ℂ) + 1) * u by dsimp [z]; ring,
      show ((1 - (-z)) / 2) * (-u) = -((m : ℂ) + 1) * u by dsimp [z]; ring] at hguinand
    change K * oddZetaSteenSeriesLog F m (-u) +
        K * completedZetaOmega F (2 * (m : ℂ) + 1) *
          (Complex.exp ((m : ℂ) * u) - Complex.exp (-(m : ℂ) * u)) =
      K * oddZetaSteenSeriesLog F m u +
        K * completedZetaOmega F (2 * (m : ℂ) + 2) *
          (Complex.exp (((m : ℂ) + 1) * u) - Complex.exp (-((m : ℂ) + 1) * u)) at hguinand
    linear_combination hguinand
  let β : ℝ := (absDiscr F : ℝ) / ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)
  have hβ_pos : 0 < β :=
    div_pos hD_pos (mul_pos (pow_pos (by norm_num) _) (pow_pos Real.pi_pos _))
  have hβ_cne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
  have hm_half_re : 0 < ((m : ℂ) + 1 / 2).re := by simp; linarith
  have h2m_one_re : 0 < (2 * (m : ℂ) + 1).re := by simp; linarith
  have hβ_cpow_ne : (β : ℂ) ^ ((m : ℂ) + 1 / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hβ_cne]; exact Complex.exp_ne_zero _
  let P : ℂ := (β : ℂ) ^ ((m : ℂ) + 1 / 2) *
    Complex.Gamma ((m : ℂ) + 1 / 2) ^ nrRealPlaces F *
    Complex.Gamma (2 * (m : ℂ) + 1) ^ nrComplexPlaces F
  have hP_ne : P ≠ 0 := mul_ne_zero
    (mul_ne_zero hβ_cpow_ne (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos hm_half_re)))
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h2m_one_re))
  have hΩ1 : completedZetaOmega F (2 * (m : ℂ) + 1) = P * dedekindZetaC F (2 * (m : ℂ) + 1) := by
    rw [completedZetaOmega_eq_of_one_lt_re F (by simp; linarith),
      show (2 * (m : ℂ) + 1) / 2 = (m : ℂ) + 1 / 2 by ring]
  have hΩ2 : completedZetaOmega F (2 * (m : ℂ) + 2) =
      ((β : ℂ) ^ ((m : ℂ) + 1) * Complex.Gamma ((m : ℂ) + 1) ^ nrRealPlaces F *
        Complex.Gamma (2 * (m : ℂ) + 2) ^ nrComplexPlaces F) *
        dedekindZetaC F (2 * (m : ℂ) + 2) := by
    rw [completedZetaOmega_eq_of_one_lt_re F (by simp; linarith),
      show (2 * (m : ℂ) + 2) / 2 = (m : ℂ) + 1 by ring]
  have h_beta_inv : (β : ℂ) ^ ((m : ℂ) + 1 / 2) *
      (((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
        (absDiscr F : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) = 1 := by
    have hinv_eq : (((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
        (absDiscr F : ℝ) : ℝ) : ℂ) = (β : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv, inv_div]
    rw [hinv_eq, Complex.inv_cpow _ _ (arg_ne_pi_of_re_pos' (by simpa using hβ_pos)),
      mul_inv_cancel₀ hβ_cpow_ne]
  have h_beta_sqrt :
      (β : ℂ) ^ ((m : ℂ) + 1 / 2) * (Real.sqrt β : ℂ) = (β : ℂ) ^ ((m : ℂ) + 1) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hβ_pos.le, ← Complex.cpow_add _ _ hβ_cne]
    congr 1; push_cast; ring
  have h_gamma_half :
      Complex.Gamma ((m : ℂ) + 1 / 2) * ((Nat.factorial (m - 1) : ℂ) /
        ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
          (Nat.factorial (2 * m - 1) : ℂ))) = 1 := by
    have hdup := Complex.Gamma_mul_Gamma_add_half (m : ℂ)
    have hm1 : Complex.Gamma (m : ℂ) = (Nat.factorial (m - 1) : ℂ) := by
      have hcast : (m : ℂ) = ((m - 1 : ℕ) : ℂ) + 1 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hm]
      rw [hcast, Complex.Gamma_nat_eq_factorial]
    have hm2 : Complex.Gamma (2 * (m : ℂ)) = (Nat.factorial (2 * m - 1) : ℂ) := by
      have hcast : 2 * (m : ℂ) = ((2 * m - 1 : ℕ) : ℂ) + 1 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]; push_cast; ring
      rw [hcast, Complex.Gamma_nat_eq_factorial]
    rw [hm1, hm2] at hdup
    have h2 : (Nat.factorial (2 * m - 1) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : (2 : ℂ) ^ (1 - 2 * (m : ℂ)) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
    have h4 : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    calc
      Complex.Gamma ((m : ℂ) + 1 / 2) * ((Nat.factorial (m - 1) : ℂ) /
          ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
            (Nat.factorial (2 * m - 1) : ℂ)))
        = (Complex.Gamma ((m : ℂ) + 1 / 2) * (Nat.factorial (m - 1) : ℂ)) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ)) := by ring
      _ = ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
            (Nat.factorial (2 * m - 1) : ℂ)) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ)) := by
          congr 1; rw [mul_comm, hdup]; ring
      _ = 1 := div_self (mul_ne_zero (mul_ne_zero h3 h4) h2)
  have h_gamma_half_succ :
      Complex.Gamma ((m : ℂ) + 1 / 2) *
          ((Nat.factorial m : ℂ) * (Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ))) =
        Complex.Gamma ((m : ℂ) + 1) := by
    rw [Complex.Gamma_nat_eq_factorial]
    calc
      Complex.Gamma ((m : ℂ) + 1 / 2) *
          ((Nat.factorial m : ℂ) * (Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ)))
        = (Nat.factorial m : ℂ) * (Complex.Gamma ((m : ℂ) + 1 / 2) *
            ((Nat.factorial (m - 1) : ℂ) /
              ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
                (Nat.factorial (2 * m - 1) : ℂ)))) := by ring
      _ = (Nat.factorial m : ℂ) := by rw [h_gamma_half, mul_one]
  have h_gamma_odd_inv :
      Complex.Gamma (2 * (m : ℂ) + 1) * (1 / (Nat.factorial (2 * m) : ℂ)) = 1 := by
    have hcast : 2 * (m : ℂ) + 1 = ((2 * m : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [hcast, Complex.Gamma_nat_eq_factorial]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have h_gamma_odd_succ :
      Complex.Gamma (2 * (m : ℂ) + 1) * (2 * (m : ℂ) + 1) = Complex.Gamma (2 * (m : ℂ) + 2) := by
    have h := Complex.Gamma_add_one (2 * (m : ℂ) + 1) (fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this; linarith)
    rw [show 2 * (m : ℂ) + 2 = (2 * (m : ℂ) + 1) + 1 by ring, h, mul_comm]
  let c₁ : ℂ :=
    (((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^
        ((m : ℂ) + 1 / 2) *
      (((Nat.factorial (m - 1) : ℂ) /
          ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
            (Nat.factorial (2 * m - 1) : ℂ))) ^ nrRealPlaces F) *
      ((1 / (Nat.factorial (2 * m) : ℂ)) ^ nrComplexPlaces F)
  let c₂ : ℂ :=
    (Real.sqrt ((absDiscr F : ℝ) /
        ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ) *
      ((((Nat.factorial m : ℂ) * (Nat.factorial (m - 1) : ℂ) /
          ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
            (Nat.factorial (2 * m - 1) : ℂ))) ^ nrRealPlaces F)) *
      ((2 * (m : ℂ) + 1) ^ nrComplexPlaces F)
  have hPc1 : P * c₁ = 1 := by
    calc
      P * c₁
        = ((β : ℂ) ^ ((m : ℂ) + 1 / 2) *
            (((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
              (absDiscr F : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2)) *
          ((Complex.Gamma ((m : ℂ) + 1 / 2) * ((Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ)))) ^ nrRealPlaces F) *
          ((Complex.Gamma (2 * (m : ℂ) + 1) *
            (1 / (Nat.factorial (2 * m) : ℂ))) ^ nrComplexPlaces F) := by
          simp only [P, c₁, mul_pow]; ring
      _ = 1 := by
          rw [h_beta_inv, h_gamma_half, h_gamma_odd_inv, one_pow, one_pow, mul_one, mul_one]
  have hPc2 : P * (c₂ * dedekindZetaC F (2 * (m : ℂ) + 2)) =
      completedZetaOmega F (2 * (m : ℂ) + 2) := by
    rw [hΩ2]
    calc
      P * (c₂ * dedekindZetaC F (2 * (m : ℂ) + 2))
        = (((β : ℂ) ^ ((m : ℂ) + 1 / 2) * (Real.sqrt β : ℂ)) *
            ((Complex.Gamma ((m : ℂ) + 1 / 2) *
              ((Nat.factorial m : ℂ) * (Nat.factorial (m - 1) : ℂ) /
                ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
                  (Nat.factorial (2 * m - 1) : ℂ)))) ^ nrRealPlaces F) *
            ((Complex.Gamma (2 * (m : ℂ) + 1) *
              (2 * (m : ℂ) + 1)) ^ nrComplexPlaces F)) *
            dedekindZetaC F (2 * (m : ℂ) + 2) := by
          simp only [P, c₂, β, mul_pow]; ring
      _ = ((β : ℂ) ^ ((m : ℂ) + 1) * Complex.Gamma ((m : ℂ) + 1) ^ nrRealPlaces F *
            Complex.Gamma (2 * (m : ℂ) + 2) ^ nrComplexPlaces F) *
            dedekindZetaC F (2 * (m : ℂ) + 2) := by
          rw [h_beta_sqrt, h_gamma_half_succ, h_gamma_odd_succ]
  apply mul_left_cancel₀ hP_ne
  change P * (dedekindZetaC F (2 * (m : ℂ) + 1) *
      (Complex.exp ((m : ℂ) * u) - Complex.exp (-(m : ℂ) * u))) =
    P * (c₁ * (oddZetaSteenSeriesLog F m u - oddZetaSteenSeriesLog F m (-u)) +
      c₂ * dedekindZetaC F (2 * (m : ℂ) + 2) *
        (Complex.exp (((m : ℂ) + 1) * u) - Complex.exp (-((m : ℂ) + 1) * u)))
  calc
    P * (dedekindZetaC F (2 * (m : ℂ) + 1) *
        (Complex.exp ((m : ℂ) * u) - Complex.exp (-(m : ℂ) * u)))
      = completedZetaOmega F (2 * (m : ℂ) + 1) *
          (Complex.exp ((m : ℂ) * u) - Complex.exp (-(m : ℂ) * u)) := by rw [← mul_assoc, hΩ1]
    _ = (oddZetaSteenSeriesLog F m u - oddZetaSteenSeriesLog F m (-u)) +
          completedZetaOmega F (2 * (m : ℂ) + 2) *
            (Complex.exp (((m : ℂ) + 1) * u) - Complex.exp (-((m : ℂ) + 1) * u)) := homega
    _ = (P * c₁) * (oddZetaSteenSeriesLog F m u - oddZetaSteenSeriesLog F m (-u)) +
          (P * (c₂ * dedekindZetaC F (2 * (m : ℂ) + 2))) *
            (Complex.exp (((m : ℂ) + 1) * u) - Complex.exp (-((m : ℂ) + 1) * u)) := by
        rw [hPc1, one_mul, hPc2]
    _ = P * (c₁ * (oddZetaSteenSeriesLog F m u - oddZetaSteenSeriesLog F m (-u)) +
          c₂ * dedekindZetaC F (2 * (m : ℂ) + 2) *
            (Complex.exp (((m : ℂ) + 1) * u) - Complex.exp (-((m : ℂ) + 1) * u))) := by ring

/-- **Theorem 2.9 (Principal branch)**: for $m \ge 1$ and
$\mathrm{Re}(x) > 0$, explicit series relation expressing $\zeta_{\mathbb{F}}(2m + 1)$ via
$K_{\mathbb{F}, m}(x) - K_{\mathbb{F}, m}(x^{-1})$ and $\zeta_{\mathbb{F}}(2m + 2)$. -/
theorem dedekindZetaC_two_mul_add_one_eq (m : ℕ) (hm : 1 ≤ m) {x : ℂ} (hx : 0 < x.re) :
    dedekindZetaC F (2 * (m : ℂ) + 1) * (x ^ m - x⁻¹ ^ m) =
      ((((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
          (absDiscr F : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
        (((Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ))) ^ nrRealPlaces F) *
        ((1 / (Nat.factorial (2 * m) : ℂ)) ^ nrComplexPlaces F) *
        (oddZetaSteenSeries F m x - oddZetaSteenSeries F m x⁻¹)) +
      ((Real.sqrt ((absDiscr F : ℝ) /
          ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)) : ℂ) *
        ((((Nat.factorial m : ℂ) * (Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ))) ^ nrRealPlaces F)) *
        ((2 * (m : ℂ) + 1) ^ nrComplexPlaces F) *
        dedekindZetaC F (2 * (m : ℂ) + 2) *
        (x ^ (m + 1) - x⁻¹ ^ (m + 1))) := by
  have hx0 := ne_zero_of_re_pos' hx
  have hlog_inv : Complex.log x⁻¹ = -Complex.log x := Complex.log_inv x (arg_ne_pi_of_re_pos' hx)
  rw [oddZetaSteenSeries_eq_oddZetaSteenSeriesLog F m hx,
    oddZetaSteenSeries_eq_oddZetaSteenSeriesLog F m (inv_re_pos' hx), hlog_inv]
  have h := dedekindZetaC_two_mul_add_one_eq_log F m hm (abs_im_log_lt_half_pi_d' F hx)
  have hexp_pos (k : ℕ) : Complex.exp ((k : ℂ) * Complex.log x) = x ^ k := by
    rw [Complex.exp_nat_mul, Complex.exp_log hx0]
  have hexp_neg (k : ℕ) : Complex.exp (-(k : ℂ) * Complex.log x) = x⁻¹ ^ k := by
    rw [show -(k : ℂ) * Complex.log x = (k : ℂ) * Complex.log x⁻¹ by rw [hlog_inv]; ring,
      Complex.exp_nat_mul, Complex.exp_log (inv_ne_zero hx0)]
  have hexp_m1 := hexp_pos (m + 1)
  have hexp_m1_neg := hexp_neg (m + 1)
  push_cast at hexp_m1 hexp_m1_neg
  rwa [hexp_pos m, hexp_neg m, hexp_m1, hexp_m1_neg] at h

/-- **Remark 4 (Universal cover)**: if `Complex.exp u` is a primitive $2(m + 1)$-th root of unity
with $|\mathrm{Im}(u)| < \pi d / 2$, the $\zeta_{\mathbb{F}}(2m + 2)$ term vanishes. -/
theorem dedekindZetaC_two_mul_add_one_eq_log_of_root (m : ℕ) (hm : 1 ≤ m) {u : ℂ}
    (hu : |u.im| < Real.pi * (Module.finrank ℚ F : ℝ) / 2)
    (hroot : IsPrimitiveRoot (Complex.exp u) (2 * (m + 1))) :
    dedekindZetaC F (2 * (m : ℂ) + 1) * (Complex.exp ((m : ℂ) * u) - Complex.exp (-(m : ℂ) * u)) =
      ((((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
          (absDiscr F : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
        (((Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ))) ^ nrRealPlaces F) *
        ((1 / (Nat.factorial (2 * m) : ℂ)) ^ nrComplexPlaces F) *
        (oddZetaSteenSeriesLog F m u - oddZetaSteenSeriesLog F m (-u))) := by
  have h := dedekindZetaC_two_mul_add_one_eq_log F m hm hu
  have hpow : Complex.exp (2 * ((m : ℂ) + 1) * u) = 1 := by
    have h1 := hroot.pow_eq_one
    rw [← Complex.exp_nat_mul] at h1
    simpa [Nat.cast_mul, Nat.cast_add] using h1
  have hvanish :
      Complex.exp (((m : ℂ) + 1) * u) - Complex.exp (-((m : ℂ) + 1) * u) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (Complex.exp_ne_zero (((m : ℂ) + 1) * u))
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show ((m : ℂ) + 1) * u + ((m : ℂ) + 1) * u = 2 * ((m : ℂ) + 1) * u by ring,
      show ((m : ℂ) + 1) * u + -((m : ℂ) + 1) * u = 0 by ring, hpow, Complex.exp_zero, sub_self]
  rwa [hvanish, mul_zero, add_zero] at h

/-- **Remark 4 (Principal branch)**: if $x$ is a primitive $2(m + 1)$-th root of unity with
$\mathrm{Re}(x) > 0$, the $\zeta_{\mathbb{F}}(2m + 2)$ term vanishes. -/
theorem dedekindZetaC_two_mul_add_one_eq_of_root (m : ℕ) (hm : 1 ≤ m) {x : ℂ} (hx : 0 < x.re)
    (hroot : IsPrimitiveRoot x (2 * (m + 1))) :
    dedekindZetaC F (2 * (m : ℂ) + 1) * (x ^ m - x⁻¹ ^ m) =
      ((((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
          (absDiscr F : ℝ) : ℝ) : ℂ) ^ ((m : ℂ) + 1 / 2) *
        (((Nat.factorial (m - 1) : ℂ) /
            ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
              (Nat.factorial (2 * m - 1) : ℂ))) ^ nrRealPlaces F) *
        ((1 / (Nat.factorial (2 * m) : ℂ)) ^ nrComplexPlaces F) *
        (oddZetaSteenSeries F m x - oddZetaSteenSeries F m x⁻¹)) := by
  have h := dedekindZetaC_two_mul_add_one_eq F m hm hx
  have hx0 := ne_zero_of_re_pos' hx
  have hvanish : x ^ (m + 1) - x⁻¹ ^ (m + 1) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero (m + 1) hx0)
    rw [mul_sub, ← pow_add, show m + 1 + (m + 1) = 2 * (m + 1) by omega, hroot.pow_eq_one,
      ← mul_pow, mul_inv_cancel₀ hx0, one_pow, sub_self]
  rwa [hvanish, mul_zero, add_zero] at h

/-- $e^{i\pi / (m + 1)}$ is a primitive $2(m + 1)$-th root of unity. -/
theorem isPrimitiveRoot_exp_pi_div_succ (m : ℕ) :
    IsPrimitiveRoot (Complex.exp (Real.pi * Complex.I / (m + 1 : ℂ))) (2 * (m + 1)) := by
  have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : m + 1 ≠ 0)
  have h := Complex.isPrimitiveRoot_exp (2 * (m + 1)) (by omega)
  rwa [show 2 * (Real.pi : ℂ) * Complex.I / ((2 * (m + 1) : ℕ) : ℂ) =
    Real.pi * Complex.I / (m + 1 : ℂ) by push_cast; field_simp [hm1]] at h

/-- For $m \ge 2$, $\mathrm{Re}(e^{i\pi / (m + 1)}) > 0$. -/
theorem exp_pi_div_succ_re_pos {m : ℕ} (hm : 2 ≤ m) :
    0 < (Complex.exp (Real.pi * Complex.I / (m + 1 : ℂ))).re := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ m + 1)
  rw [show (Real.pi : ℂ) * Complex.I / (m + 1 : ℂ) =
      ((Real.pi / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]
  apply Real.cos_pos_of_mem_Ioo
  refine ⟨?_, ?_⟩
  · have : 0 < Real.pi / ((m : ℝ) + 1) := div_pos Real.pi_pos (by linarith)
    linarith [Real.pi_pos]
  · calc Real.pi / ((m : ℝ) + 1) ≤ Real.pi / 3 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm3
      _ < Real.pi / 2 := by linarith [Real.pi_pos]

/-- **Remark 4 (Explicit formula for $\zeta_{\mathbb{F}}(5)$)**: specializing Theorem 2.9 to
$m = 2$ and $x = e^{i\pi / 3}$. -/
theorem dedekindZetaC_five_eq :
    dedekindZetaC F 5 =
      (1 / (Complex.I * (Real.sqrt 3 : ℂ))) *
        ((((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
            (absDiscr F : ℝ) : ℝ) : ℂ) ^ (5 / 2 : ℂ)) *
        ((4 / (3 * (Real.sqrt Real.pi : ℂ))) ^ nrRealPlaces F) *
        ((1 / (24 : ℂ)) ^ nrComplexPlaces F) *
        (oddZetaSteenSeries F 2 (Complex.exp (Complex.I * Real.pi / 3)) -
          oddZetaSteenSeries F 2 (Complex.exp (-(Complex.I * Real.pi / 3)))) := by
  have hx_val : Complex.exp (Complex.I * Real.pi / 3) =
      (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
    rw [show Complex.I * Real.pi / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hx_inv : (Complex.exp (Complex.I * Real.pi / 3))⁻¹ =
      Complex.exp (-(Complex.I * Real.pi / 3)) := (Complex.exp_neg _).symm
  have hx_inv_val : Complex.exp (-(Complex.I * Real.pi / 3)) =
      (1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
    rw [show -(Complex.I * Real.pi / 3) =
        ((-(Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have hx_re : 0 < (Complex.exp (Complex.I * Real.pi / 3)).re := by
    rw [hx_val]; simp
  have hroot : IsPrimitiveRoot (Complex.exp (Complex.I * Real.pi / 3)) (2 * (2 + 1)) := by
    have h := isPrimitiveRoot_exp_pi_div_succ 2
    rwa [show (Real.pi : ℂ) * Complex.I / ((2 : ℕ) + 1 : ℂ) =
      Complex.I * Real.pi / 3 by norm_num; ring] at h
  have h := dedekindZetaC_two_mul_add_one_eq_of_root F 2 (by norm_num) hx_re hroot
  have hdiff : Complex.exp (Complex.I * Real.pi / 3) ^ 2 -
      (Complex.exp (Complex.I * Real.pi / 3))⁻¹ ^ 2 = Complex.I * (Real.sqrt 3 : ℂ) := by
    rw [hx_inv, hx_val, hx_inv_val]; ring
  have hpow2 : (2 : ℂ) ^ (1 - 2 * ((2 : ℕ) : ℂ)) = (1 / 8 : ℂ) := by
    rw [show (1 - 2 * ((2 : ℕ) : ℂ)) = -((3 : ℕ) : ℂ) by norm_num,
      Complex.cpow_neg, Complex.cpow_natCast]
    norm_num
  have hsqrtpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hr1 : (Nat.factorial (2 - 1) : ℂ) /
      ((2 : ℂ) ^ (1 - 2 * ((2 : ℕ) : ℂ)) * (Real.sqrt Real.pi : ℂ) *
        (Nat.factorial (2 * 2 - 1) : ℂ)) =
      4 / (3 * (Real.sqrt Real.pi : ℂ)) := by
    rw [hpow2]; norm_num [Nat.factorial]; field_simp [hsqrtpi]; norm_num
  have hr2 : (1 : ℂ) / (Nat.factorial (2 * 2) : ℂ) = (1 / 24 : ℂ) := by
    norm_num [Nat.factorial]
  have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hisqrt3_ne : Complex.I * (Real.sqrt 3 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hsqrt3_ne
  rw [show 2 * ((2 : ℕ) : ℂ) + 1 = 5 by norm_num,
    show ((2 : ℕ) : ℂ) + 1 / 2 = (5 / 2 : ℂ) by norm_num,
    hdiff, hr1, hr2, hx_inv] at h
  calc
    dedekindZetaC F 5
      = (1 / (Complex.I * (Real.sqrt 3 : ℂ))) *
          (dedekindZetaC F 5 * (Complex.I * (Real.sqrt 3 : ℂ))) := by
        field_simp [hisqrt3_ne]
    _ = (1 / (Complex.I * (Real.sqrt 3 : ℂ))) *
          ((((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F /
              (absDiscr F : ℝ) : ℝ) : ℂ) ^ (5 / 2 : ℂ)) *
          ((4 / (3 * (Real.sqrt Real.pi : ℂ))) ^ nrRealPlaces F) *
          ((1 / (24 : ℂ)) ^ nrComplexPlaces F) *
          (oddZetaSteenSeries F 2 (Complex.exp (Complex.I * Real.pi / 3)) -
            oddZetaSteenSeries F 2 (Complex.exp (-(Complex.I * Real.pi / 3)))) := by
        rw [h]; ring

end Theorem29

/-! ### Part 3: Non-Degenerate Witnesses ($\mathbb{Q}$, $\mathbb{Q}(i)$, $\mathbb{Q}(\zeta_5)$) -/

section Witnesses

/-- Degree $[\mathbb{Q}(\zeta_4) : \mathbb{Q}] = 2$ for `CyclotomicField 4 ℚ`. -/
theorem finrank_cyclotomicField_four : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have h := @IsCyclotomicExtension.finrank 4 _ ℚ (CyclotomicField 4 ℚ) _ _ _ _
    (CyclotomicField.isCyclotomicExtension 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  rw [h]; decide

/-- Real-place count $r_1(\mathbb{Q}(\zeta_4)) = 0$. -/
theorem nrRealPlaces_cyclotomicField_four : nrRealPlaces (CyclotomicField 4 ℚ) = 0 :=
  @IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero 4 _ (CyclotomicField 4 ℚ) _ _
    (CyclotomicField.isCyclotomicExtension 4 ℚ) (by norm_num)

/-- Complex-place count $r_2(\mathbb{Q}(\zeta_4)) = 1$. -/
theorem nrComplexPlaces_cyclotomicField_four : nrComplexPlaces (CyclotomicField 4 ℚ) = 1 := by
  have h := @IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4 _
    (CyclotomicField 4 ℚ) _ _ (CyclotomicField.isCyclotomicExtension 4 ℚ)
  rw [h]; decide

/-- Degree $[\mathbb{Q}(\zeta_5) : \mathbb{Q}] = 4$ for `CyclotomicField 5 ℚ`. -/
theorem finrank_cyclotomicField_five : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 := by
  have h := @IsCyclotomicExtension.finrank 5 _ ℚ (CyclotomicField 5 ℚ) _ _ _ _
    (CyclotomicField.isCyclotomicExtension 5 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num))
  rw [h]; decide

/-- Real-place count $r_1(\mathbb{Q}(\zeta_5)) = 0$. -/
theorem nrRealPlaces_cyclotomicField_five : nrRealPlaces (CyclotomicField 5 ℚ) = 0 :=
  @IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero 5 _ (CyclotomicField 5 ℚ) _ _
    (CyclotomicField.isCyclotomicExtension 5 ℚ) (by norm_num)

/-- Complex-place count $r_2(\mathbb{Q}(\zeta_5)) = 2$. -/
theorem nrComplexPlaces_cyclotomicField_five : nrComplexPlaces (CyclotomicField 5 ℚ) = 2 := by
  have h := @IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 5 _
    (CyclotomicField 5 ℚ) _ _ (CyclotomicField.isCyclotomicExtension 5 ℚ)
  rw [h]; decide

/-- Witness for Theorem 2.8 on $\mathbb{Q}$ (`riemannZeta 2`). -/
theorem witness_thm28_rat {x : ℂ} (hx : 0 < x.re) :
    riemannZeta 2 * (x - x⁻¹) =
      zetaTwoSeries ℚ x - zetaTwoSeries ℚ x⁻¹ + Real.pi * Complex.log x := by
  have h := dedekindZetaC_two_mul_sub_inv ℚ hx
  rw [dedekindZetaC_rat_eq_riemannZeta (by norm_num), Module.finrank_self ℚ, absDiscr_rat,
    laurentLeadZero_rat] at h
  push_cast at h
  linear_combination h

/-- Witness for Theorem 2.9 on $\mathbb{Q}$ (`riemannZeta (2 * m + 1)`). -/
theorem witness_thm29_rat (m : ℕ) (hm : 1 ≤ m) {x : ℂ} (hx : 0 < x.re) :
    riemannZeta (2 * (m : ℂ) + 1) * (x ^ m - x⁻¹ ^ m) =
      ((Real.pi : ℂ) ^ ((m : ℂ) + 1 / 2) *
        ((Nat.factorial (m - 1) : ℂ) /
          ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
            (Nat.factorial (2 * m - 1) : ℂ))) *
        (oddZetaSteenSeries ℚ m x - oddZetaSteenSeries ℚ m x⁻¹)) +
      ((Real.sqrt (1 / Real.pi) : ℂ) *
        ((Nat.factorial m : ℂ) * (Nat.factorial (m - 1) : ℂ) /
          ((2 : ℂ) ^ (1 - 2 * (m : ℂ)) * (Real.sqrt Real.pi : ℂ) *
            (Nat.factorial (2 * m - 1) : ℂ))) *
        riemannZeta (2 * (m : ℂ) + 2) *
        (x ^ (m + 1) - x⁻¹ ^ (m + 1))) := by
  have h1 : 2 * (m : ℂ) + 1 ≠ 1 := fun e ↦ by
    have := congrArg Complex.re e; simp at this
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have h2 : 2 * (m : ℂ) + 2 ≠ 1 := fun e ↦ by
    have := congrArg Complex.re e; simp at this
    have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm; linarith
  have h := dedekindZetaC_two_mul_add_one_eq ℚ m hm hx
  rw [dedekindZetaC_rat_eq_riemannZeta h1, dedekindZetaC_rat_eq_riemannZeta h2,
    Module.finrank_self ℚ, absDiscr_rat,
    nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ),
    nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)] at h
  simpa using h

/-- Witness for Theorem 2.8 on $\mathbb{Q}(\zeta_4) \simeq \mathbb{Q}(i)$ ($d = 2$). -/
theorem witness_thm28_cyclotomic4 {x : ℂ} (hx : 0 < x.re) :
    dedekindZetaC (CyclotomicField 4 ℚ) 2 * (x - x⁻¹) =
      zetaTwoSeries (CyclotomicField 4 ℚ) x - zetaTwoSeries (CyclotomicField 4 ℚ) x⁻¹ -
        ((2 * Real.pi : ℂ) ^ 2 * (laurentLeadZero (CyclotomicField 4 ℚ) : ℂ) /
          (absDiscr (CyclotomicField 4 ℚ) : ℂ)) * Complex.log x := by
  simpa [finrank_cyclotomicField_four] using
    dedekindZetaC_two_mul_sub_inv (CyclotomicField 4 ℚ) hx

/-- Witness for Theorem 2.9 on $\mathbb{Q}(\zeta_4)$ ($d = 2$, $r_1 = 0$, $r_2 = 1$). -/
theorem witness_thm29_cyclotomic4 (m : ℕ) (hm : 1 ≤ m) {x : ℂ} (hx : 0 < x.re) :
    dedekindZetaC (CyclotomicField 4 ℚ) (2 * (m : ℂ) + 1) * (x ^ m - x⁻¹ ^ m) =
      ((((4 : ℝ) * Real.pi ^ 2 / (absDiscr (CyclotomicField 4 ℚ) : ℝ) : ℝ) : ℂ) ^
          ((m : ℂ) + 1 / 2) *
        (1 / (Nat.factorial (2 * m) : ℂ)) *
        (oddZetaSteenSeries (CyclotomicField 4 ℚ) m x -
          oddZetaSteenSeries (CyclotomicField 4 ℚ) m x⁻¹)) +
      ((Real.sqrt ((absDiscr (CyclotomicField 4 ℚ) : ℝ) / ((4 : ℝ) * Real.pi ^ 2)) : ℂ) *
        (2 * (m : ℂ) + 1) *
        dedekindZetaC (CyclotomicField 4 ℚ) (2 * (m : ℂ) + 2) *
        (x ^ (m + 1) - x⁻¹ ^ (m + 1))) := by
  have h := dedekindZetaC_two_mul_add_one_eq (CyclotomicField 4 ℚ) m hm hx
  simpa only [finrank_cyclotomicField_four, nrRealPlaces_cyclotomicField_four,
    nrComplexPlaces_cyclotomicField_four, pow_zero, pow_one, mul_one, one_mul] using h

/-- Witness for Theorem 2.8 on $\mathbb{Q}(\zeta_5)$ ($d = 4$). -/
theorem witness_thm28_cyclotomic5 {x : ℂ} (hx : 0 < x.re) :
    dedekindZetaC (CyclotomicField 5 ℚ) 2 * (x - x⁻¹) =
      zetaTwoSeries (CyclotomicField 5 ℚ) x - zetaTwoSeries (CyclotomicField 5 ℚ) x⁻¹ -
        ((2 * Real.pi : ℂ) ^ 4 * (laurentLeadZero (CyclotomicField 5 ℚ) : ℂ) /
          (absDiscr (CyclotomicField 5 ℚ) : ℂ)) * Complex.log x := by
  simpa [finrank_cyclotomicField_five] using
    dedekindZetaC_two_mul_sub_inv (CyclotomicField 5 ℚ) hx

/-- Witness for Theorem 2.9 on $\mathbb{Q}(\zeta_5)$ ($d = 4$, $r_1 = 0$, $r_2 = 2$). -/
theorem witness_thm29_cyclotomic5 (m : ℕ) (hm : 1 ≤ m) {x : ℂ} (hx : 0 < x.re) :
    dedekindZetaC (CyclotomicField 5 ℚ) (2 * (m : ℂ) + 1) * (x ^ m - x⁻¹ ^ m) =
      ((((4 : ℝ) ^ 2 * Real.pi ^ 4 / (absDiscr (CyclotomicField 5 ℚ) : ℝ) : ℝ) : ℂ) ^
          ((m : ℂ) + 1 / 2) *
        ((1 / (Nat.factorial (2 * m) : ℂ)) ^ 2) *
        (oddZetaSteenSeries (CyclotomicField 5 ℚ) m x -
          oddZetaSteenSeries (CyclotomicField 5 ℚ) m x⁻¹)) +
      ((Real.sqrt ((absDiscr (CyclotomicField 5 ℚ) : ℝ) / ((4 : ℝ) ^ 2 * Real.pi ^ 4)) : ℂ) *
        ((2 * (m : ℂ) + 1) ^ 2) *
        dedekindZetaC (CyclotomicField 5 ℚ) (2 * (m : ℂ) + 2) *
        (x ^ (m + 1) - x⁻¹ ^ (m + 1))) := by
  have h := dedekindZetaC_two_mul_add_one_eq (CyclotomicField 5 ℚ) m hm hx
  simpa only [finrank_cyclotomicField_five, nrRealPlaces_cyclotomicField_five,
    nrComplexPlaces_cyclotomicField_five, pow_zero, mul_one] using h

end Witnesses

end Papers.arxiv_2608_07094
