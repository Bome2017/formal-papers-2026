module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Wang, "Morrey's Derivation of
   Hydrodynamics from Statistical Mechanics: A Modern Exposition", arXiv:2608.10612,
   https://arxiv.org/abs/2608.10612. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Positive Part and 1D Beta-Gamma Integral Helpers

Positive part `posPart` and one-dimensional Beta-Gamma integrability and evaluation lemmas
on `Set.Ioo 0 1` proved directly from `Complex.betaIntegral`, separated from spherical Haar
disintegration for lightweight module compilation.

## Main declarations

* `Papers.«arxiv-2608.10612».posPart`: positive part `max y 0` and algebraic scaling lemmas.
* `Papers.«arxiv-2608.10612».integrableOn_Ioo_rpow_mul_one_sub_rpow`,
  `Papers.«arxiv-2608.10612».integral_Ioo_rpow_mul_one_sub_rpow_eq_gamma`:
  integrability and Beta-Gamma value of `u^(d/2 - 1) * (1 - u)^p` on `(0, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2608.10612`, Section 5.3 `(5.14)`–`(5.16)`,
  lines 1246–1301).
-/

public section

noncomputable section

open MeasureTheory Real Set

namespace Papers.arxiv_2608_10612

/-- Positive part `max y 0` used for velocity-space energy cutoffs. -/
@[expose] def posPart (y : ℝ) : ℝ := max y 0

theorem posPart_def (y : ℝ) : posPart y = max y 0 := rfl
theorem posPart_nonneg (y : ℝ) : 0 ≤ posPart y := le_max_right y 0
theorem posPart_of_nonneg {y : ℝ} (hy : 0 ≤ y) : posPart y = y := max_eq_left hy
theorem posPart_of_nonpos {y : ℝ} (hy : y ≤ 0) : posPart y = 0 := max_eq_right hy

theorem posPart_eq_ite (y : ℝ) : posPart y = y * (if 0 ≤ y then 1 else 0) := by
  by_cases hy : 0 ≤ y <;> simp [posPart_def, hy, le_of_not_ge]

theorem posPart_mul_nonneg {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : posPart (a * y) = a * posPart y := by
  rw [posPart_def, posPart_def, mul_max_of_nonneg _ _ ha, mul_zero]

theorem posPart_sub_nonneg_of_le {a : ℝ} (ha : 0 ≤ a) (R : ℝ) :
    posPart (R - a) = posPart (posPart R - a) := by
  by_cases hR : 0 ≤ R
  · rw [posPart_of_nonneg hR]
  · have hR' := le_of_not_ge hR
    rw [posPart_of_nonpos hR', posPart_of_nonpos (by linarith), posPart_of_nonpos (by linarith)]

private lemma complex_betaIntegrand_eq_ofReal {a b : ℝ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
      ((x ^ (a - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
  have ha : ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hb : ((b : ℂ) - 1) = ((b - 1 : ℝ) : ℂ) := by push_cast; rfl
  have h1 : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
  rw [ha, hb, h1, ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow (sub_nonneg.mpr hx1),
    ← Complex.ofReal_mul]

/-- Integrability of `u ↦ u^(d/2 - 1) * (1 - u)^p` on `Set.Ioo 0 1` for `d ≥ 1` and `p > -1`. -/
theorem integrableOn_Ioo_rpow_mul_one_sub_rpow {d : ℕ} [NeZero d] {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun u : ℝ ↦ u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ p) (Set.Ioo 0 1) := by
  have hd : 0 < (d : ℝ) / 2 := by
    have : 0 < d := NeZero.pos d
    positivity
  have hc_int : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ ((((d : ℝ) / 2 : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((p + 1 : ℝ) : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using hd) (by simpa using show 0 < p + 1 by linarith)
  have hIoc : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ ((((d : ℝ) / 2 : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((p + 1 : ℝ) : ℂ) - 1)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hc_int
  have hre : IntegrableOn
      (fun x : ℝ ↦ Complex.reCLM ((x : ℂ) ^ ((((d : ℝ) / 2 : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((p + 1 : ℝ) : ℂ) - 1))) (Set.Ioo 0 1) :=
    Complex.reCLM.integrable_comp (hIoc.mono_set Ioo_subset_Ioc_self)
  refine hre.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  dsimp only
  rw [complex_betaIntegrand_eq_ofReal hx.1.le hx.2.le, Complex.reCLM_apply, Complex.ofReal_re,
    add_sub_cancel_right]

/-- Evaluation `∫_{0}^{1} u^(d/2 - 1) (1 - u)^p du = Γ(d/2) Γ(p + 1) / Γ(d/2 + p + 1)`
for `d ≥ 1` and `p > -1`. -/
theorem integral_Ioo_rpow_mul_one_sub_rpow_eq_gamma {d : ℕ} [NeZero d] {p : ℝ} (hp : -1 < p) :
    ∫ u in Set.Ioo (0 : ℝ) 1, u ^ ((d : ℝ) / 2 - 1) * (1 - u) ^ p =
      Real.Gamma ((d : ℝ) / 2) * Real.Gamma (p + 1) / Real.Gamma ((d : ℝ) / 2 + (p + 1)) := by
  have hd : 0 < (d : ℝ) / 2 := by
    have : 0 < d := NeZero.pos d
    positivity
  have hp1 : 0 < p + 1 := by linarith
  have hc_int : IntervalIntegrable
      (fun x : ℝ ↦ (x : ℂ) ^ ((((d : ℝ) / 2 : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((p + 1 : ℝ) : ℂ) - 1)) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using hd) (by simpa using hp1)
  have hIoc : IntegrableOn
      (fun x : ℝ ↦ (x : ℂ) ^ ((((d : ℝ) / 2 : ℝ) : ℂ) - 1) *
        (1 - (x : ℂ)) ^ (((p + 1 : ℝ) : ℂ) - 1)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hc_int
  have hre_comm : (Complex.betaIntegral (((d : ℝ) / 2 : ℝ) : ℂ) ((p + 1 : ℝ) : ℂ)).re =
      ∫ x in Set.Ioc (0 : ℝ) 1, Complex.reCLM
        ((x : ℂ) ^ ((((d : ℝ) / 2 : ℝ) : ℂ) - 1) *
          (1 - (x : ℂ)) ^ (((p + 1 : ℝ) : ℂ) - 1)) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one]
    exact (Complex.reCLM.integral_comp_comm hIoc).symm
  have hcongr : ∫ x in Set.Ioc (0 : ℝ) 1, Complex.reCLM
        ((x : ℂ) ^ ((((d : ℝ) / 2 : ℝ) : ℂ) - 1) *
          (1 - (x : ℂ)) ^ (((p + 1 : ℝ) : ℂ) - 1)) =
      ∫ x in Set.Ioo (0 : ℝ) 1, x ^ ((d : ℝ) / 2 - 1) * (1 - x) ^ p := by
    rw [integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    rw [complex_betaIntegrand_eq_ofReal hx.1.le hx.2.le, Complex.reCLM_apply, Complex.ofReal_re,
      add_sub_cancel_right]
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div
    (((d : ℝ) / 2 : ℝ) : ℂ) ((p + 1 : ℝ) : ℂ) (by simpa using hd) (by simpa using hp1)
  rw [← hcongr, ← hre_comm, hbeta, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    Complex.ofReal_re]

end Papers.arxiv_2608_10612
