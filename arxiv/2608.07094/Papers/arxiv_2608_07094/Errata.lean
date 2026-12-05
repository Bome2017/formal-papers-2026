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

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

/-!
# Counterexamples for Source Discrepancies (`arXiv:2608.07094v1`)

Genuine-carrier disproofs (under standard Lean axioms, zero `sorry`) for the two mathematical
errata in Bansal and Maji (`arXiv:2608.07094v1`):

1. **Sign error in Theorem 2.6 (`\label{Case z=1 F}`, Eq. `\label{I_F(1,x)}`, line 338)**:
   the printed `-` sign before $2^{2r_1 + 2r_2} \pi^{r_2} C_{\mathbb{F}}^2 \log(x)$ fails on the
   valid point $x = 2$ over $\mathbb{Q}$ (`printed_theorem26_false_rat`) and over every number field
   $\mathbb{F}$ (`printed_theorem26_false_every_field`, `not_forall_printed_theorem26`).
2. **Principal-branch domain error (`|\mathrm{Arg}(x)| < \pi d / 2`,
   $d = [\mathbb{F} : \mathbb{Q}] \ge 2$)**: with principal argument
   $\mathrm{Arg}(x) \in (-\pi, \pi]$, the domain $|\mathrm{Arg}(x)| < \pi d / 2$ already enters the
   left half-plane at $d = 2$ (`neg_one_add_I_mem_printed_domain_cyclotomic4` on
   `CyclotomicField 4 ℚ`) and contains $x = -1$ at $d = 4$ (`neg_one_mem_printed_domain_cyclotomic5`
   on `CyclotomicField 5 ℚ`), refuting:
   * Theorem 2.6 for both `+` and `-` signs (`guinandEtaSeries_printed_domain_false_cyclotomic5`),
   * Theorem 2.8 (`\label{Dedekind at 2 thm}`, Eq. `\label{Dedekind zeta at 2}`,
     `printed_theorem28_false_cyclotomic5`),
   * Lemma 3.2 (`\label{Lemma reln bw V_z and V_-z}`, `printed_lemma32_false_cyclotomic5`),
   * Theorem 2.1 (`\label{Main thm 1}`, Eq. `\label{main eqn}`,
     `printed_theorem21_false_cyclotomic5`).
-/

public section

open Complex MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace Set
  TauCeti TauCeti.LFunctions

namespace Papers.arxiv_2608_07094

/-- Printed series $S_{\mathbb{F}}(x)$ from `\label{Dedekind at 2 thm}`. -/
noncomputable def printedZetaTwoSeries (F : Type*) [Field F] [NumberField F] (x : ℂ) : ℂ :=
  ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
      ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
    ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
      Complex.steenV (etaSteenParamsF F)
        ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x / (absDiscr F : ℂ))

/-- Function-level unfolding equation for `printedZetaTwoSeries`. -/
theorem printedZetaTwoSeries_def (F : Type*) [Field F] [NumberField F] :
    printedZetaTwoSeries F = fun x ↦
      ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
          ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
          Complex.steenV (etaSteenParamsF F)
            ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x /
              (absDiscr F : ℂ)) := by rfl

/-- Pointwise evaluation equation for `printedZetaTwoSeries`. -/
@[simp]
theorem printedZetaTwoSeries_apply (F : Type*) [Field F] [NumberField F] (x : ℂ) :
    printedZetaTwoSeries F x =
      ((2 : ℂ) ^ nrComplexPlaces F * (Real.pi : ℂ) ^ (nrRealPlaces F + nrComplexPlaces F) /
          ((Real.sqrt (absDiscr F : ℝ) : ℂ) * (laurentLeadZero F : ℂ))) *
        ∑' n : ℕ, if n = 0 then 0 else (fieldDivisorSum F 1 n / (n : ℂ)) *
          Complex.steenV (etaSteenParamsF F)
            ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (n : ℂ) * x /
              (absDiscr F : ℂ)) := by rfl

/-! ### Erratum 1: Sign error in `\label{Case z=1 F}` (Eq. `\label{I_F(1,x)}`) -/

private lemma log_two_ne_zero : Complex.log (2 : ℂ) ≠ 0 := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
  exact Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num)).ne'

private lemma log_neg_one_ne_zero : Complex.log (-1) ≠ 0 := by
  rw [Complex.log_neg_one]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero

private lemma etaLogConst_ne_zero (F : Type*) [Field F] [NumberField F] :
    (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
      (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (laurentLeadZero_ne_zero F)))

/-- The point $x = 2$ belongs to both $\mathrm{Re}(x) > 0$ and $|\mathrm{Arg}(x)| < \pi d / 2$
for every number field $\mathbb{F}$. -/
theorem two_mem_printed_domain (F : Type*) [Field F] [NumberField F] :
    (2 : ℂ) ≠ 0 ∧ 0 < (2 : ℂ).re ∧
      |(2 : ℂ).arg| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Complex.ofNat_arg, abs_zero]
  exact div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr Module.finrank_pos)) two_pos

/-- Disproof over every number field $\mathbb{F}$ at $x = 2$ of the printed minus-sign formula
in `\label{Case z=1 F}`. -/
theorem printed_theorem26_false_every_field (F : Type*) [Field F] [NumberField F] :
    guinandEtaSeries F 2 ≠
      guinandEtaSeries F (2 : ℂ)⁻¹ -
        (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
          (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * Complex.log 2 := by
  intro h
  have htrue := guinandEtaSeries_eq F (by norm_num : (0 : ℝ) < (2 : ℂ).re)
  exact (mul_ne_zero (mul_ne_zero two_ne_zero (etaLogConst_ne_zero F)) log_two_ne_zero)
    (by linear_combination htrue.symm - h.symm)

/-- Disproof over $\mathbb{Q}$ at $x = 2$ of the printed minus-sign formula in
`\label{Case z=1 F}`. -/
theorem printed_theorem26_false_rat :
    guinandEtaSeries ℚ 2 ≠
      guinandEtaSeries ℚ (2 : ℂ)⁻¹ -
        (2 : ℂ) ^ (2 * nrRealPlaces ℚ + 2 * nrComplexPlaces ℚ) *
          (Real.pi : ℂ) ^ nrComplexPlaces ℚ * (laurentLeadZero ℚ : ℂ) ^ 2 * Complex.log 2 :=
  printed_theorem26_false_every_field ℚ

/-- Universal negation of the printed minus-sign identity in `\label{Case z=1 F}`
on the domain $x \neq 0$, $|\mathrm{Arg}(x)| < \pi d / 2$ for every number field $\mathbb{F}$. -/
theorem not_forall_printed_theorem26 (F : Type*) [Field F] [NumberField F] :
    ¬ ∀ x : ℂ, x ≠ 0 → |x.arg| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 →
      guinandEtaSeries F x =
        guinandEtaSeries F x⁻¹ -
          (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
            (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * Complex.log x := by
  intro H
  obtain ⟨h2ne, -, h2arg⟩ := two_mem_printed_domain F
  exact printed_theorem26_false_every_field F (H 2 h2ne h2arg)

/-! ### Erratum 2: Principal-branch domain `|Arg x| < π d / 2` enters `Re x ≤ 0` for `d ≥ 2` -/

/-- The Gaussian cyclotomic field `CyclotomicField 4 ℚ` has degree $2$ over $\mathbb{Q}$. -/
theorem cyclotomic4_finrank : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have _inst : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  rw [IsCyclotomicExtension.finrank (n := 4) (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

/-- At degree $d = 2$ on `CyclotomicField 4 ℚ`, the point $-1 + i$ satisfies
$\mathrm{Re}(-1 + i) < 0$ yet lies inside the printed domain $|\mathrm{Arg}(x)| < \pi d / 2$. -/
theorem neg_one_add_I_mem_printed_domain_cyclotomic4 :
    (-1 + Complex.I) ≠ 0 ∧ (-1 + Complex.I).re < 0 ∧
      (-1 + Complex.I).arg = 3 * Real.pi / 4 ∧
      |(-1 + Complex.I).arg| < Real.pi * (Module.finrank ℚ (CyclotomicField 4 ℚ) : ℝ) / 2 := by
  have hnorm : ‖-1 + Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; norm_num
  have hdiv : (-1 + Complex.I).re / ‖-1 + Complex.I‖ = -(Real.sqrt 2 / 2) := by
    rw [hnorm]; norm_num; rw [neg_div, neg_inj, eq_div_iff two_ne_zero, one_div,
      inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr two_pos).ne', Real.mul_self_sqrt]
    norm_num
  have harg : (-1 + Complex.I).arg = 3 * Real.pi / 4 := by
    rw [Complex.arg_of_im_pos (by norm_num), hdiv, Real.arccos_neg, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    ring
  refine ⟨fun h ↦ by have := congrArg Complex.re h; norm_num at this, by norm_num, harg, ?_⟩
  rw [harg, cyclotomic4_finrank, abs_of_pos (by positivity)]
  norm_num; linarith [Real.pi_pos]

/-- The cyclotomic field `CyclotomicField 5 ℚ` has degree $4$ over $\mathbb{Q}$. -/
theorem cyclotomic5_finrank : Module.finrank ℚ (CyclotomicField 5 ℚ) = 4 := by
  have _inst : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
    CyclotomicField.isCyclotomicExtension 5 ℚ
  rw [IsCyclotomicExtension.finrank (n := 5) (CyclotomicField 5 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by decide))]
  decide

/-- On `CyclotomicField 5 ℚ` (degree $4$), $x = -1$ belongs to the printed domain
$x \neq 0$ and $|\mathrm{Arg}(x)| < \pi d / 2$. -/
theorem neg_one_mem_printed_domain_cyclotomic5 :
    (-1 : ℂ) ≠ 0 ∧
      |(-1 : ℂ).arg| < Real.pi * (Module.finrank ℚ (CyclotomicField 5 ℚ) : ℝ) / 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [Complex.arg_neg_one, cyclotomic5_finrank, abs_of_pos Real.pi_pos]
  norm_num; linarith [Real.pi_pos]

/-- On `CyclotomicField 5 ℚ` at $x = -1$, the printed formula `\label{I_F(1,x)}` fails for both
`+` and `-` signs on the $\log(x)$ term. -/
theorem guinandEtaSeries_printed_domain_false_cyclotomic5 :
    let F := CyclotomicField 5 ℚ
    guinandEtaSeries F (-1) ≠
      guinandEtaSeries F (-1 : ℂ)⁻¹ +
        (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
          (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * Complex.log (-1) ∧
    guinandEtaSeries F (-1) ≠
      guinandEtaSeries F (-1 : ℂ)⁻¹ -
        (2 : ℂ) ^ (2 * nrRealPlaces F + 2 * nrComplexPlaces F) *
          (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) ^ 2 * Complex.log (-1) := by
  dsimp only; set F := CyclotomicField 5 ℚ
  have hc := mul_ne_zero (etaLogConst_ne_zero F) log_neg_one_ne_zero
  constructor <;> intro h <;> rw [inv_neg_one] at h
  · exact hc (by linear_combination -h)
  · exact hc (by linear_combination h)

/-- On `CyclotomicField 5 ℚ` at $x = -1$, the printed identity `\label{Dedekind zeta at 2}`
fails because $x - x^{-1} = 0$ and $S_{\mathbb{F}}(x) - S_{\mathbb{F}}(x^{-1}) = 0$, whereas
$\log(-1) = \pi i \neq 0$. -/
theorem printed_theorem28_false_cyclotomic5 :
    let F := CyclotomicField 5 ℚ
    dedekindZetaC F 2 * ((-1 : ℂ) - (-1 : ℂ)⁻¹) ≠
      printedZetaTwoSeries F (-1) - printedZetaTwoSeries F (-1 : ℂ)⁻¹ -
        ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (laurentLeadZero F : ℂ) / (absDiscr F : ℂ)) *
          Complex.log (-1) := by
  dsimp only; set F := CyclotomicField 5 ℚ; intro h
  rw [inv_neg_one, sub_self, mul_zero, sub_self, zero_sub] at h
  have hnum : ((2 * Real.pi : ℂ) ^ Module.finrank ℚ F * (laurentLeadZero F : ℂ) /
      (absDiscr F : ℂ)) * Complex.log (-1) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.ofReal_ne_zero.mpr (laurentLeadZero_ne_zero F)))
      (Nat.cast_ne_zero.mpr (absDiscr_pos F).ne')) log_neg_one_ne_zero
  exact hnum (neg_eq_zero.mp h.symm)

private lemma exists_pos_steenVF_one_sq_ne_zero (F : Type*) [Field F] [NumberField F] :
    ∃ t : ℝ, 0 < t ∧ steenVF F 1 ((t : ℂ) ^ 2) ≠ 0 := by
  by_contra hnone; push Not at hnone
  have hm := mellin_steenVF_sq F (s := 1) (z := 1) (by norm_num) (by norm_num)
  have hint0 : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ ((1 : ℂ) - 1) * steenVF F 1
      (((Real.pi ^ Module.finrank ℚ F * x / ((NumberField.discr F).natAbs : ℝ)) ^ 2 : ℝ) : ℂ) =
      0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    let t : ℝ := Real.pi ^ Module.finrank ℚ F * x / ((NumberField.discr F).natAbs : ℝ)
    have htpos : 0 < t := div_pos (mul_pos (pow_pos Real.pi_pos _) (mem_Ioi.mp hx))
      (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero F)))
    have hsq : (((t : ℝ) ^ 2 : ℝ) : ℂ) = (t : ℂ) ^ 2 := by push_cast; rfl
    change (x : ℂ) ^ ((1 : ℂ) - 1) * steenVF F 1 (((t ^ 2 : ℝ) : ℂ)) = 0
    rw [hsq, hnone t htpos, mul_zero]
  rw [hint0, mul_zero] at hm
  have hA : ((((NumberField.discr F).natAbs : ℝ) /
      ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ (1 : ℂ) ≠ 0 := by
    rw [Complex.cpow_one]
    exact Complex.ofReal_ne_zero.mpr (div_pos (Nat.cast_pos.mpr (Int.natAbs_pos.mpr
      (NumberField.discr_ne_zero F))) (by positivity)).ne'
  have hrhs : ((((NumberField.discr F).natAbs : ℝ) /
      ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F) : ℝ) : ℂ) ^ (1 : ℂ) *
      Complex.Gamma (1 / 2) ^ nrRealPlaces F * Complex.Gamma ((1 + 1) / 2) ^ nrRealPlaces F *
      Complex.Gamma 1 ^ nrComplexPlaces F * Complex.Gamma (1 + 1) ^ nrComplexPlaces F ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA
      (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos (by norm_num))))
      (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos (by norm_num))))
      (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos (by norm_num))))
      (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos (by norm_num)))
  exact hrhs hm.symm

/-- Disproof on `CyclotomicField 5 ℚ` at $z = 1$ of `\label{Lemma reln bw V_z and V_-z}`
on the printed domain $|\mathrm{Arg}(x)| < \pi d / 2$. -/
theorem printed_lemma32_false_cyclotomic5 :
    ¬ ∀ x : ℂ, x ≠ 0 →
      |x.arg| < Real.pi * (Module.finrank ℚ (CyclotomicField 5 ℚ) : ℝ) / 2 →
      steenVF (CyclotomicField 5 ℚ) 1 (x ^ 2) =
        x ^ (1 : ℂ) * steenVF (CyclotomicField 5 ℚ) (-1) (x ^ 2) := by
  intro H; set F := CyclotomicField 5 ℚ
  obtain ⟨t, ht, hvt⟩ := exists_pos_steenVF_one_sq_ne_zero F
  have hnt_arg : |(-(t : ℂ)).arg| < Real.pi * (Module.finrank ℚ F : ℝ) / 2 := by
    rw [← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr ht),
      cyclotomic5_finrank, abs_of_pos Real.pi_pos]
    norm_num; linarith [Real.pi_pos]
  have hneg := H (-(t : ℂ)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr ht.ne')) hnt_arg
  rw [neg_sq, Complex.cpow_one] at hneg
  have hpos := steenVF_sq_eq F 1 (by simpa using ht : 0 < (t : ℂ).re)
  rw [Complex.cpow_one] at hpos
  exact hvt (by linear_combination (hpos + hneg) / 2)

private lemma fieldSteenSeries_neg_one_eq (F : Type*) [Field F] [NumberField F] (z : ℂ) :
    fieldSteenSeries F z (-1) =
      ((Real.pi ^ Module.finrank ℚ F / (absDiscr F : ℝ) : ℝ) : ℂ) ^ z *
        fieldSteenSeries F (-z) (-1) := by
  let d := Module.finrank ℚ F; let α : ℝ := Real.pi ^ d / (absDiscr F : ℝ)
  have hα : 0 < α := div_pos (pow_pos Real.pi_pos d) (Nat.cast_pos.mpr (absDiscr_pos F))
  rw [fieldSteenSeries_apply, fieldSteenSeries_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, neg_neg]
    have harg1 : (Real.pi ^ d : ℂ) * (n : ℂ) * (-1) / (absDiscr F : ℂ) =
        -(((α * n : ℝ) : ℂ)) := by push_cast [α]; ring
    have hre : 0 < (((α * n : ℝ) : ℂ)).re := by
      simpa using mul_pos hα (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    have hcpow : (((α * n : ℝ) : ℂ)) ^ z = (α : ℂ) ^ z * (n : ℂ) ^ z := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hα.le (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
    rw [harg1, neg_sq, steenVF_sq_eq F z hre, hcpow, fieldDivisorSum_eq_cpow_mul_neg F z hn]
    ring

private lemma neg_one_cpow_two_mul_sub_one_div_two (m : ℤ) :
    (-1 : ℂ) ^ ((2 * (m : ℂ) - 1) / 2) = (-1 : ℂ) ^ m * (-Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show (Real.pi * Complex.I) * ((2 * (m : ℂ) - 1) / 2) =
      (m : ℂ) * (Real.pi * Complex.I) + -((Real.pi / 2 : ℂ) * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.exp_neg,
    show (Real.pi / 2 : ℂ) * Complex.I = (Real.pi : ℂ) / 2 * Complex.I by rfl,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma polar_diff_even_nat (k : ℕ) :
    (-1 : ℂ) ^ ((((2 * k : ℕ) : ℂ) - 1) / 2) -
        (-1 : ℂ) ^ ((1 - ((2 * k : ℕ) : ℂ)) / 2) = -2 * (-1 : ℂ) ^ (k : ℤ) * Complex.I ∧
    (-1 : ℂ) ^ ((-((2 * k : ℕ) : ℂ) - 1) / 2) -
        (-1 : ℂ) ^ ((1 - -((2 * k : ℕ) : ℂ)) / 2) = -2 * (-1 : ℂ) ^ (k : ℤ) * Complex.I := by
  have hnegk : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ (k : ℤ) := by
    rw [zpow_neg, ← inv_zpow, inv_neg_one]
  have hadd1 : (-1 : ℂ) ^ ((k : ℤ) + 1) = -((-1 : ℂ) ^ (k : ℤ)) := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have hnegk1 : (-1 : ℂ) ^ (-(k : ℤ) + 1) = -((-1 : ℂ) ^ (k : ℤ)) := by
    rw [zpow_add₀ (by norm_num), zpow_one, hnegk]; ring
  rw [show (((2 * k : ℕ) : ℂ) - 1) / 2 = (2 * ((k : ℤ) : ℂ) - 1) / 2 by push_cast; ring,
    show (1 - ((2 * k : ℕ) : ℂ)) / 2 = (2 * ((-k + 1 : ℤ) : ℂ) - 1) / 2 by push_cast; ring,
    show (-((2 * k : ℕ) : ℂ) - 1) / 2 = (2 * ((-k : ℤ) : ℂ) - 1) / 2 by push_cast; ring,
    show (1 - -((2 * k : ℕ) : ℂ)) / 2 = (2 * ((k + 1 : ℤ) : ℂ) - 1) / 2 by push_cast; ring,
    neg_one_cpow_two_mul_sub_one_div_two, neg_one_cpow_two_mul_sub_one_div_two,
    neg_one_cpow_two_mul_sub_one_div_two, neg_one_cpow_two_mul_sub_one_div_two,
    hnegk, hnegk1, hadd1]
  constructor <;> ring

private lemma guinandIota_even_nat_neg_one_eq_iff (F : Type*) [Field F] [NumberField F] (k : ℕ) :
    guinandIota F ((2 * k : ℕ) : ℂ) (-1) =
        guinandIota F (-((2 * k : ℕ) : ℂ)) (-1 : ℂ)⁻¹ ↔
      completedZetaOmega F ((2 * k : ℕ) : ℂ) = completedZetaOmega F ((2 * k + 1 : ℕ) : ℂ) := by
  let d := Module.finrank ℚ F; let α : ℝ := Real.pi ^ d / (absDiscr F : ℝ)
  have hα : 0 < α := div_pos (pow_pos Real.pi_pos d) (Nat.cast_pos.mpr (absDiscr_pos F))
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  let z : ℂ := ((2 * k : ℕ) : ℂ)
  have hneg1_zpow : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ (k : ℤ) := by
    rw [zpow_neg, ← inv_zpow, inv_neg_one]
  have hcpow_series :
      ((Real.pi ^ d : ℂ) * (-1) / (absDiscr F : ℂ)) ^ (-z / 2) * (α : ℂ) ^ z =
        ((Real.pi ^ d : ℂ) * (-1) / (absDiscr F : ℂ)) ^ (-(-z) / 2) := by
    rw [show (Real.pi ^ d : ℂ) * (-1) / (absDiscr F : ℂ) = -((α : ℂ)) by push_cast [α]; ring,
      show -z / 2 = ((-(k : ℤ) : ℤ) : ℂ) by dsimp [z]; push_cast; ring,
      show -(-z) / 2 = (((k : ℤ) : ℤ) : ℂ) by dsimp [z]; push_cast; ring,
      Complex.cpow_intCast, Complex.cpow_intCast,
      show -((α : ℂ)) = (-1 : ℂ) * (α : ℂ) by ring, mul_zpow, mul_zpow, hneg1_zpow,
      show (α : ℂ) ^ z = (α : ℂ) ^ (2 * (k : ℤ)) by
        dsimp [z]; rw [Complex.cpow_natCast, ← zpow_natCast]; push_cast; rfl,
      mul_assoc, ← zpow_add₀ hα_ne, show -(k : ℤ) + 2 * (k : ℤ) = (k : ℤ) by ring]
  have hseries :
      ((Real.pi ^ d : ℂ) * (-1) / (absDiscr F : ℂ)) ^ (-z / 2) * 2 * (-1 : ℂ) ^ (1 / 2 : ℂ) *
          fieldSteenSeries F z (-1) =
        ((Real.pi ^ d : ℂ) * (-1) / (absDiscr F : ℂ)) ^ (-(-z) / 2) * 2 *
          (-1 : ℂ) ^ (1 / 2 : ℂ) * fieldSteenSeries F (-z) (-1) := by
    rw [fieldSteenSeries_neg_one_eq F z]
    linear_combination 2 * (-1 : ℂ) ^ (1 / 2 : ℂ) * fieldSteenSeries F (-z) (-1) * hcpow_series
  obtain ⟨hp1, hp2⟩ := polar_diff_even_nat k
  have hpolar_ne : -2 * (-1 : ℂ) ^ (k : ℤ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ (by norm_num))) Complex.I_ne_zero
  have hpref_ne : (2 : ℂ) ^ d * (Real.pi : ℂ) ^ nrComplexPlaces F *
      (laurentLeadZero F : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      (Complex.ofReal_ne_zero.mpr (laurentLeadZero_ne_zero F))
  have hΩ_sym : completedZetaOmega F (-z) = completedZetaOmega F ((2 * k + 1 : ℕ) : ℂ) := by
    rw [← completedZetaOmega_one_sub F (-z)]; congr 1; dsimp [z]; push_cast; ring
  rw [inv_neg_one, guinandIota_apply, guinandIota_apply, hseries, hp1, hp2, hΩ_sym]
  exact ⟨fun heq ↦ sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination heq :
    ((2 : ℂ) ^ d * (Real.pi : ℂ) ^ nrComplexPlaces F * (laurentLeadZero F : ℂ) *
      (-2 * (-1 : ℂ) ^ (k : ℤ) * Complex.I)) *
      (completedZetaOmega F z - completedZetaOmega F ((2 * k + 1 : ℕ) : ℂ)) = 0)).resolve_left
    (mul_ne_zero hpref_ne hpolar_ne)), fun heq ↦ by rw [heq]⟩

private lemma dedekindZetaC_ofReal_eq_tsum (F : Type*) [Field F] [NumberField F] {x : ℝ}
    (hx : 1 < x) :
    dedekindZetaC F (x : ℂ) =
      ((∑' n : ℕ, if n = 0 then (0 : ℝ) else
        (dedekindZetaCoeff F n : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) ∧
    1 ≤ (∑' n : ℕ, if n = 0 then (0 : ℝ) else (dedekindZetaCoeff F n : ℝ) / (n : ℝ) ^ x) ∧
    Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else
      (dedekindZetaCoeff F n : ℝ) / (n : ℝ) ^ x) := by
  have hxre : 1 < (x : ℂ).re := by simpa using hx
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hx1 : (x : ℂ) ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
  have hzeta : dedekindZetaC F (x : ℂ) =
      LSeries (fun n ↦ (dedekindZetaCoeff F n : ℂ)) (x : ℂ) := by
    rw [dedekindZetaC_eq_dedekindZetaCont_of_ne F hx0 hx1,
      dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hxre, dedekindZeta_eq_LSeries_dedekindZetaCoeff]
  have hsumC : LSeriesSummable (fun n ↦ (dedekindZetaCoeff F n : ℂ)) (x : ℂ) :=
    (LSeriesSummable_dedekindZetaCoeff_iff F).mpr hxre
  have hterm : LSeries.term (fun n ↦ (dedekindZetaCoeff F n : ℂ)) (x : ℂ) =
      fun n : ℕ ↦ ((if n = 0 then (0 : ℝ) else
        (dedekindZetaCoeff F n : ℝ) / (n : ℝ) ^ x : ℝ) : ℂ) := by
    ext n; by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte]
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_div, Complex.ofReal_natCast]
  rw [LSeriesSummable, hterm] at hsumC
  have hsum := Complex.summable_ofReal.mp hsumC
  have hc1 : dedekindZetaCoeff F 1 = 1 := by
    rw [← card_normFiber_eq_dedekindZetaCoeff F one_ne_zero, normFiber_one, Finset.card_singleton]
  have hge1 : 1 ≤ ∑' n : ℕ, if n = 0 then (0 : ℝ) else
      (dedekindZetaCoeff F n : ℝ) / (n : ℝ) ^ x :=
    (by simp [hc1] : (if (1 : ℕ) = 0 then (0 : ℝ) else
        (dedekindZetaCoeff F 1 : ℝ) / ((1 : ℕ) : ℝ) ^ x) = 1) ▸
      hsum.le_tsum 1 fun n _ ↦ by
        by_cases hn : n = 0 <;> [simp [hn]; (simp only [hn, ↓reduceIte]; positivity)]
  rw [hzeta, LSeries, hterm, ← Complex.ofReal_tsum]
  exact ⟨rfl, hge1, hsum⟩

/-- Disproof on `CyclotomicField 5 ℚ` at $x = -1$ of `\label{Main thm 1}` (Eq. `\label{main eqn}`)
on the printed domain $|\mathrm{Arg}(x)| < \pi d / 2$. -/
theorem printed_theorem21_false_cyclotomic5 :
    ∃ z : ℂ, z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧
      guinandIota (CyclotomicField 5 ℚ) z (-1) ≠
        guinandIota (CyclotomicField 5 ℚ) (-z) (-1 : ℂ)⁻¹ := by
  let F := CyclotomicField 5 ℚ
  have _inst : IsCyclotomicExtension {5} ℚ F := CyclotomicField.isCyclotomicExtension 5 ℚ
  have hr1 : nrRealPlaces F = 0 :=
    IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by norm_num : 2 < 5)
      (IsCyclotomicExtension.zeta_spec 5 ℚ F)
  have hr2 : nrComplexPlaces F = 2 := by
    have hrank : nrRealPlaces F + 2 * nrComplexPlaces F = 4 :=
      (card_add_two_mul_card_eq_rank F).trans cyclotomic5_finrank
    omega
  let A : ℝ := (absDiscr F : ℝ) / ((4 : ℝ) ^ nrComplexPlaces F * Real.pi ^ Module.finrank ℚ F)
  have hA : 0 < A := div_pos (Nat.cast_pos.mpr (absDiscr_pos F)) (by positivity)
  obtain ⟨_, _, hsum2⟩ := dedekindZetaC_ofReal_eq_tsum F (by norm_num : (1 : ℝ) < 2)
  set r2 : ℝ := ∑' n : ℕ, if n = 0 then (0 : ℝ) else (dedekindZetaCoeff F n : ℝ) / (n : ℝ) ^ (2 : ℝ)
  obtain ⟨k0, hk0⟩ := exists_nat_gt (r2 / Real.sqrt A)
  let k : ℕ := k0 + 1
  let z : ℂ := ((2 * k : ℕ) : ℂ)
  refine ⟨z, Nat.cast_ne_zero.mpr (by omega),
    fun h ↦ by have := congrArg Complex.re h; simp [z] at this; norm_cast at this; omega,
    fun h ↦ by have := congrArg Complex.re h; simp [z] at this; linarith, ?_⟩
  change guinandIota F ((2 * k : ℕ) : ℂ) (-1) ≠ guinandIota F (-((2 * k : ℕ) : ℂ)) (-1 : ℂ)⁻¹
  rw [ne_eq, guinandIota_even_nat_neg_one_eq_iff F k]
  obtain ⟨hζ2k, _, hsum2k⟩ :=
    dedekindZetaC_ofReal_eq_tsum F (by simp [k]; linarith : (1 : ℝ) < 2 * k)
  obtain ⟨hζ2k1, hr2k1_ge, _⟩ :=
    dedekindZetaC_ofReal_eq_tsum F (by simp [k]; linarith : (1 : ℝ) < 2 * k + 1)
  set r2k : ℝ :=
    ∑' n : ℕ, if n = 0 then (0 : ℝ) else (dedekindZetaCoeff F n : ℝ) / (n : ℝ) ^ (2 * k : ℝ)
  set r2k1 : ℝ :=
    ∑' n : ℕ, if n = 0 then (0 : ℝ) else (dedekindZetaCoeff F n : ℝ) / (n : ℝ) ^ (2 * k + 1 : ℝ)
  have hr2k_le : r2k ≤ r2 := hsum2k.tsum_le_tsum (fun n ↦ by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hpow := Real.rpow_le_rpow_of_exponent_le
        (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))
        (by push_cast [k]; linarith : (2 : ℝ) ≤ 2 * k)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hpow) hsum2
  have hΩ2k : completedZetaOmega F ((2 * k : ℕ) : ℂ) =
      ((A ^ (k : ℝ) * Real.Gamma (2 * k : ℝ) ^ 2 * r2k : ℝ) : ℂ) := by
    rw [completedZetaOmega_eq_of_one_lt_re F (by simp [k]; linarith), hr1, pow_zero, mul_one,
      show ((2 * k : ℕ) : ℂ) = ((2 * k : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      show ((2 * k : ℝ) : ℂ) / 2 = ((k : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hA.le, hr2, hζ2k]
    push_cast; ring
  have hΩ2k1 : completedZetaOmega F ((2 * k + 1 : ℕ) : ℂ) =
      ((A ^ ((k : ℝ) + 1 / 2) * Real.Gamma (2 * k + 1 : ℝ) ^ 2 * r2k1 : ℝ) : ℂ) := by
    rw [completedZetaOmega_eq_of_one_lt_re F (by simp [k]; linarith), hr1, pow_zero, mul_one,
      show ((2 * k + 1 : ℕ) : ℂ) = ((2 * k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal,
      show ((2 * k + 1 : ℝ) : ℂ) / 2 = (((k : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hA.le, hr2, hζ2k1]
    push_cast; ring
  have hsqrt_lt : r2 < Real.sqrt A * (2 * k : ℝ) ^ 2 := by
    have hk_lt : r2 / Real.sqrt A < (2 * k : ℝ) ^ 2 := by
      have hk_gt : r2 / Real.sqrt A < (k : ℝ) := hk0.trans (by push_cast [k]; linarith)
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Nat.succ_pos k0)
      nlinarith
    linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr hA)).mp hk_lt]
  intro hΩ_eq
  rw [hΩ2k, hΩ2k1, Complex.ofReal_inj, Real.rpow_add hA, ← Real.sqrt_eq_rpow,
    Real.Gamma_add_one (by positivity)] at hΩ_eq
  have hpos : 0 < A ^ (k : ℝ) * Real.Gamma (2 * k : ℝ) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hA _) (pow_pos (Real.Gamma_pos_of_pos (by positivity)) 2)
  have h1 : A ^ (k : ℝ) * Real.Gamma (2 * k : ℝ) ^ 2 * (Real.sqrt A * (2 * k : ℝ) ^ 2) =
      A ^ (k : ℝ) * Real.sqrt A * ((2 * k : ℝ) * Real.Gamma (2 * k : ℝ)) ^ 2 * 1 := by ring
  have hrhs_ge : A ^ (k : ℝ) * Real.Gamma (2 * k : ℝ) ^ 2 * (Real.sqrt A * (2 * k : ℝ) ^ 2) ≤
      A ^ (k : ℝ) * Real.sqrt A * ((2 * k : ℝ) * Real.Gamma (2 * k : ℝ)) ^ 2 * r2k1 :=
    h1 ▸ mul_le_mul_of_nonneg_left hr2k1_ge (by positivity)
  linarith [mul_le_mul_of_nonneg_left hr2k_le hpos.le, mul_lt_mul_of_pos_left hsqrt_lt hpos]

/-- Universal negation of the printed domain in `\label{Main thm 1}` (Eq. `\label{main eqn}`)
over `CyclotomicField 5 ℚ`. -/
theorem not_forall_printed_theorem21_cyclotomic5 :
    ¬ ∀ z x : ℂ, z ≠ 0 → z ≠ 1 → z ≠ -1 → x ≠ 0 →
      |x.arg| < Real.pi * (Module.finrank ℚ (CyclotomicField 5 ℚ) : ℝ) / 2 →
      guinandIota (CyclotomicField 5 ℚ) z x = guinandIota (CyclotomicField 5 ℚ) (-z) x⁻¹ := by
  intro H
  obtain ⟨z, hz0, hz1, hzm1, hne⟩ := printed_theorem21_false_cyclotomic5
  obtain ⟨hx0, hxarg⟩ := neg_one_mem_printed_domain_cyclotomic5
  exact hne (H z (-1) hz0 hz1 hzm1 hx0 hxarg)

end Papers.arxiv_2608_07094
