module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kruchinin, Vladimir Kruchinin, "A
   Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications",
   arXiv:2602.07822, https://arxiv.org/abs/2602.07822. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.Dilogarithm
public import Papers.arxiv_2602_07822.AnalyticConvergence
public import Papers.arxiv_2602_07822.IntegralFamily

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Analytic Convergence of the Integral Modifications $I, J, K$

Formalization of Section 3.4.2 (lines 584--597) of Dmitry Kruchinin and Vladimir Kruchinin, *"A
Family of Generating Functions for Reciprocal Binomial Coefficients and Its Applications"*
(`arXiv:2602.07822`, `ReciprecalBinomial_26_AAM_v3_engl.tex`).

## Main declarations

- **Closed-form analytic definitions**:
  `Papers.arxiv_2602_07822.genFunIReal`, `genFunIReal_def`,
  `Papers.arxiv_2602_07822.genFunIComplex`, `genFunIComplex_def`,
  `Papers.arxiv_2602_07822.genFunJReal`, `genFunJReal_def`,
  `Papers.arxiv_2602_07822.genFunKReal`, `genFunKReal_def`.
- **Support vanishings**: `bivCoeff_genFunI_zero_of_le`, `bivCoeff_genFunJ_zero_of_le`,
  `bivCoeff_genFunK_zero_of_le`.
- **Analytic convergence & `HasSum` evaluations**:
  `genFunI_complex_summable`, `genFunI_complex_hasSum`, `genFunI_real_summable`,
  `genFunI_real_hasSum`, `genFunK_real_summable`, `genFunJ_real_summable`,
  `genFunJ_real_hasSum`, `genFunK_real_hasSum_zero`, `genFunK_real_hasSum`.

## Source correspondence & errata

- Section 3.4.2 (lines 584--597): `genFunIReal`..`genFunK_real_hasSum`.
- Source discrepancies: none in Section 3.4.2.
-/

public section

open Filter MeasureTheory Set
open scoped Polynomial PowerSeries Real Topology

namespace Papers.arxiv_2602_07822

/-! ### Real and Complex Analytic Integral Modifications $I, J, K$ -/

section AnalyticGenFunIJK

/-- Real analytic closed form of $I(x, y) = \frac{\log((1 - x)(1 - xy))}{(x - 1)y - 1}$. -/
noncomputable def genFunIReal (x y : ℝ) : ℝ :=
  Real.log ((1 - x) * (1 - x * y)) / ((x - 1) * y - 1)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunIReal`. -/
theorem genFunIReal_def (x y : ℝ) :
    genFunIReal x y = Real.log ((1 - x) * (1 - x * y)) / ((x - 1) * y - 1) := by rfl

/-- Complex analytic closed form of $I(x, y) = \frac{\log(1 - x) + \log(1 - xy)}{(x - 1)y - 1}$. -/
noncomputable def genFunIComplex (x y : ℂ) : ℂ :=
  (Complex.log (1 - x) + Complex.log (1 - x * y)) / ((x - 1) * y - 1)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunIComplex`. -/
theorem genFunIComplex_def (x y : ℂ) :
    genFunIComplex x y = (Complex.log (1 - x) + Complex.log (1 - x * y)) / ((x - 1) * y - 1) := by
  rfl

/-- Real analytic closed form of
$J(x, y) = \frac{\mathrm{Li}_2(x(1 + (1 - x)y)) - \mathrm{Li}_2(x)}{1 - x}$. -/
noncomputable def genFunJReal (x y : ℝ) : ℝ :=
  (MultipleZeta.polylog 2 (x * (1 + (1 - x) * y)) - MultipleZeta.polylog 2 x) / (1 - x)

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunJReal`. -/
theorem genFunJReal_def (x y : ℝ) :
    genFunJReal x y = (MultipleZeta.polylog 2 (x * (1 + (1 - x) * y)) -
      MultipleZeta.polylog 2 x) / (1 - x) := by rfl

/-- Real analytic closed form of $K(x, y) = \partial_x J(x, y)$. -/
noncomputable def genFunKReal (x y : ℝ) : ℝ :=
  (1 - x)⁻¹ *
      (Real.log (1 - x) / x -
        (1 + (1 - 2 * x) * y) * Real.log (1 - x * (1 + (1 - x) * y)) /
          (x * (1 + (1 - x) * y))) +
    (MultipleZeta.polylog 2 (x * (1 + (1 - x) * y)) - MultipleZeta.polylog 2 x) / (1 - x) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2602_07822.genFunKReal`. -/
theorem genFunKReal_def (x y : ℝ) :
    genFunKReal x y = (1 - x)⁻¹ * (Real.log (1 - x) / x - (1 + (1 - 2 * x) * y) *
      Real.log (1 - x * (1 + (1 - x) * y)) / (x * (1 + (1 - x) * y))) +
      (MultipleZeta.polylog 2 (x * (1 + (1 - x) * y)) - MultipleZeta.polylog 2 x) /
        (1 - x) ^ 2 := by rfl

private lemma setIntegral_pow_Ioc (m : ℕ) : ∫ t in Ioc (0 : ℝ) 1, t ^ m = (m + 1 : ℝ)⁻¹ := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]; simp [one_div]

private lemma norm_inv_nat_mul_le {𝕜 : Type*} [RCLike 𝕜] (k : ℕ) (a b : 𝕜) :
    ‖((k : 𝕜) + 1)⁻¹ * (a * b)‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_mul, norm_mul, norm_inv, ← Nat.cast_add_one, RCLike.norm_natCast]
  exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    (inv_le_one_of_one_le₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]))

private lemma summable_row_of_biv {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) (bound : ℕ → ℕ)
    (hvan : ∀ n m, bound n ≤ m → f n m = 0) :
    Summable fun n : ℕ ↦ ∑ m ∈ Finset.range (bound n), f n m :=
  hf.prod.congr fun n ↦ tsum_eq_sum (s := Finset.range (bound n)) fun m hm ↦
    hvan n m (not_lt.mp (Finset.mem_range.not.mp hm))

private lemma hasSum_row_of_biv {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) {S : E} (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2)
    (hsum : HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2) S) (bound : ℕ → ℕ)
    (hvan : ∀ n m, bound n ≤ m → f n m = 0) :
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range (bound n), f n m) S :=
  (hf.tsum_prod.symm.trans hsum.tsum_eq) ▸ (hf.prod.hasSum.congr_fun fun n ↦
    (tsum_eq_sum (s := Finset.range (bound n)) fun m hm ↦
      hvan n m (not_lt.mp (Finset.mem_range.not.mp hm))).symm)

private lemma summable_succ_fst_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) (hf0 : ∀ m, f 0 m = 0) (hs : Summable fun p : ℕ × ℕ ↦ ‖f (p.1 + 1) p.2‖) :
    Summable fun p : ℕ × ℕ ↦ f p.1 p.2 := by
  have hg : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := fun _ _ h ↦
    Prod.ext (Nat.succ.inj (Prod.mk.injEq .. ▸ h).1) (Prod.mk.injEq .. ▸ h).2
  exact Summable.of_norm ((hg.summable_iff fun p hp ↦ by
    rcases p with ⟨_ | k, m⟩
    · simp [hf0 m]
    · exact absurd ⟨(k, m), rfl⟩ hp).mp hs)

private lemma summable_succ_snd_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (f : ℕ → ℕ → E) (hf0 : ∀ n, f n 0 = 0) (hs : Summable fun p : ℕ × ℕ ↦ ‖f p.1 (p.2 + 1)‖) :
    Summable fun p : ℕ × ℕ ↦ f p.1 p.2 := by
  have hg : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := fun _ _ h ↦
    Prod.ext (Prod.mk.injEq .. ▸ h).1 (Nat.succ.inj (Prod.mk.injEq .. ▸ h).2)
  exact Summable.of_norm ((hg.summable_iff fun p hp ↦ by
    rcases p with ⟨n, _ | r⟩
    · simp [hf0 n]
    · exact absurd ⟨(n, r), rfl⟩ hp).mp hs)

private lemma real_dom_to_complex {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    ‖(x : ℂ)‖ < 1 ∧ ‖(x : ℂ) * (y : ℂ)‖ < 1 :=
  ⟨by simpa [Complex.norm_real, Real.norm_eq_abs] using hx,
    by rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]; exact hxy⟩

private lemma real_den_to_complex {x y : ℝ} (hd : 1 + y - x * y ≠ 0) :
    (1 : ℂ) + (y : ℂ) - (x : ℂ) * (y : ℂ) ≠ 0 := by exact_mod_cast hd

/-- Vanishing of `[x^n y^m] genFunI` whenever `n ≤ m`. -/
theorem bivCoeff_genFunI_zero_of_le {n m : ℕ} (h : n ≤ m) : bivCoeff n m genFunI = 0 := by
  rcases n with _ | k <;> [simp; (rw [bivCoeff_genFunI, ite_eq_right (Nat.succ_ne_zero k),
    Nat.add_sub_cancel, recipBinom_of_lt (by omega : k < m), mul_zero])]

/-- Vanishing of `[x^n y^m] genFunJ` whenever `n + 1 ≤ m`. -/
theorem bivCoeff_genFunJ_zero_of_le {n m : ℕ} (h : n + 1 ≤ m) :
    bivCoeff n m genFunJ = 0 := by
  rcases n with _ | k <;> [simp; rcases m with _ | r <;> [simp; (rw [bivCoeff_genFunJ,
    ite_eq_right (by omega : ¬ (k + 1 = 0 ∨ r + 1 = 0)), Nat.add_sub_cancel, Nat.add_sub_cancel,
    recipBinom_of_lt (by omega : k < r), mul_zero])]]

/-- Vanishing of `[x^n y^m] genFunK` whenever `n + 2 ≤ m`. -/
theorem bivCoeff_genFunK_zero_of_le {n m : ℕ} (h : n + 2 ≤ m) :
    bivCoeff n m genFunK = 0 := by
  rcases m with _ | r <;> [simp; (rw [bivCoeff_genFunK, ite_eq_right (Nat.succ_ne_zero r),
    Nat.add_sub_cancel, recipBinom_of_lt (by omega : n < r), mul_zero])]

/-- Absolute summability of the bivariate and row-grouped complex series for $I(x, y)$ on
$\|x\| < 1, \|xy\| < 1$. -/
theorem genFunI_complex_summable {x y : ℂ} (hx : ‖x‖ < 1) (hxy : ‖x * y‖ < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI : ℚ) : ℂ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range n, ((bivCoeff n m genFunI : ℚ) : ℂ) * x ^ n * y ^ m) := by
  obtain ⟨hA, _⟩ := genFunA_complex_summable hx hxy
  have hs : Summable fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI : ℚ) : ℂ) * x ^ p.1 * y ^ p.2 := by
    refine summable_succ_fst_norm (fun n m ↦ ((bivCoeff n m genFunI : ℚ) : ℂ) * x ^ n * y ^ m)
      (fun m ↦ by simp) ((hA.norm.mul_left ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    rw [bivCoeff_genFunI, ite_eq_right (Nat.succ_ne_zero p.1), Nat.add_sub_cancel]; push_cast
    exact (le_of_eq (congrArg norm (by rw [pow_succ' x p.1]; ring))).trans
      (norm_inv_nat_mul_le p.1 x _)
  exact ⟨hs, summable_row_of_biv _ hs (fun n ↦ n) fun n m h ↦ by
    rw [bivCoeff_genFunI_zero_of_le h]; simp⟩

/-- Closed-form `HasSum` evaluation of the complex bivariate and row-grouped series for $I(x, y)$
on $\|x\| < 1, \|xy\| < 1, 1 + y - xy \ne 0$. -/
theorem genFunI_complex_hasSum {x y : ℂ} (hx : ‖x‖ < 1) (hxy : ‖x * y‖ < 1)
    (hd : 1 + y - x * y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI : ℚ) : ℂ) * x ^ p.1 * y ^ p.2)
      (genFunIComplex x y) ∧
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range n, ((bivCoeff n m genFunI : ℚ) : ℂ) * x ^ n * y ^ m)
      (genFunIComplex x y) := by
  obtain ⟨hs, _⟩ := genFunI_complex_summable hx hxy
  have hIC : -(Complex.log (1 - x) + Complex.log (1 - x * y)) / (1 + y - x * y) =
      genFunIComplex x y := by
    rw [genFunIComplex_def, show (x - 1) * y - 1 = -(1 + y - x * y) by ring, div_neg, neg_div]
  have hrow_n : HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range n,
      ((bivCoeff n m genFunI : ℚ) : ℂ) * x ^ n * y ^ m) (genFunIComplex x y) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa only [Finset.sum_range_one, Finset.range_zero, Finset.sum_empty, sub_zero] using
      hIC ▸ (complex_hasSum_row_I hx hxy hd).congr_fun fun k ↦ by
        rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [bivCoeff_genFunI, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
        push_cast; ring
  have hprod : ∑' p : ℕ × ℕ, ((bivCoeff p.1 p.2 genFunI : ℚ) : ℂ) * x ^ p.1 * y ^ p.2 =
      genFunIComplex x y := by
    rw [hs.tsum_prod, ← hrow_n.tsum_eq]
    exact tsum_congr fun n ↦ tsum_eq_sum (s := Finset.range n) fun m hm ↦ by
      rw [bivCoeff_genFunI_zero_of_le (Finset.mem_range.not.mp hm |> not_lt.mp)]; simp
  exact ⟨hprod ▸ hs.hasSum, hrow_n⟩

/-- Absolute summability of the real bivariate and row-grouped series for $I(x, y)$ on
$|x| < 1, |xy| < 1$. -/
theorem genFunI_real_summable {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range n, ((bivCoeff n m genFunI : ℚ) : ℝ) * x ^ n * y ^ m) := by
  obtain ⟨hxC, hxyC⟩ := real_dom_to_complex hx hxy
  obtain ⟨h1, h2⟩ := genFunI_complex_summable hxC hxyC
  exact reCLM_biv_summable genFunI (fun n ↦ n) h1 h2

/-- Closed-form `HasSum` evaluation of the real bivariate and row-grouped series for $I(x, y)$
on $|x| < 1, |xy| < 1, 1 + y - xy \ne 0$. -/
theorem genFunI_real_hasSum {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1)
    (hd : 1 + y - x * y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunI : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunIReal x y) ∧
    HasSum (fun n : ℕ ↦ ∑ m ∈ Finset.range n, ((bivCoeff n m genFunI : ℚ) : ℝ) * x ^ n * y ^ m)
      (genFunIReal x y) := by
  obtain ⟨hxC, hxyC⟩ := real_dom_to_complex hx hxy
  obtain ⟨h1, h2⟩ := genFunI_complex_hasSum hxC hxyC (real_den_to_complex hd)
  have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have h1xy : 0 < 1 - x * y := by linarith [(abs_lt.mp hxy).2]
  have hIC : Complex.reCLM (genFunIComplex (x : ℂ) (y : ℂ)) = genFunIReal x y := by
    rw [show genFunIComplex (x : ℂ) (y : ℂ) = (genFunIReal x y : ℂ) by
      rw [genFunIComplex_def, genFunIReal_def]
      have hlog : Complex.log (1 - (x : ℂ)) + Complex.log (1 - (x : ℂ) * y) =
          (Real.log ((1 - x) * (1 - x * y)) : ℂ) := by
        rw [Real.log_mul h1x.ne' h1xy.ne', Complex.ofReal_add,
          Complex.ofReal_log h1x.le, Complex.ofReal_log h1xy.le]; push_cast; rfl
      rw [hlog]; push_cast; rfl, Complex.reCLM_apply, Complex.ofReal_re]
  exact reCLM_biv_hasSum genFunI (fun n ↦ n) hIC h1 h2

/-- Absolute summability of the real bivariate and row-grouped series for $K(x, y)$ on
$|x| < 1, |xy| < 1$. -/
theorem genFunK_real_summable {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunK : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 2), ((bivCoeff n m genFunK : ℚ) : ℝ) * x ^ n * y ^ m) := by
  obtain ⟨hA, _⟩ := genFunA_real_summable hx hxy
  have hs : Summable fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunK : ℚ) : ℝ) * x ^ p.1 * y ^ p.2 := by
    refine summable_succ_snd_norm (fun n m ↦ ((bivCoeff n m genFunK : ℚ) : ℝ) * x ^ n * y ^ m)
      (fun n ↦ by simp) ((hA.norm.mul_left ‖y‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    rw [bivCoeff_genFunK, ite_eq_right (Nat.succ_ne_zero p.2), Nat.add_sub_cancel]; push_cast
    exact (le_of_eq (congrArg norm (by rw [pow_succ' y p.2]; ring))).trans
      (norm_inv_nat_mul_le p.2 y _)
  exact ⟨hs, summable_row_of_biv _ hs (· + 2) fun n m h ↦ by
    rw [bivCoeff_genFunK_zero_of_le h]; simp⟩

/-- Absolute summability of the real bivariate and row-grouped series for $J(x, y)$ on
$|x| < 1, |xy| < 1$. -/
theorem genFunJ_real_summable {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1) :
    Summable (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunJ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) ∧
    Summable (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunJ : ℚ) : ℝ) * x ^ n * y ^ m) := by
  obtain ⟨hK, _⟩ := genFunK_real_summable hx hxy
  have hs : Summable fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunJ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2 := by
    refine summable_succ_fst_norm (fun n m ↦ ((bivCoeff n m genFunJ : ℚ) : ℝ) * x ^ n * y ^ m)
      (fun m ↦ by simp) ((hK.norm.mul_left ‖x‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_)
    have hcoeff : ((bivCoeff (p.1 + 1) p.2 genFunJ : ℚ) : ℝ) =
        ((p.1 : ℝ) + 1)⁻¹ * ((bivCoeff p.1 p.2 genFunK : ℚ) : ℝ) := by
      rcases p.2 with _ | r <;> [simp; (rw [bivCoeff_genFunJ, bivCoeff_genFunK,
        ite_eq_right (by omega : ¬ (p.1 + 1 = 0 ∨ r + 1 = 0)),
        ite_eq_right (Nat.succ_ne_zero r)]; push_cast; field_simp)]
    rw [hcoeff]; exact (le_of_eq (congrArg norm (by rw [pow_succ' x p.1]; ring))).trans
      (norm_inv_nat_mul_le p.1 x _)
  exact ⟨hs, summable_row_of_biv _ hs (· + 1) fun n m h ↦ by
    rw [bivCoeff_genFunJ_zero_of_le h]; simp⟩

private lemma tsum_eq_integral_col (a b : ℕ → ℕ → ℝ) {x y : ℝ} (ha0 : ∀ n, a n 0 = 0)
    (hstep : ∀ n r : ℕ, ((r : ℝ) + 1) * a n (r + 1) = b n r)
    (hb : Summable fun p : ℕ × ℕ ↦ |b p.1 p.2| * |x| ^ p.1 * |y| ^ p.2) :
    (∑' p : ℕ × ℕ, a p.1 p.2 * x ^ p.1 * y ^ p.2) =
        (∫ t in (0 : ℝ)..1, y * ∑' p : ℕ × ℕ, b p.1 p.2 * x ^ p.1 * (t * y) ^ p.2) ∧
      IntervalIntegrable (fun t : ℝ ↦ y * ∑' p : ℕ × ℕ, b p.1 p.2 * x ^ p.1 * (t * y) ^ p.2)
        volume 0 1 := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let F : ℕ × ℕ → ℝ → ℝ := fun p t ↦ y * (b p.1 p.2 * x ^ p.1 * (t * y) ^ p.2)
  have hF_norm : ∀ p : ℕ × ℕ, ∫ t, ‖F p t‖ ∂μ ≤ |y| * (|b p.1 p.2| * |x| ^ p.1 * |y| ^ p.2) :=
    fun p ↦ by
      have hcongr : ∀ t ∈ Ioc (0 : ℝ) 1,
          ‖F p t‖ = (|y| * (|b p.1 p.2| * |x| ^ p.1 * |y| ^ p.2)) * t ^ p.2 := fun t ht ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul,
          mul_pow, abs_of_pos ht.1]; ring
      change ∫ t in Ioc (0 : ℝ) 1, ‖F p t‖ ∂volume ≤ _
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul, setIntegral_pow_Ioc]
      exact mul_le_of_le_one_right (by positivity)
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) p.2]))
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun p ↦ (by fun_prop : Continuous (F p)).integrableOn_Ioc)
    ((hb.mul_left |y|).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm)
  have hterm : (fun p : ℕ × ℕ ↦ ∫ t, F p t ∂μ) =
      fun p : ℕ × ℕ ↦ a p.1 (p.2 + 1) * x ^ p.1 * y ^ (p.2 + 1) := funext fun p ↦ by
    change ∫ t in Ioc (0 : ℝ) 1, F p t = _
    rw [show F p = fun t : ℝ ↦ (y * (b p.1 p.2 * x ^ p.1 * y ^ p.2)) * t ^ p.2 from
        funext fun t ↦ by dsimp only [F]; rw [mul_pow]; ring,
      integral_const_mul, setIntegral_pow_Ioc, ← hstep p.1 p.2, pow_succ' y p.2]
    have hp2 : (p.2 : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp2]
  rw [hterm] at hhas
  have he_inj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) := fun _ _ h ↦
    Prod.ext (Prod.mk.injEq .. ▸ h).1 (Nat.succ.inj (Prod.mk.injEq .. ▸ h).2)
  have hsum_a : HasSum (fun p : ℕ × ℕ ↦ a p.1 p.2 * x ^ p.1 * y ^ p.2)
      (∫ t in Ioc (0 : ℝ) 1, ∑' p : ℕ × ℕ, F p t) :=
    (he_inj.hasSum_iff fun p hp ↦ by
      rcases p with ⟨n, _ | r⟩
      · simp [ha0 n]
      · exact absurd ⟨(n, r), rfl⟩ hp).mp hhas
  have hpt : ∀ t : ℝ, (∑' p : ℕ × ℕ, F p t) =
      y * ∑' p : ℕ × ℕ, b p.1 p.2 * x ^ p.1 * (t * y) ^ p.2 := fun t ↦ by
    dsimp only [F]; rw [tsum_mul_left]
  rw [hsum_a.tsum_eq, intervalIntegral.integral_of_le zero_le_one]
  refine ⟨congrArg (fun g ↦ ∫ t in Ioc (0 : ℝ) 1, g t) (funext hpt),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (MeasureTheory.Measure.integrableOn_of_bounded (by simp)
        (((AEMeasurable.tsum fun p ↦ (by fun_prop : Continuous (F p)).aemeasurable).congr
          (ae_of_all _ hpt)).aestronglyMeasurable)
        (M := |y| * ∑' p : ℕ × ℕ, |b p.1 p.2| * |x| ^ p.1 * |y| ^ p.2) ?_)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hbound : ∀ p : ℕ × ℕ, ‖F p t‖ ≤ |y| * (|b p.1 p.2| * |x| ^ p.1 * |y| ^ p.2) := fun p ↦ by
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul,
      mul_pow, abs_of_pos ht.1]
    have htp : t ^ p.2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    calc |y| * (|b p.1 p.2| * |x| ^ p.1 * (t ^ p.2 * |y| ^ p.2))
        ≤ |y| * (|b p.1 p.2| * |x| ^ p.1 * (1 * |y| ^ p.2)) := by gcongr
      _ = |y| * (|b p.1 p.2| * |x| ^ p.1 * |y| ^ p.2) := by ring
  have hft : Summable fun p : ℕ × ℕ ↦ ‖F p t‖ :=
    (hb.mul_left |y|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  rw [← hpt t]
  exact (norm_tsum_le_tsum_norm hft).trans
    ((hft.tsum_le_tsum hbound (hb.mul_left |y|)).trans_eq tsum_mul_left)

private lemma integral_eq_sub_of_hasDerivAt_away {G g : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn G (Icc 0 1)) (hint : IntervalIntegrable g volume 0 1)
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, 1 + a * t ≠ 0 → HasDerivAt G (g t) t) :
    ∫ t in (0 : ℝ)..1, g t = G 1 - G 0 := by
  have ht0 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := (hc 0 ⟨le_rfl, zero_le_one⟩).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  have ht1 : Tendsto G (𝓝[<] 1) (𝓝 (G 1)) := (hc 1 ⟨zero_le_one, le_rfl⟩).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  by_cases hroot : ∃ t₀ ∈ Ioo (0 : ℝ) 1, 1 + a * t₀ = 0
  · rcases hroot with ⟨t₀, ht₀, ht₀_eq⟩
    have ha : a ≠ 0 := by rintro rfl; simp at ht₀_eq
    have ht₀_only : ∀ t, 1 + a * t = 0 → t = t₀ := fun t ht ↦ mul_left_cancel₀ ha (by linarith)
    have hcm := (hc.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)).tendsto
    have hs1 : uIcc 0 t₀ ⊆ uIcc 0 1 :=
      uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (Or.inl ⟨ht₀.1.le, ht₀.2.le⟩))
    have hs2 : uIcc t₀ 1 ⊆ uIcc 0 1 :=
      uIcc_subset_uIcc (mem_uIcc.mpr (Or.inl ⟨ht₀.1.le, ht₀.2.le⟩)) right_mem_uIcc
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hs1) (hint.mono_set hs2),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht₀.1
        (fun t ht ↦ hd t ⟨ht.1, ht.2.trans ht₀.2⟩ fun hz ↦ (ht₀_only t hz ▸ ht.2).false)
        (hint.mono_set hs1) ht0 (hcm.mono_left nhdsWithin_le_nhds),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht₀.2
        (fun t ht ↦ hd t ⟨ht₀.1.trans ht.1, ht.2⟩ fun hz ↦ (ht₀_only t hz ▸ ht.1).false)
        (hint.mono_set hs2) (hcm.mono_left nhdsWithin_le_nhds) ht1]; ring
  · push Not at hroot
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
      (fun t ht ↦ hd t ht (hroot t ht)) hint ht0 ht1

private noncomputable def logRatio (z : ℝ) : ℝ := if z = 0 then -1 else Real.log (1 - z) / z

private lemma logRatio_continuousOn {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn logRatio (Icc (-r) r) := by
  have htsum_eq : ∀ z ∈ Icc (-r) r, logRatio z = -∑' n : ℕ, z ^ n / (n + 1 : ℝ) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [logRatio, ite_eq_left rfl, tsum_eq_single 0 (fun n hn ↦ by simp [hn])]; simp
    · have hs := (hasSum_nat_add_iff' 1).mpr
        (Real.hasSum_pow_div_natCast ((abs_le.mpr hz).trans_lt hr1))
      simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero,
        Nat.cast_add, Nat.cast_one] at hs
      rw [logRatio, ite_eq_right hz0, ((hs.div_const z).congr_fun fun n ↦ by
        rw [pow_succ', mul_div_assoc, mul_div_cancel_left₀ _ hz0]).tsum_eq]; ring
  refine ((continuousOn_tsum (fun n ↦ ((continuous_pow n).div_const _).continuousOn)
    (summable_geometric_of_lt_one hr0 hr1) fun n z hz ↦ ?_).neg).congr htsum_eq
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
  exact (div_le_self (pow_nonneg (abs_nonneg z) n)
    (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
    (pow_le_pow_left₀ (abs_nonneg z) (abs_le.mpr hz) n)

private lemma hasDerivAt_logRatio {z : ℝ} (hz0 : z ≠ 0) (hz1 : 0 < 1 - z) :
    HasDerivAt logRatio ((-z / (1 - z) - Real.log (1 - z)) / z ^ 2) z := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s) / s)
      ((-z / (1 - z) - Real.log (1 - z)) / z ^ 2) z :=
    ((((hasDerivAt_id' z).const_sub 1).log hz1.ne').div (hasDerivAt_id' z) hz0).congr_deriv
      (by field_simp [hz0, hz1.ne'])
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_ne.mem_nhds hz0) fun s hs ↦ by rw [logRatio, ite_eq_right hs])

private lemma affine_u_mem_Icc {x y s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    x * (1 + (1 - x) * (s * y)) ∈
      Icc (-max |x| |x * (1 + (1 - x) * y)|) (max |x| |x * (1 + (1 - x) * y)|) :=
  abs_le.mp <| by
    rw [show x * (1 + (1 - x) * (s * y)) = (1 - s) * x + s * (x * (1 + (1 - x) * y)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hs.2] : 0 ≤ 1 - s), abs_of_nonneg hs.1]
    linarith [mul_le_mul_of_nonneg_left (le_max_left |x| |x * (1 + (1 - x) * y)|)
        (by linarith [hs.2] : 0 ≤ 1 - s),
      mul_le_mul_of_nonneg_left (le_max_right |x| |x * (1 + (1 - x) * y)|) hs.1]

private lemma affine_u_step {x y t : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1)
    (hxu : |x * (1 + (1 - x) * y)| < 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (htw : 1 + ((1 - x) * y) * t ≠ 0) :
    1 + (1 - x) * (t * y) ≠ 0 ∧ |x * (t * y)| < 1 ∧ 1 + (t * y) - x * (t * y) ≠ 0 ∧
      |x * (1 + (1 - x) * (t * y))| < 1 ∧
      HasDerivAt (fun s : ℝ ↦ x * (1 + (1 - x) * (s * y))) (x * (1 - x) * y) t := by
  have htw' : 1 + (1 - x) * (t * y) ≠ 0 := by convert htw using 2; ring
  have ht_xy : |x * (t * y)| < 1 := by
    rw [show x * (t * y) = t * (x * y) by ring, abs_mul, abs_of_pos ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2.le).trans_lt hxy
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + (1 - x) * (s * y)) ((1 - x) * y) t := by
    simpa using (((hasDerivAt_id t).mul_const y).const_mul (1 - x)).const_add 1
  exact ⟨htw', ht_xy,
    by simpa [show 1 + (t * y) - x * (t * y) = 1 + (1 - x) * (t * y) by ring] using htw',
    (abs_le.mpr (affine_u_mem_Icc (Ioo_subset_Icc_self ht))).trans_lt (max_lt hx hxu),
    (h1.const_mul x).congr_deriv (by ring)⟩

/-- Closed-form `HasSum` evaluation of the real bivariate and row-grouped series for $J(x, y)$
on $|x| < 1, |xy| < 1, |x(1 + (1 - x)y)| < 1$. -/
theorem genFunJ_real_hasSum {x y : ℝ} (hx : |x| < 1) (hxy : |x * y| < 1)
    (hxu : |x * (1 + (1 - x) * y)| < 1) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunJ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunJReal x y) ∧
    HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 1), ((bivCoeff n m genFunJ : ℚ) : ℝ) * x ^ n * y ^ m)
      (genFunJReal x y) := by
  obtain ⟨hs_J, _⟩ := genFunJ_real_summable hx hxy
  have hJ_sum : (∑' p : ℕ × ℕ, ((bivCoeff p.1 p.2 genFunJ : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) =
      genFunJReal x y := by
    by_cases hx0 : x = 0
    · subst hx0
      rw [genFunJReal_def, zero_mul, MultipleZeta.polylog_two_zero, sub_self, zero_div]
      exact (tsum_congr fun p ↦ by
        rcases p with ⟨_ | k, m⟩ <;> [simp; simp [zero_pow (Nat.succ_ne_zero k)]]).trans tsum_zero
    · obtain ⟨hI, _⟩ := genFunI_real_summable hx hxy
      have hstep : ∀ n r : ℕ, ((r : ℝ) + 1) * ((bivCoeff n (r + 1) genFunJ : ℚ) : ℝ) =
          ((bivCoeff n r genFunI : ℚ) : ℝ) := fun n r ↦ by
        rcases n with _ | k
        · simp
        · rw [bivCoeff_genFunJ, bivCoeff_genFunI,
            ite_eq_right (by omega : ¬ (k + 1 = 0 ∨ r + 1 = 0)),
            ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, Nat.add_sub_cancel]
          push_cast
          have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hr1]
      have hcol := tsum_eq_integral_col (fun n m ↦ ((bivCoeff n m genFunJ : ℚ) : ℝ))
        (fun n r ↦ ((bivCoeff n r genFunI : ℚ) : ℝ)) (x := x) (y := y) (fun _ ↦ by simp)
        hstep (hI.abs.congr fun p ↦ by rw [abs_mul, abs_mul, abs_pow, abs_pow])
      let G : ℝ → ℝ := fun t ↦ genFunJReal x (t * y)
      have hG_cont : ContinuousOn G (Icc 0 1) :=
        (((MultipleZeta.continuousOn_polylog_of_two_le le_rfl).comp
          (f := fun s : ℝ ↦ x * (1 + (1 - x) * (s * y))) (by fun_prop) fun _ hs ↦
            Icc_subset_Icc (neg_le_neg (max_lt hx hxu).le) (max_lt hx hxu).le
              (affine_u_mem_Icc hs)).sub
          (continuousOn_const (c := MultipleZeta.polylog 2 x))).div_const (1 - x) |>.congr
          fun _ _ ↦ by dsimp only [G]; rw [genFunJReal_def]; rfl
      have hG_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, 1 + ((1 - x) * y) * t ≠ 0 →
          HasDerivAt G (y * ∑' p : ℕ × ℕ,
            ((bivCoeff p.1 p.2 genFunI : ℚ) : ℝ) * x ^ p.1 * (t * y) ^ p.2) t :=
        fun t ht htw ↦ by
          obtain ⟨htw', ht_xy, hdw, hus, hu_d⟩ := affine_u_step hx hxy hxu ht htw
          rw [(genFunI_real_hasSum hx ht_xy hdw).1.tsum_eq]
          have h1x : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
          refine (((MultipleZeta.hasDerivAt_polylog_two (mul_ne_zero hx0 htw') hus).comp t
            hu_d).sub_const _).div_const (1 - x) |>.congr_deriv ?_
          rw [genFunIReal_def, show 1 - x * (1 + (1 - x) * (t * y)) = (1 - x) * (1 - x * (t * y))
            by ring, show (x - 1) * (t * y) - 1 = -(1 + (1 - x) * (t * y)) by ring]
          field_simp [hx0, htw', h1x]
      rw [hcol.1, integral_eq_sub_of_hasDerivAt_away hG_cont hcol.2 hG_deriv]
      simp [G, genFunJReal_def]
  exact ⟨hJ_sum ▸ hs_J.hasSum,
    hasSum_row_of_biv (fun n m ↦ ((bivCoeff n m genFunJ : ℚ) : ℝ) * x ^ n * y ^ m)
      hs_J (hJ_sum ▸ hs_J.hasSum) (· + 1) fun n m h ↦ by
        rw [bivCoeff_genFunJ_zero_of_le h]; simp⟩

/-- Closed-form `HasSum` evaluation of the real bivariate and row-grouped series for $K(x, y)$
at $x = 0$: for every $y \in \mathbb{R}$, both series sum to $y$. -/
theorem genFunK_real_hasSum_zero (y : ℝ) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunK : ℚ) : ℝ) * (0 : ℝ) ^ p.1 * y ^ p.2) y ∧
    HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 2), ((bivCoeff n m genFunK : ℚ) : ℝ) * (0 : ℝ) ^ n * y ^ m) y :=
  ⟨(hasSum_single (0, 1) fun p hp ↦ by
      rcases p with ⟨_ | k, _ | _ | r'⟩ <;> simp_all).trans_eq (by simp),
   (hasSum_single 0 fun n hn ↦ by rcases n with _ | k <;> [exact absurd rfl hn; simp]).trans_eq
      (by simp [Finset.sum_range_succ])⟩

/-- Closed-form `HasSum` evaluation of the real bivariate and row-grouped series for $K(x, y)$
on $x \ne 0, |x| < 1, |xy| < 1, |x(1 + (1 - x)y)| < 1, 1 + (1 - x)y \ne 0$. -/
theorem genFunK_real_hasSum {x y : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) (hxy : |x * y| < 1)
    (hxu : |x * (1 + (1 - x) * y)| < 1) (hd : 1 + (1 - x) * y ≠ 0) :
    HasSum (fun p : ℕ × ℕ ↦ ((bivCoeff p.1 p.2 genFunK : ℚ) : ℝ) * x ^ p.1 * y ^ p.2)
      (genFunKReal x y) ∧
    HasSum (fun n : ℕ ↦
      ∑ m ∈ Finset.range (n + 2), ((bivCoeff n m genFunK : ℚ) : ℝ) * x ^ n * y ^ m)
      (genFunKReal x y) := by
  obtain ⟨hs_K, _⟩ := genFunK_real_summable hx hxy
  have hK_sum : (∑' p : ℕ × ℕ, ((bivCoeff p.1 p.2 genFunK : ℚ) : ℝ) * x ^ p.1 * y ^ p.2) =
      genFunKReal x y := by
    obtain ⟨hA, _⟩ := genFunA_real_summable hx hxy
    have hcol := tsum_eq_integral_col (fun n m ↦ ((bivCoeff n m genFunK : ℚ) : ℝ))
      (fun n r ↦ (recipBinom n r : ℝ)) (x := x) (y := y) (fun _ ↦ by simp)
      (fun n r ↦ by
        rw [bivCoeff_genFunK, ite_eq_right (Nat.succ_ne_zero r), Nat.add_sub_cancel]
        push_cast; field_simp)
      (hA.abs.congr fun p ↦ by rw [abs_mul, abs_mul, abs_pow, abs_pow])
    let rmax : ℝ := max |x| |x * (1 + (1 - x) * y)|
    have hrmax1 : rmax < 1 := max_lt hx hxu
    let G : ℝ → ℝ := fun t ↦
      (1 - x)⁻¹ * (Real.log (1 - x) / x -
          (1 + (1 - 2 * x) * (t * y)) * logRatio (x * (1 + (1 - x) * (t * y)))) +
        (MultipleZeta.polylog 2 (x * (1 + (1 - x) * (t * y))) - MultipleZeta.polylog 2 x) /
          (1 - x) ^ 2
    have hG_cont : ContinuousOn G (Icc 0 1) :=
      (continuousOn_const.mul (continuousOn_const.sub
        ((by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 + (1 - 2 * x) * (t * y)) (Icc 0 1)).mul
          ((logRatio_continuousOn ((abs_nonneg x).trans (le_max_left _ _)) hrmax1).comp
            (f := fun t : ℝ ↦ x * (1 + (1 - x) * (t * y))) (by fun_prop) fun _ hs ↦
              affine_u_mem_Icc hs)))).add
        ((((MultipleZeta.continuousOn_polylog_of_two_le le_rfl).comp
          (f := fun t : ℝ ↦ x * (1 + (1 - x) * (t * y))) (by fun_prop) fun _ hs ↦
            Icc_subset_Icc (neg_le_neg hrmax1.le) hrmax1.le (affine_u_mem_Icc hs)).sub
          (continuousOn_const (c := MultipleZeta.polylog 2 x))).div_const _)
    have hG_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, 1 + ((1 - x) * y) * t ≠ 0 →
        HasDerivAt G (y * ∑' p : ℕ × ℕ, (recipBinom p.1 p.2 : ℝ) * x ^ p.1 * (t * y) ^ p.2) t :=
      fun t ht htw ↦ by
        obtain ⟨htw', hsxy, hdw, hus, hu_d⟩ := affine_u_step hx hxy hxu ht htw
        rw [(genFunA_real_hasSum hx hsxy hdw).1.tsum_eq]
        have hu0 : x * (1 + (1 - x) * (t * y)) ≠ 0 := mul_ne_zero hx0 htw'
        have h1x : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
        have h1xsy : 0 < 1 - x * (t * y) := by linarith [(abs_lt.mp hsxy).2]
        have h1u : 1 - x * (1 + (1 - x) * (t * y)) = (1 - x) * (1 - x * (t * y)) := by ring
        have hnum_d : HasDerivAt (fun s : ℝ ↦ 1 + (1 - 2 * x) * (s * y)) ((1 - 2 * x) * y) t := by
          simpa using (((hasDerivAt_id t).mul_const y).const_mul (1 - 2 * x)).const_add 1
        have hpart1 := ((hnum_d.mul ((hasDerivAt_logRatio hu0
          (h1u ▸ mul_pos h1x h1xsy)).comp t hu_d)).const_sub
          (Real.log (1 - x) / x)).const_mul (1 - x)⁻¹
        have hpart2 := ((MultipleZeta.hasDerivAt_polylog_two hu0 hus).comp t hu_d).sub_const
          (MultipleZeta.polylog 2 x) |>.div_const ((1 - x) ^ 2)
        refine (hpart1.add hpart2).congr_deriv ?_
        dsimp only [Function.comp_apply]
        rw [logRatio, ite_eq_right hu0, genFunAReal_def, h1u,
          show 1 + t * y - x * (t * y) = 1 + (1 - x) * (t * y) by ring]
        have htxy : 1 - x * t * y ≠ 0 := by rw [mul_assoc]; exact h1xsy.ne'
        have htxy2 : 1 + (1 - x) * t * y ≠ 0 := by rw [mul_assoc]; exact htw'
        apply mul_left_cancel₀ (by positivity :
          (1 - x) ^ 2 * x ^ 2 * (1 + (1 - x) * (t * y)) ^ 2 * (1 - x * (t * y)) ≠ 0)
        rw [mul_add]; field_simp [hx0, h1x.ne', h1xsy.ne', htw', htxy, htxy2]; ring
    rw [hcol.1, integral_eq_sub_of_hasDerivAt_away hG_cont hcol.2 hG_deriv]
    have hG0 : G 0 = 0 := by simp [G, logRatio, hx0]
    have hG1 : G 1 = genFunKReal x y := by
      dsimp only [G]; rw [one_mul, logRatio, ite_eq_right (mul_ne_zero hx0 hd), genFunKReal_def]
      ring
    rw [hG0, hG1, sub_zero]
  exact ⟨hK_sum ▸ hs_K.hasSum,
    hasSum_row_of_biv (fun n m ↦ ((bivCoeff n m genFunK : ℚ) : ℝ) * x ^ n * y ^ m)
      hs_K (hK_sum ▸ hs_K.hasSum) (· + 2) fun n m h ↦ by
        rw [bivCoeff_genFunK_zero_of_le h]; simp⟩

end AnalyticGenFunIJK

end Papers.arxiv_2602_07822
