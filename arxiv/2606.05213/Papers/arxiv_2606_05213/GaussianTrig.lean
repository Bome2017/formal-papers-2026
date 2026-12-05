module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Dattoli, Roberto Ricci, Tommaso
   Severati, "Umbral methods, function factorisation and generalisation of the Fourier transform
   method", arXiv:2606.05213 (v1), https://arxiv.org/abs/2606.05213. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Papers.arxiv_2606_05213.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Trigonometry and Kramers--Kronig Relations (`arXiv:2606.05213v1`, Section 1)

This module formalizes Section 1 of Dattoli, Ricci, and Severati (`arXiv:2606.05213v1`), proving:

* the umbral series expansions of `gaussianCos`, `gaussianExp`, and `gaussianSin`;
* the Lorentzian partial fraction decomposition;
* the corrected Gaussian Euler formulas relating `gaussianCos` and `gaussianSin` to `gaussianExp`
  (together with counterexamples refuting the literal `e_g(±ix)` typo in Section 1);
* the Kramers--Kronig / Cauchy principal-value Hilbert transform relations between `gaussianCos`
  and `gaussianSin`, proved under standard Lean axioms.
-/

namespace Papers.arxiv_2606_05213

public section

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-! ### Umbral Series Expansions and Lorentzian Partial Fraction -/

/-- Umbral series expansion `C_g(z) = ∑_{r=0}^∞ z^{2r} (-1)^r ĉ^r φ₀` (Section 1). -/
theorem gaussianCos_eq_umbral_tsum (z : ℂ) :
    gaussianCos z = ∑' r : ℕ, z ^ (2 * r) * (-1 : ℂ) ^ r * umbralC (r : ℂ) := by
  have hsum : HasSum (fun r : ℕ ↦ (-z ^ 2) ^ r / (r.factorial : ℂ)) (Complex.exp (-z ^ 2)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp (-z ^ 2)
  rw [gaussianCos_def, ← hsum.tsum_eq]
  congr 1
  ext r
  rw [umbralC_def, add_comm (1 : ℂ), Complex.Gamma_nat_eq_factorial, div_eq_mul_inv]
  congr 1
  calc (-z ^ 2) ^ r = ((-1 : ℂ) * z ^ 2) ^ r := by ring
    _ = (-1 : ℂ) ^ r * (z ^ 2) ^ r := mul_pow _ _ _
    _ = z ^ (2 * r) * (-1 : ℂ) ^ r := by rw [← pow_mul, mul_comm]

/-- Partial fraction identity `1 / (1 + u^2) = (1 / 2) * (1 / (1 - i u) + 1 / (1 + i u))`
(Section 1, Eq. (2)). -/
theorem lorentzian_partial_fraction {u : ℂ} (h1 : 1 - Complex.I * u ≠ 0)
    (h2 : 1 + Complex.I * u ≠ 0) :
    1 / (1 + u ^ 2) = (1 / 2 : ℂ) * (1 / (1 - Complex.I * u) + 1 / (1 + Complex.I * u)) := by
  have hprod : (1 - Complex.I * u) * (1 + Complex.I * u) = 1 + u ^ 2 := by
    ring_nf
    simp [Complex.I_sq]
  rw [← hprod]
  field_simp [h1, h2]
  ring

/-- Umbral series expansion `e_g(z) = ∑_{r=0}^∞ (i z)^r ĉ^{r/2} φ₀` (Section 1, Eq. (3)). -/
theorem gaussianExp_eq_umbral_tsum (z : ℂ) :
    gaussianExp z = ∑' r : ℕ, (Complex.I * z) ^ r * umbralC ((r : ℂ) / 2) := by
  have hpos : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  have hsum := Complex.hasSum_mittagLeffler hpos 1 (Complex.I * z)
  rw [gaussianExp_def, ← hsum.tsum_eq]
  congr 1
  ext r
  have harg : (1 / 2 : ℂ) * (r : ℂ) + 1 = 1 + (r : ℂ) / 2 := by ring
  rw [umbralC_def, div_eq_mul_inv, harg]

/-! ### Corrected Gaussian Euler Formulas and Series for `S_g` -/

private lemma gaussianCos_neg (z : ℂ) : gaussianCos (-z) = gaussianCos z := by
  simp [gaussianCos_def]

private lemma gaussianSin_neg (z : ℂ) : gaussianSin (-z) = -gaussianSin z := by
  simp [gaussianSin_def, Complex.erfi_neg]

/-- Corrected Gaussian Euler formula for cosine:
`C_g(z) = (1 / 2) * (e_g(z) + e_g(-z))` (repaired Section 1, Eq. (5)). -/
theorem gaussianCos_eq_half_sum_gaussianExp (z : ℂ) :
    gaussianCos z = (1 / 2 : ℂ) * (gaussianExp z + gaussianExp (-z)) := by
  rw [gaussianExp_eq_cos_add_I_sin z, gaussianExp_eq_cos_add_I_sin (-z),
    gaussianCos_neg, gaussianSin_neg]
  ring

/-- Corrected Gaussian Euler formula for sine:
`S_g(z) = (1 / (2 i)) * (e_g(z) - e_g(-z))` (repaired Section 1, Eq. (4)). -/
theorem gaussianSin_eq_half_sub_gaussianExp (z : ℂ) :
    gaussianSin z = (1 / (2 * Complex.I)) * (gaussianExp z - gaussianExp (-z)) := by
  rw [gaussianExp_eq_cos_add_I_sin z, gaussianExp_eq_cos_add_I_sin (-z),
    gaussianCos_neg, gaussianSin_neg]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [hI]
  ring

/-- Power series expansion
`S_g(z) = ∑_{q=0}^∞ (-1)^q z^{2q+1} / Γ(q + 3/2)` (Section 1). -/
theorem gaussianSin_eq_tsum (z : ℂ) :
    gaussianSin z =
      ∑' q : ℕ, (-1 : ℂ) ^ q * z ^ (2 * q + 1) / Complex.Gamma ((q : ℂ) + 3 / 2) := by
  have hpos : (0 : ℝ) < ((1 / 2 : ℂ)).re := by norm_num
  let f : ℕ → ℂ := fun n ↦ (Complex.I * z) ^ n / Complex.Gamma ((1 / 2 : ℂ) * n + 1)
  have hfull : HasSum f (gaussianExp z) := by
    rw [gaussianExp_def]
    exact Complex.hasSum_mittagLeffler hpos 1 (Complex.I * z)
  have heven : HasSum (fun q : ℕ ↦ f (2 * q)) (gaussianCos z) := by
    have hexp : HasSum (fun q : ℕ ↦ (-z ^ 2) ^ q / (q.factorial : ℂ)) (gaussianCos z) := by
      rw [gaussianCos_def, Complex.exp_eq_exp_ℂ]
      exact NormedSpace.expSeries_div_hasSum_exp (-z ^ 2)
    refine hexp.congr_fun fun q ↦ ?_
    dsimp only [f]
    have hpow : (-z ^ 2) ^ q = (Complex.I * z) ^ (2 * q) := by
      rw [pow_mul, mul_pow, Complex.I_sq]
      ring
    have harg : (1 / 2 : ℂ) * (2 * q : ℕ) + 1 = (q : ℂ) + 1 := by
      push_cast; ring
    rw [hpow, harg, Complex.Gamma_nat_eq_factorial]
  have hinj : Function.Injective (fun q : ℕ ↦ 2 * q + 1) := fun a b h ↦ by dsimp at h; omega
  have hodd_sum : Summable (fun q : ℕ ↦ f (2 * q + 1)) := hfull.summable.comp_injective hinj
  have hsplit : HasSum f (gaussianCos z + ∑' q : ℕ, f (2 * q + 1)) :=
    heven.even_add_odd hodd_sum.hasSum
  have hEq : gaussianCos z + ∑' q : ℕ, f (2 * q + 1) = gaussianExp z := hsplit.unique hfull
  have hI_sin : Complex.I * gaussianSin z = ∑' q : ℕ, f (2 * q + 1) := by
    rw [gaussianExp_eq_cos_add_I_sin] at hEq
    linear_combination -hEq
  have hterm : (fun q : ℕ ↦ f (2 * q + 1)) =
      fun q : ℕ ↦ Complex.I * ((-1 : ℂ) ^ q * z ^ (2 * q + 1) /
        Complex.Gamma ((q : ℂ) + 3 / 2)) := by
    ext q
    dsimp only [f]
    have hpow : (Complex.I * z) ^ (2 * q + 1) = Complex.I * ((-1 : ℂ) ^ q * z ^ (2 * q + 1)) := by
      rw [mul_pow, pow_succ, pow_mul, Complex.I_sq]
      ring
    have harg : (1 / 2 : ℂ) * (2 * q + 1 : ℕ) + 1 = (q : ℂ) + 3 / 2 := by
      push_cast; ring
    rw [hpow, harg, mul_div_assoc]
  rw [hterm, tsum_mul_left] at hI_sin
  exact mul_left_cancel₀ Complex.I_ne_zero hI_sin

/-! ### Refutation of the Literal `e_g(±ix)` Typo in Section 1, Eqs. (4)--(5) -/

/-- Counterexample showing that the literal printed right-hand side
`(1 / 2) * (e_g(i x) + e_g(-i x))` in Section 1, Eq. (5) disagrees with `C_g(x)` at `x = 1`. -/
theorem erratum_gaussianCos_literal_false :
    ∃ x : ℝ,
      (1 / 2 : ℂ) *
        (gaussianExp (Complex.I * (x : ℂ)) + gaussianExp (-Complex.I * (x : ℂ))) ≠
      gaussianCos (x : ℂ) := by
  refine ⟨1, ?_⟩
  have h1 : (1 / 2 : ℂ) *
      (gaussianExp (Complex.I * (1 : ℂ)) + gaussianExp (-Complex.I * (1 : ℂ))) =
      (Real.exp 1 : ℂ) := by
    have h := (gaussianCos_eq_half_sum_gaussianExp Complex.I).symm
    simp only [mul_one]
    rw [h, gaussianCos_def, Complex.I_sq, neg_neg, Complex.ofReal_exp, Complex.ofReal_one]
  have h2 : gaussianCos ((1 : ℝ) : ℂ) = (Real.exp (-1) : ℂ) := by
    rw [gaussianCos_ofReal, realGaussianCos_def]
    norm_num
  rw [Complex.ofReal_one, h1, ← Complex.ofReal_one, h2]
  intro hEq
  have hreal : Real.exp 1 = Real.exp (-1) := Complex.ofReal_injective hEq
  have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Counterexample showing that the literal printed right-hand side
`(1 / (2 i)) * (e_g(i x) - e_g(-i x))` in Section 1, Eq. (4) disagrees with `S_g(x)` at `x = 1`. -/
theorem erratum_gaussianSin_literal_false :
    ∃ x : ℝ,
      (1 / (2 * Complex.I)) *
        (gaussianExp (Complex.I * (x : ℂ)) - gaussianExp (-Complex.I * (x : ℂ))) ≠
      gaussianSin (x : ℂ) := by
  refine ⟨1, ?_⟩
  have h1 : (1 / (2 * Complex.I)) *
      (gaussianExp (Complex.I * ((1 : ℝ) : ℂ)) - gaussianExp (-Complex.I * ((1 : ℝ) : ℂ))) =
      Complex.I * ((Real.exp 1 * (1 - TauCeti.Real.erfc 1) : ℝ) : ℂ) := by
    have h := (gaussianSin_eq_half_sub_gaussianExp Complex.I).symm
    rw [Complex.ofReal_one, mul_one, mul_one, h, gaussianSin_def, Complex.erfi_def, Complex.I_sq,
      neg_neg, show Complex.I * Complex.I = -1 by rw [← sq, Complex.I_sq], Complex.erf_neg]
    have herf1 : Complex.erf (1 : ℂ) = ((1 - TauCeti.Real.erfc 1 : ℝ) : ℂ) := by
      have hc := Complex.erfc_def (1 : ℂ)
      rw [← Complex.ofReal_one, Complex.erfc_ofReal, Complex.ofReal_one] at hc
      push_cast
      linear_combination hc
    rw [herf1]
    push_cast
    ring
  have h2 : gaussianSin ((1 : ℝ) : ℂ) =
      (((2 / Real.sqrt Real.pi) * Real.dawson 1 : ℝ) : ℂ) := by
    rw [gaussianSin_ofReal, realGaussianSin_def, exp_neg_sq_mul_realErfi_eq_dawson]
  rw [h1, h2]
  intro hEq
  have hre := congr_arg Complex.re hEq
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero,
    sub_self, Complex.ofReal_re] at hre
  have hpos : 0 < (2 / Real.sqrt Real.pi) * Real.dawson 1 :=
    mul_pos (div_pos two_pos (Real.sqrt_pos.mpr Real.pi_pos)) (Real.dawson_pos zero_lt_one)
  linarith

/-! ### Principal-Value Folding Helpers -/

private lemma integral_cauchy_trunc_eq_folded_real {u : ℝ → ℝ} {x δ : ℝ} (hδ : 0 < δ)
    (h1 : IntegrableOn (fun t : ℝ ↦ u (x + t) / t) (Ici δ))
    (h2 : IntegrableOn (fun t : ℝ ↦ u (x - t) / t) (Ici δ)) :
    (∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, u ξ / (ξ - x)) =
      ∫ t in Ici δ, (u (x + t) - u (x - t)) / t := by
  have hset : {ξ : ℝ | δ ≤ |ξ - x|} = Iic (x - δ) ∪ Ici (x + δ) := by
    ext ξ
    simp only [mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor <;> rintro (h | h)
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  have hdisj : Disjoint (Iic (x - δ)) (Ici (x + δ)) :=
    Set.disjoint_left.mpr fun _ ha hb ↦ by linarith [mem_Iic.mp ha, mem_Ici.mp hb]
  have hIci_int : IntegrableOn (fun ξ : ℝ ↦ u ξ / (ξ - x)) (Ici (x + δ)) := by
    rw [← integrable_indicator_iff measurableSet_Ici] at h1 ⊢
    have hcomp := h1.comp_sub_right x
    refine hcomp.congr (.of_forall fun ξ ↦ ?_)
    have hmem : ξ - x ∈ Ici δ ↔ ξ ∈ Ici (x + δ) := by
      simp only [mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only
    by_cases hξ : ξ ∈ Ici (x + δ)
    · rw [indicator_of_mem hξ, indicator_of_mem (hmem.mpr hξ), add_sub_cancel]
    · rw [indicator_of_notMem hξ, indicator_of_notMem (mt hmem.mp hξ)]
  have hIic_int : IntegrableOn (fun ξ : ℝ ↦ u ξ / (ξ - x)) (Iic (x - δ)) := by
    rw [← integrable_indicator_iff measurableSet_Ici] at h2
    rw [← integrable_indicator_iff measurableSet_Iic]
    have hcomp := h2.neg.comp_sub_left x
    refine hcomp.congr (.of_forall fun ξ ↦ ?_)
    have hmem : x - ξ ∈ Ici δ ↔ ξ ∈ Iic (x - δ) := by
      simp only [mem_Ici, mem_Iic]; constructor <;> intro h <;> linarith
    dsimp only
    by_cases hξ : ξ ∈ Iic (x - δ)
    · simp only [Pi.neg_apply, indicator_of_mem hξ, indicator_of_mem (hmem.mpr hξ), sub_sub_cancel]
      have : ξ - x = -(x - ξ) := by ring
      rw [this, div_neg]
    · simp only [Pi.neg_apply, indicator_of_notMem hξ, indicator_of_notMem (mt hmem.mp hξ),
        neg_zero]
  rw [hset, setIntegral_union hdisj measurableSet_Ici hIic_int hIci_int]
  have hR : (∫ ξ in Ici (x + δ), u ξ / (ξ - x)) = ∫ t in Ici δ, u (x + t) / t := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_add_left_eq_self (μ := volume) _ x]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : x + t ∈ Ici (x + δ) ↔ t ∈ Ici δ := by
      simp only [mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only
    by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, add_sub_cancel_left]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have hL : (∫ ξ in Iic (x - δ), u ξ / (ξ - x)) = ∫ t in Ici δ, -(u (x - t) / t) := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ x]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : x - t ∈ Iic (x - δ) ↔ t ∈ Ici δ := by
      simp only [mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    dsimp only
    by_cases ht : t ∈ Ici δ
    · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, sub_sub_cancel_left, div_neg]
    · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht]
  have h2neg : IntegrableOn (fun t : ℝ ↦ -(u (x - t) / t)) (Ici δ) := h2.neg
  rw [hL, hR, ← integral_add h2neg h1]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  ring

private lemma tendsto_setIntegral_Ici_to_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi (0 : ℝ))) :
    Tendsto (fun δ : ℝ ↦ ∫ t in Ici δ, g t) (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
  have hlim : Tendsto (fun δ : ℝ ↦ ∫ t in Ioi (0 : ℝ), (Ici δ).indicator g t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), g t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖g t‖)
      (.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Ici)
      (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
      hg.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht] with δ hδ
    exact (indicator_of_mem hδ.2.le g).symm
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  rw [setIntegral_indicator measurableSet_Ici,
    inter_eq_self_of_subset_right (Ici_subset_Ioi.mpr hδ)]

/-! ### Kramers--Kronig Relation `C_g → S_g` -/

private lemma abs_exp_neg_sq_sub_le (a b : ℝ) :
    |Real.exp (-a ^ 2) - Real.exp (-b ^ 2)| ≤ 2 * |a - b| := by
  have hderiv : ∀ y : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2))
      (-2 * y * Real.exp (-y ^ 2)) y := by
    intro y
    have hp : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)) (-2 * y) y := by
      have h1 := (hasDerivAt_pow 2 y).neg
      refine h1.congr_deriv ?_
      ring
    refine hp.exp.congr_deriv ?_
    ring
  have hbound : ∀ y : ℝ, ‖-2 * y * Real.exp (-y ^ 2)‖ ≤ 2 := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
      abs_of_pos (Real.exp_pos _)]
    have h1 : |y| ≤ 1 + y ^ 2 := by
      have : 0 ≤ (|y| - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith [sq_abs y]
    have h2 : 1 + y ^ 2 ≤ Real.exp (y ^ 2) := by
      linarith [Real.add_one_le_exp (y ^ 2)]
    have h3 : |y| * Real.exp (-y ^ 2) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h1.trans h2
    nlinarith
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun y _ ↦ (hderiv y).differentiableAt)
    (fun y _ ↦ by rw [(hderiv y).deriv]; exact hbound y)
    convex_univ (mem_univ b) (mem_univ a)

private lemma exp_neg_shift_sq_le {x M t : ℝ} (hx : |x| ≤ M) :
    Real.exp (-(x + t) ^ 2) ≤ Real.exp (M ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsq : x ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  have hquad : 0 ≤ (t + 2 * x) ^ 2 := sq_nonneg _
  nlinarith

private lemma exp_neg_sub_sq_le {x M t : ℝ} (hx : |x| ≤ M) :
    Real.exp (-(x - t) ^ 2) ≤ Real.exp (M ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
  have h := exp_neg_shift_sq_le (x := -x) (M := M) (t := t) (by rwa [abs_neg])
  have heq : (-x + t) ^ 2 = (x - t) ^ 2 := by ring
  rwa [heq] at h

private lemma integrableOn_gaussianCos_folded (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Real.exp (-(x - t) ^ 2) - Real.exp (-(x + t) ^ 2)) / t)
      (Ioi (0 : ℝ)) := by
  let dom : ℝ → ℝ := fun t ↦
    (Ioc (0 : ℝ) 1).indicator (fun _ ↦ 4) t +
      (2 * Real.exp (x ^ 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn ((Ioc (0 : ℝ) 1).indicator fun _ : ℝ ↦ (4 : ℝ)) (Ioi 0) :=
      ((integrableOn_const (C := (4 : ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc).integrableOn
    have h2 : IntegrableOn (fun t : ℝ ↦ (2 * Real.exp (x ^ 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
        (Ioi 0) :=
      ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).integrableOn
    exact h1.add h2
  have hcont : ContinuousOn
      (fun t : ℝ ↦ (Real.exp (-(x - t) ^ 2) - Real.exp (-(x + t) ^ 2)) / t) (Ioi 0) := by
    refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ ne_of_gt ht
    fun_prop
  refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht]
  by_cases ht1 : t ≤ 1
  · have hlip := abs_exp_neg_sq_sub_le (x - t) (x + t)
    have habs2 : |(x - t) - (x + t)| = 2 * t := by
      rw [show (x - t) - (x + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [habs2] at hlip
    have h4 : |Real.exp (-(x - t) ^ 2) - Real.exp (-(x + t) ^ 2)| / t ≤ 4 :=
      (div_le_iff₀ ht).mpr (by linarith)
    have hpos2 : 0 ≤ 2 * Real.exp (x ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by positivity
    dsimp only [dom]
    rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩)]
    linarith
  · push Not at ht1
    have h1 := exp_neg_sub_sq_le (x := x) (M := |x|) (t := t) le_rfl
    have h2 := exp_neg_shift_sq_le (x := x) (M := |x|) (t := t) le_rfl
    rw [sq_abs] at h1 h2
    have hdiv : |Real.exp (-(x - t) ^ 2) - Real.exp (-(x + t) ^ 2)| / t ≤
        |Real.exp (-(x - t) ^ 2) - Real.exp (-(x + t) ^ 2)| :=
      div_le_self (abs_nonneg _) ht1.le
    have habs : |Real.exp (-(x - t) ^ 2) - Real.exp (-(x + t) ^ 2)| ≤
        Real.exp (-(x - t) ^ 2) + Real.exp (-(x + t) ^ 2) := by
      have := abs_sub (Real.exp (-(x - t) ^ 2)) (Real.exp (-(x + t) ^ 2))
      rwa [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at this
    dsimp only [dom]
    rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht1.not_ge h.2), zero_add]
    linarith

private lemma integral_exp_neg_sub_add_shift_Ioi (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), (Real.exp (-(x - t) ^ 2) + Real.exp (-(x + t) ^ 2)) =
      Real.sqrt Real.pi := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x - t) ^ 2)) (Ioi 0) := by
    have hcomp : Integrable (fun t : ℝ ↦ Real.exp (-(x - t) ^ 2)) := by
      simpa [neg_sq] using (integrable_exp_neg_mul_sq zero_lt_one).comp_sub_left x
    exact hcomp.integrableOn
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x + t) ^ 2)) (Ioi 0) := by
    have hcomp : Integrable (fun t : ℝ ↦ Real.exp (-(x + t) ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq zero_lt_one).comp_add_left x
    exact hcomp.integrableOn
  rw [integral_add h1 h2]
  have hL : (∫ t in Ioi (0 : ℝ), Real.exp (-(x - t) ^ 2)) =
      ∫ u in Iio x, Real.exp (-u ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Iio]
    conv_rhs => rw [← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ x]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : x - t ∈ Iio x ↔ t ∈ Ioi (0 : ℝ) := by
      simp only [mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
    dsimp only
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mp ht)]
  have hR : (∫ t in Ioi (0 : ℝ), Real.exp (-(x + t) ^ 2)) =
      ∫ u in Ioi x, Real.exp (-u ^ 2) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    conv_rhs => rw [← MeasureTheory.integral_add_left_eq_self (μ := volume) _ x]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    have hmem : x + t ∈ Ioi x ↔ t ∈ Ioi (0 : ℝ) := by
      simp only [mem_Ioi]; constructor <;> intro h <;> linarith
    dsimp only
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem (hmem.mpr ht)]
    · rw [indicator_of_notMem ht, indicator_of_notMem (mt hmem.mp ht)]
  have hg_int : Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have hdisj : Disjoint (Iio x) (Ioi x) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  rw [hL, hR, ← setIntegral_union hdisj measurableSet_Ioi
    hg_int.integrableOn hg_int.integrableOn]
  have hae : (Iio x ∪ Ioi x : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio x ∪ Ioi x)ᶜ = ({x} : Set ℝ) := by
      ext u
      simp only [mem_compl_iff, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff]
      constructor
      · intro h; push Not at h; linarith
      · rintro rfl; simp
    rw [ae_eq_univ, hcompl, measure_singleton]
  rw [setIntegral_congr_set hae, setIntegral_univ]
  simpa using integral_gaussian (1 : ℝ)

private lemma realGaussianCos_folded_eq_realGaussianSin (x : ℝ) :
    (Real.pi)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (Real.exp (-(x - t) ^ 2) - Real.exp (-(x + t) ^ 2)) / t =
      realGaussianSin x := by
  let H : ℝ → ℝ := fun y ↦
    (Real.pi)⁻¹ *
      ∫ t in Ioi (0 : ℝ), (Real.exp (-(y - t) ^ 2) - Real.exp (-(y + t) ^ 2)) / t
  have hH_deriv : ∀ x₀ : ℝ, HasDerivAt H (-2 * x₀ * H x₀ + 2 / Real.sqrt Real.pi) x₀ := by
    intro x₀
    let F : ℝ → ℝ → ℝ := fun y t ↦ (Real.exp (-(y - t) ^ 2) - Real.exp (-(y + t) ^ 2)) / t
    let F' : ℝ → ℝ → ℝ := fun y t ↦
      -2 * y * F y t + 2 * (Real.exp (-(y - t) ^ 2) + Real.exp (-(y + t) ^ 2))
    let M : ℝ := |x₀| + 1
    let bound : ℝ → ℝ := fun t ↦
      (2 * M) * (Ioc (0 : ℝ) 1).indicator (fun _ ↦ 4) t +
        (4 * (M + 1) * Real.exp (M ^ 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn ((Ioc (0 : ℝ) 1).indicator fun _ : ℝ ↦ (4 : ℝ)) (Ioi 0) :=
        ((integrableOn_const (C := (4 : ℝ)) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
          measurableSet_Ioc).integrableOn
      have h2 : IntegrableOn
          (fun t : ℝ ↦ (4 * (M + 1) * Real.exp (M ^ 2)) * Real.exp (-(1 / 2 : ℝ) * t ^ 2))
          (Ioi 0) :=
        ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _).integrableOn
      exact (h1.const_mul (2 * M)).add h2
    have hF_meas : ∀ᶠ y in 𝓝 x₀, AEStronglyMeasurable (F y) (volume.restrict (Ioi (0 : ℝ))) :=
      .of_forall fun y ↦ (integrableOn_gaussianCos_folded y).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioi (0 : ℝ))) := by
      have hcont : ContinuousOn (F' x₀) (Ioi (0 : ℝ)) := by
        refine ContinuousOn.add ?_ (by fun_prop)
        refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ ne_of_gt ht
        fun_prop
      exact hcont.aestronglyMeasurable measurableSet_Ioi
    have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ y ∈ Metric.ball x₀ 1, HasDerivAt (fun u ↦ F u t) (F' y t) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y _
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u - t) ^ 2))
          (Real.exp (-(y - t) ^ 2) * (-2 * (y - t))) y := by
        have ha : HasDerivAt (fun u : ℝ ↦ u - t) 1 y := (hasDerivAt_id y).sub_const t
        have hb : HasDerivAt (fun u : ℝ ↦ -((u - t) ^ 2)) (-2 * (y - t)) y := by
          have := (ha.pow 2).neg
          refine this.congr_deriv ?_; ring
        exact hb.exp
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u + t) ^ 2))
          (Real.exp (-(y + t) ^ 2) * (-2 * (y + t))) y := by
        have ha : HasDerivAt (fun u : ℝ ↦ u + t) 1 y := (hasDerivAt_id y).add_const t
        have hb : HasDerivAt (fun u : ℝ ↦ -((u + t) ^ 2)) (-2 * (y + t)) y := by
          have := (ha.pow 2).neg
          refine this.congr_deriv ?_; ring
        exact hb.exp
      have h3 := (h1.sub h2).div_const t
      refine h3.congr_deriv ?_
      dsimp only [F', F]
      field_simp [ht.ne']
      ring
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ y ∈ Metric.ball x₀ 1, ‖F' y t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hyM : |y| ≤ M := by
        have := abs_sub_abs_le_abs_sub y x₀
        dsimp only [M]; linarith
      have hM0 : 0 ≤ M := by dsimp only [M]; positivity
      have he1 := exp_neg_sub_sq_le (x := y) (M := M) (t := t) hyM
      have he2 := exp_neg_shift_sq_le (x := y) (M := M) (t := t) hyM
      have hF'abs : ‖F' y t‖ ≤ 2 * M * |F y t| +
          2 * (Real.exp (-(y - t) ^ 2) + Real.exp (-(y + t) ^ 2)) := by
        rw [Real.norm_eq_abs]
        dsimp only [F']
        calc |-2 * y * F y t + 2 * (Real.exp (-(y - t) ^ 2) + Real.exp (-(y + t) ^ 2))|
            ≤ |-2 * y * F y t| + |2 * (Real.exp (-(y - t) ^ 2) + Real.exp (-(y + t) ^ 2))| :=
              abs_add_le _ _
          _ = 2 * |y| * |F y t| + 2 * (Real.exp (-(y - t) ^ 2) + Real.exp (-(y + t) ^ 2)) := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos,
                abs_of_pos (by positivity : 0 < 2 * (Real.exp (-(y - t) ^ 2) +
                  Real.exp (-(y + t) ^ 2)))]
          _ ≤ 2 * M * |F y t| + 2 * (Real.exp (-(y - t) ^ 2) + Real.exp (-(y + t) ^ 2)) := by
              gcongr
      by_cases ht1 : t ≤ 1
      · have hlip := abs_exp_neg_sq_sub_le (y - t) (y + t)
        have habs2 : |(y - t) - (y + t)| = 2 * t := by
          rw [show (y - t) - (y + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)]
        rw [habs2] at hlip
        have hF4 : |F y t| ≤ 4 := by
          dsimp only [F]; rw [abs_div, abs_of_pos ht]; exact (div_le_iff₀ ht).mpr (by linarith)
        dsimp only [bound]
        rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, ht1⟩)]
        have hpos : 0 ≤ 4 * M * Real.exp (M ^ 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          positivity
        nlinarith
      · push Not at ht1
        have hFexp : |F y t| ≤ Real.exp (-(y - t) ^ 2) + Real.exp (-(y + t) ^ 2) := by
          dsimp only [F]
          rw [abs_div, abs_of_pos ht]
          calc |Real.exp (-(y - t) ^ 2) - Real.exp (-(y + t) ^ 2)| / t
              ≤ |Real.exp (-(y - t) ^ 2) - Real.exp (-(y + t) ^ 2)| :=
                div_le_self (abs_nonneg _) ht1.le
            _ ≤ Real.exp (-(y - t) ^ 2) + Real.exp (-(y + t) ^ 2) := by
                have := abs_sub (Real.exp (-(y - t) ^ 2)) (Real.exp (-(y + t) ^ 2))
                rwa [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at this
        dsimp only [bound]
        rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht1.not_ge h.2),
          mul_zero, zero_add]
        nlinarith
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x₀ zero_lt_one) hF_meas (integrableOn_gaussianCos_folded x₀)
      hF'_meas hbound hbound_int hdiff
    have hcm := hmain.2.const_mul (Real.pi)⁻¹
    have hI1 : IntegrableOn (fun t : ℝ ↦ -2 * x₀ * F x₀ t) (Ioi 0) :=
      (integrableOn_gaussianCos_folded x₀).const_mul (-2 * x₀)
    have hI2 : IntegrableOn
        (fun t : ℝ ↦ 2 * (Real.exp (-(x₀ - t) ^ 2) + Real.exp (-(x₀ + t) ^ 2))) (Ioi 0) := by
      have ha : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x₀ - t) ^ 2)) (Ioi 0) := by
        simpa [neg_sq] using ((integrable_exp_neg_mul_sq zero_lt_one).comp_sub_left x₀).integrableOn
      have hb : IntegrableOn (fun t : ℝ ↦ Real.exp (-(x₀ + t) ^ 2)) (Ioi 0) := by
        simpa using ((integrable_exp_neg_mul_sq zero_lt_one).comp_add_left x₀).integrableOn
      exact (ha.add hb).const_mul 2
    refine hcm.congr_deriv ?_
    dsimp only [F', H]
    rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul,
      integral_exp_neg_sub_add_shift_Ioi]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpi2 : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
      (Real.mul_self_sqrt Real.pi_pos.le).symm
    rw [mul_add]
    congr 1
    · ring
    · calc (Real.pi)⁻¹ * (2 * Real.sqrt Real.pi)
          = (Real.sqrt Real.pi * Real.sqrt Real.pi)⁻¹ * (2 * Real.sqrt Real.pi) := by rw [← hpi2]
        _ = 2 / Real.sqrt Real.pi := by field_simp [hpi]
  have hS_deriv : ∀ y : ℝ, HasDerivAt realGaussianSin
      (-2 * y * realGaussianSin y + 2 / Real.sqrt Real.pi) y := by
    intro y
    have heq : realGaussianSin = fun u ↦ (2 / Real.sqrt Real.pi) * Real.dawson u := by
      ext u; rw [realGaussianSin_def, exp_neg_sq_mul_realErfi_eq_dawson]
    rw [heq]
    refine ((Real.hasDerivAt_dawson y).const_mul (2 / Real.sqrt Real.pi)).congr_deriv ?_
    ring
  have hzero : ∀ y : ℝ, HasDerivAt (fun u ↦ Real.exp (u ^ 2) * (H u - realGaussianSin u)) 0 y := by
    intro y
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2)) (Real.exp (y ^ 2) * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).exp
    have hsub := (hH_deriv y).sub (hS_deriv y)
    refine (hexp.mul hsub).congr_deriv ?_
    dsimp only [Pi.sub_apply]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun y ↦ (hzero y).differentiableAt)
    (fun y ↦ (hzero y).deriv) x 0
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    have : (fun t : ℝ ↦ (Real.exp (-(0 - t) ^ 2) - Real.exp (-(0 + t) ^ 2)) / t) =
        fun _ ↦ 0 := by
      ext t; simp
    rw [this, integral_zero, mul_zero]
  have hS0 : realGaussianSin 0 = 0 := by
    simp [realGaussianSin_def]
  rw [hH0, hS0, sub_self, mul_zero] at hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left (Real.exp_pos _).ne')

/-- Explicit Cauchy principal-value limit for the Kramers--Kronig transform of `C_g`
(Section 1, Eq. (8)):
`-(1/π) ∫_{|ξ - x| ≥ δ} C_g(ξ) / (ξ - x) dξ → S_g(x)` as `δ → 0⁺`. -/
theorem tendsto_kramersKronig_gaussianCos (x : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ -(Real.pi : ℂ)⁻¹ *
        ∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, gaussianCos (ξ : ℂ) / ((ξ - x : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (gaussianSin (x : ℂ))) := by
  have hreal : Tendsto
      (fun δ : ℝ ↦ -(Real.pi)⁻¹ *
        ∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, realGaussianCos ξ / (ξ - x))
      (𝓝[>] 0)
      (𝓝 (realGaussianSin x)) := by
    have hfold : Tendsto
        (fun δ : ℝ ↦ (Real.pi)⁻¹ *
          ∫ t in Ici δ, (Real.exp (-(x - t) ^ 2) - Real.exp (-(x + t) ^ 2)) / t)
        (𝓝[>] 0)
        (𝓝 (realGaussianSin x)) := by
      rw [← realGaussianCos_folded_eq_realGaussianSin x]
      exact (tendsto_setIntegral_Ici_to_Ioi (integrableOn_gaussianCos_folded x)).const_mul _
    refine hfold.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hint_shift : ∀ s : ℝ,
        IntegrableOn (fun t : ℝ ↦ realGaussianCos (s + t) / t) (Ici δ) := by
      intro s
      have hcont : ContinuousOn (fun t : ℝ ↦ realGaussianCos (s + t) / t) (Ici δ) := by
        refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ (hδ.trans_le ht).ne'
        simp only [realGaussianCos_def]
        fun_prop
      have hdom : IntegrableOn (fun t : ℝ ↦ δ⁻¹ * Real.exp (-(s + t) ^ 2)) (Ici δ) := by
        simpa using (((integrable_exp_neg_mul_sq zero_lt_one).comp_add_left s).const_mul
          δ⁻¹).integrableOn
      refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : δ ≤ t)
      rw [realGaussianCos_def, Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _),
        abs_of_pos (hδ.trans_le ht), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ ht) (Real.exp_pos _).le
    have h1 : IntegrableOn (fun t : ℝ ↦ realGaussianCos (x + t) / t) (Ici δ) := hint_shift x
    have h2 : IntegrableOn (fun t : ℝ ↦ realGaussianCos (x - t) / t) (Ici δ) := by
      have h := hint_shift (-x)
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ici
      simp only [realGaussianCos_def]
      congr 2
      ring
    rw [integral_cauchy_trunc_eq_folded_real hδ h1 h2, neg_mul, ← mul_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    simp only [realGaussianCos_def]
    ring
  have hcomp := (Complex.continuous_ofReal.tendsto (realGaussianSin x)).comp hreal
  rw [← gaussianSin_ofReal x] at hcomp
  refine hcomp.congr fun δ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv]
  congr 1
  have hco : Complex.ofReal (∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, realGaussianCos ξ / (ξ - x)) =
      ∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, Complex.ofReal (realGaussianCos ξ / (ξ - x)) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hco]
  refine setIntegral_congr_fun (measurableSet_le measurable_const
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable) fun ξ _ ↦ ?_
  rw [Complex.ofReal_div, gaussianCos_ofReal]

/-- Kramers--Kronig / Hilbert transform relation `S_g(x) = H[C_g](x)` (Section 1, Eq. (8)). -/
theorem kramersKronig_gaussianCos_to_sin (x : ℝ) :
    gaussianSin (x : ℂ) = Complex.hilbertTransformPV (fun ξ : ℝ ↦ gaussianCos (ξ : ℂ)) x := by
  rw [Complex.hilbertTransformPV_def]
  have h := tendsto_kramersKronig_gaussianCos x
  have heq : (fun δ : ℝ ↦ -(Real.pi : ℂ)⁻¹ *
        ∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, gaussianCos (ξ : ℂ) / ((ξ - x : ℝ) : ℂ)) =
      fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ ξ in {ξ : ℝ | δ ≤ |x - ξ|}, gaussianCos (ξ : ℂ) / ((x - ξ : ℝ) : ℂ) := by
    ext δ
    have hset : {ξ : ℝ | δ ≤ |ξ - x|} = {ξ : ℝ | δ ≤ |x - ξ|} := by
      ext ξ; simp [abs_sub_comm]
    rw [hset, neg_mul, ← mul_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun (measurableSet_le measurable_const
      (continuous_abs.comp (continuous_const.sub continuous_id)).measurable) fun ξ _ ↦ ?_
    have : ((ξ - x : ℝ) : ℂ) = -((x - ξ : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_neg, neg_neg]
  rw [heq] at h
  exact h.limUnder_eq.symm

/-! ### Kramers--Kronig Relation `S_g → C_g` -/

private lemma dawson_deriv_bound_ge_two {u : ℝ} (hu : 2 ≤ u) :
    |1 - 2 * u * Real.dawson u| ≤ (4 * Real.exp 1 + 6) / u ^ 2 := by
  have hu0 : 0 < u := by linarith
  have hu2_ge1 : 1 ≤ u / 2 := by linarith
  have hu2_le : u / 2 ≤ u := by linarith
  have hint_exp : Continuous fun s : ℝ ↦ Real.exp (s ^ 2) := by fun_prop
  have hint_div : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s ^ 2) / s ^ 2) volume 1 u := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div hint_exp.continuousOn (continuousOn_pow 2) fun s hs ↦ ?_
    rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ u)] at hs
    exact pow_ne_zero 2 (by linarith [hs.1])
  have hftc : Real.exp (u ^ 2) / (2 * u) - Real.exp 1 / 2 =
      (∫ s in (1 : ℝ)..u, Real.exp (s ^ 2)) -
        ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / (2 * s ^ 2) := by
    have hderiv : ∀ s ∈ uIcc (1 : ℝ) u,
        HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2) / (2 * t))
          (Real.exp (s ^ 2) - Real.exp (s ^ 2) / (2 * s ^ 2)) s := by
      intro s hs
      rw [uIcc_of_le (by linarith : (1 : ℝ) ≤ u)] at hs
      have hs0 : s ≠ 0 := by linarith [hs.1]
      have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2)) (Real.exp (s ^ 2) * (2 * s)) s := by
        simpa using (hasDerivAt_pow 2 s).exp
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 s := by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      exact (hnum.div hden (mul_ne_zero two_ne_zero hs0)).congr_deriv (by field_simp [hs0])
    have hint_half :
        IntervalIntegrable (fun s : ℝ ↦ Real.exp (s ^ 2) / (2 * s ^ 2)) volume 1 u := by
      simpa [div_mul_eq_div_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        hint_div.const_mul (2⁻¹ : ℝ)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hint_exp.intervalIntegrable 1 u).sub hint_half)
    rw [intervalIntegral.integral_sub (hint_exp.intervalIntegrable 1 u) hint_half] at h
    simpa [one_pow, mul_one] using h.symm
  have hsplit01 : ∫ s in (0 : ℝ)..u, Real.exp (s ^ 2) =
      (∫ s in (0 : ℝ)..1, Real.exp (s ^ 2)) + ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint_exp.intervalIntegrable 0 1) (hint_exp.intervalIntegrable 1 u)).symm
  have hhalf : ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / (2 * s ^ 2) =
      (1 / 2 : ℝ) * ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hexp1 : Real.exp (-u ^ 2) * Real.exp (u ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hident : 2 * u * Real.dawson u - 1 =
      2 * u * Real.exp (-u ^ 2) * ((∫ s in (0 : ℝ)..1, Real.exp (s ^ 2)) - Real.exp 1 / 2) +
        u * Real.exp (-u ^ 2) * ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2 := by
    rw [Real.dawson_def, hsplit01]
    have h1u : ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) = Real.exp (u ^ 2) / (2 * u) - Real.exp 1 / 2 +
        (1 / 2 : ℝ) * ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2 := by linarith [hftc, hhalf]
    rw [h1u]
    have hcancel : 2 * u * Real.exp (-u ^ 2) * (Real.exp (u ^ 2) / (2 * u)) = 1 := by
      calc 2 * u * Real.exp (-u ^ 2) * (Real.exp (u ^ 2) / (2 * u))
          = (2 * u / (2 * u)) * (Real.exp (-u ^ 2) * Real.exp (u ^ 2)) := by ring
        _ = 1 := by rw [div_self (mul_ne_zero two_ne_zero hu0.ne'), hexp1, mul_one]
    linear_combination hcancel
  have hint_div1 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s ^ 2) / s ^ 2) volume 1 (u / 2) :=
    hint_div.mono_set fun s hs ↦ by
      rw [uIcc_of_le hu2_ge1] at hs; rw [uIcc_of_le (by linarith)]; exact ⟨hs.1, hs.2.trans hu2_le⟩
  have hint_div2 : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s ^ 2) / s ^ 2) volume (u / 2) u :=
    hint_div.mono_set fun s hs ↦ by
      rw [uIcc_of_le hu2_le] at hs; rw [uIcc_of_le (by linarith)]; exact ⟨hu2_ge1.trans hs.1, hs.2⟩
  have hsplit_div : ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2 =
      (∫ s in (1 : ℝ)..(u / 2), Real.exp (s ^ 2) / s ^ 2) +
        ∫ s in (u / 2)..u, Real.exp (s ^ 2) / s ^ 2 :=
    (intervalIntegral.integral_add_adjacent_intervals hint_div1 hint_div2).symm
  have hpart1 : ∫ s in (1 : ℝ)..(u / 2), Real.exp (s ^ 2) / s ^ 2 ≤
      (u / 2) * Real.exp (u ^ 2 / 4) := by
    have hle : ∫ s in (1 : ℝ)..(u / 2), Real.exp (s ^ 2) / s ^ 2 ≤
        ∫ _ in (1 : ℝ)..(u / 2), Real.exp (u ^ 2 / 4) := by
      refine intervalIntegral.integral_mono_on hu2_ge1 hint_div1 intervalIntegrable_const ?_
      intro s hs
      have hs1 : 1 ≤ s ^ 2 := by nlinarith [hs.1]
      have hs2 : s ^ 2 ≤ u ^ 2 / 4 := by nlinarith [hs.1, hs.2]
      calc Real.exp (s ^ 2) / s ^ 2 ≤ Real.exp (s ^ 2) :=
            div_le_self (Real.exp_pos _).le hs1
        _ ≤ Real.exp (u ^ 2 / 4) := Real.exp_le_exp.mpr hs2
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hpos : 0 < Real.exp (u ^ 2 / 4) := Real.exp_pos _
    nlinarith
  have hpart2 : ∫ s in (u / 2)..u, Real.exp (s ^ 2) / s ^ 2 ≤
      (4 / u ^ 3) * Real.exp (u ^ 2) := by
    have hcont2 : Continuous fun s : ℝ ↦ (4 / u ^ 3) * (2 * s * Real.exp (s ^ 2)) := by fun_prop
    have hle : ∫ s in (u / 2)..u, Real.exp (s ^ 2) / s ^ 2 ≤
        ∫ s in (u / 2)..u, (4 / u ^ 3) * (2 * s * Real.exp (s ^ 2)) := by
      refine intervalIntegral.integral_mono_on hu2_le hint_div2 (hcont2.intervalIntegrable _ _) ?_
      intro s hs
      have hs0 : 0 < s := by linarith [hs.1]
      have hcube : u ^ 3 ≤ 8 * s ^ 3 := by
        have h2s : u ≤ 2 * s := by linarith [hs.1]
        have hp : u ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ hu0.le h2s 3
        linarith
      have h1 : 1 / s ^ 2 ≤ 8 * s / u ^ 3 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hs0) (pow_pos hu0 3)]
        nlinarith
      calc Real.exp (s ^ 2) / s ^ 2 = (1 / s ^ 2) * Real.exp (s ^ 2) := by ring
        _ ≤ (8 * s / u ^ 3) * Real.exp (s ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (4 / u ^ 3) * (2 * s * Real.exp (s ^ 2)) := by ring
    have heval : ∫ s in (u / 2)..u, (4 / u ^ 3) * (2 * s * Real.exp (s ^ 2)) =
        (4 / u ^ 3) * (Real.exp (u ^ 2) - Real.exp ((u / 2) ^ 2)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hderiv : ∀ s ∈ uIcc (u / 2) u,
          HasDerivAt (fun t : ℝ ↦ Real.exp (t ^ 2)) (2 * s * Real.exp (s ^ 2)) s := by
        intro s _
        refine ((hasDerivAt_pow 2 s).exp).congr_deriv ?_
        ring
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun s : ℝ ↦ 2 * s * Real.exp (s ^ 2)).intervalIntegrable _ _)
    rw [heval] at hle
    have hpos : 0 ≤ (4 / u ^ 3) * Real.exp ((u / 2) ^ 2) := by positivity
    linarith
  have hnonneg_div : 0 ≤ ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ ↦ by positivity
  have hI01_le : |((∫ s in (0 : ℝ)..1, Real.exp (s ^ 2)) - Real.exp 1 / 2)| ≤ Real.exp 1 := by
    have h0 : 0 ≤ ∫ s in (0 : ℝ)..1, Real.exp (s ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ (Real.exp_pos _).le
    have h1 : ∫ s in (0 : ℝ)..1, Real.exp (s ^ 2) ≤ Real.exp 1 := by
      have h := intervalIntegral.integral_mono_on zero_le_one
        (hint_exp.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume) (c := Real.exp 1))
        fun s hs ↦ Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])
      simpa using h
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (1 : ℝ)]
  have hexp_bound1 : u * Real.exp (-u ^ 2) ≤ 2 / u ^ 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg u) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hu4 : u ^ 3 / 2 ≤ Real.exp (u ^ 2) := by nlinarith [sq_nonneg u]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hu0)]
    nlinarith
  have hexp_bound2 : (u ^ 2 / 2) * Real.exp (-(3 / 4 : ℝ) * u ^ 2) ≤ 2 / u ^ 2 := by
    have hsum : 1 + (3 / 4 : ℝ) * u ^ 2 + ((3 / 4 : ℝ) * u ^ 2) ^ 2 / 2 ≤
        Real.exp ((3 / 4 : ℝ) * u ^ 2) := by
      simpa [Finset.sum_range_succ, Nat.factorial] using
        Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) * u ^ 2) 3
    have hpow : u ^ 4 / 4 ≤ Real.exp ((3 / 4 : ℝ) * u ^ 2) := by
      have : ((3 / 4 : ℝ) * u ^ 2) ^ 2 / 2 = (9 / 32 : ℝ) * u ^ 4 := by ring
      nlinarith [sq_nonneg u, pow_nonneg hu0.le 4]
    have hneg : Real.exp (-(3 / 4 : ℝ) * u ^ 2) = (Real.exp ((3 / 4 : ℝ) * u ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hneg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hu0)]
    nlinarith
  have hterm2 : u * Real.exp (-u ^ 2) * ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2 ≤
      6 / u ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hsplit_div ▸ add_le_add hpart1 hpart2)
      (by positivity : 0 ≤ u * Real.exp (-u ^ 2))
    have hsimp1 : u * Real.exp (-u ^ 2) * ((u / 2) * Real.exp (u ^ 2 / 4)) =
        (u ^ 2 / 2) * Real.exp (-(3 / 4 : ℝ) * u ^ 2) := by
      calc u * Real.exp (-u ^ 2) * ((u / 2) * Real.exp (u ^ 2 / 4))
          = (u ^ 2 / 2) * (Real.exp (-u ^ 2) * Real.exp (u ^ 2 / 4)) := by ring
        _ = (u ^ 2 / 2) * Real.exp (-u ^ 2 + u ^ 2 / 4) := by rw [← Real.exp_add]
        _ = (u ^ 2 / 2) * Real.exp (-(3 / 4 : ℝ) * u ^ 2) := by congr 2; ring
    have hsimp2 : u * Real.exp (-u ^ 2) * ((4 / u ^ 3) * Real.exp (u ^ 2)) = 4 / u ^ 2 := by
      calc u * Real.exp (-u ^ 2) * ((4 / u ^ 3) * Real.exp (u ^ 2))
          = (4 * u / u ^ 3) * (Real.exp (-u ^ 2) * Real.exp (u ^ 2)) := by ring
        _ = 4 / u ^ 2 := by rw [hexp1, mul_one]; field_simp [hu0.ne']
    rw [mul_add, hsimp1, hsimp2] at hmul
    have h24 : 2 / u ^ 2 + 4 / u ^ 2 = 6 / u ^ 2 := by ring
    linarith [hexp_bound2]
  rw [abs_sub_comm, hident]
  calc |2 * u * Real.exp (-u ^ 2) * ((∫ s in (0 : ℝ)..1, Real.exp (s ^ 2)) - Real.exp 1 / 2) +
        u * Real.exp (-u ^ 2) * ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2|
      ≤ |2 * u * Real.exp (-u ^ 2) * ((∫ s in (0 : ℝ)..1, Real.exp (s ^ 2)) - Real.exp 1 / 2)| +
        |u * Real.exp (-u ^ 2) * ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2| := abs_add_le _ _
    _ = 2 * (u * Real.exp (-u ^ 2)) * |(∫ s in (0 : ℝ)..1, Real.exp (s ^ 2)) - Real.exp 1 / 2| +
        u * Real.exp (-u ^ 2) * ∫ s in (1 : ℝ)..u, Real.exp (s ^ 2) / s ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * u * Real.exp (-u ^ 2)),
          abs_of_nonneg (mul_nonneg (by positivity) hnonneg_div)]
        ring
    _ ≤ 2 * (2 / u ^ 2) * Real.exp 1 + 6 / u ^ 2 := by
        have h1 : 2 * (u * Real.exp (-u ^ 2)) *
            |(∫ s in (0 : ℝ)..1, Real.exp (s ^ 2)) - Real.exp 1 / 2| ≤
            2 * (2 / u ^ 2) * Real.exp 1 := by
          gcongr
        linarith
    _ = (4 * Real.exp 1 + 6) / u ^ 2 := by ring

private lemma dawson_deriv_bound :
    ∃ C > (0 : ℝ), ∀ u : ℝ, |1 - 2 * u * Real.dawson u| ≤ C / (1 + u ^ 2) := by
  have hcont : Continuous fun u : ℝ ↦ (1 + u ^ 2) * |1 - 2 * u * Real.dawson u| := by
    have hd := Real.continuous_dawson
    fun_prop
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-2 : ℝ) 2) hcont.continuousOn
  let C : ℝ := max 1 (max C₀ (2 * (4 * Real.exp 1 + 6)))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u ↦ ?_⟩
  have hpos : 0 < 1 + u ^ 2 := by positivity
  by_cases hu : |u| ≤ 2
  · have hmem : u ∈ Icc (-2 : ℝ) 2 := abs_le.mp hu
    have hb := hC₀ u hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpos.le (abs_nonneg _))] at hb
    rw [le_div_iff₀ hpos, mul_comm]
    exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
  · push Not at hu
    have hge : 2 ≤ |u| := hu.le
    have heven : |1 - 2 * abs u * Real.dawson (abs u)| = |1 - 2 * u * Real.dawson u| := by
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.dawson_neg]; ring_nf
    have hb := dawson_deriv_bound_ge_two hge
    rw [heven, sq_abs] at hb
    have h1u : 1 + u ^ 2 ≤ 2 * u ^ 2 := by nlinarith [sq_abs u]
    have hCge : 2 * (4 * Real.exp 1 + 6) ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hu2 : 0 < u ^ 2 := by nlinarith [sq_abs u]
    calc |1 - 2 * u * Real.dawson u|
        ≤ (4 * Real.exp 1 + 6) / u ^ 2 := hb
      _ = (2 * (4 * Real.exp 1 + 6)) / (2 * u ^ 2) := by ring
      _ ≤ C / (2 * u ^ 2) := by gcongr
      _ ≤ C / (1 + u ^ 2) := by gcongr

private lemma dawson_abs_bound :
    ∃ M > (0 : ℝ), ∀ u : ℝ, |Real.dawson u| ≤ M / (1 + |u|) := by
  obtain ⟨C, hC, hderiv⟩ := dawson_deriv_bound
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1) Real.continuous_dawson.continuousOn
  let M : ℝ := max 1 (max (2 * B) (1 + C))
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u ↦ ?_⟩
  have hpos : 0 < 1 + |u| := by positivity
  by_cases hu : |u| ≤ 1
  · have hb := hB u (abs_le.mp hu)
    rw [Real.norm_eq_abs] at hb
    rw [le_div_iff₀ hpos]
    have h2B : 2 * B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hb
    nlinarith
  · push Not at hu
    have hd := hderiv u
    have hC1 : |1 - 2 * u * Real.dawson u| ≤ C := by
      refine hd.trans ?_
      exact div_le_self hC.le (by nlinarith [sq_nonneg u])
    have h2u : 2 * |u| * |Real.dawson u| ≤ 1 + C := by
      have htri : |2 * u * Real.dawson u| ≤ |1 - 2 * u * Real.dawson u| + 1 := by
        have := abs_sub_abs_le_abs_sub (2 * u * Real.dawson u) 1
        rw [abs_sub_comm, abs_one] at this
        linarith
      rw [abs_mul, abs_mul, abs_of_pos two_pos] at htri
      linarith
    have h1C : 1 + C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    rw [le_div_iff₀ hpos]
    nlinarith [abs_nonneg (Real.dawson u)]

private lemma integrableOn_dawson_shift_div (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ Real.dawson (x + t) / t) (Ici δ) := by
  obtain ⟨M, hM, hMb⟩ := dawson_abs_bound
  let R : ℝ := max δ (2 * |x| + 1)
  have hRpos : 0 < R := lt_of_lt_of_le hδ (le_max_left _ _)
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.dawson (x + t) / t) (Ici δ) := by
    refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ (hδ.trans_le ht).ne'
    exact (Real.continuous_dawson.comp (continuous_const.add continuous_id)).continuousOn
  let dom : ℝ → ℝ := fun t ↦
    (Ioc (0 : ℝ) R).indicator (fun _ ↦ M / δ) t +
      (Ioi R).indicator (fun t ↦ 2 * M * t ^ (-2 : ℝ)) t
  have hdom_int : IntegrableOn dom (Ici δ) := by
    have h1 : IntegrableOn ((Ioc (0 : ℝ) R).indicator fun _ : ℝ ↦ M / δ) (Ici δ) :=
      ((integrableOn_const (C := M / δ) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
        measurableSet_Ioc).integrableOn
    have h2 : IntegrableOn ((Ioi R).indicator fun t : ℝ ↦ 2 * M * t ^ (-2 : ℝ)) (Ici δ) :=
      (IntegrableOn.integrable_indicator
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hRpos).const_mul (2 * M))
        measurableSet_Ioi).integrableOn
    exact h1.add h2
  refine hdom_int.mono' (hcont.aestronglyMeasurable measurableSet_Ici) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : δ ≤ t)
  have ht0 : 0 < t := hδ.trans_le ht
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
  by_cases htR : t ≤ R
  · have hb : |Real.dawson (x + t)| ≤ M :=
      (hMb (x + t)).trans (div_le_self hM.le (by linarith [abs_nonneg (x + t)]))
    have hdiv : |Real.dawson (x + t)| / t ≤ M / δ :=
      div_le_div₀ hM.le hb hδ ht
    dsimp only [dom]
    rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) R from ⟨ht0, htR⟩),
      indicator_of_notMem (show t ∉ Ioi R from fun h ↦ htR.not_gt h), add_zero]
    exact hdiv
  · push Not at htR
    have hxt : t / 2 ≤ |x + t| := by
      have h2x : 2 * |x| + 1 ≤ R := le_max_right _ _
      have := abs_sub_abs_le_abs_sub t (-x)
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_pos ht0] at this
      linarith
    have h1xt : t / 2 ≤ 1 + |x + t| := by linarith
    have hb : |Real.dawson (x + t)| ≤ 2 * M / t := by
      calc |Real.dawson (x + t)| ≤ M / (1 + |x + t|) := hMb (x + t)
        _ ≤ M / (t / 2) := by gcongr
        _ = 2 * M / t := by ring
    have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    dsimp only [dom]
    rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) R from fun h ↦ htR.not_ge h.2), zero_add,
      indicator_of_mem (show t ∈ Ioi R from htR), hrpow]
    calc |Real.dawson (x + t)| / t ≤ (2 * M / t) / t := by gcongr
      _ = 2 * M * (t ^ 2)⁻¹ := by ring

private lemma Ioi_zero_eq_Ioc_union_Ioi {R : ℝ} (hR : 0 ≤ R) :
    Ioi (0 : ℝ) = Ioc (0 : ℝ) R ∪ Ioi R := by
  ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
  exact ⟨fun ht ↦ if h : t ≤ R then Or.inl ⟨ht, h⟩ else Or.inr (lt_of_not_ge h),
    fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hR.trans_lt h2)⟩

private lemma integrableOn_dawson_folded (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Real.dawson (x + t) - Real.dawson (x - t)) / t) (Ioi (0 : ℝ)) := by
  obtain ⟨C, hC, hderiv⟩ := dawson_deriv_bound
  have h1 : IntegrableOn (fun t : ℝ ↦ (Real.dawson (x + t) - Real.dawson (x - t)) / t)
      (Ioc (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (Real.dawson (x + t) - Real.dawson (x - t)) / t)
        (Ioc 0 1) := by
      refine ContinuousOn.div ?_ continuousOn_id fun t ht ↦ ne_of_gt ht.1
      exact ((Real.continuous_dawson.comp (continuous_const.add continuous_id)).sub
        (Real.continuous_dawson.comp (continuous_const.sub continuous_id))).continuousOn
    refine (integrableOn_const (C := 2 * C) (hs := measure_Ioc_lt_top.ne)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0]
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.dawson)
      (fun u _ ↦ (Real.hasDerivAt_dawson u).differentiableAt)
      (fun u _ ↦ by
        rw [(Real.hasDerivAt_dawson u).deriv, Real.norm_eq_abs]
        exact (hderiv u).trans (div_le_self hC.le (by nlinarith [sq_nonneg u])))
      convex_univ (mem_univ (x - t)) (mem_univ (x + t))
    have habs2 : |x + t - (x - t)| = 2 * t := by
      rw [show x + t - (x - t) = 2 * t by ring, abs_of_pos (by positivity)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, habs2] at hlip
    exact (div_le_iff₀ ht0).mpr (by linarith)
  have h2 : IntegrableOn (fun t : ℝ ↦ (Real.dawson (x + t) - Real.dawson (x - t)) / t)
      (Ioi (1 : ℝ)) := by
    have ha : IntegrableOn (fun t : ℝ ↦ Real.dawson (x + t) / t) (Ioi 1) :=
      (integrableOn_dawson_shift_div x zero_lt_one).mono_set Ioi_subset_Ici_self
    have hb : IntegrableOn (fun t : ℝ ↦ Real.dawson (x - t) / t) (Ioi 1) := by
      have h : IntegrableOn (fun t : ℝ ↦ -(Real.dawson (-x + t) / t)) (Ioi 1) :=
        ((integrableOn_dawson_shift_div (-x) zero_lt_one).mono_set Ioi_subset_Ici_self).neg
      refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      have : x - t = -(-x + t) := by ring
      rw [this, Real.dawson_neg, neg_div]
    refine (ha.sub hb).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.sub_apply]
    ring
  rw [Ioi_zero_eq_Ioc_union_Ioi zero_le_one]
  exact h1.union h2

private lemma integrableOn_dawson_add_sub (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ Real.dawson (x + t) + Real.dawson (x - t)) (Ioi (0 : ℝ)) := by
  obtain ⟨C, hC, hderiv⟩ := dawson_deriv_bound
  let R : ℝ := 2 * |x| + 1
  have hRpos : 0 < R := by dsimp only [R]; positivity
  have hcont : Continuous fun t : ℝ ↦ Real.dawson (x + t) + Real.dawson (x - t) :=
    (Real.continuous_dawson.comp (continuous_const.add continuous_id)).add
      (Real.continuous_dawson.comp (continuous_const.sub continuous_id))
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.dawson (x + t) + Real.dawson (x - t)) (Ioc (0 : ℝ) R) :=
    (hcont.continuousOn.integrableOn_Icc).mono_set fun _ h ↦ ⟨h.1.le, h.2⟩
  have h2 : IntegrableOn (fun t : ℝ ↦ Real.dawson (x + t) + Real.dawson (x - t)) (Ioi R) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (8 * |x| * C) * t ^ (-2 : ℝ)) (Ioi R) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hRpos).const_mul _
    refine hdom.mono' (hcont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : R < t)
    have ht0 : 0 < t := hRpos.trans ht
    have heq : Real.dawson (x + t) + Real.dawson (x - t) =
        Real.dawson (t + x) - Real.dawson (t - x) := by
      have : x - t = -(t - x) := by ring
      rw [add_comm x t, this, Real.dawson_neg, ← sub_eq_add_neg]
    rw [heq, Real.norm_eq_abs]
    have hm1 : t - x ∈ Ici (t / 2) := by
      rw [mem_Ici]; have := neg_abs_le x; have := le_abs_self x; dsimp only [R] at ht; linarith
    have hm2 : t + x ∈ Ici (t / 2) := by
      rw [mem_Ici]; have := neg_abs_le x; have := le_abs_self x; dsimp only [R] at ht; linarith
    have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.dawson)
      (fun u _ ↦ (Real.hasDerivAt_dawson u).differentiableAt)
      (fun u (hu : t / 2 ≤ u) ↦ by
        rw [(Real.hasDerivAt_dawson u).deriv, Real.norm_eq_abs]
        have hu2 : t ^ 2 / 4 ≤ u ^ 2 := by nlinarith
        calc |1 - 2 * u * Real.dawson u| ≤ C / (1 + u ^ 2) := hderiv u
          _ ≤ C / (t ^ 2 / 4) := by gcongr; linarith
          _ = 4 * C / t ^ 2 := by ring)
      (convex_Ici (t / 2)) hm1 hm2
    have habs2 : |t + x - (t - x)| = 2 * |x| := by
      rw [show t + x - (t - x) = 2 * x by ring, abs_mul, abs_of_pos two_pos]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, habs2] at hlip
    have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
    rw [hrpow]
    calc |Real.dawson (t + x) - Real.dawson (t - x)|
        ≤ (4 * C / t ^ 2) * (2 * |x|) := hlip
      _ = 8 * |x| * C * (t ^ 2)⁻¹ := by ring
  rw [Ioi_zero_eq_Ioc_union_Ioi hRpos.le]
  exact h1.union h2

private lemma integral_dawson_add_sub_Ioi (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), (Real.dawson (x + t) + Real.dawson (x - t)) = 0 := by
  have hint := integrableOn_dawson_add_sub x
  have htend1 : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (Real.dawson (x + t) + Real.dawson (x - t)))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), (Real.dawson (x + t) + Real.dawson (x - t)))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have htend2 : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, (Real.dawson (x + t) + Real.dawson (x - t)))
      atTop (𝓝 0) := by
    obtain ⟨M, hM, hMb⟩ := dawson_abs_bound
    have hcont : Continuous Real.dawson := Real.continuous_dawson
    have hodd : ∫ u in (-x)..x, Real.dawson u = 0 := by
      have h := intervalIntegral.integral_comp_neg (a := -x) (b := x) Real.dawson
      simp only [Real.dawson_neg, neg_neg, intervalIntegral.integral_neg] at h
      linarith
    have heval : ∀ T : ℝ,
        (∫ t in (0 : ℝ)..T, (Real.dawson (x + t) + Real.dawson (x - t))) =
          ∫ u in (T - x)..(T + x), Real.dawson u := by
      intro T
      have hfun : (fun t : ℝ ↦ Real.dawson (x + t) + Real.dawson (x - t)) =
          fun t : ℝ ↦ Real.dawson (t + x) - Real.dawson (t - x) := by
        ext t
        have : x - t = -(t - x) := by ring
        rw [add_comm x t, this, Real.dawson_neg, ← sub_eq_add_neg]
      have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.dawson (t + x)) volume 0 T :=
        (hcont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.dawson (t - x)) volume 0 T :=
        (hcont.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 T
      rw [hfun, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_comp_add_right Real.dawson x,
        intervalIntegral.integral_comp_sub_right Real.dawson x,
        zero_add, zero_sub]
      have hA := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (-x) x)
        (hcont.intervalIntegrable (μ := volume) x (T - x))
      have hB := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) x (T - x))
        (hcont.intervalIntegrable (μ := volume) (T - x) (T + x))
      linarith
    simp_rw [heval]
    refine squeeze_zero_norm' (a := fun T : ℝ ↦ (2 * |x| * M) / (1 + (T - |x|))) ?_ ?_
    · filter_upwards [eventually_ge_atTop (|x| + 1)] with T hT
      have hbound : ∀ u ∈ uIoc (T - x) (T + x), ‖Real.dawson u‖ ≤ M / (1 + (T - |x|)) := by
        intro u hu
        have huIcc : u ∈ uIcc (T - x) (T + x) := ⟨hu.1.le, hu.2⟩
        have hlo : T - |x| ≤ u := by
          rcases le_total (T - x) (T + x) with hle | hle
          · rw [uIcc_of_le hle] at huIcc; linarith [huIcc.1, le_abs_self x]
          · rw [uIcc_of_ge hle] at huIcc; linarith [huIcc.1, neg_abs_le x]
        have hu_pos : 0 < T - |x| := by linarith
        rw [Real.norm_eq_abs]
        calc |Real.dawson u| ≤ M / (1 + |u|) := hMb u
          _ ≤ M / (1 + (T - |x|)) := by
              gcongr
              linarith [le_abs_self u]
      have hint_b := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      have hlen : |T + x - (T - x)| = 2 * |x| := by
        rw [show T + x - (T - x) = 2 * x by ring, abs_mul, abs_of_pos two_pos]
      rw [hlen] at hint_b
      calc ‖∫ u in (T - x)..(T + x), Real.dawson u‖
          ≤ M / (1 + (T - |x|)) * (2 * |x|) := hint_b
        _ = 2 * |x| * M / (1 + (T - |x|)) := by ring
    · have hden : Tendsto (fun T : ℝ ↦ 1 + (T - |x|)) atTop atTop := by
        simpa [sub_eq_add_neg] using
          tendsto_atTop_add_const_left atTop 1
            (tendsto_atTop_add_const_right atTop (-|x|) tendsto_id)
      simpa using tendsto_const_nhds.div_atTop hden
  exact tendsto_nhds_unique htend1 htend2

private lemma dawson_div_eq_integral_Ioo {t : ℝ} (ht : 0 < t) :
    Real.dawson t / t = ∫ v in Ioo (0 : ℝ) 1, Real.exp (-(1 - v ^ 2) * t ^ 2) := by
  rw [Real.dawson_def]
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun u : ℝ ↦ Real.exp (u ^ 2)) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have h1 :
      ∫ u in (0 : ℝ)..t, Real.exp (u ^ 2) = t * ∫ v in (0 : ℝ)..1, Real.exp ((t * v) ^ 2) := by
    have := congr_arg (fun y : ℝ ↦ t * y) hsub
    rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at this
    exact this.symm
  rw [h1, show Real.exp (-t ^ 2) * (t * ∫ v in (0 : ℝ)..1, Real.exp ((t * v) ^ 2)) / t =
      Real.exp (-t ^ 2) * ∫ v in (0 : ℝ)..1, Real.exp ((t * v) ^ 2) by
    field_simp [ht.ne']]
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

private lemma integral_dawson_div_Ioi :
    ∫ t in Ioi (0 : ℝ), Real.dawson t / t = Real.pi * Real.sqrt Real.pi / 4 := by
  have hint : IntegrableOn (fun t : ℝ ↦ Real.dawson t / t) (Ioi (0 : ℝ)) := by
    have h0 := integrableOn_dawson_folded 0
    have hfun : (fun t : ℝ ↦ Real.dawson t / t) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * ((Real.dawson (0 + t) - Real.dawson (0 - t)) / t) := by
      ext t; simp [Real.dawson_neg]; ring
    rw [hfun]
    exact h0.const_mul (1 / 2 : ℝ)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ ↦ Real.dawson t / t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact div_nonneg (Real.dawson_pos ht).le ht.le
  have hlint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.dawson t / t) =
      ENNReal.ofReal (Real.pi * Real.sqrt Real.pi / 4) := by
    have h1 : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.dawson t / t)) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ v in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (-(1 - v ^ 2) * t ^ 2)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [dawson_div_eq_integral_Ioo ht]
      have hcont : Continuous fun v : ℝ ↦ Real.exp (-(1 - v ^ 2) * t ^ 2) := by fun_prop
      exact ofReal_integral_eq_lintegral_ofReal
        ((hcont.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
        (.of_forall fun _ ↦ (Real.exp_pos _).le)
    rw [h1]
    have hmeas : AEMeasurable
        (Function.uncurry fun t v : ℝ ↦ ENNReal.ofReal (Real.exp (-(1 - v ^ 2) * t ^ 2)))
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦
        Real.exp (-(1 - p.2 ^ 2) * p.1 ^ 2))).aemeasurable
    rw [lintegral_lintegral_swap hmeas]
    have h2 : (∫⁻ v in Ioo (0 : ℝ) 1, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(1 - v ^ 2) * t ^ 2))) =
        ∫⁻ v in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt (Real.pi / (1 - v ^ 2)) / 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      have hpos : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_neg_mul_sq hpos).integrableOn
        (.of_forall fun _ ↦ (Real.exp_pos _).le),
        integral_gaussian_Ioi]
    rw [h2]
    have himg : Real.sin '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
      ext v
      constructor
      · rintro ⟨θ, hθ, rfl⟩
        have hθIcc : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩
        have hpiIcc : Real.pi / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [Real.pi_pos], le_rfl⟩
        exact ⟨Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]),
          by simpa [Real.sin_pi_div_two] using Real.strictMonoOn_sin hθIcc hpiIcc hθ.2⟩
      · intro hv
        refine ⟨Real.arcsin v, ⟨Real.arcsin_pos.mpr hv.1, ?_⟩,
          Real.sin_arcsin (by linarith [hv.1]) hv.2.le⟩
        simpa [Real.arcsin_one] using Real.arcsin_lt_arcsin (by linarith [hv.1]) hv.2 (by linarith)
    have hinj : InjOn Real.sin (Ioo (0 : ℝ) (Real.pi / 2)) :=
      (Real.strictMonoOn_sin.mono fun θ (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) ↦
        ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩).injOn
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt) hinj]
    have hconst : (∫⁻ θ in Ioo (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal |Real.cos θ| *
            ENNReal.ofReal (Real.sqrt (Real.pi / (1 - Real.sin θ ^ 2)) / 2)) =
        ∫⁻ _ in Ioo (0 : ℝ) (Real.pi / 2), ENNReal.ofReal (Real.sqrt Real.pi / 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
      have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      rw [abs_of_pos hcos, ← ENNReal.ofReal_mul hcos.le]
      congr 1
      have h1s : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1s, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hcos.le]
      field_simp [hcos.ne']
    rw [hconst, setLIntegral_const, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hof := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [hlint] at hof
  have hq : (0 : ℝ) ≤ Real.pi * Real.sqrt Real.pi / 4 := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) hq).mp hof

private lemma dawson_folded_eq_exp_neg_sq (x : ℝ) :
    (2 / (Real.pi * Real.sqrt Real.pi)) *
      ∫ t in Ioi (0 : ℝ), (Real.dawson (x + t) - Real.dawson (x - t)) / t =
      Real.exp (-x ^ 2) := by
  obtain ⟨C, hC, hderiv_b⟩ := dawson_deriv_bound
  let K : ℝ → ℝ := fun y ↦
    (2 / (Real.pi * Real.sqrt Real.pi)) *
      ∫ t in Ioi (0 : ℝ), (Real.dawson (y + t) - Real.dawson (y - t)) / t
  have hK_deriv : ∀ x₀ : ℝ, HasDerivAt K (-2 * x₀ * K x₀) x₀ := by
    intro x₀
    let F : ℝ → ℝ → ℝ := fun y t ↦ (Real.dawson (y + t) - Real.dawson (y - t)) / t
    let F' : ℝ → ℝ → ℝ := fun y t ↦
      -2 * y * F y t - 2 * (Real.dawson (y + t) + Real.dawson (y - t))
    let M : ℝ := |x₀| + 1
    have hM0 : 0 < M := by dsimp only [M]; positivity
    let R : ℝ := 2 * M + 2
    have hR0 : 0 < R := by dsimp only [R]; linarith
    have hdd_deriv : ∀ u : ℝ, HasDerivAt (fun v ↦ 1 - 2 * v * Real.dawson v)
        (-2 * Real.dawson u - 2 * u * (1 - 2 * u * Real.dawson u)) u := by
      intro u
      have h1 : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have h2 := (h1.mul (Real.hasDerivAt_dawson u)).const_sub 1
      refine h2.congr_deriv ?_
      ring
    have hdd_cont : Continuous fun u : ℝ ↦
        -2 * Real.dawson u - 2 * u * (1 - 2 * u * Real.dawson u) := by
      have hd := Real.continuous_dawson; fun_prop
    obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (-(M + R)) (M + R)) hdd_cont.continuousOn
    let L : ℝ := max L₀ 0
    let bound : ℝ → ℝ := fun t ↦
      (Ioc (0 : ℝ) R).indicator (fun _ ↦ 2 * L) t +
        (Ioi R).indicator (fun t ↦ (8 * C) * t ^ (-2 : ℝ)) t
    have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn ((Ioc (0 : ℝ) R).indicator fun _ : ℝ ↦ 2 * L) (Ioi 0) :=
        ((integrableOn_const (C := 2 * L) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
          measurableSet_Ioc).integrableOn
      have h2 : IntegrableOn ((Ioi R).indicator fun t : ℝ ↦ (8 * C) * t ^ (-2 : ℝ)) (Ioi 0) :=
        (IntegrableOn.integrable_indicator
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR0).const_mul (8 * C))
          measurableSet_Ioi).integrableOn
      exact h1.add h2
    have hF_meas : ∀ᶠ y in 𝓝 x₀, AEStronglyMeasurable (F y) (volume.restrict (Ioi (0 : ℝ))) :=
      .of_forall fun y ↦ (integrableOn_dawson_folded y).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrableOn_dawson_folded x₀).const_mul (-2 * x₀)).sub
        ((integrableOn_dawson_add_sub x₀).const_mul 2) |>.aestronglyMeasurable
    have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ y ∈ Metric.ball x₀ 1, HasDerivAt (fun u ↦ F u t) (F' y t) y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y _
      have h1 : HasDerivAt (fun u ↦ Real.dawson (u + t))
          (1 - 2 * (y + t) * Real.dawson (y + t)) y := by
        have hc := (Real.hasDerivAt_dawson (y + t)).comp y ((hasDerivAt_id y).add_const t)
        simpa [Function.comp_def] using hc
      have h2 : HasDerivAt (fun u ↦ Real.dawson (u - t))
          (1 - 2 * (y - t) * Real.dawson (y - t)) y := by
        have hc := (Real.hasDerivAt_dawson (y - t)).comp y ((hasDerivAt_id y).sub_const t)
        simpa [Function.comp_def] using hc
      refine ((h1.sub h2).div_const t).congr_deriv ?_
      dsimp only [F', F]
      field_simp [ht.ne']
      ring
    have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        ∀ y ∈ Metric.ball x₀ 1, ‖F' y t‖ ≤ bound t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) y hy
      rw [Metric.mem_ball, Real.dist_eq] at hy
      have hyM : |y| ≤ M := by
        have := abs_sub_abs_le_abs_sub y x₀; dsimp only [M]; linarith
      have hF'eq : F' y t =
          ((1 - 2 * (y + t) * Real.dawson (y + t)) -
            (1 - 2 * (y - t) * Real.dawson (y - t))) / t := by
        dsimp only [F', F]; field_simp [ht.ne']; ring
      rw [hF'eq, Real.norm_eq_abs, abs_div, abs_of_pos ht]
      by_cases htR : t ≤ R
      · have hmem1 : y - t ∈ Icc (-(M + R)) (M + R) := by
          have := abs_le.mp hyM; constructor <;> linarith
        have hmem2 : y + t ∈ Icc (-(M + R)) (M + R) := by
          have := abs_le.mp hyM; constructor <;> linarith
        have hlip := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := fun v ↦ 1 - 2 * v * Real.dawson v)
          (fun u _ ↦ (hdd_deriv u).differentiableAt)
          (fun u hu ↦ by
            rw [(hdd_deriv u).deriv]
            exact (hL₀ u hu).trans (le_max_left L₀ 0))
          (convex_Icc _ _) hmem1 hmem2
        have habs2 : |y + t - (y - t)| = 2 * t := by
          rw [show y + t - (y - t) = 2 * t by ring, abs_of_pos (by positivity)]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, habs2] at hlip
        dsimp only [bound]
        rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) R from ⟨ht, htR⟩),
          indicator_of_notMem (show t ∉ Ioi R from fun h ↦ htR.not_gt h), add_zero]
        exact (div_le_iff₀ ht).mpr (by linarith)
      · push Not at htR
        have ht1 : 1 ≤ t := by dsimp only [R] at htR; linarith
        have hyt1 : t / 2 ≤ |y + t| := by
          have := abs_sub_abs_le_abs_sub t (-y)
          rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_pos ht] at this
          dsimp only [R] at htR; linarith
        have hyt2 : t / 2 ≤ |y - t| := by
          have := abs_sub_abs_le_abs_sub t y
          rw [abs_sub_comm, abs_of_pos ht] at this
          dsimp only [R] at htR; linarith
        have hb1 : |1 - 2 * (y + t) * Real.dawson (y + t)| ≤ 4 * C / t ^ 2 := by
          have hsq : t ^ 2 / 4 ≤ (y + t) ^ 2 := by
            rw [← sq_abs (y + t)]; nlinarith
          calc |1 - 2 * (y + t) * Real.dawson (y + t)| ≤ C / (1 + (y + t) ^ 2) := hderiv_b _
            _ ≤ C / (t ^ 2 / 4) := by gcongr; linarith
            _ = 4 * C / t ^ 2 := by ring
        have hb2 : |1 - 2 * (y - t) * Real.dawson (y - t)| ≤ 4 * C / t ^ 2 := by
          have hsq : t ^ 2 / 4 ≤ (y - t) ^ 2 := by
            rw [← sq_abs (y - t)]; nlinarith
          calc |1 - 2 * (y - t) * Real.dawson (y - t)| ≤ C / (1 + (y - t) ^ 2) := hderiv_b _
            _ ≤ C / (t ^ 2 / 4) := by gcongr; linarith
            _ = 4 * C / t ^ 2 := by ring
        have hrpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_natCast]
        dsimp only [bound]
        rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) R from fun h ↦ htR.not_ge h.2), zero_add,
          indicator_of_mem (show t ∈ Ioi R from htR), hrpow]
        have htri := abs_sub (1 - 2 * (y + t) * Real.dawson (y + t))
          (1 - 2 * (y - t) * Real.dawson (y - t))
        calc |1 - 2 * (y + t) * Real.dawson (y + t) -
                (1 - 2 * (y - t) * Real.dawson (y - t))| / t
            ≤ |1 - 2 * (y + t) * Real.dawson (y + t) -
                (1 - 2 * (y - t) * Real.dawson (y - t))| := div_le_self (abs_nonneg _) ht1
          _ ≤ 4 * C / t ^ 2 + 4 * C / t ^ 2 := by linarith
          _ = 8 * C * (t ^ 2)⁻¹ := by ring
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds x₀ zero_lt_one) hF_meas (integrableOn_dawson_folded x₀)
      hF'_meas hbound hbound_int hdiff
    have hcm := hmain.2.const_mul (2 / (Real.pi * Real.sqrt Real.pi))
    refine hcm.congr_deriv ?_
    dsimp only [F', K]
    rw [integral_sub ((integrableOn_dawson_folded x₀).const_mul (-2 * x₀))
        ((integrableOn_dawson_add_sub x₀).const_mul 2),
      integral_const_mul, integral_const_mul, integral_dawson_add_sub_Ioi, mul_zero, sub_zero]
    ring
  have hzero : ∀ y : ℝ, HasDerivAt (fun u ↦ Real.exp (u ^ 2) * K u) 0 y := by
    intro y
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (u ^ 2)) (Real.exp (y ^ 2) * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).exp
    refine (hexp.mul (hK_deriv y)).congr_deriv ?_
    ring
  have hconst := is_const_of_deriv_eq_zero (fun y ↦ (hzero y).differentiableAt)
    (fun y ↦ (hzero y).deriv) x 0
  have hK0 : K 0 = 1 := by
    dsimp only [K]
    have hfun : (fun t : ℝ ↦ (Real.dawson (0 + t) - Real.dawson (0 - t)) / t) =
        fun t : ℝ ↦ 2 * (Real.dawson t / t) := by
      ext t; simp [Real.dawson_neg]; ring
    rw [hfun, integral_const_mul, integral_dawson_div_Ioi]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi, hsq]
    norm_num
  rw [hK0, zero_pow two_ne_zero, Real.exp_zero, mul_one] at hconst
  have hexp_mul := congr_arg (fun y : ℝ ↦ Real.exp (-x ^ 2) * y) hconst
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at hexp_mul
  exact hexp_mul

/-- Explicit Cauchy principal-value limit for the Kramers--Kronig transform of `S_g`
(Section 1, Eq. (8)):
`(1/π) ∫_{|ξ - x| ≥ δ} S_g(ξ) / (ξ - x) dξ → C_g(x)` as `δ → 0⁺`. -/
theorem tendsto_kramersKronig_gaussianSin (x : ℝ) :
    Tendsto
      (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, gaussianSin (ξ : ℂ) / ((ξ - x : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (gaussianCos (x : ℂ))) := by
  have hS : ∀ u : ℝ, realGaussianSin u = (2 / Real.sqrt Real.pi) * Real.dawson u := fun u ↦ by
    rw [realGaussianSin_def, exp_neg_sq_mul_realErfi_eq_dawson]
  have hreal : Tendsto
      (fun δ : ℝ ↦ (Real.pi)⁻¹ *
        ∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, realGaussianSin ξ / (ξ - x))
      (𝓝[>] 0)
      (𝓝 (realGaussianCos x)) := by
    have hfold : Tendsto
        (fun δ : ℝ ↦ (2 / (Real.pi * Real.sqrt Real.pi)) *
          ∫ t in Ici δ, (Real.dawson (x + t) - Real.dawson (x - t)) / t)
        (𝓝[>] 0)
        (𝓝 (realGaussianCos x)) := by
      rw [realGaussianCos_def, ← dawson_folded_eq_exp_neg_sq x]
      exact (tendsto_setIntegral_Ici_to_Ioi (integrableOn_dawson_folded x)).const_mul _
    refine hfold.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have h1 : IntegrableOn (fun t : ℝ ↦ realGaussianSin (x + t) / t) (Ici δ) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_dawson_shift_div x hδ).const_mul (2 / Real.sqrt Real.pi))
        (fun t _ ↦ by rw [hS]; ring) measurableSet_Ici
    have h2 : IntegrableOn (fun t : ℝ ↦ realGaussianSin (x - t) / t) (Ici δ) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_dawson_shift_div (-x) hδ).const_mul (-(2 / Real.sqrt Real.pi)))
        (fun t _ ↦ by rw [hS, show x - t = -(-x + t) by ring, Real.dawson_neg]; ring)
        measurableSet_Ici
    rw [integral_cauchy_trunc_eq_folded_real hδ h1 h2]
    have hcongr : (∫ t in Ici δ, (realGaussianSin (x + t) - realGaussianSin (x - t)) / t) =
        (2 / Real.sqrt Real.pi) *
          ∫ t in Ici δ, (Real.dawson (x + t) - Real.dawson (x - t)) / t := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
      rw [hS, hS]; ring
    rw [hcongr]
    ring
  have hcomp := (Complex.continuous_ofReal.tendsto (realGaussianCos x)).comp hreal
  rw [← gaussianCos_ofReal x] at hcomp
  refine hcomp.congr fun δ ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul, Complex.ofReal_inv]
  congr 1
  have hco : Complex.ofReal (∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, realGaussianSin ξ / (ξ - x)) =
      ∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, Complex.ofReal (realGaussianSin ξ / (ξ - x)) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hco]
  refine setIntegral_congr_fun (measurableSet_le measurable_const
    (continuous_abs.comp (continuous_id.sub continuous_const)).measurable) fun ξ _ ↦ ?_
  rw [Complex.ofReal_div, gaussianSin_ofReal]

/-- Kramers--Kronig / Hilbert transform relation `C_g(x) = -H[S_g](x)` (Section 1, Eq. (8)). -/
theorem kramersKronig_gaussianSin_to_cos (x : ℝ) :
    gaussianCos (x : ℂ) = -Complex.hilbertTransformPV (fun ξ : ℝ ↦ gaussianSin (ξ : ℂ)) x := by
  rw [Complex.hilbertTransformPV_def]
  have h := (tendsto_kramersKronig_gaussianSin x).neg
  have heq : (fun δ : ℝ ↦ -((Real.pi : ℂ)⁻¹ *
        ∫ ξ in {ξ : ℝ | δ ≤ |ξ - x|}, gaussianSin (ξ : ℂ) / ((ξ - x : ℝ) : ℂ))) =
      fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
        ∫ ξ in {ξ : ℝ | δ ≤ |x - ξ|}, gaussianSin (ξ : ℂ) / ((x - ξ : ℝ) : ℂ) := by
    ext δ
    have hset : {ξ : ℝ | δ ≤ |ξ - x|} = {ξ : ℝ | δ ≤ |x - ξ|} := by
      ext ξ; simp [abs_sub_comm]
    rw [hset, ← mul_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun (measurableSet_le measurable_const
      (continuous_abs.comp (continuous_const.sub continuous_id)).measurable) fun ξ _ ↦ ?_
    have : ((ξ - x : ℝ) : ℂ) = -((x - ξ : ℝ) : ℂ) := by push_cast; ring
    rw [this, div_neg, neg_neg]
  rw [heq] at h
  rw [h.limUnder_eq, neg_neg]

end

end Papers.arxiv_2606_05213
