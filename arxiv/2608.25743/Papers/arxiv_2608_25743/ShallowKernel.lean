module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Bandlimited Smooth Kernels and Periodic Trapezoidal Quadrature

This module provides the compactly-frequency-supported smooth kernels in dimensions `1` and `2`
together with the exponentially accurate periodic trapezoidal quadrature rule on `[0, 2π]`, used
for the `L = 1`, `q + d = 2` boundary case of Lemma 1 in `arXiv:2608.25743v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_25743

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

/-! ### Shared Integration-by-Parts, Decay, and Fourier Inversion Helpers -/

private lemma ibp_zero_bdry (r : ℝ) {c : ℝ} {u u' v v' : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hv : ∀ x, HasDerivAt (fun t ↦ c * v t) (v' x) x)
    (hu' : Continuous u') (hv' : Continuous v') (hneg : u (-r) = 0) (hpos : u r = 0) :
    ∫ x in (-r)..r, u x * v' x = -c * ∫ x in (-r)..r, u' x * v x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -r) (b := r)
    (fun x _ ↦ hu x) (fun x _ ↦ hv x) (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  simp only [hneg, hpos, zero_mul, sub_self, zero_sub] at h
  rw [h, show (fun x ↦ u' x * (c * v x)) = fun x ↦ c * (u' x * v x) from funext fun x ↦ by ring,
    intervalIntegral.integral_const_mul, neg_mul]

private lemma abs_integral_quartic_cos_le {r ω φ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hω : ω ≠ 0) :
    |∫ x in (-r)..r, (r ^ 2 - x ^ 2) ^ 4 * Real.cos (ω * x + φ)| ≤ 6528 / |ω| ^ 4 := by
  let g0 : ℝ → ℝ := fun x ↦ (r ^ 2 - x ^ 2) ^ 4
  let g1 : ℝ → ℝ := fun x ↦ -8 * x * (r ^ 2 - x ^ 2) ^ 3
  let g2 : ℝ → ℝ := fun x ↦ (r ^ 2 - x ^ 2) ^ 2 * (56 * x ^ 2 - 8 * r ^ 2)
  let g3 : ℝ → ℝ := fun x ↦ (r ^ 2 - x ^ 2) * (144 * r ^ 2 * x - 336 * x ^ 3)
  let g4 : ℝ → ℝ := fun x ↦ 1680 * x ^ 4 - 1440 * r ^ 2 * x ^ 2 + 144 * r ^ 4
  have hlin : ∀ x, HasDerivAt (fun t ↦ ω * t + φ) ω x := fun x ↦ by
    simpa using ((hasDerivAt_id x).const_mul ω).add_const φ
  have hvs : ∀ x, HasDerivAt (fun t ↦ ω⁻¹ * Real.sin (ω * t + φ)) (Real.cos (ω * x + φ)) x :=
    fun x ↦ by simpa [Function.comp_def, mul_comm (Real.cos _) ω, inv_mul_cancel_left₀ hω] using
      ((Real.hasDerivAt_sin (ω * x + φ)).comp x (hlin x)).const_mul ω⁻¹
  have hvc : ∀ x, HasDerivAt (fun t ↦ (-ω⁻¹) * Real.cos (ω * t + φ)) (Real.sin (ω * x + φ)) x :=
    fun x ↦ by simpa [Function.comp_def, mul_comm (Real.sin _) ω, inv_mul_cancel_left₀ hω] using
      ((Real.hasDerivAt_cos (ω * x + φ)).comp x (hlin x)).const_mul (-ω⁻¹)
  have hbase : ∀ x, HasDerivAt (fun t ↦ r ^ 2 - t ^ 2) (-2 * x) x := fun x ↦ by
    convert (hasDerivAt_pow 2 x).const_sub (r ^ 2) using 1; ring
  have h01 : ∀ x, HasDerivAt g0 (g1 x) x := fun x ↦ by
    convert (hbase x).pow 4 using 1; dsimp [g1]; ring
  have h12 : ∀ x, HasDerivAt g1 (g2 x) x := fun x ↦ by
    convert ((by simpa using (hasDerivAt_id x).const_mul (-8 : ℝ) :
      HasDerivAt (fun t ↦ -8 * t) (-8) x).mul ((hbase x).pow 3)) using 1; dsimp [g2]; ring
  have h23 : ∀ x, HasDerivAt g2 (g3 x) x := fun x ↦ by
    convert ((hbase x).pow 2).mul (by
      convert ((hasDerivAt_pow 2 x).const_mul 56).sub_const (8 * r ^ 2) using 1; ring :
      HasDerivAt (fun t ↦ 56 * t ^ 2 - 8 * r ^ 2) (112 * x) x) using 1; dsimp [g3]; ring
  have h34 : ∀ x, HasDerivAt g3 (g4 x) x := fun x ↦ by
    convert (hbase x).mul (by
      convert (by simpa using (hasDerivAt_id x).const_mul (144 * r ^ 2) :
        HasDerivAt (fun t ↦ 144 * r ^ 2 * t) _ x).sub
        ((hasDerivAt_pow 3 x).const_mul (336 : ℝ)) using 1; ring :
      HasDerivAt (fun t ↦ 144 * r ^ 2 * t - 336 * t ^ 3) (144 * r ^ 2 - 1008 * x ^ 2) x) using 1
    dsimp [g4]; ring
  have heq : ∫ x in (-r)..r, (r ^ 2 - x ^ 2) ^ 4 * Real.cos (ω * x + φ) =
      ω⁻¹ ^ 4 * ∫ x in (-r)..r, g4 x * Real.cos (ω * x + φ) := by
    have s1 := ibp_zero_bdry r h01 hvs (by fun_prop) (by fun_prop) (by simp [g0]) (by simp [g0])
    have s2 := ibp_zero_bdry r h12 hvc (by fun_prop) (by fun_prop) (by simp [g1]) (by simp [g1])
    have s3 := ibp_zero_bdry r h23 hvs (by fun_prop) (by fun_prop) (by simp [g2]) (by simp [g2])
    have s4 := ibp_zero_bdry r h34 hvc (by fun_prop) (by fun_prop) (by simp [g3]) (by simp [g3])
    change ∫ x in (-r)..r, g0 x * Real.cos (ω * x + φ) = _; rw [s1, s2, s3, s4]; ring
  rw [heq, abs_mul, abs_pow, abs_inv]
  have hbound : |∫ x in (-r)..r, g4 x * Real.cos (ω * x + φ)| ≤ 6528 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r)
      (C := 3264) (f := fun x ↦ g4 x * Real.cos (ω * x + φ)) fun x hx ↦ ?_
    · rw [Real.norm_eq_abs, show r - -r = 2 * r by ring,
        abs_of_nonneg (a := 2 * r) (by linarith)] at hnorm; nlinarith
    · rw [Set.uIoc_of_le (by linarith)] at hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have hr2 : r ^ 2 ≤ 1 := by nlinarith
      have hg4 : |g4 x| ≤ 3264 := by
        dsimp [g4]; rw [abs_le]
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg r, sq_nonneg (x ^ 2), sq_nonneg (r ^ 2)]
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hg4 (Real.abs_cos_le_one _) (abs_nonneg _)
        (by norm_num)).trans (by norm_num)
  rw [inv_pow, div_eq_inv_mul]; gcongr

private lemma one_add_pow_four_le (x : ℝ) : (1 + x) ^ 4 ≤ 8 * (1 + x ^ 4) := by
  have h1 : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
  have h2 : (1 + x ^ 2) ^ 2 ≤ 2 * (1 + x ^ 4) := by nlinarith [sq_nonneg (1 - x ^ 2)]
  nlinarith [sq_nonneg (1 + x)]

private lemma continuous_quartic_bump {E : Type*} [NormedAddCommGroup E] :
    Continuous (fun ξ : E ↦ if ‖ξ‖ ≤ 1 then (1 - ‖ξ‖ ^ 2) ^ 4 else 0) := by
  rw [show (fun ξ : E ↦ if ‖ξ‖ ≤ 1 then (1 - ‖ξ‖ ^ 2) ^ 4 else 0) =
      fun ξ : E ↦ (max (1 - ‖ξ‖ ^ 2) 0) ^ 4 by
    ext ξ; split_ifs with h
    · rw [max_eq_left (by nlinarith [norm_nonneg ξ])]
    · push Not at h; rw [max_eq_right (by nlinarith [norm_nonneg ξ])]; norm_num]
  fun_prop

section SharedEuclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integrable_quartic_bump :
    Integrable (fun ξ : E ↦ if ‖ξ‖ ≤ 1 then (1 - ‖ξ‖ ^ 2) ^ 4 else 0) := by
  refine (continuous_quartic_bump (E := E)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) fun ξ hξ ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right]; by_contra h; exact hξ (by simp [h])

private lemma integral_odd_eq_zero (f : E → ℝ) (hf : ∀ x, f (-x) = -f x) : ∫ x : E, f x = 0 := by
  have h1 : ∫ x : E, f (-x) = ∫ x : E, f x := integral_neg_eq_self f volume
  have h2 : ∫ x : E, f (-x) = -(∫ x : E, f x) := by simp_rw [hf, integral_neg]
  linarith

private lemma fourierInv_of_even_real {g : E → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g)
    (hg_even : ∀ ξ, g (-ξ) = g ξ) (z : E) :
    ((∫ ξ : E, g ξ * Real.cos (2 * Real.pi * inner ℝ ξ z) : ℝ) : ℂ) =
      𝓕⁻ (fun ξ : E ↦ (g ξ : ℂ)) z := by
  rw [Real.fourierInv_eq']
  have htrig : ∀ h : ℝ → ℝ, Continuous h → (∀ t, |h t| ≤ 1) →
      Integrable (fun ξ : E ↦ g ξ * h (2 * Real.pi * inner ℝ ξ z)) := fun h hc hb ↦
    hg_int.norm.mono' (hg_cont.mul (hc.comp (by fun_prop))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb _))
  have hcos := htrig Real.cos Real.continuous_cos Real.abs_cos_le_one
  have hsin := htrig Real.sin Real.continuous_sin Real.abs_sin_le_one
  simp_rw [show ∀ ξ : E,
      Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) • (g ξ : ℂ) =
        ((g ξ * Real.cos (2 * Real.pi * inner ℝ ξ z) : ℝ) : ℂ) +
        Complex.I * ((g ξ * Real.sin (2 * Real.pi * inner ℝ ξ z) : ℝ) : ℂ) from fun ξ ↦ by
    rw [smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast
    ring]
  have hof : ∀ h : E → ℝ, Integrable h → ∫ ξ : E, (h ξ : ℂ) = ↑(∫ ξ : E, h ξ) := fun _ hh ↦
    Complex.ofRealCLM.integral_comp_comm hh
  rw [integral_add hcos.ofReal (hsin.ofReal.const_mul _), integral_const_mul, hof _ hcos,
    hof _ hsin]
  have hsin0 : ∫ ξ : E, g ξ * Real.sin (2 * Real.pi * inner ℝ ξ z) = 0 :=
    integral_odd_eq_zero _ fun ξ ↦ by rw [hg_even, inner_neg_left, mul_neg, Real.sin_neg, mul_neg]
  simp [hsin0]

private lemma continuous_of_fourierInv {g f : E → ℝ} (hg_int : Integrable g)
    (hf_eq : ∀ z : E, (f z : ℂ) = 𝓕⁻ (fun ξ : E ↦ (g ξ : ℂ)) z) : Continuous f := by
  have hcomp : Continuous (fun z : E ↦ (f z : ℂ)) := by
    rw [show (fun z : E ↦ (f z : ℂ)) = 𝓕⁻ (fun ξ : E ↦ (g ξ : ℂ)) from funext hf_eq]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner.neg hg_int.ofReal
  exact Complex.continuous_re.comp hcomp

private lemma integral_of_even_fourierInv {g f : E → ℝ} (hg_cont : Continuous g)
    (hg_int : Integrable g) (hg_even : ∀ ξ, g (-ξ) = g ξ) (hg0 : g 0 = 1) (hf_int : Integrable f)
    (hf_eq : ∀ z : E, (f z : ℂ) = 𝓕⁻ (fun ξ : E ↦ (g ξ : ℂ)) z) : ∫ z : E, f z = 1 := by
  have hfour_eq : 𝓕 (fun ξ : E ↦ (g ξ : ℂ)) = fun z : E ↦ (f z : ℂ) := by
    ext z; rw [Real.fourier_eq', hf_eq, Real.fourierInv_eq', ← integral_neg_eq_self
      (fun ξ : E ↦ Complex.exp (↑(2 * Real.pi * inner ℝ ξ z) * Complex.I) • (g ξ : ℂ)) volume]
    congr 1; ext ξ; simp only [inner_neg_left, hg_even, mul_neg, neg_mul]
  have hcont : Continuous (fun ξ : E ↦ (g ξ : ℂ)) := Complex.continuous_ofReal.comp hg_cont
  have hinv := congr_fun (hcont.fourier_fourierInv_eq hg_int.ofReal (hfour_eq ▸ hf_int.ofReal)) 0
  rw [(funext hf_eq).symm, Real.fourier_eq', hg0] at hinv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, Complex.ofReal_one] at hinv
  have hcast : ∫ v : E, (f v : ℂ) = ((∫ z : E, f z : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hf_int
  rw [hcast] at hinv; exact Complex.ofReal_injective hinv

private lemma integrable_of_poly_decay {f : E → ℝ} (C : ℝ) {k : ℕ}
    (hk : (Module.finrank ℝ E : ℝ) < (k : ℝ)) (hf : Continuous f)
    (hle : ∀ x : E, |f x| ≤ C / (1 + ‖x‖) ^ k) : Integrable f := by
  refine ((integrable_one_add_norm (E := E) (μ := volume) (r := (k : ℝ)) hk).const_mul C).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  exact hle x

private lemma integrable_rpow_norm_of_quartic {f : E → ℝ} {C p : ℝ} {q : ℕ} (hq : q ≤ 4)
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hdim : (Module.finrank ℝ E : ℝ) < ((4 - q : ℕ) : ℝ))
    (hf : Continuous f) (hle : ∀ x : E, |f x| ≤ C / (1 + ‖x‖) ^ 4) :
    Integrable (fun x : E ↦ ‖x‖ ^ p * |f x|) := by
  refine integrable_of_poly_decay (E := E) C (k := 4 - q) hdim
    ((continuous_norm.rpow_const fun _ ↦ Or.inr hp0).mul (continuous_abs.comp hf)) fun x ↦ ?_
  have hpos : (0 : ℝ) < 1 + ‖x‖ := by positivity
  rw [abs_of_nonneg (by positivity)]
  have hrpow : ‖x‖ ^ p ≤ (1 + ‖x‖) ^ q :=
    (Real.rpow_le_rpow (norm_nonneg x) (by linarith) hp0).trans
      ((Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hpq).trans_eq
        (Real.rpow_natCast _ q))
  calc ‖x‖ ^ p * |f x| ≤ (1 + ‖x‖) ^ q * (C / (1 + ‖x‖) ^ 4) :=
        mul_le_mul hrpow (hle x) (abs_nonneg _) (by positivity)
    _ = C / (1 + ‖x‖) ^ (4 - q) := by
        rw [show (1 + ‖x‖) ^ 4 = (1 + ‖x‖) ^ q * (1 + ‖x‖) ^ (4 - q) by
          rw [← pow_add, Nat.add_sub_of_le hq]]; field_simp [hpos.ne']

end SharedEuclidean

/-! ### 1. One-Dimensional Bandlimited Smooth Kernel -/

/-- Compactly supported smooth 1D Fourier profile `(1 - ξ^2)^4` on `[-1, 1]`. -/
@[expose] noncomputable def psiHat1 (ξ : ℝ) : ℝ := if |ξ| ≤ 1 then (1 - ξ ^ 2) ^ 4 else 0

/-- Definitional equation for `psiHat1`. -/
theorem psiHat1_def (ξ : ℝ) : psiHat1 ξ = if |ξ| ≤ 1 then (1 - ξ ^ 2) ^ 4 else 0 := rfl

/-- 1D bandlimited smooth kernel obtained as the cosine inverse Fourier transform of `psiHat1`. -/
@[expose] noncomputable def psi1 (t : ℝ) : ℝ :=
  ∫ ξ in (-1 : ℝ)..1, psiHat1 ξ * Real.cos (2 * Real.pi * ξ * t)

/-- Definitional equation for `psi1`. -/
theorem psi1_def (t : ℝ) :
    psi1 t = ∫ ξ in (-1 : ℝ)..1, psiHat1 ξ * Real.cos (2 * Real.pi * ξ * t) := rfl

/-- Normalization of `psiHat1` at the origin. -/
theorem psiHat1_zero : psiHat1 0 = 1 := by simp [psiHat1]

/-- Evenness of `psiHat1`. -/
theorem psiHat1_even (ξ : ℝ) : psiHat1 (-ξ) = psiHat1 ξ := by simp [psiHat1]

private lemma psiHat1_eq_bump :
    psiHat1 = fun ξ : ℝ ↦ if ‖ξ‖ ≤ 1 then (1 - ‖ξ‖ ^ 2) ^ 4 else 0 :=
  funext fun ξ ↦ by simp [psiHat1, Real.norm_eq_abs, sq_abs]

/-- Continuity of `psiHat1` on `ℝ`. -/
theorem psiHat1_continuous : Continuous psiHat1 := psiHat1_eq_bump ▸ continuous_quartic_bump

/-- Vanishing of `psiHat1` outside `[-1, 1]`. -/
theorem psiHat1_eq_zero_of_gt {ξ : ℝ} (h : 1 < |ξ|) : psiHat1 ξ = 0 := by
  simp [psiHat1, not_le.mpr h]

/-- Evenness of `psi1`. -/
theorem psi1_even (t : ℝ) : psi1 (-t) = psi1 t := by simp [psi1, mul_neg, Real.cos_neg]

private lemma integrable_psiHat1 : Integrable psiHat1 := psiHat1_eq_bump ▸ integrable_quartic_bump

/-- `psi1` coincides with the inverse Fourier transform of `psiHat1` on `ℝ`. -/
theorem psi1_eq_fourierInv (t : ℝ) :
    (psi1 t : ℂ) = 𝓕⁻ (fun ξ : ℝ ↦ (psiHat1 ξ : ℂ)) t := by
  rw [← fourierInv_of_even_real psiHat1_continuous integrable_psiHat1 psiHat1_even t]
  congr 1; rw [psi1, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ ?_).trans
    (by congr 1; ext ξ; simp only [RCLike.inner_apply, conj_trivial]; ring_nf)
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hξ
  rcases hξ with h | h
  · rcases lt_or_eq_of_le h with hlt | rfl
    · simp [psiHat1_eq_zero_of_gt (by rw [abs_of_neg (by linarith)]; linarith)]
    · simp [psiHat1]
  · simp [psiHat1_eq_zero_of_gt (by rw [abs_of_pos (by linarith)]; linarith)]

/-- Quartic decay of `psi1`: `|psi1 t| ≤ C₁ / (1 + |t|)^4`. -/
theorem abs_psi1_le : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ t : ℝ, |psi1 t| ≤ C₁ / (1 + |t|) ^ 4 := by
  refine ⟨16 + 8 * (6528 / (2 * Real.pi) ^ 4), by positivity, fun t ↦ ?_⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + |t|) ^ 4)]
  have htriv : |psi1 t| ≤ 2 := by
    rw [psi1]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := 1) (f := fun ξ ↦ psiHat1 ξ * Real.cos (2 * Real.pi * ξ * t)) fun ξ hξ ↦ ?_
    · rw [Real.norm_eq_abs] at hnorm; linarith [show (1 : ℝ) * |1 - (-1 : ℝ)| = 2 by norm_num]
    · rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
      have habs : |ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
      rw [Real.norm_eq_abs, abs_mul, psiHat1, ite_eq_left_iff.mpr fun h ↦ absurd habs h,
        abs_of_nonneg (by positivity)]
      exact (mul_le_mul (pow_le_one₀ (by nlinarith [abs_le.mp habs]) (by nlinarith [sq_nonneg ξ]))
        (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have hdecay : |t| ^ 4 * |psi1 t| ≤ 6528 / (2 * Real.pi) ^ 4 := by
    by_cases ht : t = 0
    · subst ht; norm_num; positivity
    · rw [show psi1 t = ∫ ξ in (-1 : ℝ)..1, (1 ^ 2 - ξ ^ 2) ^ 4 *
          Real.cos ((2 * Real.pi * t) * ξ + 0) by
        rw [psi1]; refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
        rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hξ
        simp only [psiHat1, abs_le.mpr hξ, ↓reduceIte, one_pow, add_zero]; ring_nf]
      have hibp := abs_integral_quartic_cos_le (r := 1) (ω := 2 * Real.pi * t) (φ := 0)
        zero_le_one le_rfl (mul_ne_zero (by positivity) ht)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow] at hibp
      exact (mul_le_mul_of_nonneg_left hibp (by positivity)).trans_eq
        (by field_simp [(by positivity : 0 < |t| ^ 4).ne'])
  calc |psi1 t| * (1 + |t|) ^ 4 ≤ |psi1 t| * (8 * (1 + |t| ^ 4)) := by
        gcongr; exact one_add_pow_four_le |t|
    _ = 8 * |psi1 t| + 8 * (|t| ^ 4 * |psi1 t|) := by ring
    _ ≤ 16 + 8 * (6528 / (2 * Real.pi) ^ 4) := by linarith

private lemma continuous_psi1 : Continuous psi1 :=
  continuous_of_fourierInv integrable_psiHat1 psi1_eq_fourierInv

/-- Integrability of `psi1` on `ℝ`. -/
theorem integrable_psi1 : Integrable psi1 := by
  obtain ⟨C₁, _, hle⟩ := abs_psi1_le
  exact integrable_of_poly_decay (E := ℝ) C₁ (k := 4) (by norm_num) continuous_psi1
    fun t ↦ by simpa only [Real.norm_eq_abs] using hle t

/-- Unit integral of `psi1` via Fourier inversion at `0`. -/
theorem integral_psi1 : ∫ t : ℝ, psi1 t = 1 :=
  integral_of_even_fourierInv psiHat1_continuous integrable_psiHat1 psiHat1_even
    psiHat1_zero integrable_psi1 psi1_eq_fourierInv

/-- Integrability of `|t|^p * |psi1 t|` for `0 ≤ p ≤ 2`. -/
theorem integrable_rpow_abs_mul_abs_psi1 {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    Integrable (fun t : ℝ ↦ |t| ^ p * |psi1 t|) := by
  obtain ⟨C₁, _, hle⟩ := abs_psi1_le
  exact integrable_rpow_norm_of_quartic (E := ℝ) (C := C₁) (q := 2) (by decide) hp0
    (by exact_mod_cast hp2) (by norm_num) continuous_psi1
    fun t ↦ by simpa only [Real.norm_eq_abs] using hle t

/-- Integrability of `t ↦ t * psi1 t` on `ℝ`. -/
theorem integrable_mul_psi1 : Integrable (fun t : ℝ ↦ t * psi1 t) :=
  (integrable_rpow_abs_mul_abs_psi1 zero_le_one one_le_two).mono'
    (continuous_id.mul continuous_psi1).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by simp [Real.norm_eq_abs])

/-- Zero first moment of `psi1` (odd integrable integrand). -/
theorem integral_mul_psi1 : ∫ t : ℝ, t * psi1 t = 0 :=
  integral_odd_eq_zero _ fun t ↦ by rw [psi1_even, neg_mul]

/-! ### 2. Two-Dimensional Radial Bandlimited Smooth Kernel -/

/-- Compactly supported radial smooth 2D Fourier profile `(1 - ‖ξ‖^2)^4` on the unit disk. -/
@[expose] noncomputable def psiHat2 (ξ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if ‖ξ‖ ≤ 1 then (1 - ‖ξ‖ ^ 2) ^ 4 else 0

/-- Definitional equation for `psiHat2`. -/
theorem psiHat2_def (ξ : EuclideanSpace ℝ (Fin 2)) :
    psiHat2 ξ = if ‖ξ‖ ≤ 1 then (1 - ‖ξ‖ ^ 2) ^ 4 else 0 := rfl

/-- 2D radial bandlimited smooth kernel obtained as the cosine inverse Fourier transform of
`psiHat2`. -/
@[expose] noncomputable def psi2 (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ ξ : EuclideanSpace ℝ (Fin 2), psiHat2 ξ * Real.cos (2 * Real.pi * inner ℝ ξ z)

/-- Definitional equation for `psi2`. -/
theorem psi2_def (z : EuclideanSpace ℝ (Fin 2)) :
    psi2 z =
      ∫ ξ : EuclideanSpace ℝ (Fin 2), psiHat2 ξ * Real.cos (2 * Real.pi * inner ℝ ξ z) := rfl

/-- Normalization of `psiHat2` at the origin. -/
theorem psiHat2_zero : psiHat2 0 = 1 := by simp [psiHat2]

private lemma psiHat2_even (ξ : EuclideanSpace ℝ (Fin 2)) : psiHat2 (-ξ) = psiHat2 ξ := by
  simp [psiHat2]

/-- Continuity of `psiHat2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem psiHat2_continuous : Continuous psiHat2 := continuous_quartic_bump

/-- Integrability of `psiHat2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem psiHat2_integrable : Integrable psiHat2 := integrable_quartic_bump

/-- `psi2` coincides with the inverse Fourier transform of `psiHat2` on `ℝ^2`. -/
theorem psi2_eq_fourierInv (z : EuclideanSpace ℝ (Fin 2)) :
    (psi2 z : ℂ) = 𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ (psiHat2 ξ : ℂ)) z :=
  fourierInv_of_even_real psiHat2_continuous psiHat2_integrable psiHat2_even z

private lemma abs_slice_integral_le {a b y : ℝ} (ha : a ≠ 0) :
    |∫ x : ℝ, (if x ^ 2 + y ^ 2 ≤ 1 then (1 - x ^ 2 - y ^ 2) ^ 4 else 0) *
      Real.cos (2 * Real.pi * (x * a + y * b))| ≤
      if |y| ≤ 1 then 6528 / |2 * Real.pi * a| ^ 4 else 0 := by
  split_ifs with hy
  · set r : ℝ := Real.sqrt (1 - y ^ 2)
    have hy2 : y ^ 2 ≤ 1 := by nlinarith [abs_le.mp hy]
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hr2 : r ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
    have hset : ∫ x : ℝ, (if x ^ 2 + y ^ 2 ≤ 1 then (1 - x ^ 2 - y ^ 2) ^ 4 else 0) *
        Real.cos (2 * Real.pi * (x * a + y * b)) = ∫ x in (-r)..r, (r ^ 2 - x ^ 2) ^ 4 *
          Real.cos ((2 * Real.pi * a) * x + 2 * Real.pi * y * b) := by
      rw [intervalIntegral.integral_of_le (by linarith)]; symm
      refine (setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_)
      · simp only [show x ^ 2 + y ^ 2 ≤ 1 by nlinarith [hx.1, hx.2], ↓reduceIte, hr2]
        congr 1 <;> ring_nf
      · rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
        rcases hx with hle | hgt
        · rcases lt_or_eq_of_le hle with hlt | rfl
          · simp [show ¬(x ^ 2 + y ^ 2 ≤ 1) by nlinarith]
          · split_ifs
            · rw [show 1 - (-r) ^ 2 - y ^ 2 = 0 by linarith [neg_sq r]]; norm_num
            · simp
        · simp [show ¬(x ^ 2 + y ^ 2 ≤ 1) by nlinarith]
    rw [hset]
    exact abs_integral_quartic_cos_le hr0 (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg y]))
      (mul_ne_zero (by positivity) ha)
  · push Not at hy; have hy2 : 1 < y ^ 2 := by nlinarith [sq_abs y]
    simp [show ∀ x : ℝ, ¬(x ^ 2 + y ^ 2 ≤ 1) from fun x ↦ by nlinarith [sq_nonneg x]]

private lemma iter_integral_fourth_bound (a b : ℝ) :
    |a| ^ 4 * |∫ y : ℝ, ∫ x : ℝ, (if x ^ 2 + y ^ 2 ≤ 1 then (1 - x ^ 2 - y ^ 2) ^ 4 else 0) *
      Real.cos (2 * Real.pi * (x * a + y * b))| ≤ 13056 / (2 * Real.pi) ^ 4 := by
  by_cases ha : a = 0
  · subst ha; norm_num; positivity
  · have hind : (fun y : ℝ ↦ if |y| ≤ 1 then 6528 / |2 * Real.pi * a| ^ 4 else 0) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ 6528 / |2 * Real.pi * a| ^ 4) := by
      ext y; simp [Set.indicator, Set.mem_Icc, abs_le]
    have hnorm : |∫ y : ℝ, ∫ x : ℝ, (if x ^ 2 + y ^ 2 ≤ 1 then (1 - x ^ 2 - y ^ 2) ^ 4 else 0) *
        Real.cos (2 * Real.pi * (x * a + y * b))| ≤
        ∫ y : ℝ, if |y| ≤ 1 then 6528 / |2 * Real.pi * a| ^ 4 else 0 := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le
        (hind ▸ (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs]; exact abs_slice_integral_le ha
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1), smul_eq_mul,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_pow] at hnorm
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq
      (by field_simp [(by positivity : 0 < |a| ^ 4).ne']; ring)

/-- Quartic radial decay of `psi2`: `|psi2 z| ≤ C₂ / (1 + ‖z‖)^4`. -/
theorem abs_psi2_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ z : EuclideanSpace ℝ (Fin 2), |psi2 z| ≤ C₂ / (1 + ‖z‖) ^ 4 := by
  let M₀ : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin 2), |psiHat2 ξ|
  have hM₀ : 0 ≤ M₀ := integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨8 * M₀ + 1 + 32 * (13056 / (2 * Real.pi) ^ 4), by positivity, fun z ↦ ?_⟩
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ‖z‖) ^ 4)]
  have htriv : |psi2 z| ≤ M₀ := by
    rw [psi2, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le psiHat2_integrable.abs (Filter.Eventually.of_forall fun ξ ↦
      by rw [Real.norm_eq_abs, abs_mul]
         exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))
  let F : ℝ × ℝ → ℝ := fun p ↦ (if p.1 ^ 2 + p.2 ^ 2 ≤ 1 then (1 - p.1 ^ 2 - p.2 ^ 2) ^ 4 else 0) *
    Real.cos (2 * Real.pi * (p.1 * z 0 + p.2 * z 1))
  have hF_eq : ∀ p : ℝ × ℝ,
      psiHat2 (e.symm p) * Real.cos (2 * Real.pi * inner ℝ (e.symm p) z) = F p := fun p ↦ by
    have hnsq : ‖e.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e, MeasurableEquiv.finTwoArrow, Real.norm_eq_abs, sq_abs]
    have hinn : inner ℝ (e.symm p) z = p.1 * z 0 + p.2 * z 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [e, MeasurableEquiv.finTwoArrow, mul_comm]
    have hnorm : ‖e.symm p‖ ≤ 1 ↔ p.1 ^ 2 + p.2 ^ 2 ≤ 1 := by
      rw [← hnsq]; constructor <;> (intro h; nlinarith [norm_nonneg (e.symm p)])
    dsimp [F]; simp only [psiHat2, hnorm, hnsq, hinn]; split_ifs <;> ring_nf
  have hF_int : Integrable F (volume.prod volume) := by
    have hcos : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
        psiHat2 ξ * Real.cos (2 * Real.pi * inner ℝ ξ z)) :=
      psiHat2_integrable.norm.mono' (psiHat2_continuous.mul (by fun_prop)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    rw [← Measure.volume_eq_prod]
    exact ((he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hcos).congr
      (Filter.Eventually.of_forall hF_eq)
  have hpsiF : psi2 z = ∫ p : ℝ × ℝ, F p ∂(volume.prod volume) := by
    rw [← Measure.volume_eq_prod, psi2, ← he.symm.integral_comp'
      (fun ξ ↦ psiHat2 ξ * Real.cos (2 * Real.pi * inner ℝ ξ z))]
    congr 1; ext p; exact hF_eq p
  have hz0 : |z 0| ^ 4 * |psi2 z| ≤ 13056 / (2 * Real.pi) ^ 4 := by
    rw [hpsiF, integral_prod_symm _ hF_int]; exact iter_integral_fourth_bound (z 0) (z 1)
  have hz1 : |z 1| ^ 4 * |psi2 z| ≤ 13056 / (2 * Real.pi) ^ 4 := by
    rw [hpsiF, integral_prod _ hF_int, show (∫ x : ℝ, ∫ y : ℝ, F (x, y)) = ∫ x : ℝ, ∫ y : ℝ,
        (if y ^ 2 + x ^ 2 ≤ 1 then (1 - y ^ 2 - x ^ 2) ^ 4 else 0) *
          Real.cos (2 * Real.pi * (y * z 1 + x * z 0)) by
      congr 1; ext x; congr 1; ext y; dsimp [F]
      rw [show x ^ 2 + y ^ 2 = y ^ 2 + x ^ 2 by ring]; split_ifs <;> ring_nf]
    exact iter_integral_fourth_bound (z 1) (z 0)
  have hnorm4 : ‖z‖ ^ 4 ≤ 2 * (|z 0| ^ 4 + |z 1| ^ 4) := by
    have hsq : ‖z‖ ^ 2 = |z 0| ^ 2 + |z 1| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|z 0| ^ 2 - |z 1| ^ 2)]
  calc |psi2 z| * (1 + ‖z‖) ^ 4
      ≤ |psi2 z| * (8 * (1 + 2 * (|z 0| ^ 4 + |z 1| ^ 4))) := by
        gcongr; linarith [one_add_pow_four_le ‖z‖]
    _ = 8 * |psi2 z| + 16 * (|z 0| ^ 4 * |psi2 z|) + 16 * (|z 1| ^ 4 * |psi2 z|) := by ring
    _ ≤ 8 * M₀ + 1 + 32 * (13056 / (2 * Real.pi) ^ 4) := by linarith

private lemma continuous_psi2 : Continuous psi2 :=
  continuous_of_fourierInv psiHat2_integrable psi2_eq_fourierInv

/-- Integrability of `psi2` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_psi2 : Integrable psi2 := by
  obtain ⟨C₂, _, hle⟩ := abs_psi2_le
  exact integrable_of_poly_decay (E := EuclideanSpace ℝ (Fin 2)) C₂ (k := 4)
    (by simp; norm_num) continuous_psi2 hle

/-- Unit integral of `psi2` on `EuclideanSpace ℝ (Fin 2)` via Fourier inversion at `0`. -/
theorem integral_psi2 : ∫ z : EuclideanSpace ℝ (Fin 2), psi2 z = 1 :=
  integral_of_even_fourierInv psiHat2_continuous psiHat2_integrable psiHat2_even
    psiHat2_zero integrable_psi2 psi2_eq_fourierInv

/-- Integrability of `‖z‖^p * |psi2 z|` on `EuclideanSpace ℝ (Fin 2)` for `0 ≤ p ≤ 1`. -/
theorem integrable_rpow_norm_mul_abs_psi2 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ p * |psi2 z|) := by
  obtain ⟨C₂, _, hle⟩ := abs_psi2_le
  exact integrable_rpow_norm_of_quartic (E := EuclideanSpace ℝ (Fin 2)) (C := C₂) (q := 1)
    (by decide) hp0 (by exact_mod_cast hp1) (by simp; norm_num) continuous_psi2 hle

/-! ### 3. Exponential-Accuracy Periodic Trapezoidal Rule -/

private lemma norm_exp_sub_sum_le (w : ℂ) (M : ℕ) :
    ‖Complex.exp w - ∑ n ∈ Finset.range M, w ^ n / (n.factorial : ℂ)‖ ≤
      ‖w‖ ^ M / (M.factorial : ℝ) * Real.exp ‖w‖ := by
  have hsum : HasSum (fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) w
  have htail := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ w ^ n / (n.factorial : ℂ)) M).mpr hsum
  have hdom : HasSum (fun k : ℕ ↦ ‖w‖ ^ M / (M.factorial : ℝ) * (‖w‖ ^ k / (k.factorial : ℝ)))
      (‖w‖ ^ M / (M.factorial : ℝ) * Real.exp ‖w‖) :=
    HasSum.mul_left _ (by rw [Real.exp_eq_exp_ℝ]; simpa [div_eq_inv_mul, smul_eq_mul] using
      NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖w‖)
  have hpt : ∀ k : ℕ, ‖w ^ (k + M) / ((k + M).factorial : ℂ)‖ ≤
      ‖w‖ ^ M / (M.factorial : ℝ) * (‖w‖ ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [norm_div, norm_pow, Complex.norm_natCast, pow_add, mul_comm (‖w‖ ^ k)]
    have hfac : (M.factorial : ℝ) * (k.factorial : ℝ) ≤ ((k + M).factorial : ℝ) := by
      exact_mod_cast (mul_comm k.factorial M.factorial ▸ Nat.le_of_dvd (Nat.factorial_pos _)
        (Nat.factorial_mul_factorial_dvd_factorial_add k M))
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans_eq (by ring)
  have hns := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hdom.summable
  rw [← htail.tsum_eq, ← hdom.tsum_eq]
  exact (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hpt hdom.summable)

private lemma intervalIntegral_finset_sum_zero_two_pi {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : ∫ x in (0 : ℝ)..(2 * Real.pi), (∑ i ∈ s, f i x) =
      ∑ i ∈ s, ∫ x in (0 : ℝ)..(2 * Real.pi), f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : ∀ j ∈ s, Continuous (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add ((hf i (Finset.mem_insert_self i s)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦ ∑ j ∈ s, f j x).intervalIntegrable _ _), ih hc]

private lemma avg_integral_exp_int (k : ℤ) (a : ℝ) : (2 * Real.pi : ℂ)⁻¹ *
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * ((θ : ℂ) - a))) =
    if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    push_cast; field_simp [show (2 * Real.pi : ℂ) ≠ 0 by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne']
  · simp_rw [show ∀ θ : ℝ, Complex.exp (Complex.I * (k : ℂ) * ((θ : ℂ) - a)) =
        Complex.exp (-(Complex.I * (k : ℂ) * a)) * Complex.exp ((Complex.I * (k : ℂ)) * θ)
        from fun θ ↦ by rw [← Complex.exp_add]; congr 1; ring]
    rw [intervalIntegral.integral_const_mul,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk))]
    push_cast; rw [show Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi : ℂ)) = 1 by
      rw [show Complex.I * (k : ℂ) * (2 * Real.pi : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I)
        by ring, Complex.exp_int_mul_two_pi_mul_I]]; simp

private lemma avg_sum_exp_int {M : ℕ} (hM : 1 ≤ M) {k : ℤ} (hk1 : -(M : ℤ) < k) (hk2 : k < M)
    (a : ℝ) : (M : ℂ)⁻¹ * ∑ j : Fin M,
      Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi * (j : ℂ) / M - a)) =
    if k = 0 then 1 else 0 := by
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  split_ifs with hk
  · subst hk; simp [hM0]
  · set ζ : ℂ := Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi / M))
    simp_rw [show ∀ j : Fin M, Complex.exp (Complex.I * (k : ℂ) *
        (2 * Real.pi * (j : ℂ) / M - a)) = Complex.exp (-(Complex.I * (k : ℂ) * a)) * ζ ^ (j : ℕ)
      from fun j ↦ by rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring,
        ← Finset.mul_sum]
    have hζ_ne : ζ ≠ 1 := by
      intro heq; obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp heq
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero
        (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne') Complex.I_ne_zero
      have hkmZ : k = m * (M : ℤ) := by
        exact_mod_cast (div_eq_iff hM0).mp (mul_right_cancel₀ h2piI
          ((show (k : ℂ) / M * (2 * Real.pi * Complex.I) =
            Complex.I * (k : ℂ) * (2 * Real.pi / M) by ring).trans hm))
      have hm0 : m ≠ 0 := by rintro rfl; simp only [zero_mul] at hkmZ; exact hk hkmZ
      rcases lt_or_gt_of_ne hm0 with hlt | hgt <;> nlinarith
    have hζM : ζ ^ M = 1 := by
      rw [← Complex.exp_nat_mul, show (M : ℂ) * (Complex.I * (k : ℂ) * (2 * Real.pi / M)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hM0], Complex.exp_int_mul_two_pi_mul_I]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j) M, geom_sum_eq hζ_ne, hζM]; simp

private lemma trapezoid_cos_pow_exact {M n : ℕ} (hM : 1 ≤ M) (hn : n < M) (a : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ((Real.cos (θ - a) : ℂ) ^ n)) =
    (M : ℂ)⁻¹ * ∑ j : Fin M, ((Real.cos (2 * Real.pi * (j : ℝ) / M - a) : ℂ) ^ n) := by
  simp_rw [show ∀ θ : ℝ, ((Real.cos (θ - a) : ℂ) ^ n) =
      (2 : ℂ)⁻¹ ^ n * ∑ r ∈ Finset.range (n + 1), (n.choose r : ℂ) *
        Complex.exp (Complex.I * (((2 * (r : ℤ) - (n : ℤ)) : ℤ) : ℂ) * ((θ : ℂ) - a)) from
    fun θ ↦ by
      rw [show (Real.cos (θ - a) : ℂ) = (2 : ℂ)⁻¹ * (Complex.exp (Complex.I * ((θ : ℂ) - a)) +
          Complex.exp (-(Complex.I * ((θ : ℂ) - a)))) by
        rw [Complex.ofReal_cos, Complex.ofReal_sub, Complex.cos]; ring_nf, mul_pow, add_pow]
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
        mul_comm _ (n.choose r : ℂ)]
      congr 2; push_cast [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]; ring]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_finset_sum_zero_two_pi _ _ fun r _ ↦ by fun_prop]
  simp_rw [intervalIntegral.integral_const_mul]; rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]; rw [mul_left_comm (2 * Real.pi : ℂ)⁻¹, mul_left_comm (M : ℂ)⁻¹]
  congr 1; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  set k : ℤ := 2 * (r : ℤ) - (n : ℤ)
  rw [mul_left_comm (2 * Real.pi : ℂ)⁻¹, mul_left_comm (M : ℂ)⁻¹]; congr 1
  rw [avg_integral_exp_int k a, ← avg_sum_exp_int hM (by omega : -(M : ℤ) < k) (by omega : k < M) a]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl

/-- Exponential-accuracy periodic trapezoidal quadrature error for `θ ↦ exp (i z cos (θ - a))`
on `[0, 2π]`. -/
theorem trapezoid_exp_cos_error {M : ℕ} (hM : 1 ≤ M) (z a : ℝ) :
    ‖(2 * Real.pi : ℂ)⁻¹ *
        (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * z * Real.cos (θ - a))) -
      (M : ℂ)⁻¹ *
        ∑ j : Fin M, Complex.exp (Complex.I * z * Real.cos (2 * Real.pi * j / M - a))‖ ≤
    2 * (|z| ^ M / (M.factorial : ℝ)) * Real.exp |z| := by
  let f : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * z * Real.cos (θ - a))
  let S : ℝ → ℂ := fun θ ↦
    ∑ n ∈ Finset.range M, (Complex.I * z * Real.cos (θ - a)) ^ n / (n.factorial : ℂ)
  let B : ℝ := |z| ^ M / (M.factorial : ℝ) * Real.exp |z|
  have hpt : ∀ θ : ℝ, ‖f θ - S θ‖ ≤ B := fun θ ↦ by
    have hw : ‖Complex.I * (z : ℂ) * (Real.cos (θ - a) : ℂ)‖ ≤ |z| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    exact (norm_exp_sub_sum_le _ M).trans (by dsimp [B]; gcongr)
  have hexact : (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), S θ) =
      (M : ℂ)⁻¹ * ∑ j : Fin M, S (2 * Real.pi * (j : ℝ) / M) := by
    dsimp [S]
    simp_rw [show ∀ θ : ℝ, ∑ n ∈ Finset.range M,
        (Complex.I * (z : ℂ) * (Real.cos (θ - a) : ℂ)) ^ n / (n.factorial : ℂ) =
      ∑ n ∈ Finset.range M, ((Complex.I * (z : ℂ)) ^ n / (n.factorial : ℂ)) *
        ((Real.cos (θ - a) : ℂ) ^ n) from fun θ ↦
      Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow, mul_div_right_comm]]
    rw [intervalIntegral_finset_sum_zero_two_pi _ _ fun n _ ↦ by fun_prop]
    simp_rw [intervalIntegral.integral_const_mul]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [mul_left_comm (2 * Real.pi : ℂ)⁻¹, mul_left_comm (M : ℂ)⁻¹]; congr 1
    exact trapezoid_cos_pow_exact hM (Finset.mem_range.mp hn) a
  have hI : ‖(2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) -
      (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), S θ)‖ ≤ B := by
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous f).intervalIntegrable _ _)
      ((by fun_prop : Continuous S).intervalIntegrable _ _), norm_mul, norm_inv,
      show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := B) (f := fun θ ↦ f θ - S θ) (fun θ _ ↦ hpt θ)
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hnorm
    exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq
      (by field_simp [(by positivity : (0 : ℝ) < 2 * Real.pi).ne'])
  have hT : ‖(M : ℂ)⁻¹ * (∑ j : Fin M, f (2 * Real.pi * (j : ℝ) / M)) -
      (M : ℂ)⁻¹ * (∑ j : Fin M, S (2 * Real.pi * (j : ℝ) / M))‖ ≤ B := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have hsn : ‖∑ j : Fin M, (f (2 * Real.pi * (j : ℝ) / M) - S (2 * Real.pi * (j : ℝ) / M))‖ ≤
        (M : ℝ) * B := (norm_sum_le _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hpt _).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsn (by positivity)).trans_eq
      (by field_simp [(Nat.cast_ne_zero.mpr (by omega) : (M : ℝ) ≠ 0)])
  have hdiff : (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) -
      (M : ℂ)⁻¹ * ∑ j : Fin M, f (2 * Real.pi * (j : ℝ) / M) =
      ((2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) -
        (2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), S θ)) -
      ((M : ℂ)⁻¹ * ∑ j : Fin M, f (2 * Real.pi * (j : ℝ) / M) -
        (M : ℂ)⁻¹ * ∑ j : Fin M, S (2 * Real.pi * (j : ℝ) / M)) := by rw [hexact]; ring
  change ‖(2 * Real.pi : ℂ)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) -
    (M : ℂ)⁻¹ * ∑ j : Fin M, f (2 * Real.pi * (j : ℝ) / M)‖ ≤ _
  rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith [add_le_add hI hT])

/-- Geometric decay corollary for the periodic trapezoidal quadrature error when
`4 * e * |z| ≤ M`. -/
theorem trapezoid_exp_cos_error_le {M : ℕ} (hM : 1 ≤ M) {z : ℝ}
    (hMz : 4 * Real.exp 1 * |z| ≤ (M : ℝ)) :
    2 * (|z| ^ M / (M.factorial : ℝ)) * Real.exp |z| ≤ 2 * (1 / 2 : ℝ) ^ M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv_fac : ((M.factorial : ℝ))⁻¹ ≤ (Real.exp 1 / (M : ℝ)) ^ M := by
    rw [div_pow, le_div_iff₀ (pow_pos hMpos M), ← div_eq_inv_mul]
    exact (Real.pow_div_factorial_le_exp (x := (M : ℝ)) (Nat.cast_nonneg M) M).trans_eq
      (by rw [← Real.exp_nat_mul, mul_one])
  have hz_ratio : |z| * (Real.exp 1 / (M : ℝ)) ≤ 1 / 4 := by
    rw [show |z| * (Real.exp 1 / (M : ℝ)) = Real.exp 1 * |z| / (M : ℝ) by ring,
      div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 4)]; linarith
  have he1 : (1 : ℝ) ≤ Real.exp 1 := by simp
  have hexp_q : Real.exp (1 / 4 : ℝ) ≤ 2 := by
    have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg (Real.exp (1 / 4 : ℝ)),
      sq_nonneg ((Real.exp (1 / 4 : ℝ)) ^ 2 - 4)]
  have hexp_z : Real.exp |z| ≤ 2 ^ M :=
    (Real.exp_le_exp.mpr (by nlinarith [abs_nonneg z])).trans
      ((show Real.exp ((M : ℝ) / 4) = (Real.exp (1 / 4 : ℝ)) ^ M by
        rw [← Real.exp_nat_mul]; ring_nf).le.trans (pow_le_pow_left₀ (Real.exp_pos _).le hexp_q M))
  have hmain : |z| ^ M / (M.factorial : ℝ) * Real.exp |z| ≤ (1 / 2 : ℝ) ^ M := by
    calc |z| ^ M / (M.factorial : ℝ) * Real.exp |z|
        = |z| ^ M * ((M.factorial : ℝ))⁻¹ * Real.exp |z| := by ring
      _ ≤ |z| ^ M * (Real.exp 1 / (M : ℝ)) ^ M * 2 ^ M := by gcongr
      _ = (|z| * (Real.exp 1 / (M : ℝ))) ^ M * 2 ^ M := by rw [mul_pow]
      _ ≤ (1 / 4 : ℝ) ^ M * 2 ^ M := by gcongr
      _ = (1 / 2 : ℝ) ^ M := by rw [← mul_pow]; norm_num
  linarith

end Papers.arxiv_2608_25743
