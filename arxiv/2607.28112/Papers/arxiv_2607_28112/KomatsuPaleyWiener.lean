module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.LogConvexMinorant
public import Papers.arxiv_2607_28112.UltraTestSpaces
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion
public import TauCeti.Analysis.Fourier.Decay

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Komatsu Lemmas 3.3 and 3.4: Associated-Weight Derivation Bounds and Paley–Wiener Estimates

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Komatsu Lemma 3.4 (`\eqref{mixeddcassofct}`, `\eqref{mixeddcassofctcombine}`): preservation of
  `IsWeightSeq1D` under `(N, N¹)_{dc}`, the associated-weight shift inequality
  `ω_{N¹}(t) + log t ≤ ω_N(D₁ t) + D₂`, the iterated two-step bound with `2 log t`, and the
  integrable `L¹` decay corollary `exp_assocFun1D_sub_le_inv_one_add_sq`.
- Paley–Wiener-type result `Lemma \ref{Komatsulemma33}` on `Fin d → ℝ` and `Fin d → ℂ`:
  holomorphicity and exponential decay of `fourierLaplace`, inverse Fourier regularity in the
  global ultradifferentiable class `ℬ_{M,h}(ℝ^d)` (`IsGlobalUltraBound`), derivative
  intertwining `partialDerivVec_invFourierPhys`, and Fourier inversion.
- One-dimensional `ℝ` specializations (`fourierLaplace1D`, `invFourier1D`) for spatial variables.

## Main declarations

- `isWeightSeq1D_of_hasMixedDerivClosed1D`, `assocFun1D_add_log_le_of_hasMixedDerivClosed1D`,
  `assocFun1D_add_two_mul_log_le_of_two_dc`, `exp_assocFun1D_sub_le_inv_one_add_sq`.
- `cplxEuclidNorm`, `fourierLaplace`, `supportFun`, `invFourierPhys`.
- `differentiable_fourierLaplace`, `norm_fourierLaplace_le`, `norm_fourierLaplace_ofReal_le`,
  `norm_fourierLaplace_testFun_le`.
- `partialDerivVec_invFourierPhys`, `invFourierPhys_mem_globalUltraBound`,
  `fourierLaplace_ofReal_eq_fourier`, `invFourierPhys_fourierLaplace_eq`.
- `fourierLaplace1D`, `invFourier1D`, `fourierLaplace1D_eq_fourierLaplace`,
  `invFourier1D_eq_invFourierPhys`, `norm_fourierLaplace1D_ofReal_le`,
  `invFourier1D_fourierLaplace1D_eq`, `iteratedDeriv_invFourier1D`,
  `norm_iteratedDeriv_invFourier1D_le`, `isGlobalUltraBound_invFourier1D`,
  `isGlobalUltraBound1D_of_invFourier1D`, `hasDerivAt_invFourier1D`.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 4.2 (`\label{PWtheoremsection}`,
  `Lemma \ref{Komatsulemma33}`) and Section 4.3 (`\eqref{mixeddcassofct}`,
  `\eqref{mixeddcassofctcombine}`).
- Errata: None.
-/

public section
namespace Papers.arxiv_2607_28112

open Complex Filter Finset MeasureTheory MultiIndex Real Set TopologicalSpace
open scoped ContDiff FourierTransform RealInnerProductSpace Topology

/-! ### Komatsu Lemma 3.4: Associated-Weight Bounds under Derivation Closedness -/

section KomatsuLemma34

/-- One-dimensional mixed derivation closedness `(N, N1)_{dc}` transfers `IsWeightSeq1D`
from `N` to `N1`. -/
theorem isWeightSeq1D_of_hasMixedDerivClosed1D {N N1 : ℕ → ℝ} (hN : IsWeightSeq1D N)
    (hN1 : IsPosSeq1D N1) (hdc : HasMixedDerivClosed1D N N1) : IsWeightSeq1D N1 := by
  rw [isWeightSeq1D_iff] at hN ⊢; rw [isPosSeq1D_iff] at hN1
  refine ⟨isPosSeq1D_iff.mpr hN1, tendsto_atTop_atTop.mpr fun B ↦ ?_⟩
  rcases hasMixedDerivClosed1D_iff.mp hdc with ⟨C, hC, hbd⟩
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let M : ℝ := max 1 (C ^ 2 * max B 0)
  have hM1 : 1 ≤ M := le_max_left _ _
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hN.2 M
  refine ⟨max K 1, fun p hp ↦ ?_⟩
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (le_trans (le_max_right K 1) hp)
  have hq : M ≤ (N (p + 1)) ^ (((p + 1 : ℕ) : ℝ)⁻¹) := by
    simpa [Nat.cast_add, Nat.cast_one] using hK (p + 1) (by omega)
  have hNpos : 0 < N (p + 1) := isPosSeq1D_iff.mp hN.1 (p + 1)
  have hNpow : M ^ (p + 1) ≤ N (p + 1) := by
    have hr := pow_le_pow_left₀ (by positivity) hq (p + 1)
    rwa [← Real.rpow_natCast (N (p + 1) ^ _), ← Real.rpow_mul hNpos.le,
      inv_mul_cancel₀ (by positivity), Real.rpow_one] at hr
  have hB0 : (max B 0) ^ p ≤ N1 p := by
    have h1 : C ^ (p + 1) * (max B 0) ^ p ≤ C ^ (p + 1) * N1 p := calc
      C ^ (p + 1) * (max B 0) ^ p ≤ C ^ (2 * p) * (max B 0) ^ p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC (by omega)) (by positivity)
      _ = (C ^ 2 * max B 0) ^ p := by rw [pow_mul, mul_pow]
      _ ≤ M ^ p := pow_le_pow_left₀ (by positivity) (le_max_right _ _) p
      _ ≤ M ^ (p + 1) := pow_le_pow_right₀ hM1 (Nat.le_succ p)
      _ ≤ N (p + 1) := hNpow
      _ ≤ C ^ (p + 1) * N1 p := hbd p
    exact le_of_mul_le_mul_left h1 (pow_pos hC0 _)
  have hr := Real.rpow_le_rpow (by positivity) hB0 (inv_nonneg.mpr hp0.le)
  rw [← Real.rpow_natCast (max B 0), ← Real.rpow_mul (le_max_right B 0),
    mul_inv_cancel₀ hp0.ne', Real.rpow_one] at hr
  exact (le_max_left B 0).trans hr

/-- Komatsu Lemma 3.4 (`\eqref{mixeddcassofct}`): `(N, N1)_{dc}` yields
`assocFun1D N1 t + log t ≤ assocFun1D N (D₁ * t) + D₂` for all `t > 0`. -/
theorem assocFun1D_add_log_le_of_hasMixedDerivClosed1D {N N1 : ℕ → ℝ} (hN : IsWeightSeq1D N)
    (hN1 : IsPosSeq1D N1) (hdc : HasMixedDerivClosed1D N N1) :
    ∃ D₁ ≥ (1 : ℝ), ∃ D₂ > (0 : ℝ), ∀ t > (0 : ℝ),
      assocFun1D N1 t + Real.log t ≤ assocFun1D N (D₁ * t) + D₂ := by
  have hN1w := isWeightSeq1D_of_hasMixedDerivClosed1D hN hN1 hdc
  have hNp := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hN).1
  have hN1p := isPosSeq1D_iff.mp hN1
  rcases hasMixedDerivClosed1D_iff.mp hdc with ⟨C, hC, hbd⟩
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  refine ⟨C, hC, max 1 (Real.log (N1 0 / N 0)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun t ht ↦ ?_⟩
  have hle : assocFun1D N1 t ≤
      assocFun1D N (C * t) + max 1 (Real.log (N1 0 / N 0)) - Real.log t := by
    rw [assocFun1D_eq_sSup hN1w ht.ne']
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have hNp0 := hNp 0
    have hterm : N1 0 * |t| ^ p / N1 p ≤
        (N1 0 / N 0) * (N 0 * |C * t| ^ (p + 1) / N (p + 1)) / t := by
      rw [abs_of_pos ht, abs_of_pos (mul_pos hC0 ht), mul_pow, le_div_iff₀ ht,
        div_mul_eq_mul_div, div_le_iff₀ (hN1p p)]
      have hratio : N1 0 * t ^ p * t = (N1 0 / N 0) * (N 0 * (t ^ p * t)) := by
        field_simp [hNp0.ne']
      rw [hratio, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (div_pos (hN1p 0) hNp0).le
      rw [div_mul_eq_mul_div, le_div_iff₀ (hNp (p + 1))]
      calc N 0 * (t ^ p * t) * N (p + 1)
          ≤ N 0 * (t ^ p * t) * (C ^ (p + 1) * N1 p) :=
            mul_le_mul_of_nonneg_left (hbd p) (by positivity)
        _ = N 0 * (C ^ (p + 1) * t ^ (p + 1)) * N1 p := by rw [pow_succ]; ring
    have hpos1 : 0 < N1 0 / N 0 := div_pos (hN1p 0) hNp0
    have hpos2 : 0 < N 0 * |C * t| ^ (p + 1) / N (p + 1) :=
      div_pos (mul_pos hNp0 (pow_pos (abs_pos.mpr (mul_pos hC0 ht).ne') _)) (hNp (p + 1))
    have hlog := Real.log_le_log
      (div_pos (mul_pos (hN1p 0) (pow_pos (abs_pos.mpr ht.ne') p)) (hN1p p)) hterm
    rw [Real.log_div (mul_pos hpos1 hpos2).ne' ht.ne', Real.log_mul hpos1.ne' hpos2.ne'] at hlog
    linarith [le_assocFun1D hN (mul_pos hC0 ht).ne' (p + 1),
      le_max_right (1 : ℝ) (Real.log (N1 0 / N 0))]
  linarith

/-- Two-step iteration of Komatsu Lemma 3.4 (`\eqref{mixeddcassofctcombine}`):
`(N, N1)_{dc}` and `(N1, L)_{dc}` give `assocFun1D L t + 2 * log t ≤ assocFun1D N (D₁ * t) + D₂`
for all `t > 0`. -/
theorem assocFun1D_add_two_mul_log_le_of_two_dc {N N1 L : ℕ → ℝ} (hN : IsWeightSeq1D N)
    (hN1 : IsPosSeq1D N1) (hL : IsPosSeq1D L)
    (hdc1 : HasMixedDerivClosed1D N N1) (hdc2 : HasMixedDerivClosed1D N1 L) :
    ∃ D₁ ≥ (1 : ℝ), ∃ D₂ > (0 : ℝ), ∀ t > (0 : ℝ),
      assocFun1D L t + 2 * Real.log t ≤ assocFun1D N (D₁ * t) + D₂ := by
  have hN1w := isWeightSeq1D_of_hasMixedDerivClosed1D hN hN1 hdc1
  obtain ⟨A₁, hA₁, A₂, hA₂, h1⟩ := assocFun1D_add_log_le_of_hasMixedDerivClosed1D hN hN1 hdc1
  obtain ⟨B₁, hB₁, B₂, hB₂, h2⟩ := assocFun1D_add_log_le_of_hasMixedDerivClosed1D hN1w hL hdc2
  have hB1p : 0 < B₁ := lt_of_lt_of_le zero_lt_one hB₁
  refine ⟨A₁ * B₁, by nlinarith, A₂ + B₂, add_pos hA₂ hB₂, fun t ht ↦ ?_⟩
  have h1' := h1 (B₁ * t) (mul_pos hB1p ht)
  rw [Real.log_mul hB1p.ne' ht.ne', show A₁ * (B₁ * t) = A₁ * B₁ * t by ring] at h1'
  linarith [h2 t ht, Real.log_nonneg hB₁]

/-- Ready-to-use `L¹` decay corollary of Komatsu Lemma 3.4 covering all `ξ : ℝ` including `0`. -/
theorem exp_assocFun1D_sub_le_inv_one_add_sq {N N1 L : ℕ → ℝ} (hN : IsWeightSeq1D N)
    (hN1 : IsPosSeq1D N1) (hL : IsPosSeq1D L) (hdc1 : HasMixedDerivClosed1D N N1)
    (hdc2 : HasMixedDerivClosed1D N1 L) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ξ : ℝ,
      Real.exp (assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|)) ≤ C * (1 + ξ ^ 2)⁻¹ := by
  have hLw := isWeightSeq1D_of_hasMixedDerivClosed1D
    (isWeightSeq1D_of_hasMixedDerivClosed1D hN hN1 hdc1) hL hdc2
  obtain ⟨D₁, hD₁, D₂, _, h2⟩ := assocFun1D_add_two_mul_log_le_of_two_dc hN hN1 hL hdc1 hdc2
  have hD₁pos : 0 < D₁ := lt_of_lt_of_le zero_lt_one hD₁
  let h : ℝ := D₁ / c₁
  have hh : 0 < h := div_pos hD₁pos hc₁
  let C : ℝ := max (2 * Real.exp (assocFun1D L (1 / h))) (2 * Real.exp D₂ * h ^ 2)
  refine ⟨h, hh, C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun ξ ↦ ?_⟩
  by_cases hξ : |ξ| ≤ 1
  · have hωL : assocFun1D L (|ξ| / h) ≤ assocFun1D L (1 / h) :=
      assocFun1D_monoOn_Ici hLw (div_nonneg (abs_nonneg ξ) hh.le)
        (div_nonneg zero_le_one hh.le) (div_le_div_of_nonneg_right hξ hh.le)
    have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
    have hsq : (1 : ℝ) ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    calc Real.exp (assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|))
        ≤ Real.exp (assocFun1D L (1 / h)) :=
          Real.exp_le_exp.mpr (by linarith [assocFun1D_nonneg N (c₁ * |ξ|)])
      _ ≤ Real.exp (assocFun1D L (1 / h)) * (2 * (1 + ξ ^ 2)⁻¹) :=
          le_mul_of_one_le_right (Real.exp_pos _).le hsq
      _ = (2 * Real.exp (assocFun1D L (1 / h))) * (1 + ξ ^ 2)⁻¹ := by ring
      _ ≤ C * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (by positivity))
  · push Not at hξ
    have htpos : 0 < |ξ| / h := div_pos (lt_trans zero_lt_one hξ) hh
    have hbound := h2 (|ξ| / h) htpos
    rw [show D₁ * (|ξ| / h) = c₁ * |ξ| by
      dsimp only [h]; field_simp [hc₁.ne', hD₁pos.ne']] at hbound
    have hexp : Real.exp (assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|)) ≤
        Real.exp D₂ * h ^ 2 * (ξ ^ 2)⁻¹ := by
      refine (Real.exp_le_exp.mpr (show assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|) ≤
        D₂ - 2 * Real.log (|ξ| / h) by linarith)).trans_eq ?_
      rw [Real.exp_sub, show (2 : ℝ) * Real.log (|ξ| / h) = Real.log ((|ξ| / h) ^ 2) by
        rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos htpos 2), div_pow, sq_abs,
        div_eq_mul_inv, inv_div, div_eq_mul_inv]
      ring
    have hsq : (ξ ^ 2)⁻¹ ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
      have hξ2 : 1 < ξ ^ 2 := by nlinarith [sq_abs ξ]
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 + ξ ^ 2)
        (by linarith : 1 + ξ ^ 2 ≤ 2 * ξ ^ 2)
      calc (ξ ^ 2)⁻¹ = 2 * (2 * ξ ^ 2)⁻¹ := by field_simp [show ξ ^ 2 ≠ 0 by linarith]
        _ ≤ 2 * (1 + ξ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv zero_le_two
    calc Real.exp (assocFun1D L (|ξ| / h) - assocFun1D N (c₁ * |ξ|))
        ≤ Real.exp D₂ * h ^ 2 * (ξ ^ 2)⁻¹ := hexp
      _ ≤ Real.exp D₂ * h ^ 2 * (2 * (1 + ξ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * Real.exp D₂ * h ^ 2) * (1 + ξ ^ 2)⁻¹ := by ring
      _ ≤ C * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (by positivity))

end KomatsuLemma34

/-! ### Paley–Wiener Definitions and `Lemma \ref{Komatsulemma33}` -/

section PaleyWienerDefs

/-- Complex Euclidean norm `|ζ| := sqrt (∑ j, ‖ζ j‖^2)` on `Fin d → ℂ`. -/
noncomputable def cplxEuclidNorm {d : ℕ} (ζ : Fin d → ℂ) : ℝ :=
  Real.sqrt (∑ j : Fin d, ‖ζ j‖ ^ 2)

theorem cplxEuclidNorm_def {d : ℕ} (ζ : Fin d → ℂ) :
    cplxEuclidNorm ζ = Real.sqrt (∑ j : Fin d, ‖ζ j‖ ^ 2) := by rfl

theorem cplxEuclidNorm_nonneg {d : ℕ} (ζ : Fin d → ℂ) : 0 ≤ cplxEuclidNorm ζ :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem cplxEuclidNorm_zero {d : ℕ} :
    cplxEuclidNorm (0 : Fin d → ℂ) = 0 := by simp [cplxEuclidNorm]

theorem cplxEuclidNorm_ofReal {d : ℕ} (ξ : Fin d → ℝ) :
    cplxEuclidNorm (fun j ↦ (ξ j : ℂ)) = euclidNorm ξ := by
  rw [cplxEuclidNorm_def, euclidNorm_def]; simp [Complex.norm_real]

/-- Fourier–Laplace transform `∫ x, exp (-i ∑ j, x_j ζ_j) f(x) dx` on `Fin d → ℂ`. -/
noncomputable def fourierLaplace {d : ℕ} (f : (Fin d → ℝ) → ℂ) (ζ : Fin d → ℂ) : ℂ :=
  ∫ x : Fin d → ℝ, Complex.exp (-Complex.I * ∑ j : Fin d, (x j : ℂ) * ζ j) * f x

theorem fourierLaplace_def {d : ℕ} (f : (Fin d → ℝ) → ℂ) (ζ : Fin d → ℂ) :
    fourierLaplace f ζ =
      ∫ x : Fin d → ℝ, Complex.exp (-Complex.I * ∑ j : Fin d, (x j : ℂ) * ζ j) * f x := by rfl

/-- Support function `H_K(ζ) := sup_{x ∈ K} ∑ j, x_j Im(ζ_j)` of `K ⊆ Fin d → ℝ`. -/
noncomputable def supportFun {d : ℕ} (K : Set (Fin d → ℝ)) (ζ : Fin d → ℂ) : ℝ :=
  sSup ((fun x : Fin d → ℝ ↦ ∑ j : Fin d, x j * (ζ j).im) '' K)

theorem supportFun_def {d : ℕ} (K : Set (Fin d → ℝ)) (ζ : Fin d → ℂ) :
    supportFun K ζ = sSup ((fun x : Fin d → ℝ ↦ ∑ j : Fin d, x j * (ζ j).im) '' K) := by rfl

theorem supportFun_ofReal {d : ℕ} (K : Set (Fin d → ℝ)) (ξ : Fin d → ℝ) :
    supportFun K (fun j ↦ (ξ j : ℂ)) = 0 := by
  rw [supportFun_def]
  by_cases hK : K.Nonempty
  · have himg : ((fun x : Fin d → ℝ ↦ ∑ j : Fin d, x j * ((ξ j : ℂ)).im) '' K) = {0} := by
      ext r; simp only [Complex.ofReal_im, mul_zero, Finset.sum_const_zero, Set.mem_image,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hr ↦ ⟨hK.some, hK.some_mem, hr.symm⟩⟩
    rw [himg, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hK, Set.image_empty, Real.sSup_empty]

/-- Physics-normalized inverse Fourier transform `(2π)^{-d} ∫ ξ, exp (i ∑ j, ξ_j x_j) g(ξ) dξ`. -/
noncomputable def invFourierPhys {d : ℕ} (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℤ)) : ℝ) •
    ∫ ξ : Fin d → ℝ, Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ

theorem invFourierPhys_def {d : ℕ} (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    invFourierPhys g x = ((2 * Real.pi) ^ (-(d : ℤ)) : ℝ) •
      ∫ ξ : Fin d → ℝ, Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ := by
  rfl

end PaleyWienerDefs

section PaleyWienerPartI

private lemma eqOn_partialDerivVec_zero {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsClosed K)
    {f : (Fin d → ℝ) → ℂ} (hf : EqOn f 0 Kᶜ) (α : MultiIndex d) :
    EqOn (partialDerivVec ℝ α f) 0 Kᶜ := fun x hx ↦ by
  have hev : f =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hf
  rw [partialDerivVec_congr_of_eventuallyEq hev α, partialDerivVec_zero_fun]; rfl

private lemma contDiff_partialDerivVec {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f)
    (α : MultiIndex d) : ContDiff ℝ ∞ (partialDerivVec ℝ α f) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.degree ↦ Fin d → ℝ) ℂ
    (fun k ↦ Pi.single (α.coordFun k) 1)).contDiff.comp (hf.iteratedFDeriv_right (by simp))

private lemma hasCompactSupport_of_eqOn_zero {d : ℕ} (K : Compacts (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact K.isCompact fun _ hx ↦ by
    by_contra hxK; exact hx (hf hxK)

private lemma fourierLaplace_integrable {d : ℕ} (K : Compacts (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf_cont : Continuous f) (hf_supp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ)
    (ζ : Fin d → ℂ) :
    Integrable (fun x : Fin d → ℝ ↦
      Complex.exp (-Complex.I * ∑ j : Fin d, (x j : ℂ) * ζ j) * f x) :=
  (Continuous.integrable_of_hasCompactSupport (by fun_prop))
    (hasCompactSupport_of_eqOn_zero K fun x hx ↦ by simp [hf_supp hx])

/-- `Komatsulemma33` (i), holomorphicity: `fourierLaplace f` is entire on `Fin d → ℂ`. -/
theorem differentiable_fourierLaplace {d : ℕ} (K : Compacts (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf_cont : Continuous f)
    (hf_supp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ) :
    Differentiable ℂ (fourierLaplace f) := fun ζ₀ ↦ by
  let L (x : Fin d → ℝ) : (Fin d → ℂ) →L[ℂ] ℂ :=
    (-Complex.I) • ∑ j : Fin d, (x j : ℂ) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) j
  have hL (x : Fin d → ℝ) (v : Fin d → ℂ) :
      L x v = -Complex.I * ∑ j : Fin d, (x j : ℂ) * v j := by simp [L, Finset.mul_sum]
  let F (ζ : Fin d → ℂ) (x : Fin d → ℝ) : ℂ :=
    Complex.exp (-Complex.I * ∑ j : Fin d, (x j : ℂ) * ζ j) * f x
  let F' (ζ : Fin d → ℂ) (x : Fin d → ℝ) : (Fin d → ℂ) →L[ℂ] ℂ := (F ζ x) • L x
  obtain ⟨R₀, hR₀⟩ := K.isCompact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let R : ℝ := max R₀ 0
  have hR : (K : Set (Fin d → ℝ)) ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hR0 : 0 ≤ R := le_max_right _ _
  obtain ⟨Mf, hMf⟩ := K.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  let C : ℝ := Real.exp (d * R * (‖ζ₀‖ + 1)) * max Mf 0 * (d * R)
  have hdiff (x : Fin d → ℝ) (ζ : Fin d → ℂ) : HasFDerivAt (fun ζ' ↦ F ζ' x) (F' ζ x) ζ := by
    have hl : HasFDerivAt (fun ζ' ↦ -Complex.I * ∑ j : Fin d, (x j : ℂ) * ζ' j) (L x) ζ := by
      simpa only [← funext (hL x)] using (L x).hasFDerivAt
    convert ((Complex.hasDerivAt_exp _).hasFDerivAt.comp ζ hl).mul_const (f x) using 1
    · ext ζ'; rfl
    · ext v; simp [F', F, hL]; ring
  have hF_meas : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable (F ζ) volume :=
    Filter.Eventually.of_forall fun ζ ↦ (by fun_prop : Continuous (F ζ)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' ζ₀) volume :=
    ((by fun_prop : Continuous (F ζ₀)).smul (by fun_prop : Continuous L)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂volume, ∀ ζ ∈ Metric.ball ζ₀ 1,
      ‖F' ζ x‖ ≤ (K : Set (Fin d → ℝ)).indicator (fun _ ↦ C) x := by
    refine Filter.Eventually.of_forall fun x ζ hζ ↦ ?_
    by_cases hx : x ∈ (K : Set (Fin d → ℝ))
    · rw [Set.indicator_of_mem hx]
      have hxR : ‖x‖ ≤ R := by simpa using hR hx
      have hζn : ‖ζ‖ ≤ ‖ζ₀‖ + 1 := by
        calc ‖ζ‖ = ‖(ζ - ζ₀) + ζ₀‖ := by simp
          _ ≤ ‖ζ - ζ₀‖ + ‖ζ₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖ζ₀‖ := by
              rw [← dist_eq_norm]; exact add_le_add (Metric.mem_ball.mp hζ).le le_rfl
          _ = ‖ζ₀‖ + 1 := add_comm _ _
      have hexp_re : (-Complex.I * ∑ j : Fin d, (x j : ℂ) * ζ j).re ≤ d * R * (‖ζ₀‖ + 1) := by
        calc (-Complex.I * ∑ j : Fin d, (x j : ℂ) * ζ j).re
            ≤ ‖-Complex.I * ∑ j : Fin d, (x j : ℂ) * ζ j‖ := Complex.re_le_norm _
          _ = ‖∑ j : Fin d, (x j : ℂ) * ζ j‖ := by simp
          _ ≤ ∑ j : Fin d, ‖(x j : ℂ) * ζ j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin d, R * (‖ζ₀‖ + 1) := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul ((Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j).trans hxR)
                ((norm_le_pi_norm ζ j).trans hζn) (norm_nonneg _) hR0
          _ = d * R * (‖ζ₀‖ + 1) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hF_bd : ‖F ζ x‖ ≤ Real.exp (d * R * (‖ζ₀‖ + 1)) * max Mf 0 := by
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul (Real.exp_le_exp.mpr hexp_re) ((hMf x hx).trans (le_max_left _ _))
          (norm_nonneg _) (Real.exp_pos _).le
      have hL_bd : ‖L x‖ ≤ d * R := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        rw [hL]
        calc ‖-Complex.I * ∑ j : Fin d, (x j : ℂ) * v j‖
            = ‖∑ j : Fin d, (x j : ℂ) * v j‖ := by simp
          _ ≤ ∑ j : Fin d, ‖(x j : ℂ) * v j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin d, R * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul ((Real.norm_eq_abs (x j) ▸ norm_le_pi_norm x j).trans hxR)
                (norm_le_pi_norm v j) (norm_nonneg _) hR0
          _ = d * R * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [norm_smul]
      exact (mul_le_mul hF_bd hL_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [Set.indicator_of_notMem hx]
      have hzero : F' ζ x = 0 := by ext v; simp [F', F, hf_supp hx]
      rw [hzero, norm_zero]
  have hbound_int : Integrable ((K : Set (Fin d → ℝ)).indicator fun _ ↦ C) volume :=
    (integrableOn_const K.isCompact.measure_lt_top.ne).integrable_indicator
      K.isCompact.measurableSet
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds ζ₀ one_pos)
    hF_meas (fourierLaplace_integrable K hf_cont hf_supp ζ₀) hF'_meas hbound hbound_int
    (Filter.Eventually.of_forall fun x ζ _ ↦ hdiff x ζ)).differentiableAt

private lemma fourierLaplace_ibp_step {d : ℕ} [NeZero d] (K : Compacts (Fin d → ℝ))
    {g : (Fin d → ℝ) → ℂ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : EqOn g 0 (K : Set (Fin d → ℝ))ᶜ)
    (j : Fin d) (ζ : Fin d → ℂ) :
    (Complex.I * ζ j) * fourierLaplace g ζ =
      fourierLaplace (fun x ↦ fderiv ℝ g x (Pi.single j 1)) ζ := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  subst hn
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  let g' : (Fin (n + 1) → ℝ) → ℂ := fun x ↦ fderiv ℝ g x (Pi.single j 1)
  have hg'_cont : Continuous g' := (hg_cd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg'_supp : EqOn g' 0 (K : Set (Fin (n + 1) → ℝ))ᶜ := fun x hx ↦ by
    have hev : g =ᶠ[𝓝 x] 0 :=
      Filter.eventually_of_mem (K.isCompact.isClosed.isOpen_compl.mem_nhds hx) hg_supp
    simp [g', hev.fderiv_eq]
  let E : (Fin (n + 1) → ℝ) → ℂ := fun x ↦
    Complex.exp (-Complex.I * ∑ k : Fin (n + 1), (x k : ℂ) * ζ k)
  let H1 : (Fin (n + 1) → ℝ) → ℂ := fun x ↦ E x * g' x
  let H2 : (Fin (n + 1) → ℝ) → ℂ := fun x ↦ E x * g x
  have hH1_comp : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ H1 (e.symm p)) (volume.prod volume) :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (fourierLaplace_integrable K hg'_cont hg'_supp ζ)
  have hH2_comp : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ H2 (e.symm p)) (volume.prod volume) :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (fourierLaplace_integrable K hg_cd.continuous hg_supp ζ)
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : Fin (n + 1) → ℝ)
  have hslice (y : Fin n → ℝ) :
      (Complex.I * ζ j) * ∫ t : ℝ, H2 (j.insertNth t y) = ∫ t : ℝ, H1 (j.insertNth t y) := by
    let u : ℝ → ℂ := fun t ↦ E (j.insertNth t y)
    let u' : ℝ → ℂ := fun t ↦ (-Complex.I * ζ j) * u t
    let v : ℝ → ℂ := fun t ↦ g (j.insertNth t y)
    let v' : ℝ → ℂ := fun t ↦ g' (j.insertNth t y)
    have hE_eq (t : ℝ) : u t = Complex.exp (-Complex.I * (t : ℂ) * ζ j +
        (-Complex.I * ∑ m : Fin n, (y m : ℂ) * ζ (j.succAbove m))) := by
      dsimp only [u, E]; congr 1
      rw [Fin.sum_univ_succAbove _ j]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]; ring
    have hu (t : ℝ) : HasDerivAt u (u' t) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * ζ j +
          (-Complex.I * ∑ m : Fin n, (y m : ℂ) * ζ (j.succAbove m))) (-Complex.I * ζ j) t := by
        simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (-Complex.I)).mul_const (ζ j)
          ).add_const (-Complex.I * ∑ m : Fin n, (y m : ℂ) * ζ (j.succAbove m))
      convert (Complex.hasDerivAt_exp _).comp t hlin using 1
      · ext s; exact hE_eq s
      · dsimp only [u']; rw [← hE_eq t]; ring
    have hv (t : ℝ) : HasDerivAt v (v' t) t := by
      have hins :
          HasDerivAt (fun s : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) s y) (Pi.single j 1) t := by
        have hd := ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ))).const_add
          (j.insertNth (α := fun _ ↦ ℝ) 0 y)
        convert hd using 1
        · ext s k; induction k using j.succAboveCases
          · simp
          · simp [j.succAbove_ne _]
        · simp
      exact (hg_cd.differentiable (by simp) (j.insertNth t y)).hasFDerivAt.comp_hasDerivAt t hins
    have hsupp_slice (φ : (Fin (n + 1) → ℝ) → ℂ) (hφ : EqOn φ 0 (K : Set _)ᶜ) :
        HasCompactSupport (fun t : ℝ ↦ φ (j.insertNth t y)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
        fun t ht ↦ by
          by_contra htR; refine ht (hφ fun hK ↦ htR ?_)
          have hjt : |t| ≤ ‖j.insertNth (α := fun _ ↦ ℝ) t y‖ := by
            simpa [Fin.insertNth_apply_same, Real.norm_eq_abs] using
              norm_le_pi_norm (j.insertNth (α := fun _ ↦ ℝ) t y) j
          exact abs_le.mp (hjt.trans (by simpa using hR hK))
    have hcont_ins : Continuous (fun t : ℝ ↦ j.insertNth (α := fun _ ↦ ℝ) t y) := by
      rw [continuous_pi_iff]; intro k
      induction k using j.succAboveCases
      · simp only [Fin.insertNth_apply_same]; exact continuous_id
      · simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
    have huv' : Integrable (u * v') :=
      ((by dsimp only [u]; fun_prop : Continuous u).mul (hg'_cont.comp hcont_ins)
        ).integrable_of_hasCompactSupport (hsupp_slice g' hg'_supp).mul_left
    have hu'v : Integrable (u' * v) :=
      ((by dsimp only [u', u]; fun_prop : Continuous u').mul (hg_cd.continuous.comp hcont_ins)
        ).integrable_of_hasCompactSupport (hsupp_slice g hg_supp).mul_left
    have huv : Integrable (u * v) :=
      ((by dsimp only [u]; fun_prop : Continuous u).mul (hg_cd.continuous.comp hcont_ins)
        ).integrable_of_hasCompactSupport (hsupp_slice g hg_supp).mul_left
    have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun t _ ↦ hu t) (fun t _ ↦ hv t) huv' hu'v huv
    dsimp only [H1, H2]
    rw [show (∫ t : ℝ, E (j.insertNth t y) * g' (j.insertNth t y)) = ∫ t : ℝ, u t * v' t from rfl,
      hibp, show (∫ t : ℝ, u' t * v t) = (-Complex.I * ζ j) * ∫ t : ℝ, u t * v t from by
        rw [← integral_const_mul]; congr 1 with t; dsimp only [u']; ring]
    ring
  rw [fourierLaplace_def, fourierLaplace_def]
  change (Complex.I * ζ j) * ∫ x, H2 x = ∫ x, H1 x
  rw [← he_mp.symm.integral_comp', ← he_mp.symm.integral_comp',
    integral_prod_symm _ hH1_comp, integral_prod_symm _ hH2_comp, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hslice)

private lemma fourierLaplace_ibp_pow {d : ℕ} [NeZero d] (K : Compacts (Fin d → ℝ))
    {f : (Fin d → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ)
    (j : Fin d) (ζ : Fin d → ℂ) (p : ℕ) :
    (Complex.I * ζ j) ^ p * fourierLaplace f ζ =
      fourierLaplace (partialDerivVec ℝ (Pi.single j p) f) ζ := by
  induction p with
  | zero =>
    simp only [pow_zero, one_mul, Pi.single_zero]; congr 1; ext x; rw [partialDerivVec_zero]
  | succ p ih =>
    have hstep := fourierLaplace_ibp_step K (contDiff_partialDerivVec hf_cd (Pi.single j p))
      (eqOn_partialDerivVec_zero K.isCompact.isClosed hf_supp (Pi.single j p)) j ζ
    have hpd : (fun x ↦ fderiv ℝ (partialDerivVec ℝ (Pi.single j p) f) x (Pi.single j 1)) =
        partialDerivVec ℝ (Pi.single j (p + 1)) f := by
      ext x
      rw [show (Pi.single j (p + 1) : MultiIndex d) = Pi.single j 1 + Pi.single j p by
        rw [← Pi.single_add, add_comm 1 p],
        partialDerivVec_single_add j _ (hf_cd.contDiffAt.of_le (by simp))]
    rw [pow_succ', mul_assoc, ih, hstep, hpd]

private lemma le_supportFun_of_mem {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {x : Fin d → ℝ} (hx : x ∈ K) (ζ : Fin d → ℂ) :
    ∑ j : Fin d, x j * (ζ j).im ≤ supportFun K ζ := by
  rw [supportFun_def]
  exact le_csSup (hK.image (by fun_prop : Continuous fun y : Fin d → ℝ ↦
    ∑ j : Fin d, y j * (ζ j).im)).bddAbove ⟨x, hx, rfl⟩

/-- `Komatsulemma33` (i), exponential decay estimate on `Fin d → ℂ`:
`|𝓕(f)(ζ)| ≤ M₀ |K| ‖f‖_{M,K,h} exp(-ω_M(|ζ| / (√d · h)) + H_K(ζ))`. -/
theorem norm_fourierLaplace_le {d : ℕ} [NeZero d] {M : ℕ → ℝ} (hw : IsWeightSeq1D M)
    {h : ℝ} (hh : 0 < h) (K : Compacts (Fin d → ℝ)) {f : (Fin d → ℝ) → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ)
    (hf_bd : HasUltraWeightBound (seqWeight M h) (K : Set (Fin d → ℝ)) f) (ζ : Fin d → ℂ) :
    ‖fourierLaplace f ζ‖ ≤
      M 0 * (MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal *
        ultraWeightNorm (seqWeight M h) (K : Set (Fin d → ℝ)) f *
        Real.exp (-assocFun1D M (cplxEuclidNorm ζ / (Real.sqrt d * h)) +
          supportFun (K : Set (Fin d → ℝ)) ζ) := by
  have hMp := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1
  have hM0p : 0 < M 0 := hMp 0
  have huwn := ultraWeightNorm_nonneg hf_bd
  have hKvol : 0 ≤ (MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal := ENNReal.toReal_nonneg
  by_cases hKne : (K : Set (Fin d → ℝ)).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    have hf0 : ∀ x, f x = 0 := fun x ↦ hf_supp (by simp [hKne])
    have hfl0 : fourierLaplace f ζ = 0 := by simp [fourierLaplace, hf0]
    simp [hfl0, hKne]
  have h_ibp_bd (j : Fin d) (p : ℕ) :
      ‖ζ j‖ ^ p * ‖fourierLaplace f ζ‖ ≤
        (MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal *
          Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) *
          (ultraWeightNorm (seqWeight M h) (K : Set (Fin d → ℝ)) f * (h ^ p * M p)) := by
    have heq := congrArg norm (fourierLaplace_ibp_pow K hf_cd hf_supp j ζ p)
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul] at heq
    rw [heq, fourierLaplace_def]
    let g := partialDerivVec ℝ (Pi.single j p) f
    have hg_supp := eqOn_partialDerivVec_zero K.isCompact.isClosed hf_supp (Pi.single j p)
    have hint_eq : ∫ x : Fin d → ℝ,
        Complex.exp (-Complex.I * ∑ k : Fin d, (x k : ℂ) * ζ k) * g x =
        ∫ x in (K : Set (Fin d → ℝ)),
          Complex.exp (-Complex.I * ∑ k : Fin d, (x k : ℂ) * ζ k) * g x :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        dsimp only [g]; rw [hg_supp hx, Pi.zero_apply, mul_zero]).symm
    rw [hint_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    let B : ℝ := Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) *
      (ultraWeightNorm (seqWeight M h) (K : Set (Fin d → ℝ)) f * (h ^ p * M p))
    have hpt : ∀ x ∈ (K : Set (Fin d → ℝ)),
        ‖Complex.exp (-Complex.I * ∑ k : Fin d, (x k : ℂ) * ζ k) * g x‖ ≤ B := fun x hx ↦ by
      rw [norm_mul, Complex.norm_exp]
      have hre : (-Complex.I * ∑ k : Fin d, (x k : ℂ) * ζ k).re =
          ∑ k : Fin d, x k * (ζ k).im := by simp [Complex.re_sum]
      have hsw : 0 ≤ seqWeight M h (MultiIndex.degree (Pi.single j p)) := by
        rw [seqWeight_apply]; exact mul_nonneg (pow_nonneg hh.le _) (hMp _).le
      have hpd := norm_partialDerivVec_le_ultraWeightNorm hf_bd (Pi.single j p) hx hsw
      rw [MultiIndex.degree_single, seqWeight_apply] at hpd
      exact mul_le_mul (Real.exp_le_exp.mpr (hre ▸ le_supportFun_of_mem K.isCompact hx ζ))
        hpd (norm_nonneg _) (Real.exp_pos _).le
    have hKint : IntegrableOn (fun x : Fin d → ℝ ↦
        ‖Complex.exp (-Complex.I * ∑ k : Fin d, (x k : ℂ) * ζ k) * g x‖)
        (K : Set (Fin d → ℝ)) :=
      (Continuous.norm ((by fun_prop : Continuous fun x : Fin d → ℝ ↦
        Complex.exp (-Complex.I * ∑ k : Fin d, (x k : ℂ) * ζ k)).mul
          (contDiff_partialDerivVec hf_cd _).continuous)).continuousOn.integrableOn_compact
            K.isCompact
    calc ∫ x in (K : Set (Fin d → ℝ)),
          ‖Complex.exp (-Complex.I * ∑ k : Fin d, (x k : ℂ) * ζ k) * g x‖
        ≤ ∫ _x in (K : Set (Fin d → ℝ)), B :=
          setIntegral_mono_on hKint (integrableOn_const K.isCompact.measure_lt_top.ne)
            K.isCompact.measurableSet hpt
      _ = (MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal * B := by
          simp [MeasureTheory.measureReal_def, smul_eq_mul]
      _ = (MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal *
            Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) *
            (ultraWeightNorm (seqWeight M h) (K : Set (Fin d → ℝ)) f * (h ^ p * M p)) := by
          dsimp only [B]; ring
  let A₀ : ℝ := M 0 * (MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal *
    ultraWeightNorm (seqWeight M h) (K : Set (Fin d → ℝ)) f
  have hA₀ : 0 ≤ A₀ := by positivity
  by_cases hfl : ‖fourierLaplace f ζ‖ = 0
  · rw [hfl]; positivity
  have hfl_pos : 0 < ‖fourierLaplace f ζ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfl)
  by_cases hζ0 : cplxEuclidNorm ζ = 0
  · have hH0 : supportFun (K : Set (Fin d → ℝ)) ζ = 0 := by
      have hζfun : ζ = fun j ↦ ((0 : Fin d → ℝ) j : ℂ) := funext fun j ↦ by
        have hsum0 : ∑ k : Fin d, ‖ζ k‖ ^ 2 = 0 :=
          (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp
            (cplxEuclidNorm_def ζ ▸ hζ0)
        have hsq : ‖ζ j‖ ^ 2 ≤ 0 :=
          (Finset.single_le_sum (f := fun k : Fin d ↦ ‖ζ k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans_eq hsum0
        simpa using norm_eq_zero.mp (by nlinarith [norm_nonneg (ζ j)])
      rw [hζfun, supportFun_ofReal]
    have h0 := h_ibp_bd 0 0
    simp only [pow_zero, one_mul, hH0, Real.exp_zero, mul_one] at h0
    rw [hζ0, zero_div, assocFun1D_zero, neg_zero, hH0, add_zero, Real.exp_zero, mul_one]
    exact h0.trans_eq (by ring)
  have hζ_pos : 0 < cplxEuclidNorm ζ :=
    lt_of_le_of_ne (cplxEuclidNorm_nonneg ζ) (Ne.symm hζ0)
  let t : ℝ := cplxEuclidNorm ζ / (Real.sqrt d * h)
  have ht_pos : 0 < t :=
    div_pos hζ_pos (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))) hh)
  obtain ⟨j, hj⟩ := exists_abs_ge_euclidNorm_div_sqrt (fun k ↦ ‖ζ k‖)
  have hj' : t * h ≤ ‖ζ j‖ := by
    have heu : euclidNorm (fun k ↦ ‖ζ k‖) = cplxEuclidNorm ζ := by
      rw [euclidNorm_def, cplxEuclidNorm_def]
    rw [heu, abs_of_nonneg (norm_nonneg _)] at hj
    dsimp only [t]; rwa [div_mul_eq_mul_div, mul_div_mul_right _ _ hh.ne']
  have h0 := h_ibp_bd j 0
  simp only [pow_zero, one_mul] at h0
  have hA_pos : 0 < A₀ * Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) := by
    nlinarith [Real.exp_pos (supportFun (K : Set (Fin d → ℝ)) ζ)]
  have hsup : assocFun1D M t ≤ Real.log
      (A₀ * Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) / ‖fourierLaplace f ζ‖) := by
    rw [assocFun1D_eq_sSup hw ht_pos.ne']
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have hcomb : t ^ p * h ^ p * ‖fourierLaplace f ζ‖ ≤
        (MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal *
          Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) *
          (ultraWeightNorm (seqWeight M h) (K : Set (Fin d → ℝ)) f * (h ^ p * M p)) := by
      rw [← mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj' p)
        (norm_nonneg _)).trans (h_ibp_bd j p)
    have hterm : M 0 * |t| ^ p / M p ≤
        A₀ * Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) / ‖fourierLaplace f ζ‖ := by
      rw [abs_of_pos ht_pos, le_div_iff₀ hfl_pos, div_mul_eq_mul_div, div_le_iff₀ (hMp p)]
      have hh_pos : 0 < h ^ p := pow_pos hh p
      calc M 0 * t ^ p * ‖fourierLaplace f ζ‖
          = (M 0 * (t ^ p * h ^ p * ‖fourierLaplace f ζ‖)) / h ^ p := by field_simp [hh_pos.ne']
        _ ≤ (M 0 * ((MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal *
              Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) *
              (ultraWeightNorm (seqWeight M h) (K : Set (Fin d → ℝ)) f * (h ^ p * M p)))) /
            h ^ p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hM0p.le) hh_pos.le
        _ = A₀ * Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) * M p := by
            dsimp only [A₀]; field_simp [hh_pos.ne']
    exact Real.log_le_log
      (div_pos (mul_pos hM0p (pow_pos (abs_pos.mpr ht_pos.ne') p)) (hMp p)) hterm
  have hexp := Real.exp_le_exp.mpr hsup
  rw [Real.exp_log (div_pos hA_pos hfl_pos), le_div_iff₀ hfl_pos] at hexp
  have hexp_inv := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-assocFun1D M t)).le
  rw [Real.exp_add, Real.exp_neg, ← mul_assoc]
  rw [Real.exp_neg] at hexp_inv
  calc ‖fourierLaplace f ζ‖
      = (Real.exp (assocFun1D M t) * ‖fourierLaplace f ζ‖) * (Real.exp (assocFun1D M t))⁻¹ := by
        field_simp [(Real.exp_pos (assocFun1D M t)).ne']
    _ ≤ (A₀ * Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ)) * (Real.exp (assocFun1D M t))⁻¹ :=
        hexp_inv
    _ = A₀ * (Real.exp (assocFun1D M t))⁻¹ * Real.exp (supportFun (K : Set (Fin d → ℝ)) ζ) := by
        dsimp only [A₀]; ring

/-- Real-frequency specialization of `norm_fourierLaplace_le`, where `supportFun` vanishes. -/
theorem norm_fourierLaplace_ofReal_le {d : ℕ} [NeZero d] {M : ℕ → ℝ} (hw : IsWeightSeq1D M)
    {h : ℝ} (hh : 0 < h) (K : Compacts (Fin d → ℝ)) {f : (Fin d → ℝ) → ℂ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_supp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ)
    (hf_bd : HasUltraWeightBound (seqWeight M h) (K : Set (Fin d → ℝ)) f) (ξ : Fin d → ℝ) :
    ‖fourierLaplace f (fun j ↦ (ξ j : ℂ))‖ ≤
      M 0 * (MeasureTheory.volume (K : Set (Fin d → ℝ))).toReal *
        ultraWeightNorm (seqWeight M h) (K : Set (Fin d → ℝ)) f *
        Real.exp (-assocFun1D M (euclidNorm ξ / (Real.sqrt d * h))) := by
  simpa [cplxEuclidNorm_ofReal, supportFun_ofReal] using
    norm_fourierLaplace_le hw hh K hf_cd hf_supp hf_bd (fun j ↦ (ξ j : ℂ))

/-- Test-function wrapper of `norm_fourierLaplace_le` for
`f ∈ tfStepSub U K.1 (seqWeight M h)`. -/
theorem norm_fourierLaplace_testFun_le {d : ℕ} [NeZero d] {U : Opens (Fin d → ℝ)}
    {M : ℕ → ℝ} (hw : IsWeightSeq1D M) {h : ℝ} (hh : 0 < h) (K : CompactInOpen U)
    {f : TestFunction U ℂ ⊤} (hf : f ∈ tfStepSub U K.1 (seqWeight M h)) (ζ : Fin d → ℂ) :
    ‖fourierLaplace f ζ‖ ≤
      M 0 * (MeasureTheory.volume (K.1 : Set (Fin d → ℝ))).toReal *
        ultraWeightNorm (seqWeight M h) (K.1 : Set (Fin d → ℝ)) f *
        Real.exp (-assocFun1D M (cplxEuclidNorm ζ / (Real.sqrt d * h)) +
          supportFun (K.1 : Set (Fin d → ℝ)) ζ) :=
  norm_fourierLaplace_le hw hh K.1 f.contDiff hf.1 hf.2 ζ

end PaleyWienerPartI

section PaleyWienerPartII

private lemma not_integrable_mul_of_not_aestronglyMeasurable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {m g : X → ℂ} (hmeas : ¬ AEStronglyMeasurable g μ) (hm : Measurable m)
    (hne : ∀ᵐ ξ ∂μ, m ξ ≠ 0) : ¬ Integrable (fun ξ ↦ m ξ * g ξ) μ := by
  intro hint; apply hmeas
  refine (hm.inv.aestronglyMeasurable.mul hint.aestronglyMeasurable).congr ?_
  filter_upwards [hne] with ξ hξ
  dsimp only [Pi.mul_apply, Pi.inv_apply]; rw [← mul_assoc, inv_mul_cancel₀ hξ, one_mul]

private lemma invFourierPhys_eq_zero_of_not_aestronglyMeasurable {d : ℕ}
    {g : (Fin d → ℝ) → ℂ} (hmeas : ¬ AEStronglyMeasurable g volume) :
    invFourierPhys g = 0 := by
  ext y; rw [invFourierPhys_def]
  have hnot := not_integrable_mul_of_not_aestronglyMeasurable (μ := volume) hmeas
    (by fun_prop : Continuous fun ξ : Fin d → ℝ ↦
      Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (y j : ℂ))).measurable
    (Filter.Eventually.of_forall fun _ ↦ Complex.exp_ne_zero _)
  simp [integral_undef hnot]

private lemma euclidNorm_pow_le_exp_assocFun1D {d : ℕ} {M : ℕ → ℝ} (hw : IsWeightSeq1D M)
    {h : ℝ} (hh : 0 < h) (p : ℕ) (ξ : Fin d → ℝ) :
    (euclidNorm ξ) ^ p ≤ (M p / M 0) * h ^ p * Real.exp (assocFun1D M (euclidNorm ξ / h)) := by
  have hMp := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1
  by_cases hξ : euclidNorm ξ = 0
  · rcases p with _ | p
    · simp [hξ, (hMp 0).ne']
    · rw [hξ, zero_pow (Nat.succ_ne_zero p)]
      exact mul_nonneg (mul_nonneg (div_nonneg (hMp _).le (hMp 0).le) (pow_nonneg hh.le _))
        (Real.exp_pos _).le
  · have ht : 0 < euclidNorm ξ / h :=
      div_pos (lt_of_le_of_ne (euclidNorm_nonneg ξ) (Ne.symm hξ)) hh
    have hexp := Real.exp_le_exp.mpr (le_assocFun1D hw ht.ne' p)
    rw [Real.exp_log (div_pos (mul_pos (hMp 0) (pow_pos (abs_pos.mpr ht.ne') p)) (hMp p)),
      abs_of_pos ht, div_pow] at hexp
    have h1 := mul_le_mul_of_nonneg_left hexp (div_nonneg (hMp p).le (hMp 0).le)
    have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hh.le p)
    exact (le_of_eq (by field_simp [(hMp 0).ne', (hMp p).ne', (pow_pos hh p).ne'])).trans
      (h2.trans_eq (by ring))

private lemma abs_monomial_le_euclidNorm_pow {d : ℕ} (ξ : Fin d → ℝ) (α : MultiIndex d) :
    |MultiIndex.monomial ξ α| ≤ (euclidNorm ξ) ^ α.degree := by
  rw [abs_monomial, MultiIndex.monomial_def, MultiIndex.degree_def, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) fun i _ ↦
    pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_euclidNorm ξ i) _

private lemma continuous_euclidNorm {d : ℕ} : Continuous (euclidNorm (d := d)) := by
  simp_rw [funext euclidNorm_def]; fun_prop

private lemma integrable_euclidNorm_pow_mul_norm {d : ℕ} {M : ℕ → ℝ} (hw : IsWeightSeq1D M)
    {h : ℝ} (hh : 0 < h) {g : (Fin d → ℝ) → ℂ} (hg_meas : AEStronglyMeasurable g volume)
    (hg : Integrable (fun ξ : Fin d → ℝ ↦ Real.exp (assocFun1D M (euclidNorm ξ / h)) * ‖g ξ‖))
    (p : ℕ) : Integrable (fun ξ : Fin d → ℝ ↦ (euclidNorm ξ) ^ p * ‖g ξ‖) := by
  have hMp := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1
  refine (hg.const_mul ((M p / M 0) * h ^ p)).mono'
    ((continuous_euclidNorm.pow p).aestronglyMeasurable.mul hg_meas.norm)
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (euclidNorm_nonneg ξ) p) (norm_nonneg _))]
  exact (mul_le_mul_of_nonneg_right (euclidNorm_pow_le_exp_assocFun1D hw hh p ξ)
    (norm_nonneg _)).trans_eq (by ring)

private noncomputable def fourierInvWeightIntegral {d : ℕ}
    (w g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℤ)) : ℝ) •
    ∫ ξ : Fin d → ℝ, w ξ * Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ

private lemma hasFDerivAt_fourierInvWeightIntegral {d : ℕ} {w g : (Fin d → ℝ) → ℂ}
    (hw_cont : Continuous w) (hg_meas : AEStronglyMeasurable g volume)
    (hw0 : Integrable (fun ξ : Fin d → ℝ ↦ ‖w ξ‖ * ‖g ξ‖))
    (hw1 : Integrable (fun ξ : Fin d → ℝ ↦ euclidNorm ξ * (‖w ξ‖ * ‖g ξ‖)))
    (x₀ : Fin d → ℝ) :
    ∃ D : (Fin d → ℝ) →L[ℝ] ℂ, HasFDerivAt (fourierInvWeightIntegral w g) D x₀ ∧
      ∀ j : Fin d, D (Pi.single j 1) =
        fourierInvWeightIntegral (fun ξ ↦ Complex.I * (ξ j : ℂ) * w ξ) g x₀ := by
  let L (ξ : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℂ :=
    Complex.I • ∑ j : Fin d, (ξ j : ℂ) • (Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))
  have hL (ξ v : Fin d → ℝ) : L ξ v = Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (v j : ℂ) := by
    simp [L, Finset.mul_sum]
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℤ))
  let F (x ξ : Fin d → ℝ) : ℂ :=
    w ξ * Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ
  let F' (x ξ : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℂ := (F x ξ) • L ξ
  have hF_meas (x : Fin d → ℝ) : AEStronglyMeasurable (F x) volume :=
    ((hw_cont.mul (by fun_prop : Continuous fun ξ : Fin d → ℝ ↦
      Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)))).aestronglyMeasurable.mul
        hg_meas)
  have hre (ξ x : Fin d → ℝ) : (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)).re = 0 := by
    simp [Complex.re_sum]
  have hF_int : Integrable (F x₀) volume :=
    hw0.mono' (hF_meas x₀) (Filter.Eventually.of_forall fun ξ ↦ by
      rw [norm_mul, norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one])
  have hF'_meas : AEStronglyMeasurable (F' x₀) volume :=
    (hF_meas x₀).smul (by fun_prop : Continuous L).aestronglyMeasurable
  have hbound : ∀ᵐ ξ ∂volume, ∀ x ∈ Metric.ball x₀ 1,
      ‖F' x ξ‖ ≤ (d : ℝ) * (euclidNorm ξ * (‖w ξ‖ * ‖g ξ‖)) := by
    refine Filter.Eventually.of_forall fun ξ x _ ↦ ?_
    have hF_norm : ‖F x ξ‖ = ‖w ξ‖ * ‖g ξ‖ := by
      rw [norm_mul, norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
    have hL_norm : ‖L ξ‖ ≤ (d : ℝ) * euclidNorm ξ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (Nat.cast_nonneg d) (euclidNorm_nonneg ξ)) fun v ↦ ?_
      rw [hL]
      calc ‖Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (v j : ℂ)‖
          = ‖∑ j : Fin d, (ξ j : ℂ) * (v j : ℂ)‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ ∑ j : Fin d, ‖(ξ j : ℂ) * (v j : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin d, euclidNorm ξ * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul (abs_apply_le_euclidNorm ξ j)
              (Real.norm_eq_abs (v j) ▸ norm_le_pi_norm v j) (abs_nonneg _) (euclidNorm_nonneg ξ)
        _ = (d : ℝ) * euclidNorm ξ * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [norm_smul, hF_norm]
    exact (mul_le_mul_of_nonneg_left hL_norm (by positivity)).trans_eq (by ring)
  have hdiff (ξ x : Fin d → ℝ) : HasFDerivAt (fun x' ↦ F x' ξ) (F' x ξ) x := by
    have hl : HasFDerivAt (fun x' : Fin d → ℝ ↦
        Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x' j : ℂ)) (L ξ) x := by
      simpa only [← funext (hL ξ)] using (L ξ).hasFDerivAt
    have hm := (((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp x hl |>.const_mul
      (w ξ)).mul_const (g ξ)
    convert hm using 1
    · ext x'; rfl
    · ext v; simp [F', F, hL]; ring
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas hbound (hw1.const_mul d)
    (Filter.Eventually.of_forall fun ξ x _ ↦ hdiff ξ x)
  have hF'_int : Integrable (F' x₀) volume :=
    (hw1.const_mul d).mono' hF'_meas (hbound.mono fun ξ hξ ↦ hξ x₀ (Metric.mem_ball_self one_pos))
  refine ⟨c • ∫ ξ : Fin d → ℝ, F' x₀ ξ, hderiv.const_smul c, fun j ↦ ?_⟩
  rw [smul_apply, ContinuousLinearMap.integral_apply hF'_int]
  dsimp only [fourierInvWeightIntegral, c]
  congr 1; congr 1 with ξ
  have hLj : L ξ (Pi.single j 1) = Complex.I * (ξ j : ℂ) := by
    rw [hL, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  simp only [F', F, smul_apply, hLj, smul_eq_mul]; ring

private lemma ae_ne_zero_monomial_mul_exp {d : ℕ} (α : MultiIndex d) (x : Fin d → ℝ) :
    ∀ᵐ ξ ∂(volume : Measure (Fin d → ℝ)),
      (Complex.I ^ α.degree * ((MultiIndex.monomial ξ α : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) ≠ 0 := by
  by_cases hα : α = 0
  · subst hα; filter_upwards with ξ; simp [Complex.exp_ne_zero]
  · have : NeZero d := ⟨by rintro rfl; exact hα (Subsingleton.elim α 0)⟩
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
    subst hn
    have hsub : {ξ : Fin (n + 1) → ℝ | MultiIndex.monomial ξ α = 0} ⊆
        ⋃ i : Fin (n + 1), {ξ : Fin (n + 1) → ℝ | ξ i = 0} := fun ξ hξ ↦ by
      rw [Set.mem_ofPred_eq, MultiIndex.monomial_def, Finset.prod_eq_zero_iff] at hξ
      obtain ⟨i, _, hi⟩ := hξ
      exact Set.mem_iUnion.mpr ⟨i, eq_zero_of_pow_eq_zero hi⟩
    have hnull : volume {ξ : Fin (n + 1) → ℝ | MultiIndex.monomial ξ α = 0} = 0 :=
      measure_mono_null hsub (measure_iUnion_null fun i ↦ by
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
        have he_mp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
        have hpre : {ξ : Fin (n + 1) → ℝ | ξ i = 0} = e ⁻¹' (({0} : Set ℝ) ×ˢ Set.univ) := by
          ext ξ; simp [e]
        rw [hpre, he_mp.measure_preimage
          (MeasurableSet.prod (measurableSet_singleton 0) MeasurableSet.univ).nullMeasurableSet,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul])
    rw [ae_iff]
    refine measure_mono_null (fun ξ hξ ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, ne_eq, not_not, mul_eq_zero, Complex.exp_ne_zero, or_false,
      pow_eq_zero_iff', Complex.I_ne_zero, false_and, Complex.ofReal_eq_zero, false_or] at hξ
    exact hξ

private lemma contDiff_invFourierPhys_of_integrable {d : ℕ} {g : (Fin d → ℝ) → ℂ}
    (hg_pow : ∀ n : ℕ, Integrable (fun ξ : Fin d → ℝ ↦ (euclidNorm ξ) ^ n * ‖g ξ‖)) :
    ContDiff ℝ ∞ (invFourierPhys g) := by
  let eLp : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_mp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_ofLp (Fin d)
  let fE : EuclideanSpace ℝ (Fin d) → ℂ := fun v ↦ g (-(WithLp.ofLp v))
  have hfE_pow (n : ℕ) : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ n * ‖fE v‖) := by
    have hneg : Integrable (fun ξ : Fin d → ℝ ↦ (euclidNorm (-ξ)) ^ n * ‖g (-ξ)‖) :=
      (Measure.measurePreserving_neg volume).integrable_comp_emb
        (Homeomorph.neg _).toMeasurableEquiv.measurableEmbedding |>.mpr (hg_pow n)
    refine ((he_mp.integrable_comp_emb eLp.measurableEmbedding).mpr hneg).congr
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have hnv : ‖v‖ = euclidNorm (-(WithLp.ofLp v)) := by
      rw [EuclideanSpace.norm_eq, euclidNorm_def]; congr 2; ext j; simp [Real.norm_eq_abs, sq_abs]
    simp only [Function.comp_apply, eLp, MeasurableEquiv.coe_toLp_symm, hnv, fE]
  have hF_cd : ContDiff ℝ ∞ (𝓕 fE) := Real.contDiff_fourier (fun n _ ↦ hfE_pow n)
  let T : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (2 * Real.pi)⁻¹ •
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
  have hinv_eq : invFourierPhys g = fun x ↦ ((2 * Real.pi) ^ (-(d : ℤ)) : ℝ) • 𝓕 fE (T x) := by
    ext x
    rw [invFourierPhys_def, Real.fourier_eq']
    congr 1
    have h1 := he_mp.integral_comp' (f := eLp)
      (fun ξ ↦ Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ)
    rw [← h1, ← integral_neg_eq_self]
    congr 1 with v
    have hinner : -2 * Real.pi * ⟪v, T x⟫ = ∑ j : Fin d, ((-WithLp.ofLp v) j) * x j := by
      have hT (j : Fin d) : WithLp.ofLp (T x) j = (2 * Real.pi)⁻¹ * x j := rfl
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, neg_mul, Finset.sum_neg_distrib,
        Finset.mul_sum, hT, Pi.neg_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      field_simp [Real.pi_ne_zero]
    have he : eLp (-v) = -(WithLp.ofLp v) := rfl
    dsimp only [fE]
    rw [he, smul_eq_mul]
    congr 1; congr 1
    rw [hinner, Complex.ofReal_sum, mul_comm _ Complex.I]
    simp only [Complex.ofReal_mul]
  rw [hinv_eq]
  exact ((hF_cd.comp T.contDiff).const_smul ((2 * Real.pi) ^ (-(d : ℤ)) : ℝ))

/-- Derivative intertwining formula for `invFourierPhys` under `exp(ω_M(|ξ|/h)) * ‖g(ξ)‖ ∈ L¹`. -/
theorem partialDerivVec_invFourierPhys {d : ℕ} {M : ℕ → ℝ} (hw : IsWeightSeq1D M)
    {h : ℝ} (hh : 0 < h) {g : (Fin d → ℝ) → ℂ}
    (hg : Integrable (fun ξ : Fin d → ℝ ↦ Real.exp (assocFun1D M (euclidNorm ξ / h)) * ‖g ξ‖))
    (α : MultiIndex d) (x : Fin d → ℝ) :
    partialDerivVec ℝ α (invFourierPhys g) x =
      ((2 * Real.pi) ^ (-(d : ℤ)) : ℝ) • ∫ ξ : Fin d → ℝ,
        (Complex.I ^ α.degree * ((MultiIndex.monomial ξ α : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ := by
  by_cases hmeas : AEStronglyMeasurable g volume
  swap
  · have hnot_rhs : ¬ Integrable (fun ξ : Fin d → ℝ ↦
        (Complex.I ^ α.degree * ((MultiIndex.monomial ξ α : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ) :=
      not_integrable_mul_of_not_aestronglyMeasurable (μ := volume) hmeas
        (Measurable.mul (Measurable.const_mul (Complex.measurable_ofReal.comp
          (by simp only [MultiIndex.monomial_def]; fun_prop)) _) (by fun_prop : Continuous fun ξ :
            Fin d → ℝ ↦ Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ))).measurable)
        (ae_ne_zero_monomial_mul_exp α x)
    rw [invFourierPhys_eq_zero_of_not_aestronglyMeasurable hmeas, partialDerivVec_zero_fun,
      integral_undef hnot_rhs, smul_zero]
  have hpow := integrable_euclidNorm_pow_mul_norm hw hh hmeas hg
  have hcd : ContDiff ℝ ∞ (invFourierPhys g) := contDiff_invFourierPhys_of_integrable hpow
  suffices hgen : ∀ (n : ℕ) (β : MultiIndex d), β.degree = n → ∀ y : Fin d → ℝ,
      partialDerivVec ℝ β (invFourierPhys g) y =
        fourierInvWeightIntegral
          (fun ξ ↦ Complex.I ^ β.degree * ((MultiIndex.monomial ξ β : ℝ) : ℂ)) g y from
    hgen α.degree α rfl x
  intro n; induction n with
  | zero =>
    intro β hβ y; obtain rfl : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hβ
    simp [partialDerivVec_zero, fourierInvWeightIntegral, invFourierPhys_def]
  | succ n ih =>
    intro β hβ y
    obtain ⟨i, hi⟩ : ∃ i : Fin d, β i ≠ 0 := by
      by_contra h; push Not at h
      have h0 : β = 0 := funext h
      rw [h0] at hβ; simp at hβ
    let γ : MultiIndex d := Function.update β i (β i - 1)
    have hγβ : Pi.single i 1 + γ = β := by
      ext k; by_cases hk : k = i
      · subst hk; simp [γ]; omega
      · simp [γ, hk]
    have hγdeg : γ.degree = n := by
      have hd := congrArg MultiIndex.degree hγβ
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hβ] at hd; omega
    have hih : partialDerivVec ℝ γ (invFourierPhys g) =
        fourierInvWeightIntegral
          (fun ξ ↦ Complex.I ^ γ.degree * ((MultiIndex.monomial ξ γ : ℝ) : ℂ)) g :=
      funext fun z ↦ ih γ hγdeg z
    rw [← hγβ, partialDerivVec_single_add i γ (hcd.contDiffAt.of_le (by simp)), hih]
    let w : (Fin d → ℝ) → ℂ := fun ξ ↦ Complex.I ^ γ.degree * ((MultiIndex.monomial ξ γ : ℝ) : ℂ)
    have hw_cont : Continuous w := by
      dsimp only [w]; simp only [MultiIndex.monomial_def]; fun_prop
    have hw_bd (p : ℕ) :
        Integrable (fun ξ : Fin d → ℝ ↦ (euclidNorm ξ) ^ p * (‖w ξ‖ * ‖g ξ‖)) := by
      refine (hpow (p + γ.degree)).mono' (((continuous_euclidNorm.pow p).mul hw_cont.norm
        ).aestronglyMeasurable.mul hmeas.norm |>.congr (Filter.Eventually.of_forall fun ξ ↦ by
          simp [mul_assoc])) (Filter.Eventually.of_forall fun ξ ↦ ?_)
      have hwn : ‖w ξ‖ ≤ (euclidNorm ξ) ^ γ.degree := by
        dsimp only [w]
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul, Complex.norm_real,
          Real.norm_eq_abs]
        exact abs_monomial_le_euclidNorm_pow ξ γ
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (euclidNorm_nonneg _) _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwn (norm_nonneg _))
        (pow_nonneg (euclidNorm_nonneg _) _)).trans_eq (by rw [pow_add, mul_assoc])
    obtain ⟨D, hD, hDi⟩ := hasFDerivAt_fourierInvWeightIntegral hw_cont hmeas
      (by simpa using hw_bd 0) (by simpa using hw_bd 1) y
    rw [hD.fderiv, hDi i]
    dsimp only [fourierInvWeightIntegral, w]
    congr 1; congr 1 with ξ
    rw [MultiIndex.degree_add, MultiIndex.degree_single, MultiIndex.monomial_add_right,
      MultiIndex.monomial_single, pow_one, Complex.ofReal_mul, pow_add, pow_one]
    ring

/-- `Komatsulemma33` (ii): if `exp(ω_M(|ξ|/h)) * ‖g(ξ)‖ ∈ L¹(ℝ^d)`, then
`invFourierPhys g ∈ ℬ_{M, h}(ℝ^d)` (`IsGlobalUltraBound M h (invFourierPhys g)`). -/
theorem invFourierPhys_mem_globalUltraBound {d : ℕ} {M : ℕ → ℝ} (hw : IsWeightSeq1D M)
    {h : ℝ} (hh : 0 < h) {g : (Fin d → ℝ) → ℂ}
    (hg : Integrable (fun ξ : Fin d → ℝ ↦ Real.exp (assocFun1D M (euclidNorm ξ / h)) * ‖g ξ‖)) :
    IsGlobalUltraBound M h (invFourierPhys g) := by
  have hM0p := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1 0
  by_cases hmeas : AEStronglyMeasurable g volume
  swap
  · rw [invFourierPhys_eq_zero_of_not_aestronglyMeasurable hmeas, isGlobalUltraBound_iff]
    exact ⟨contDiff_const, .zero _ _⟩
  have hpow := integrable_euclidNorm_pow_mul_norm hw hh hmeas hg
  rw [isGlobalUltraBound_iff]
  refine ⟨contDiff_invFourierPhys_of_integrable hpow, hasUltraWeightBound_iff.mpr ?_⟩
  let C : ℝ := ((2 * Real.pi) ^ (-(d : ℤ))) * (M 0)⁻¹ *
    ∫ ξ : Fin d → ℝ, Real.exp (assocFun1D M (euclidNorm ξ / h)) * ‖g ξ‖
  have hint_nn : 0 ≤ ∫ ξ : Fin d → ℝ, Real.exp (assocFun1D M (euclidNorm ξ / h)) * ‖g ξ‖ :=
    integral_nonneg fun ξ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine ⟨C, by positivity, fun α x _ ↦ ?_⟩
  rw [partialDerivVec_invFourierPhys hw hh hg α x, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint_le : ‖∫ ξ : Fin d → ℝ,
      (Complex.I ^ α.degree * ((MultiIndex.monomial ξ α : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ‖ ≤
      (M α.degree / M 0) * h ^ α.degree *
        ∫ ξ : Fin d → ℝ, Real.exp (assocFun1D M (euclidNorm ξ / h)) * ‖g ξ‖ := by
    have h1 := norm_integral_le_integral_norm (μ := volume) (fun ξ : Fin d → ℝ ↦
      (Complex.I ^ α.degree * ((MultiIndex.monomial ξ α : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ)
    have hnorm_eq : (fun ξ : Fin d → ℝ ↦
        ‖(Complex.I ^ α.degree * ((MultiIndex.monomial ξ α : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) * g ξ‖) =
        fun ξ ↦ |MultiIndex.monomial ξ α| * ‖g ξ‖ := by
      ext ξ
      have hre : (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)).re = 0 := by
        simp [Complex.re_sum]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre, Real.exp_zero, mul_one]
    rw [hnorm_eq] at h1
    have hmono_int : Integrable (fun ξ : Fin d → ℝ ↦ |MultiIndex.monomial ξ α| * ‖g ξ‖) :=
      (hpow α.degree).mono' ((by simp only [MultiIndex.monomial_def]; fun_prop :
        Continuous fun ξ : Fin d → ℝ ↦ |MultiIndex.monomial ξ α|).aestronglyMeasurable.mul
          hmeas.norm) (Filter.Eventually.of_forall fun ξ ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
            exact mul_le_mul_of_nonneg_right (abs_monomial_le_euclidNorm_pow ξ α) (norm_nonneg _))
    have h2 : ∫ ξ : Fin d → ℝ, |MultiIndex.monomial ξ α| * ‖g ξ‖ ≤
        ∫ ξ : Fin d → ℝ, ((M α.degree / M 0) * h ^ α.degree) *
          (Real.exp (assocFun1D M (euclidNorm ξ / h)) * ‖g ξ‖) :=
      integral_mono hmono_int (hg.const_mul _) fun ξ ↦
        ((mul_le_mul_of_nonneg_right (abs_monomial_le_euclidNorm_pow ξ α) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (euclidNorm_pow_le_exp_assocFun1D hw hh α.degree ξ)
            (norm_nonneg _))).trans_eq (by ring)
    rw [integral_const_mul] at h2
    exact h1.trans h2
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (by dsimp only [C]; rw [seqWeight_apply]; ring)

end PaleyWienerPartII

section FourierInversionBridge

/-- Identification of `fourierLaplace f` at real frequencies with `Real.fourier`. -/
theorem fourierLaplace_ofReal_eq_fourier {d : ℕ} (f : (Fin d → ℝ) → ℂ) (ξ : Fin d → ℝ) :
    fourierLaplace f (fun j ↦ (ξ j : ℂ)) =
      𝓕 (f ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ))
        ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ξ) := by
  let eLp : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_mp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_ofLp (Fin d)
  rw [fourierLaplace_def, ← TauCeti.integral_exp_smul_eq_fourier
    (f ∘ (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)) (WithLp.toLp 2 ξ),
    ← he_mp.integral_comp' (f := eLp) (fun x : Fin d → ℝ ↦
      Complex.exp (-Complex.I * ∑ j : Fin d, (x j : ℂ) * (ξ j : ℂ)) * f x)]
  congr 1 with v
  have hinner : ⟪v, WithLp.toLp 2 ξ⟫ = ∑ j : Fin d, WithLp.ofLp v j * ξ j := by
    rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [Function.comp_apply, eLp, MeasurableEquiv.coe_toLp_symm, smul_eq_mul, hinner,
    Complex.ofReal_sum, Complex.ofReal_mul]
  ring_nf

/-- Fourier inversion for `invFourierPhys` and `fourierLaplace` on smooth compactly supported
functions on `Fin d → ℝ`. -/
theorem invFourierPhys_fourierLaplace_eq {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) :
    invFourierPhys (fun ξ ↦ fourierLaplace f (fun j ↦ (ξ j : ℂ))) = f := by
  let L : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)
  let fE : EuclideanSpace ℝ (Fin d) → ℂ := f ∘ WithLp.ofLp
  have hfE_cd : ContDiff ℝ ∞ fE := hf_cd.comp L.toContinuousLinearMap.contDiff
  have hfE_cont : Continuous fE := hfE_cd.continuous
  have hfE_supp : HasCompactSupport fE := hf_supp.comp_homeomorph L.toHomeomorph
  have hfE_int : Integrable fE := hfE_cont.integrable_of_hasCompactSupport hfE_supp
  have hf_hat_cont : Continuous (𝓕 fE) := by
    have hc := (𝓕 (hfE_supp.toSchwartzMap hfE_cd)).continuous
    rwa [SchwartzMap.fourier_coe, funext (hfE_supp.toSchwartzMap_toFun hfE_cd)] at hc
  have hf_hat_int : Integrable (𝓕 fE) := by
    obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hfE_cd hfE_supp (d + 1)
    have hpow :
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖) ^ (-((d + 1 : ℕ) : ℝ))) :=
      integrable_one_add_norm (by simp)
    refine (hpow.const_mul C).mono' hf_hat_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ ?_)
    have h1v : 0 < 1 + ‖v‖ := by positivity
    rw [Real.rpow_neg h1v.le, Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos h1v _), mul_comm]
    exact hC v
  let eLp : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_mp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_ofLp (Fin d)
  ext x
  rw [invFourierPhys_def]
  simp_rw [fourierLaplace_ofReal_eq_fourier]
  rw [← he_mp.integral_comp' (f := eLp) (fun ξ : Fin d → ℝ ↦
    Complex.exp (Complex.I * ∑ j : Fin d, (ξ j : ℂ) * (x j : ℂ)) *
      𝓕 fE ((2 * Real.pi)⁻¹ • WithLp.toLp 2 ξ))]
  have hrew : (fun v : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (Complex.I * ∑ j : Fin d, (eLp v j : ℂ) * (x j : ℂ)) *
        𝓕 fE ((2 * Real.pi)⁻¹ • WithLp.toLp 2 (eLp v))) =
      fun v ↦ (fun u : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (↑(2 * Real.pi * ⟪u, WithLp.toLp 2 x⟫) * Complex.I) • 𝓕 fE u)
          ((2 * Real.pi)⁻¹ • v) := by
    ext v
    have hinner : 2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • v, WithLp.toLp 2 x⟫ =
        ∑ j : Fin d, eLp v j * x j := by
      rw [inner_smul_left, PiLp.inner_apply]
      simp only [eLp, MeasurableEquiv.coe_toLp_symm, RCLike.inner_apply, conj_trivial,
        mul_comm (x _)]
      field_simp [Real.pi_ne_zero]
    simp only [hinner, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
    congr 2; ring
  rw [hrew]
  dsimp only
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (fun u : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp (↑(2 * Real.pi * ⟪u, WithLp.toLp 2 x⟫) * Complex.I) • 𝓕 fE u)
    (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    finrank_euclideanSpace_fin, ← Real.fourierInv_eq']
  have hx := congrFun (hfE_cont.fourierInv_fourier_eq hfE_int hf_hat_int) (WithLp.toLp 2 x)
  rw [hx, smul_smul]
  simp [fE]

end FourierInversionBridge

/-! ### One-Dimensional `ℝ` Specializations -/

section OneDimensional

/-- One-dimensional Fourier–Laplace transform `∫ x : ℝ, exp (-i x ζ) f(x) dx`. -/
noncomputable def fourierLaplace1D (f : ℝ → ℂ) (ζ : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * ζ) * f x

theorem fourierLaplace1D_def (f : ℝ → ℂ) (ζ : ℂ) :
    fourierLaplace1D f ζ = ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * ζ) * f x := by rfl

/-- One-dimensional inverse Fourier transform `(2π)⁻¹ ∫ ξ : ℝ, exp (i ξ x) g(ξ) dξ`. -/
noncomputable def invFourier1D (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ • ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ

theorem invFourier1D_def (g : ℝ → ℂ) (x : ℝ) :
    invFourier1D g x =
      (2 * Real.pi)⁻¹ • ∫ ξ : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ := by rfl

/-- Bridge from `fourierLaplace1D` to `Fin 1 → ℝ` `fourierLaplace`. -/
theorem fourierLaplace1D_eq_fourierLaplace (f : ℝ → ℂ) (ζ : ℂ) :
    fourierLaplace1D f ζ = fourierLaplace (fun x : Fin 1 → ℝ ↦ f (x 0)) (fun _ ↦ ζ) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  rw [fourierLaplace1D_def, fourierLaplace_def,
    ← (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (f := e)
      (fun t : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * ζ) * f t)]
  congr 1 with x; simp [e, mul_assoc]

/-- Bridge from `invFourier1D` to `Fin 1 → ℝ` `invFourierPhys`. -/
theorem invFourier1D_eq_invFourierPhys (g : ℝ → ℂ) (x : ℝ) :
    invFourier1D g x = invFourierPhys (fun ξ : Fin 1 → ℝ ↦ g (ξ 0)) (fun _ ↦ x) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  rw [invFourier1D_def, invFourierPhys_def,
    show ((2 * Real.pi) ^ (-((1 : ℕ) : ℤ)) : ℝ) = (2 * Real.pi)⁻¹ by
      rw [Nat.cast_one, zpow_neg, zpow_one],
    ← (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (f := e)
      (fun ξ : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ)]
  congr 2 with ξ; simp [e, mul_assoc]

private lemma euclidNorm_fin1 (ξ : Fin 1 → ℝ) : euclidNorm ξ = |ξ 0| := by
  rw [euclidNorm_def]; simp [Real.sqrt_sq_eq_abs]

private lemma integrable_lift_fin1 {M : ℕ → ℝ} {h : ℝ} {g : ℝ → ℂ}
    (hg : Integrable (fun ξ : ℝ ↦ Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖)) :
    Integrable (fun ξ : Fin 1 → ℝ ↦ Real.exp (assocFun1D M (euclidNorm ξ / h)) * ‖g (ξ 0)‖) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hemp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  refine ((hemp.integrable_comp_emb e.measurableEmbedding).mpr hg).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [euclidNorm_fin1]

private lemma invFourier1D_eq_zero_of_not_aestronglyMeasurable {g : ℝ → ℂ}
    (hmeas : ¬ AEStronglyMeasurable g volume) : invFourier1D g = 0 := by
  ext y; rw [invFourier1D_eq_invFourierPhys]
  have hemp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hnot : ¬ AEStronglyMeasurable (fun ξ : Fin 1 → ℝ ↦ g (ξ 0)) volume := fun hm ↦
    hmeas ((hm.comp_measurePreserving hemp.symm).congr (Filter.Eventually.of_forall fun _ ↦ rfl))
  rw [invFourierPhys_eq_zero_of_not_aestronglyMeasurable hnot]; rfl

private lemma partialDerivVec_funUnique {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (α : MultiIndex 1)
    (y : Fin 1 → ℝ) :
    partialDerivVec ℝ α (fun z : Fin 1 → ℝ ↦ f (z 0)) y = iteratedDeriv α.degree f (y 0) := by
  suffices h : ∀ (n : ℕ) (β : MultiIndex 1), β.degree = n → ∀ z : Fin 1 → ℝ,
      partialDerivVec ℝ β (fun w : Fin 1 → ℝ ↦ f (w 0)) z = iteratedDeriv n f (z 0) from
    h α.degree α rfl y
  intro n; induction n with
  | zero =>
    intro β hβ z; obtain rfl : β = 0 := MultiIndex.eq_zero_of_degree_eq_zero hβ
    simp [partialDerivVec_zero]
  | succ n ih =>
    intro β hβ z
    let γ : MultiIndex 1 := fun _ ↦ n
    have hγβ : Pi.single 0 1 + γ = β := by
      ext i; fin_cases i
      have hd : β.degree = β 0 := by simp [MultiIndex.degree_def]
      simp [γ]; omega
    have hγdeg : γ.degree = n := by simp [γ, MultiIndex.degree_def]
    let proj0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    have hf1 : ContDiff ℝ ∞ (fun w : Fin 1 → ℝ ↦ f (w 0)) := hf.comp proj0.contDiff
    have hih : partialDerivVec ℝ γ (fun w : Fin 1 → ℝ ↦ f (w 0)) =
        fun w ↦ iteratedDeriv n f (w 0) := funext fun w ↦ ih γ hγdeg w
    rw [← hγβ, partialDerivVec_single_add 0 γ (hf1.contDiffAt.of_le (by simp)), hih,
      iteratedDeriv_succ]
    have hd : HasDerivAt (iteratedDeriv n f) (deriv (iteratedDeriv n f) (z 0)) (z 0) :=
      (hf.differentiable_iteratedDeriv n
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))).differentiableAt.hasDerivAt
    have hfd := hd.hasFDerivAt.comp z proj0.hasFDerivAt
    rw [show (fun w : Fin 1 → ℝ ↦ iteratedDeriv n f (w 0)) = iteratedDeriv n f ∘ proj0 from rfl,
      hfd.fderiv]
    simp [proj0, ContinuousLinearMap.toSpanSingleton_apply]

/-- 1D Paley–Wiener decay estimate on real frequencies with explicit uniform constant. -/
theorem norm_fourierLaplace1D_ofReal_le {M : ℕ → ℝ} (hw : IsWeightSeq1D M) {h : ℝ} (hh : 0 < h)
    (K : Compacts ℝ) {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hf_supp : EqOn f 0 (K : Set ℝ)ᶜ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ (p : ℕ), ∀ x ∈ (K : Set ℝ), ‖iteratedDeriv p f x‖ ≤ C * seqWeight M h p)
    (ξ : ℝ) :
    ‖fourierLaplace1D f (ξ : ℂ)‖ ≤
      M 0 * (MeasureTheory.volume (K : Set ℝ)).toReal * C *
        Real.exp (-assocFun1D M (|ξ| / h)) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let K1 : Compacts (Fin 1 → ℝ) :=
    K.map (Homeomorph.funUnique (Fin 1) ℝ).symm (Homeomorph.funUnique (Fin 1) ℝ).symm.continuous
  have hK1_set : (K1 : Set (Fin 1 → ℝ)) = e ⁻¹' (K : Set ℝ) := by
    ext x; simp only [K1, Compacts.coe_map, Homeomorph.funUnique_symm_apply, Set.mem_image,
      Set.mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy,
      fun hx ↦ ⟨x 0, hx, by ext i; fin_cases i; rfl⟩⟩
  have hvol : MeasureTheory.volume (K1 : Set (Fin 1 → ℝ)) = MeasureTheory.volume (K : Set ℝ) := by
    rw [hK1_set]
    exact (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).measure_preimage
      K.isCompact.measurableSet.nullMeasurableSet
  let f1 : (Fin 1 → ℝ) → ℂ := fun x ↦ f (x 0)
  have hf1_cd : ContDiff ℝ ∞ f1 :=
    hf_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
  have hf1_supp : EqOn f1 0 (K1 : Set (Fin 1 → ℝ))ᶜ := fun x hx ↦
    hf_supp (by rwa [hK1_set, Set.mem_compl_iff, Set.mem_preimage] at hx)
  have hpt : ∀ (α : MultiIndex 1), ∀ x ∈ (K1 : Set (Fin 1 → ℝ)),
      ‖partialDerivVec ℝ α f1 x‖ ≤ C * seqWeight M h α.degree := fun α x hx ↦ by
    rw [partialDerivVec_funUnique hf_cd α x]
    exact hbd α.degree (x 0) (by rwa [hK1_set, Set.mem_preimage] at hx)
  have hpw := norm_fourierLaplace_ofReal_le hw hh K1 hf1_cd hf1_supp
    (hasUltraWeightBound_iff.mpr ⟨C, hC, hpt⟩) (fun _ : Fin 1 ↦ ξ)
  rw [← fourierLaplace1D_eq_fourierLaplace, hvol, euclidNorm_fin1] at hpw
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at hpw
  have hMp := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1
  exact hpw.trans (by
    gcongr
    · exact mul_nonneg (hMp 0).le ENNReal.toReal_nonneg
    · exact ultraWeightNorm_le_of_bounds hC hpt)

/-- One-dimensional Fourier inversion for `invFourier1D` and `fourierLaplace1D`. -/
theorem invFourier1D_fourierLaplace1D_eq {f : ℝ → ℂ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) :
    invFourier1D (fun ξ : ℝ ↦ fourierLaplace1D f (ξ : ℂ)) = f := by
  let f1 : (Fin 1 → ℝ) → ℂ := fun x ↦ f (x 0)
  have hf1_cd : ContDiff ℝ ∞ f1 :=
    hf_cd.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff
  have hf1_supp : HasCompactSupport f1 := hf_supp.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℝ)
  ext x; rw [invFourier1D_eq_invFourierPhys]
  have heq : (fun ξ : Fin 1 → ℝ ↦ fourierLaplace1D f (ξ 0 : ℂ)) =
      fun ξ ↦ fourierLaplace f1 (fun j ↦ (ξ j : ℂ)) := by
    ext ξ; rw [fourierLaplace1D_eq_fourierLaplace]; congr 2; ext j; fin_cases j; rfl
  rw [heq, invFourierPhys_fourierLaplace_eq hf1_cd hf1_supp]

/-- Explicit integral formula for `iteratedDeriv n (invFourier1D g)`. -/
theorem iteratedDeriv_invFourier1D {M : ℕ → ℝ} (hw : IsWeightSeq1D M) {h : ℝ} (hh : 0 < h)
    {g : ℝ → ℂ} (hg : Integrable (fun ξ : ℝ ↦ Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖))
    (n : ℕ) (x : ℝ) :
    iteratedDeriv n (invFourier1D g) x =
      (2 * Real.pi)⁻¹ • ∫ ξ : ℝ,
        (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ := by
  by_cases hmeas : AEStronglyMeasurable g volume
  swap
  · have hne : ∀ᵐ (ξ : ℝ) ∂(volume : Measure ℝ),
        (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) ≠ 0 := by
      have hne0 : ∀ᵐ (ξ : ℝ) ∂(volume : Measure ℝ), ξ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with ξ hξ
      exact mul_ne_zero
        (pow_ne_zero _ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)))
        (Complex.exp_ne_zero _)
    have hnot := not_integrable_mul_of_not_aestronglyMeasurable
      (m := fun ξ : ℝ ↦ (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
      hmeas (by fun_prop) hne
    simp [invFourier1D_eq_zero_of_not_aestronglyMeasurable hmeas, integral_undef hnot]
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hemp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  let g1 : (Fin 1 → ℝ) → ℂ := fun ξ ↦ g (ξ 0)
  have hmeas1 : AEStronglyMeasurable g1 volume :=
    (hmeas.comp_measurePreserving hemp).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hg1 := integrable_lift_fin1 hg
  have hinv_eq : invFourierPhys g1 = fun y : Fin 1 → ℝ ↦ invFourier1D g (y 0) :=
    funext fun y ↦ (invFourier1D_eq_invFourierPhys g (y 0)).symm
  have hcd_phys := contDiff_invFourierPhys_of_integrable
    (integrable_euclidNorm_pow_mul_norm hw hh hmeas1 hg1)
  have hcd1 : ContDiff ℝ ∞ (invFourier1D g) := by
    rw [hinv_eq] at hcd_phys
    exact hcd_phys.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ).contDiff
  have hpd := partialDerivVec_invFourierPhys hw hh hg1 (fun _ : Fin 1 ↦ n) (fun _ ↦ x)
  rw [hinv_eq, partialDerivVec_funUnique hcd1] at hpd
  simp only [MultiIndex.degree_def, Fin.sum_univ_one] at hpd
  rw [hpd, show ((2 * Real.pi) ^ (-((1 : ℕ) : ℤ)) : ℝ) = (2 * Real.pi)⁻¹ by
    rw [Nat.cast_one, zpow_neg, zpow_one],
    ← hemp.integral_comp' (f := e) (fun ξ : ℝ ↦
      (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ)]
  congr 2 with ξ; simp [e, MultiIndex.monomial_def, mul_pow, mul_assoc]

/-- Explicit uniform derivative bound on `iteratedDeriv n (invFourier1D g)`. -/
theorem norm_iteratedDeriv_invFourier1D_le {M : ℕ → ℝ} (hw : IsWeightSeq1D M) {h : ℝ} (hh : 0 < h)
    {g : ℝ → ℂ} (hg : Integrable (fun ξ : ℝ ↦ Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖))
    (n : ℕ) (x : ℝ) :
    ‖iteratedDeriv n (invFourier1D g) x‖ ≤
      (2 * Real.pi)⁻¹ * (M 0)⁻¹ *
        (∫ ξ : ℝ, Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖) * seqWeight M h n := by
  have hMp := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1
  have hM0p := hMp 0; have hMnp := hMp n
  have hint_nn : 0 ≤ ∫ ξ : ℝ, Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖ :=
    integral_nonneg fun ξ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  by_cases hmeas : AEStronglyMeasurable g volume
  swap
  · rw [invFourier1D_eq_zero_of_not_aestronglyMeasurable hmeas,
      show (0 : ℝ → ℂ) = fun _ ↦ 0 from rfl, iteratedDeriv_const]
    simp only [ite_self, norm_zero, seqWeight_apply]
    positivity
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hemp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hpow : Integrable (fun ξ : ℝ ↦ |ξ| ^ n * ‖g ξ‖) := by
    have hp := integrable_euclidNorm_pow_mul_norm hw hh
      ((hmeas.comp_measurePreserving hemp).congr (Filter.Eventually.of_forall fun _ ↦ rfl))
      (integrable_lift_fin1 hg) n
    refine ((hemp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hp).congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [euclidNorm_fin1]; rfl
  rw [iteratedDeriv_invFourier1D hw hh hg n x, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint_norm := norm_integral_le_integral_norm (μ := volume) (fun ξ : ℝ ↦
    (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ)
  have hnorm_eq : (fun ξ : ℝ ↦
      ‖(Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ‖) =
      fun ξ ↦ |ξ| ^ n * ‖g ξ‖ := by
    ext ξ
    have hre : (Complex.I * (ξ : ℂ) * (x : ℂ)).re = 0 := by simp
    rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  rw [hnorm_eq] at hint_norm
  have h2 : ∫ ξ : ℝ, |ξ| ^ n * ‖g ξ‖ ≤
      ∫ ξ : ℝ, ((M n / M 0) * h ^ n) * (Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖) := by
    refine integral_mono hpow (hg.const_mul _) fun ξ ↦ ?_
    have h1 := euclidNorm_pow_le_exp_assocFun1D (d := 1) hw hh n (fun _ ↦ ξ)
    rw [euclidNorm_fin1] at h1
    exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq (by ring)
  rw [integral_const_mul] at h2
  calc (2 * Real.pi)⁻¹ *
        ‖∫ ξ : ℝ, (Complex.I * (ξ : ℂ)) ^ n * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ‖
      ≤ (2 * Real.pi)⁻¹ *
          ((M n / M 0) * h ^ n * ∫ ξ : ℝ, Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖) :=
        mul_le_mul_of_nonneg_left (hint_norm.trans h2) (by positivity)
    _ = (2 * Real.pi)⁻¹ * (M 0)⁻¹ *
          (∫ ξ : ℝ, Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖) * seqWeight M h n := by
        rw [seqWeight_apply]; ring

/-- Lifting `invFourier1D g` to `Fin 1 → ℝ` yields `IsGlobalUltraBound M h`. -/
theorem isGlobalUltraBound_invFourier1D {M : ℕ → ℝ} (hw : IsWeightSeq1D M) {h : ℝ} (hh : 0 < h)
    {g : ℝ → ℂ} (hg : Integrable (fun ξ : ℝ ↦ Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖)) :
    IsGlobalUltraBound M h (fun x : Fin 1 → ℝ ↦ invFourier1D g (x 0)) := by
  rw [show (fun x : Fin 1 → ℝ ↦ invFourier1D g (x 0)) =
      invFourierPhys (fun ξ : Fin 1 → ℝ ↦ g (ξ 0))
    from funext fun x ↦ invFourier1D_eq_invFourierPhys g (x 0)]
  exact invFourierPhys_mem_globalUltraBound hw hh (integrable_lift_fin1 hg)

/-- One-dimensional global ultradifferentiable regularity of `invFourier1D g`. -/
theorem isGlobalUltraBound1D_of_invFourier1D {M : ℕ → ℝ} (hw : IsWeightSeq1D M)
    {h : ℝ} (hh : 0 < h) {g : ℝ → ℂ}
    (hg : Integrable (fun ξ : ℝ ↦ Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖)) :
    ContDiff ℝ ∞ (invFourier1D g) ∧
      ∃ C ≥ (0 : ℝ), ∀ (n : ℕ) (x : ℝ),
        ‖iteratedDeriv n (invFourier1D g) x‖ ≤ C * seqWeight M h n := by
  have hM0p := isPosSeq1D_iff.mp (isWeightSeq1D_iff.mp hw).1 0
  have hint_nn : 0 ≤ ∫ ξ : ℝ, Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖ :=
    integral_nonneg fun ξ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact ⟨(isGlobalUltraBound_iff.mp (isGlobalUltraBound_invFourier1D hw hh hg)).1.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ).contDiff,
    (2 * Real.pi)⁻¹ * (M 0)⁻¹ * ∫ ξ : ℝ, Real.exp (assocFun1D M (|ξ| / h)) * ‖g ξ‖,
    by positivity, fun n x ↦ norm_iteratedDeriv_invFourier1D_le hw hh hg n x⟩

/-- Differentiation under the integral sign for `invFourier1D g`. -/
theorem hasDerivAt_invFourier1D {g : ℝ → ℂ} (hg : Integrable g)
    (hg1 : Integrable (fun ξ : ℝ ↦ ‖ξ‖ * ‖g ξ‖)) (x : ℝ) :
    HasDerivAt (invFourier1D g)
      ((2 * Real.pi)⁻¹ • ∫ ξ : ℝ, Complex.I * (ξ : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ) x := by
  by_cases hmeas : AEStronglyMeasurable g volume
  swap
  · have hne : ∀ᵐ (ξ : ℝ) ∂(volume : Measure ℝ),
        Complex.I * (ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) ≠ 0 := by
      have hne0 : ∀ᵐ (ξ : ℝ) ∂(volume : Measure ℝ), ξ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with ξ hξ
      exact mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ))
        (Complex.exp_ne_zero _)
    have hnot := not_integrable_mul_of_not_aestronglyMeasurable
      (m := fun ξ : ℝ ↦ Complex.I * (ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
      hmeas (by fun_prop) hne
    rw [invFourier1D_eq_zero_of_not_aestronglyMeasurable hmeas, integral_undef hnot, smul_zero]
    exact hasDerivAt_const x (0 : ℂ)
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hemp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  let g1 : (Fin 1 → ℝ) → ℂ := g ∘ e
  have hg1_0 : Integrable (fun ξ : Fin 1 → ℝ ↦ ‖(1 : ℂ)‖ * ‖g1 ξ‖) :=
    ((hemp.integrable_comp_emb e.measurableEmbedding).mpr hg.norm).congr
      (Filter.Eventually.of_forall fun _ ↦ by
        simp only [g1, Function.comp_apply, norm_one, one_mul]; rfl)
  have hg1_1 : Integrable (fun ξ : Fin 1 → ℝ ↦ euclidNorm ξ * (‖(1 : ℂ)‖ * ‖g1 ξ‖)) :=
    ((hemp.integrable_comp_emb e.measurableEmbedding).mpr hg1).congr
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [g1, Function.comp_apply, euclidNorm_fin1, Real.norm_eq_abs, norm_one, one_mul]
        rfl)
  obtain ⟨D, hD, hDi⟩ := hasFDerivAt_fourierInvWeightIntegral (w := fun _ ↦ (1 : ℂ))
    continuous_const (hmeas.comp_measurePreserving hemp) hg1_0 hg1_1 (fun _ ↦ x)
  let L0 : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ
  have hcomp : invFourier1D g = (fourierInvWeightIntegral (fun _ ↦ (1 : ℂ)) g1) ∘ L0 := by
    ext y; rw [Function.comp_apply, invFourier1D_eq_invFourierPhys, invFourierPhys_def]
    simp [fourierInvWeightIntegral, g1, L0, e]
  have hd := (hD.comp x L0.hasFDerivAt).hasDerivAt
  rw [← hcomp] at hd
  convert hd using 1
  rw [ContinuousLinearMap.comp_apply, show L0 1 = Pi.single 0 1 by ext i; fin_cases i; rfl, hDi 0]
  dsimp only [fourierInvWeightIntegral]
  rw [show ((2 * Real.pi) ^ (-((1 : ℕ) : ℤ)) : ℝ) = (2 * Real.pi)⁻¹ by
    rw [Nat.cast_one, zpow_neg, zpow_one],
    ← hemp.integral_comp' (f := e) (fun ξ : ℝ ↦
      Complex.I * (ξ : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) * g ξ)]
  congr 2 with ξ; simp [e, mul_assoc]

end OneDimensional

end Papers.arxiv_2607_28112
