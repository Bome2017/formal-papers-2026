module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Vali Siadat, Wilfredo Urbina-Romero,
   "Notes on Orlicz Spaces and Interpolation", arXiv:2610.38455,
   https://arxiv.org/abs/2610.38455v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_38455.TorchinskyHelpers

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Threshold Decompositions and Endpoint Estimates for Torchinsky's Theorem

Threshold functions `u(t) = Φ⁻¹(Ψ(t)^ε)` and `u⁻¹(s) = Ψ⁻¹(Φ(s)^{1/ε})`, signed level
decompositions `f = f_u + f^u` with `f_u = sgn(f) · (u ∧ |f|)` and `f^u = f - f_u`, automatic
derivation of the endpoint power-quotient monotonicity/antitonicity of `Φ` from the inverse
scaling relation `Ψ⁻¹(t) = Φ⁻¹(t^ε) t^γ`, decomposition `L^Φ ⊆ L^{p₀} + L^{p₁}`, dyadic
layercake bounds for `0 < p < ∞`, and `q = ∞` endpoint bounds for Section 4 of M. Vali Siadat &
W. Urbina-Romero, *Notes on Orlicz Spaces and Interpolation* (`arXiv:2610.38455`).

## Main declarations

* `Papers.arxiv_2610_38455.threshInv`, `Papers.arxiv_2610_38455.thresh`:
  threshold functions `u⁻¹(s) = Ψ⁻¹(Φ(s)^{1/ε})` and `u(t) = Φ⁻¹(Ψ(t)^ε)`.
* `Papers.arxiv_2610_38455.monotoneOn_div_rpow_of_threshInv`,
  `Papers.arxiv_2610_38455.antitoneOn_div_rpow_of_threshInv`:
  monotonicity of `s ↦ Φ s / s ^ p₀` and antitonicity of `s ↦ Φ s / s ^ p₁` derived from `(2.6)`
  and the power-quotient hypotheses on `Ψ`.
* `Papers.arxiv_2610_38455.signedTruncBelow`, `Papers.arxiv_2610_38455.signedTruncAbove`:
  signed lower truncation `f_u` and upper remainder `f^u = f - f_u`.
* `Papers.arxiv_2610_38455.memOrlicz_decomp_memLp_add_memLp`:
  every `f ∈ L^Φ(μ)` decomposes as `f = f₀ + f₁` with `f₀ ∈ L^{p₀}(μ)` and `f₁ ∈ L^{p₁}(μ)`.
* `Papers.arxiv_2610_38455.lintegral_signedTruncAbove_two_mul_rpow_le_Ioi`:
  dyadic layercake bound on `∫ ‖f^{2u}‖^p dμ` valid for all `0 < p < ∞`.
* `Papers.arxiv_2610_38455.essSup_op_truncBelow_top_le`,
  `Papers.arxiv_2610_38455.essSup_op_truncAbove_le_of_pos_slope`,
  `Papers.arxiv_2610_38455.essSup_op_truncBelow_le_of_neg_slope`:
  endpoint distribution vanishing when `q = ∞`.

## Source correspondence

Corresponds to `OrliczSpacesVali.tex` (Section 4, lines 755–853):
* Signed truncation decomposition `f = f_u + f^u` (`OrliczSpacesVali.tex:755`):
  `signedTruncBelow`, `signedTruncAbove`, `signedTruncBelow_add_signedTruncAbove`,
  `memOrlicz_decomp_memLp_add_memLp`.
* Threshold functions `u(t)` and `u⁻¹(s)` (`OrliczSpacesVali.tex:766, 788–800, 825`):
  `thresh`, `threshInv`, `threshInv_div_rpow_eq`, `monotoneOn_div_rpow_of_threshInv`,
  `antitoneOn_div_rpow_of_threshInv`.
* Infinite-`q` endpoint bounds (`OrliczSpacesVali.tex:825–850`):
  `essSup_op_truncBelow_top_le`, `essSup_op_truncAbove_le_of_pos_slope`,
  `essSup_op_truncBelow_le_of_neg_slope`.

## Formalization Notes

* Line 825 (`OrliczSpacesVali.tex:825`): Prints `\Psi(s)/s^{p_1}` decreases where `\Phi(s)/s^{p_1}`
  is intended; both `Φ(s)/s^{p₀}` increasing and `Φ(s)/s^{p₁}` decreasing (`p₁ < ∞`) follow from
  `(2.6)` in `monotoneOn_div_rpow_of_threshInv` and `antitoneOn_div_rpow_of_threshInv`. See
  `README.md#formalization-notes` §5.4.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2610_38455

section ThresholdAndTruncations

/-- Inverse threshold function `u⁻¹(s) = Ψ⁻¹(Φ(s)^{1/ε})` for `s > 0`, extended by `0` on
`(-∞, 0]`. -/
@[expose] def threshInv (Φ Ψ : ℝ → ℝ) (ε s : ℝ) : ℝ :=
  if 0 < s then nFunctionInv Ψ (Φ s ^ (1 / ε)) else 0

/-- Threshold function `u(t) = Φ⁻¹(Ψ(t)^ε)` for `t > 0`, extended by `0` on `(-∞, 0]`. -/
@[expose] def thresh (Φ Ψ : ℝ → ℝ) (ε t : ℝ) : ℝ :=
  if 0 < t then nFunctionInv Φ (Ψ t ^ ε) else 0

/-- Evaluation of `threshInv` on `(0, ∞)`. -/
theorem threshInv_of_pos (Φ Ψ : ℝ → ℝ) (ε : ℝ) {s : ℝ} (hs : 0 < s) :
    threshInv Φ Ψ ε s = nFunctionInv Ψ (Φ s ^ (1 / ε)) :=
  ite_eq_left hs

/-- Evaluation of `thresh` on `(0, ∞)`. -/
theorem thresh_of_pos (Φ Ψ : ℝ → ℝ) (ε : ℝ) {t : ℝ} (ht : 0 < t) :
    thresh Φ Ψ ε t = nFunctionInv Φ (Ψ t ^ ε) :=
  ite_eq_left ht

/-- Strict positivity of `threshInv Φ Ψ ε s` for `s > 0`. -/
theorem threshInv_pos {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    (ε : ℝ) {s : ℝ} (hs : 0 < s) : 0 < threshInv Φ Ψ ε s := by
  simp only [threshInv, hs, ↓reduceIte]
  rw [← nFunctionInv_zero Ψ]
  exact hΨ.strictMonoOn_nFunctionInv (mem_Ici.2 le_rfl)
    (mem_Ici.2 (Real.rpow_nonneg (hΦ.nonneg s) _))
    (Real.rpow_pos_of_pos (hΦ.pos_of_ne_zero hs.ne') _)

/-- Strict positivity of `thresh Φ Ψ ε t` for `t > 0`. -/
theorem thresh_pos {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    (ε : ℝ) {t : ℝ} (ht : 0 < t) : 0 < thresh Φ Ψ ε t := by
  simp only [thresh, ht, ↓reduceIte]
  rw [← nFunctionInv_zero Φ]
  exact hΦ.strictMonoOn_nFunctionInv (mem_Ici.2 le_rfl)
    (mem_Ici.2 (Real.rpow_nonneg (hΨ.nonneg t) _))
    (Real.rpow_pos_of_pos (hΨ.pos_of_ne_zero ht.ne') _)

/-- `thresh` is a left inverse to `threshInv` on `(0, ∞)` when `ε ≠ 0`. -/
theorem thresh_threshInv {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {ε : ℝ} (hε : ε ≠ 0) {s : ℝ} (hs : 0 < s) :
    thresh Φ Ψ ε (threshInv Φ Ψ ε s) = s := by
  have ht : 0 < threshInv Φ Ψ ε s := threshInv_pos hΦ hΨ ε hs
  rw [thresh, ite_eq_left_iff.2 fun h ↦ (h ht).elim,
    threshInv, ite_eq_left_iff.2 fun h ↦ (h hs).elim,
    hΨ.apply_nFunctionInv (Real.rpow_nonneg (hΦ.nonneg s) _), one_div,
    Real.rpow_inv_rpow (hΦ.nonneg s) hε, hΦ.nFunctionInv_apply, abs_of_pos hs]

/-- `threshInv` is a left inverse to `thresh` on `(0, ∞)` when `ε ≠ 0`. -/
theorem threshInv_thresh {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {ε : ℝ} (hε : ε ≠ 0) {t : ℝ} (ht : 0 < t) :
    threshInv Φ Ψ ε (thresh Φ Ψ ε t) = t := by
  have hs : 0 < thresh Φ Ψ ε t := thresh_pos hΦ hΨ ε ht
  rw [threshInv, ite_eq_left_iff.2 fun h ↦ (h hs).elim,
    thresh, ite_eq_left_iff.2 fun h ↦ (h ht).elim,
    hΦ.apply_nFunctionInv (Real.rpow_nonneg (hΨ.nonneg t) _), one_div,
    Real.rpow_rpow_inv (hΨ.nonneg t) hε, hΨ.nFunctionInv_apply, abs_of_pos ht]

/-- `threshInv Φ Ψ ε` is strictly increasing on `(0, ∞)` when `ε > 0`. -/
theorem strictMonoOn_threshInv_of_pos {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {ε : ℝ} (hε : 0 < ε) : StrictMonoOn (threshInv Φ Ψ ε) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  simp only [threshInv, mem_Ioi.1 hs₁, mem_Ioi.1 hs₂, ↓reduceIte]
  refine hΨ.strictMonoOn_nFunctionInv
    (mem_Ici.2 (Real.rpow_nonneg (hΦ.nonneg s₁) _))
    (mem_Ici.2 (Real.rpow_nonneg (hΦ.nonneg s₂) _)) ?_
  exact Real.rpow_lt_rpow (hΦ.nonneg s₁)
    (hΦ.strictMonoOn_Ici (mem_Ici.2 (le_of_lt hs₁)) (mem_Ici.2 (le_of_lt hs₂)) hlt)
    (one_div_pos.2 hε)

/-- `threshInv Φ Ψ ε` is strictly decreasing on `(0, ∞)` when `ε < 0`. -/
theorem strictAntiOn_threshInv_of_neg {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {ε : ℝ} (hε : ε < 0) : StrictAntiOn (threshInv Φ Ψ ε) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  simp only [threshInv, mem_Ioi.1 hs₁, mem_Ioi.1 hs₂, ↓reduceIte]
  refine hΨ.strictMonoOn_nFunctionInv
    (mem_Ici.2 (Real.rpow_nonneg (hΦ.nonneg s₂) _))
    (mem_Ici.2 (Real.rpow_nonneg (hΦ.nonneg s₁) _)) ?_
  exact Real.rpow_lt_rpow_of_neg (hΦ.pos_of_ne_zero (mem_Ioi.1 hs₁).ne')
    (hΦ.strictMonoOn_Ici (mem_Ici.2 (le_of_lt hs₁)) (mem_Ici.2 (le_of_lt hs₂)) hlt)
    (one_div_neg.2 hε)

/-- Explicit power representation `u⁻¹(s) = s · Φ(s)^{γ/ε}` under `Ψ⁻¹(t) = Φ⁻¹(t^ε) t^γ`. -/
theorem threshInv_eq_mul_rpow {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {ε γ : ℝ} (hε : ε ≠ 0)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    {s : ℝ} (hs : 0 < s) :
    threshInv Φ Ψ ε s = s * Φ s ^ (γ / ε) := by
  rw [threshInv_of_pos Φ Ψ ε hs,
    hinv _ (Real.rpow_pos_of_pos (hΦ.pos_of_ne_zero hs.ne') _), one_div,
    Real.rpow_inv_rpow (hΦ.nonneg s) hε, hΦ.nFunctionInv_apply, abs_of_pos hs,
    ← Real.rpow_mul (hΦ.nonneg s), inv_mul_eq_div]

/-- Algebraic power-quotient identity `Ψ(u⁻¹(s)) / u⁻¹(s)^q = (Φ(s) / s^p)^{q/p}` when
`1/q = ε/p + γ`. -/
theorem threshInv_div_rpow_eq {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {ε γ : ℝ} (hε : ε ≠ 0)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hline : 1 / q = ε / p + γ)
    {s : ℝ} (hs : 0 < s) :
    Ψ (threshInv Φ Ψ ε s) / threshInv Φ Ψ ε s ^ q = (Φ s / s ^ p) ^ (q / p) := by
  set u := threshInv Φ Ψ ε s
  have hΨu : Ψ u = Φ s ^ (1 / ε) := by
    dsimp [u]
    rw [threshInv_of_pos Φ Ψ ε hs, hΨ.apply_nFunctionInv (Real.rpow_nonneg (hΦ.nonneg s) _)]
  have hu_eq : u = s * Φ s ^ (γ / ε) := threshInv_eq_mul_rpow hΦ hε hinv hs
  have hexp : 1 / ε - γ / ε * q = q / p := by
    have h1 : 1 - γ * q = ε * (q / p) := by
      have := congrArg (fun z ↦ z * q) hline
      field_simp at this ⊢
      linarith
    calc 1 / ε - γ / ε * q = (1 - γ * q) / ε := by ring
      _ = ε * (q / p) / ε := by rw [h1]
      _ = q / p := mul_div_cancel_left₀ _ hε
  have hΦs : 0 < Φ s := hΦ.pos_of_ne_zero hs.ne'
  have hpow_eq : Φ s ^ (1 / ε) / (s * Φ s ^ (γ / ε)) ^ q =
      Φ s ^ (1 / ε - γ / ε * q) / s ^ q := by
    rw [Real.mul_rpow hs.le (Real.rpow_nonneg hΦs.le _), ← Real.rpow_mul hΦs.le,
      mul_comm (s ^ q), ← div_div, ← Real.rpow_sub hΦs]
  rw [hΨu, hu_eq, hpow_eq, hexp, Real.div_rpow hΦs.le (Real.rpow_nonneg hs.le p),
    ← Real.rpow_mul hs.le, mul_div_cancel₀ _ hp.ne']

/-- Power-quotient identity `Φ(s) / s^p = u⁻¹(s)^{-p}` at an infinite target exponent `q = ∞`
(`0 = ε/p + γ`). -/
theorem div_rpow_eq_threshInv_rpow_neg {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {ε γ p : ℝ} (hε : ε ≠ 0) (hp : 0 < p) (hline : (0 : ℝ) = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    {s : ℝ} (hs : 0 < s) :
    Φ s / s ^ p = threshInv Φ Ψ ε s ^ (-p) := by
  have hγ : γ / ε = -(1 / p) := by
    have h1 : ε / p + γ = 0 := hline.symm
    have h2 : γ = -(ε / p) := eq_neg_of_add_eq_zero_right h1
    rw [h2, neg_div, div_div, mul_comm p ε, ← div_div, div_self hε]
  have hΦs : 0 < Φ s := hΦ.pos_of_ne_zero hs.ne'
  rw [threshInv_eq_mul_rpow hΦ hε hinv hs, hγ,
    Real.mul_rpow hs.le (Real.rpow_nonneg hΦs.le _), ← Real.rpow_mul hΦs.le,
    neg_mul_neg, one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_neg hs.le,
    div_eq_mul_inv, mul_comm]

/-- Explicit representation `u(t) = t · Ψ(t)^{-γ}` under `Ψ⁻¹(t) = Φ⁻¹(t^ε) t^γ`. -/
theorem thresh_eq_mul_rpow_neg {Φ Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {ε γ : ℝ} (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    {t : ℝ} (ht : 0 < t) :
    thresh Φ Ψ ε t = t * Ψ t ^ (-γ) := by
  have hΨt : 0 < Ψ t := hΨ.pos_of_ne_zero ht.ne'
  have h1 := hinv (Ψ t) hΨt
  rw [hΨ.nFunctionInv_apply, abs_of_pos ht] at h1
  dsimp [thresh]
  rw [ite_eq_left_iff.2 fun h ↦ (h ht).elim, Real.rpow_neg hΨt.le,
    ← div_eq_mul_inv, eq_div_iff (Real.rpow_pos_of_pos hΨt γ).ne']
  exact h1.symm

/-- Monotonicity of `s ↦ Φ s / s ^ p` on `(0, ∞)` derived from `(2.6)` when either `ε > 0` and
`Ψ(t)/t^q` is monotone, or `ε < 0` and `Ψ(t)/t^q` is antitone (or `q = ∞`). -/
theorem monotoneOn_div_rpow_of_threshInv {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {p : ℝ} {q : ℝ≥0∞} {ε γ : ℝ} (hp : 0 < p) (hq_pos : 0 < q)
    (hline : (1 / q).toReal = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    (h_cases : (0 < ε ∧ q ≠ ∞ ∧ MonotoneOn (fun t : ℝ ↦ Ψ t / t ^ q.toReal) (Ioi 0)) ∨
      (ε < 0 ∧ (q = ∞ ∨ AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ q.toReal) (Ioi 0)))) :
    MonotoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hs₁' : 0 < s₁ := hs₁
  have hs₂' : 0 < s₂ := hs₂
  rcases h_cases with ⟨hε, hq_top, hmono⟩ | ⟨hε, hq_inf_or_anti⟩
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
    have hline' : 1 / q.toReal = ε / p + γ := by simpa [ENNReal.toReal_div] using hline
    have hu_le := (strictMonoOn_threshInv_of_pos hΦ hΨ hε).monotoneOn hs₁ hs₂ hle
    have hq_le := hmono (threshInv_pos hΦ hΨ ε hs₁') (threshInv_pos hΦ hΨ ε hs₂') hu_le
    dsimp only at hq_le ⊢
    rw [threshInv_div_rpow_eq hΦ hΨ hε.ne' hinv hp hqr hline' hs₁',
      threshInv_div_rpow_eq hΦ hΨ hε.ne' hinv hp hqr hline' hs₂'] at hq_le
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (hΦ.nonneg s₁) (Real.rpow_nonneg hs₁'.le p)) _)
      hq_le (div_nonneg hp.le hqr.le)
    rwa [← Real.rpow_mul (div_nonneg (hΦ.nonneg s₁) (Real.rpow_nonneg hs₁'.le p)),
      ← Real.rpow_mul (div_nonneg (hΦ.nonneg s₂) (Real.rpow_nonneg hs₂'.le p)),
      div_mul_div_cancel₀ hp.ne', div_self hqr.ne', Real.rpow_one, Real.rpow_one] at h1
  · rcases eq_or_ne q ∞ with rfl | hq_top
    · have hline' : (0 : ℝ) = ε / p + γ := by simpa using hline
      have hu_ge := (strictAntiOn_threshInv_of_neg hΦ hΨ hε).antitoneOn hs₁ hs₂ hle
      dsimp only
      rw [div_rpow_eq_threshInv_rpow_neg hΦ hε.ne hp hline' hinv hs₁',
        div_rpow_eq_threshInv_rpow_neg hΦ hε.ne hp hline' hinv hs₂']
      exact Real.rpow_le_rpow_of_nonpos (threshInv_pos hΦ hΨ ε hs₂') hu_ge
        (neg_nonpos.2 hp.le)
    · have hanti := hq_inf_or_anti.resolve_left hq_top
      have hqr : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
      have hline' : 1 / q.toReal = ε / p + γ := by simpa [ENNReal.toReal_div] using hline
      have hu_ge := (strictAntiOn_threshInv_of_neg hΦ hΨ hε).antitoneOn hs₁ hs₂ hle
      have hq_le := hanti (threshInv_pos hΦ hΨ ε hs₂') (threshInv_pos hΦ hΨ ε hs₁') hu_ge
      dsimp only at hq_le ⊢
      rw [threshInv_div_rpow_eq hΦ hΨ hε.ne hinv hp hqr hline' hs₁',
        threshInv_div_rpow_eq hΦ hΨ hε.ne hinv hp hqr hline' hs₂'] at hq_le
      have h1 := Real.rpow_le_rpow
        (Real.rpow_nonneg (div_nonneg (hΦ.nonneg s₁) (Real.rpow_nonneg hs₁'.le p)) _)
        hq_le (div_nonneg hp.le hqr.le)
      rwa [← Real.rpow_mul (div_nonneg (hΦ.nonneg s₁) (Real.rpow_nonneg hs₁'.le p)),
        ← Real.rpow_mul (div_nonneg (hΦ.nonneg s₂) (Real.rpow_nonneg hs₂'.le p)),
        div_mul_div_cancel₀ hp.ne', div_self hqr.ne', Real.rpow_one, Real.rpow_one] at h1

/-- Antitonicity of `s ↦ Φ s / s ^ p` on `(0, ∞)` derived from `(2.6)` when either `ε > 0` and
`Ψ(t)/t^q` is antitone (or `q = ∞`), or `ε < 0` and `Ψ(t)/t^q` is monotone. -/
theorem antitoneOn_div_rpow_of_threshInv {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {p : ℝ} {q : ℝ≥0∞} {ε γ : ℝ} (hp : 0 < p) (hq_pos : 0 < q)
    (hline : (1 / q).toReal = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    (h_cases : (0 < ε ∧ (q = ∞ ∨ AntitoneOn (fun t : ℝ ↦ Ψ t / t ^ q.toReal) (Ioi 0))) ∨
      (ε < 0 ∧ q ≠ ∞ ∧ MonotoneOn (fun t : ℝ ↦ Ψ t / t ^ q.toReal) (Ioi 0))) :
    AntitoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hs₁' : 0 < s₁ := hs₁
  have hs₂' : 0 < s₂ := hs₂
  rcases h_cases with ⟨hε, hq_inf_or_anti⟩ | ⟨hε, hq_top, hmono⟩
  · rcases eq_or_ne q ∞ with rfl | hq_top
    · have hline' : (0 : ℝ) = ε / p + γ := by simpa using hline
      have hu_le := (strictMonoOn_threshInv_of_pos hΦ hΨ hε).monotoneOn hs₁ hs₂ hle
      dsimp only
      rw [div_rpow_eq_threshInv_rpow_neg hΦ hε.ne' hp hline' hinv hs₁',
        div_rpow_eq_threshInv_rpow_neg hΦ hε.ne' hp hline' hinv hs₂']
      exact Real.rpow_le_rpow_of_nonpos (threshInv_pos hΦ hΨ ε hs₁') hu_le
        (neg_nonpos.2 hp.le)
    · have hanti := hq_inf_or_anti.resolve_left hq_top
      have hqr : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
      have hline' : 1 / q.toReal = ε / p + γ := by simpa [ENNReal.toReal_div] using hline
      have hu_le := (strictMonoOn_threshInv_of_pos hΦ hΨ hε).monotoneOn hs₁ hs₂ hle
      have hq_ge := hanti (threshInv_pos hΦ hΨ ε hs₁') (threshInv_pos hΦ hΨ ε hs₂') hu_le
      dsimp only at hq_ge ⊢
      rw [threshInv_div_rpow_eq hΦ hΨ hε.ne' hinv hp hqr hline' hs₁',
        threshInv_div_rpow_eq hΦ hΨ hε.ne' hinv hp hqr hline' hs₂'] at hq_ge
      have h1 := Real.rpow_le_rpow
        (Real.rpow_nonneg (div_nonneg (hΦ.nonneg s₂) (Real.rpow_nonneg hs₂'.le p)) _)
        hq_ge (div_nonneg hp.le hqr.le)
      rwa [← Real.rpow_mul (div_nonneg (hΦ.nonneg s₂) (Real.rpow_nonneg hs₂'.le p)),
        ← Real.rpow_mul (div_nonneg (hΦ.nonneg s₁) (Real.rpow_nonneg hs₁'.le p)),
        div_mul_div_cancel₀ hp.ne', div_self hqr.ne', Real.rpow_one, Real.rpow_one] at h1
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq_pos.ne' hq_top
    have hline' : 1 / q.toReal = ε / p + γ := by simpa [ENNReal.toReal_div] using hline
    have hu_ge := (strictAntiOn_threshInv_of_neg hΦ hΨ hε).antitoneOn hs₁ hs₂ hle
    have hq_ge := hmono (threshInv_pos hΦ hΨ ε hs₂') (threshInv_pos hΦ hΨ ε hs₁') hu_ge
    dsimp only at hq_ge ⊢
    rw [threshInv_div_rpow_eq hΦ hΨ hε.ne hinv hp hqr hline' hs₁',
      threshInv_div_rpow_eq hΦ hΨ hε.ne hinv hp hqr hline' hs₂'] at hq_ge
    have h1 := Real.rpow_le_rpow
      (Real.rpow_nonneg (div_nonneg (hΦ.nonneg s₂) (Real.rpow_nonneg hs₂'.le p)) _)
      hq_ge (div_nonneg hp.le hqr.le)
    rwa [← Real.rpow_mul (div_nonneg (hΦ.nonneg s₂) (Real.rpow_nonneg hs₂'.le p)),
      ← Real.rpow_mul (div_nonneg (hΦ.nonneg s₁) (Real.rpow_nonneg hs₁'.le p)),
      div_mul_div_cancel₀ hp.ne', div_self hqr.ne', Real.rpow_one, Real.rpow_one] at h1

/-- Lower truncation `f_u = sgn(f) · (u ∧ |f|)`. -/
@[expose] def signedTruncBelow {α : Type*} (u : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  if |f x| ≤ u then f x else if 0 ≤ f x then u else -u

/-- Upper remainder `f^u = f - f_u`. -/
@[expose] def signedTruncAbove {α : Type*} (u : ℝ) (f : α → ℝ) (x : α) : ℝ :=
  f x - signedTruncBelow u f x

/-- Pointwise decomposition `f_u + f^u = f`. -/
theorem signedTruncBelow_add_signedTruncAbove {α : Type*} (u : ℝ) (f : α → ℝ) :
    signedTruncBelow u f + signedTruncAbove u f = f := by
  ext x
  simp [signedTruncBelow, signedTruncAbove]

/-- Pointwise absolute value of `signedTruncBelow u f` for `u > 0`. -/
theorem abs_signedTruncBelow {α : Type*} {u : ℝ} (hu : 0 < u) (f : α → ℝ) (x : α) :
    |signedTruncBelow u f x| = if |f x| ≤ u then |f x| else u := by
  dsimp [signedTruncBelow]
  split_ifs <;> simp [abs_of_pos hu, abs_of_neg (neg_lt_zero.2 hu)]

/-- Pointwise extended norm of `signedTruncBelow u f` for `u > 0`. -/
theorem enorm_signedTruncBelow_eq {α : Type*} {u : ℝ} (hu : 0 < u) (f : α → ℝ) (x : α) :
    ‖signedTruncBelow u f x‖ₑ = ENNReal.ofReal (if |f x| ≤ u then |f x| else u) := by
  rw [← ofReal_norm, Real.norm_eq_abs, abs_signedTruncBelow hu]

/-- Pointwise absolute value of `signedTruncAbove u f`. -/
theorem abs_signedTruncAbove {α : Type*} (u : ℝ) (f : α → ℝ) (x : α) :
    |signedTruncAbove u f x| = if u < |f x| then |f x| - u else 0 := by
  by_cases hle : |f x| ≤ u
  · have hnot : ¬u < |f x| := not_lt.2 hle
    simp [signedTruncAbove, signedTruncBelow, hle, hnot]
  · have hgt : u < |f x| := not_le.1 hle
    by_cases hnonneg : 0 ≤ f x
    · simp only [signedTruncAbove, signedTruncBelow, hle, hgt, hnonneg, ↓reduceIte]
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (by linarith [abs_of_nonneg hnonneg])]
    · have hneg : f x < 0 := lt_of_not_ge hnonneg
      simp only [signedTruncAbove, signedTruncBelow, hle, hgt, hnonneg, ↓reduceIte,
        sub_neg_eq_add]
      rw [abs_of_neg hneg, abs_of_neg (by linarith [abs_of_neg hneg])]
      ring

/-- Pointwise extended norm of `signedTruncAbove u f`. -/
theorem enorm_signedTruncAbove_eq {α : Type*} (u : ℝ) (f : α → ℝ) (x : α) :
    ‖signedTruncAbove u f x‖ₑ = ENNReal.ofReal (if u < |f x| then |f x| - u else 0) := by
  rw [← ofReal_norm, Real.norm_eq_abs, abs_signedTruncAbove u]

/-- Strong measurability of `signedTruncBelow u f`. -/
theorem aestronglyMeasurable_signedTruncBelow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : ℝ) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (signedTruncBelow u f) μ := by
  have hm : AEMeasurable f μ := hf.aemeasurable
  have heq : signedTruncBelow u f =ᵐ[μ]
      fun x ↦ if |hm.mk f x| ≤ u then hm.mk f x else if 0 ≤ hm.mk f x then u else -u := by
    filter_upwards [hm.ae_eq_mk] with x hx
    simp [signedTruncBelow, hx]
  refine AEStronglyMeasurable.congr ?_ heq.symm
  refine (hm.measurable_mk.ite (measurableSet_le (continuous_abs.measurable.comp hm.measurable_mk)
    measurable_const) ?_).aestronglyMeasurable
  exact measurable_const.ite (measurableSet_le measurable_const hm.measurable_mk) measurable_const

/-- Strong measurability of `signedTruncAbove u f`. -/
theorem aestronglyMeasurable_signedTruncAbove {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : ℝ) {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (signedTruncAbove u f) μ :=
  hf.sub (aestronglyMeasurable_signedTruncBelow u hf)

/-- Modular `L^p` bound on `signedTruncBelow u f` when `s ↦ Φ s / s ^ p` is antitone. -/
theorem lintegral_signedTruncBelow_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {p : ℝ} (hp : 0 < p)
    (hanti : AntitoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0))
    {u : ℝ} (hu : 0 < u) {f : α → ℝ} (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1) :
    ∫⁻ x, ‖signedTruncBelow u f x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (u ^ p / Φ u) := by
  have hΦu : 0 < Φ u := hΦ.pos_of_ne_zero hu.ne'
  have hpt : ∀ x, ‖signedTruncBelow u f x‖ₑ ^ p ≤
      ENNReal.ofReal (u ^ p / Φ u) * ENNReal.ofReal (Φ |f x|) := fun x ↦ by
    rw [enorm_signedTruncBelow_eq hu]
    split_ifs with hle
    · rcases eq_or_lt_of_le (abs_nonneg (f x)) with h0 | hpos
      · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp]; exact zero_le
      · have h1 := hanti (mem_Ioi.2 hpos) (mem_Ioi.2 hu) hle
        dsimp only at h1
        rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hu p) (Real.rpow_pos_of_pos hpos p)] at h1
        have h2 : |f x| ^ p ≤ (u ^ p / Φ u) * Φ |f x| := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hΦu]; linarith
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
          ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hu.le p) hΦu.le)]
        exact ENNReal.ofReal_le_ofReal h2
    · rw [ENNReal.ofReal_rpow_of_nonneg hu.le hp.le,
        ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hu.le p) hΦu.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hΦu]
      exact mul_le_mul_of_nonneg_left
        (hΦ.strictMonoOn_Ici.monotoneOn
          (mem_Ici.2 hu.le) (mem_Ici.2 (abs_nonneg _)) (not_le.1 hle).le)
        (Real.rpow_nonneg hu.le p)
  calc ∫⁻ x, ‖signedTruncBelow u f x‖ₑ ^ p ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (u ^ p / Φ u) * ENNReal.ofReal (Φ |f x|) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (u ^ p / Φ u) * ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (u ^ p / Φ u) * 1 := mul_le_mul_of_nonneg_left hmod zero_le
    _ = ENNReal.ofReal (u ^ p / Φ u) := mul_one _

/-- Modular `L^p` bound on `signedTruncAbove u f` when `s ↦ Φ s / s ^ p` is monotone. -/
theorem lintegral_signedTruncAbove_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {p : ℝ} (hp : 0 < p)
    (hmono : MonotoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0))
    {u : ℝ} (hu : 0 < u) {f : α → ℝ} (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1) :
    ∫⁻ x, ‖signedTruncAbove u f x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (u ^ p / Φ u) := by
  have hΦu : 0 < Φ u := hΦ.pos_of_ne_zero hu.ne'
  have hpt : ∀ x, ‖signedTruncAbove u f x‖ₑ ^ p ≤
      ENNReal.ofReal (u ^ p / Φ u) * ENNReal.ofReal (Φ |f x|) := fun x ↦ by
    rw [enorm_signedTruncAbove_eq u]
    split_ifs with hgt
    · have hpos : 0 < |f x| := hu.trans hgt
      have h1 := hmono (mem_Ioi.2 hu) (mem_Ioi.2 hpos) hgt.le
      dsimp only at h1
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hu p) (Real.rpow_pos_of_pos hpos p)] at h1
      have h2 : (|f x| - u) ^ p ≤ (u ^ p / Φ u) * Φ |f x| := by
        calc (|f x| - u) ^ p ≤ |f x| ^ p :=
              Real.rpow_le_rpow (sub_nonneg.2 hgt.le) (by linarith) hp.le
          _ ≤ (u ^ p / Φ u) * Φ |f x| := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hΦu]; linarith
      rw [ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 hgt.le) hp.le,
        ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hu.le p) hΦu.le)]
      exact ENNReal.ofReal_le_ofReal h2
    · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp]; exact zero_le
  calc ∫⁻ x, ‖signedTruncAbove u f x‖ₑ ^ p ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (u ^ p / Φ u) * ENNReal.ofReal (Φ |f x|) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (u ^ p / Φ u) * ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (u ^ p / Φ u) * 1 := mul_le_mul_of_nonneg_left hmod zero_le
    _ = ENNReal.ofReal (u ^ p / Φ u) := mul_one _

/-- Membership `signedTruncBelow u f ∈ L^p(μ)` (`0 < p ≤ ∞`) when `Φ(s)/s^p` is antitone. -/
theorem memLp_signedTruncBelow_of_antitone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {p : ℝ≥0∞} (hp_pos : 0 < p)
    (hanti : p ≠ ∞ → AntitoneOn (fun s : ℝ ↦ Φ s / s ^ p.toReal) (Ioi 0))
    {u : ℝ} (hu : 0 < u) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1) :
    MemLp (signedTruncBelow u f) p μ := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · rw [MemLp, eLpNorm_exponent_top]
    · refine (eLpNormEssSup_le_of_ae_eNorm_bound (C := ENNReal.ofReal u)
        (Eventually.of_forall fun x ↦ ?_)).trans_lt ENNReal.ofReal_lt_top
      rw [enorm_signedTruncBelow_eq hu]
      split_ifs with hle
      · exact ENNReal.ofReal_le_ofReal hle
      · exact le_rfl
    · exact aestronglyMeasurable_signedTruncBelow u hf
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hptop
    rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' hptop]
    · exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hpr.le)
        ((lintegral_signedTruncBelow_rpow_le hΦ hpr (hanti hptop) hu hmod).trans_lt
          ENNReal.ofReal_lt_top).ne
    · exact aestronglyMeasurable_signedTruncBelow u hf

/-- Membership `signedTruncAbove u f ∈ L^p(μ)` (`0 < p < ∞`) when `Φ(s)/s^p` is monotone. -/
theorem memLp_signedTruncAbove_of_monotone {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {p : ℝ≥0∞} (hp_pos : 0 < p) (hptop : p ≠ ∞)
    (hmono : MonotoneOn (fun s : ℝ ↦ Φ s / s ^ p.toReal) (Ioi 0))
    {u : ℝ} (hu : 0 < u) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1) :
    MemLp (signedTruncAbove u f) p μ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hptop
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_pos.ne' hptop]
  · exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hpr.le)
      ((lintegral_signedTruncAbove_rpow_le hΦ hpr hmono hu hmod).trans_lt ENNReal.ofReal_lt_top).ne
  · exact aestronglyMeasurable_signedTruncAbove u hf

/-- Decomposition `L^Φ(μ) ⊆ L^{p₀}(μ) + L^{p₁}(μ)` when `Φ(s)/s^{p₀ ⊓ p₁}` is monotone and
`Φ(s)/s^{p₀ ⊔ p₁}` is antitone (for finite `p₀ ⊔ p₁`). -/
theorem memOrlicz_decomp_memLp_add_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {p₀ p₁ : ℝ≥0∞} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (hp_ne : p₀ ≠ p₁)
    (hmono : MonotoneOn (fun s : ℝ ↦ Φ s / s ^ (p₀ ⊓ p₁).toReal) (Ioi 0))
    (hanti : (p₀ ⊔ p₁) ≠ ∞ → AntitoneOn (fun s : ℝ ↦ Φ s / s ^ (p₀ ⊔ p₁).toReal) (Ioi 0))
    {f : α → ℝ} (hf : MemOrlicz (toYoungFunction Φ) f μ) :
    ∃ f₀ f₁ : α → ℝ, MemLp f₀ p₀ μ ∧ MemLp f₁ p₁ μ ∧ f = f₀ + f₁ := by
  by_cases hnorm0 : eLuxemburgNorm (toYoungFunction Φ) f μ = 0
  · have hae : f =ᵐ[μ] 0 :=
      (eLuxemburgNorm_eq_zero_iff_ae_eq_zero hΦ.isYoungFunction hf.aestronglyMeasurable).1 hnorm0
    refine ⟨f, 0, ?_, MemLp.zero, (add_zero f).symm⟩
    exact (memLp_congr_ae hae).2 MemLp.zero
  · set c := (eLuxemburgNorm (toYoungFunction Φ) f μ).toReal
    have hc : 0 < c := ENNReal.toReal_pos hnorm0 hf.eLuxemburgNorm_lt_top.ne
    set g : α → ℝ := fun x ↦ c⁻¹ * f x
    have hg_meas : AEStronglyMeasurable g μ := hf.aestronglyMeasurable.const_smul c⁻¹
    have hmod_g : ∫⁻ x, ENNReal.ofReal (Φ |g x|) ∂μ ≤ 1 := by
      have hdiv := lintegral_div_eLuxemburgNorm_le_one hΦ.isYoungFunction
        hf.aestronglyMeasurable hnorm0 hf.eLuxemburgNorm_lt_top.ne
      refine (lintegral_congr fun x ↦ ?_).trans_le hdiv
      rw [toYoungFunction_apply]
      congr 2
      have hc_coe : ((eLuxemburgNorm (toYoungFunction Φ) f μ).toNNReal : ℝ) = c := rfl
      rw [NNReal.coe_div, coe_nnNorm, hc_coe, Real.norm_eq_abs]
      dsimp [g]
      rw [abs_mul, abs_inv, abs_of_pos hc, inv_mul_eq_div]
    rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
    · rw [inf_of_le_left hp_lt.le] at hmono
      rw [sup_of_le_right hp_lt.le] at hanti
      have hg₀ := memLp_signedTruncAbove_of_monotone hΦ hp₀ hp_lt.ne_top hmono zero_lt_one
        hg_meas hmod_g
      have hg₁ := memLp_signedTruncBelow_of_antitone hΦ hp₁ hanti zero_lt_one hg_meas hmod_g
      refine ⟨c • signedTruncAbove 1 g, c • signedTruncBelow 1 g,
        hg₀.const_smul c, hg₁.const_smul c, ?_⟩
      ext x
      have hsum := congrFun (signedTruncBelow_add_signedTruncAbove 1 g) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g] at hsum ⊢
      calc f x = c * (c⁻¹ * f x) := by field_simp [hc.ne']
        _ = c * (signedTruncBelow 1 g x + signedTruncAbove 1 g x) := by rw [hsum]
        _ = c * signedTruncAbove 1 g x + c * signedTruncBelow 1 g x := by ring
    · rw [inf_of_le_right hp_gt.le] at hmono
      rw [sup_of_le_left hp_gt.le] at hanti
      have hg₁ := memLp_signedTruncAbove_of_monotone hΦ hp₁ hp_gt.ne_top hmono zero_lt_one
        hg_meas hmod_g
      have hg₀ := memLp_signedTruncBelow_of_antitone hΦ hp₀ hanti zero_lt_one hg_meas hmod_g
      refine ⟨c • signedTruncBelow 1 g, c • signedTruncAbove 1 g,
        hg₀.const_smul c, hg₁.const_smul c, ?_⟩
      ext x
      have hsum := congrFun (signedTruncBelow_add_signedTruncAbove 1 g) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g] at hsum ⊢
      calc f x = c * (c⁻¹ * f x) := by field_simp [hc.ne']
        _ = c * (signedTruncBelow 1 g x + signedTruncAbove 1 g x) := by rw [hsum]
        _ = c * signedTruncBelow 1 g x + c * signedTruncAbove 1 g x := by ring

/-- Dyadic constant `max (2^p - 1)⁻¹ (max 1 (3^(1 - p)))` controlling `‖f^{2u}‖_p^p` for all
`0 < p < ∞`. -/
@[expose] def truncAboveRpowConst (p : ℝ) : ℝ :=
  max (2 ^ p - 1)⁻¹ (max 1 (3 ^ (1 - p)))

/-- Strict positivity of `truncAboveRpowConst p`. -/
theorem truncAboveRpowConst_pos (p : ℝ) : 0 < truncAboveRpowConst p :=
  lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_right _ _))

/-- Layercake bound on `∫⁻ x, ‖signedTruncAbove (2 * u) f x‖ₑ ^ p ∂μ` valid for every `0 < p < ∞`
and `u > 0`, integrating only over `(u, ∞)`. -/
theorem lintegral_signedTruncAbove_two_mul_rpow_le_Ioi {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {p u : ℝ} (hp : 0 < p) (hu : 0 < u) {f : α → ℝ}
    (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖signedTruncAbove (2 * u) f x‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (p * truncAboveRpowConst p) *
        ∫⁻ w in Ioi u, ENNReal.ofReal (w ^ (p - 1)) * μ {x | ENNReal.ofReal w < ‖f x‖ₑ} := by
  have hu2 : 0 < 2 * u := by linarith
  have h2p : 0 < (2 : ℝ) ^ p - 1 := sub_pos.2 (Real.one_lt_rpow (by norm_num) hp)
  have hC_pos : 0 < truncAboveRpowConst p := truncAboveRpowConst_pos p
  rw [lintegral_enorm_rpow_eq_layercake μ (aestronglyMeasurable_signedTruncAbove (2 * u) hf) hp,
    ENNReal.ofReal_mul hp.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  have hshift_set : ∀ s : ℝ, 0 < s →
      {x : α | ENNReal.ofReal s < ‖signedTruncAbove (2 * u) f x‖ₑ} =
        {x : α | ENNReal.ofReal (2 * u + s) < ‖f x‖ₑ} := by
    intro s hs
    ext x
    simp only [mem_ofPred_eq, enorm_signedTruncAbove_eq (2 * u), ← ofReal_norm, Real.norm_eq_abs]
    split_ifs with hgt
    · rw [ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 hgt),
        ENNReal.ofReal_lt_ofReal_iff (hu2.trans hgt)]
      constructor <;> intro h <;> linarith
    · simp only [ENNReal.ofReal_zero, not_lt_zero, false_iff, not_lt]
      exact ENNReal.ofReal_le_ofReal (by linarith [not_lt.1 hgt])
  have hsplit : Ioi (0 : ℝ) = Ioc 0 u ∪ Ioi u := (Ioc_union_Ioi_eq_Ioi hu.le).symm
  rw [hsplit, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
  have hlow : ∫⁻ s in Ioo 0 u,
      ENNReal.ofReal (s ^ (p - 1)) *
        μ {x | ENNReal.ofReal s < ‖signedTruncAbove (2 * u) f x‖ₑ} ≤
      ENNReal.ofReal (truncAboveRpowConst p) *
        ∫⁻ w in Ioo u (2 * u), ENNReal.ofReal (w ^ (p - 1)) *
          μ {x | ENNReal.ofReal w < ‖f x‖ₑ} := by
    have hlow1 : ∫⁻ s in Ioo 0 u,
        ENNReal.ofReal (s ^ (p - 1)) *
          μ {x | ENNReal.ofReal s < ‖signedTruncAbove (2 * u) f x‖ₑ} ≤
        ENNReal.ofReal (u ^ p / p) * μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ} := by
      calc ∫⁻ s in Ioo 0 u,
            ENNReal.ofReal (s ^ (p - 1)) *
              μ {x | ENNReal.ofReal s < ‖signedTruncAbove (2 * u) f x‖ₑ}
          ≤ ∫⁻ s in Ioo 0 u,
              ENNReal.ofReal (s ^ (p - 1)) * μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ} := by
            refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
            rw [hshift_set s hs.1]
            exact mul_le_mul_of_nonneg_left (measure_mono fun x hx ↦
              lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith [hs.1])) hx) zero_le
        _ = (∫⁻ s in Ioo 0 u, ENNReal.ofReal (s ^ (p - 1))) *
              μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ} :=
            lintegral_mul_const'' _ (ENNReal.measurable_ofReal.comp
              (measurable_id.pow_const (p - 1))).aemeasurable
        _ = ENNReal.ofReal (u ^ p / p) * μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ} := by
            rw [TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < p - 1) hu.le, sub_add_cancel]
    have hlow2 : ENNReal.ofReal ((2 ^ p - 1) / p * u ^ p) *
          μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ} ≤
        ∫⁻ w in Ioo u (2 * u),
          ENNReal.ofReal (w ^ (p - 1)) * μ {x | ENNReal.ofReal w < ‖f x‖ₑ} := by
      have hint_diff : ∫⁻ w in Ioo u (2 * u), ENNReal.ofReal (w ^ (p - 1)) =
          ENNReal.ofReal ((2 ^ p - 1) / p * u ^ p) := by
        have h_all := TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < p - 1) hu2.le
        have h_u := TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : -1 < p - 1) hu.le
        rw [sub_add_cancel] at h_all h_u
        have hunion : Ioo 0 (2 * u) = Ioc 0 u ∪ Ioo u (2 * u) :=
          (Ioc_union_Ioo_eq_Ioo hu.le (by linarith)).symm
        rw [hunion, lintegral_union measurableSet_Ioo
          (Ioc_disjoint_Ioi_same.mono_right Ioo_subset_Ioi_self),
          ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc, h_u] at h_all
        have heq_sum : ENNReal.ofReal ((2 * u) ^ p / p) =
            ENNReal.ofReal (u ^ p / p) + ENNReal.ofReal ((2 ^ p - 1) / p * u ^ p) := by
          rw [← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hu.le p) hp.le)
            (mul_nonneg (div_nonneg h2p.le hp.le) (Real.rpow_nonneg hu.le p))]
          congr 1
          rw [Real.mul_rpow zero_le_two hu.le]
          ring
        rw [heq_sum] at h_all
        exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 h_all
      calc ENNReal.ofReal ((2 ^ p - 1) / p * u ^ p) *
            μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ}
          = (∫⁻ w in Ioo u (2 * u), ENNReal.ofReal (w ^ (p - 1))) *
              μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ} := by rw [hint_diff]
        _ = ∫⁻ w in Ioo u (2 * u),
              ENNReal.ofReal (w ^ (p - 1)) * μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ} :=
            (lintegral_mul_const'' _ (ENNReal.measurable_ofReal.comp
              (measurable_id.pow_const (p - 1))).aemeasurable).symm
        _ ≤ ∫⁻ w in Ioo u (2 * u),
              ENNReal.ofReal (w ^ (p - 1)) * μ {x | ENNReal.ofReal w < ‖f x‖ₑ} :=
            setLIntegral_mono' measurableSet_Ioo fun w hw ↦
              mul_le_mul_of_nonneg_left (measure_mono fun x hx ↦
                lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hw.2.le) hx) zero_le
    calc ∫⁻ s in Ioo 0 u,
          ENNReal.ofReal (s ^ (p - 1)) *
            μ {x | ENNReal.ofReal s < ‖signedTruncAbove (2 * u) f x‖ₑ}
        ≤ ENNReal.ofReal ((2 ^ p - 1)⁻¹) *
            (ENNReal.ofReal ((2 ^ p - 1) / p * u ^ p) *
              μ {x | ENNReal.ofReal (2 * u) < ‖f x‖ₑ}) := by
          refine hlow1.trans ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 h2p.le)]
          have h_id : (2 ^ p - 1)⁻¹ * ((2 ^ p - 1) / p * u ^ p) = u ^ p / p := by
            field_simp [h2p.ne', hp.ne']
          rw [h_id]
      _ ≤ ENNReal.ofReal (truncAboveRpowConst p) *
            ∫⁻ w in Ioo u (2 * u),
              ENNReal.ofReal (w ^ (p - 1)) * μ {x | ENNReal.ofReal w < ‖f x‖ₑ} :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hlow2
  have hhigh : ∫⁻ s in Ioi u,
      ENNReal.ofReal (s ^ (p - 1)) *
        μ {x | ENNReal.ofReal s < ‖signedTruncAbove (2 * u) f x‖ₑ} ≤
      ENNReal.ofReal (truncAboveRpowConst p) *
        ∫⁻ w in Ioi (3 * u), ENNReal.ofReal (w ^ (p - 1)) *
          μ {x | ENNReal.ofReal w < ‖f x‖ₑ} := by
    have htrans : ∫⁻ s in Ioi u,
          ENNReal.ofReal ((2 * u + s) ^ (p - 1)) * μ {x | ENNReal.ofReal (2 * u + s) < ‖f x‖ₑ} =
        ∫⁻ w in Ioi (3 * u),
          ENNReal.ofReal (w ^ (p - 1)) * μ {x | ENNReal.ofReal w < ‖f x‖ₑ} := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      conv_rhs => rw [← lintegral_add_left_eq_self _ (2 * u)]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : u < s
      · have hwu : 3 * u < 2 * u + s := by linarith
        rw [indicator_of_mem (mem_Ioi.2 hs), indicator_of_mem (mem_Ioi.2 hwu)]
      · have hwu : ¬3 * u < 2 * u + s := by linarith
        rw [indicator_of_notMem hs, indicator_of_notMem hwu]
    rw [← htrans, ← lintegral_const_mul'' _ (by
      refine ((ENNReal.measurable_ofReal.comp
        ((measurable_const.add measurable_id).pow_const (p - 1))).mul ?_).aemeasurable
      exact Antitone.measurable fun s₁ s₂ hs ↦
        measure_mono fun x hx ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hx)]
    refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
    have hs_u : u < s := hs
    have hs0 : 0 < s := hu.trans hs_u
    rw [hshift_set s hs0, ← mul_assoc, ← ENNReal.ofReal_mul hC_pos.le]
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
    rcases le_or_gt 1 p with hp1 | hp1
    · calc s ^ (p - 1) ≤ (2 * u + s) ^ (p - 1) :=
            Real.rpow_le_rpow hs0.le (by linarith) (sub_nonneg.2 hp1)
        _ = 1 * (2 * u + s) ^ (p - 1) := (one_mul _).symm
        _ ≤ truncAboveRpowConst p * (2 * u + s) ^ (p - 1) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg (by linarith) _)
    · have h3s : (2 * u + s) / 3 ≤ s := by linarith
      have hw_pos : 0 < (2 * u + s) / 3 := by positivity
      calc s ^ (p - 1) ≤ ((2 * u + s) / 3) ^ (p - 1) :=
            Real.rpow_le_rpow_of_nonpos hw_pos h3s (sub_nonpos.2 hp1.le)
        _ = 3 ^ (1 - p) * (2 * u + s) ^ (p - 1) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num),
              Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub, mul_comm]
        _ ≤ truncAboveRpowConst p * (2 * u + s) ^ (p - 1) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
              (Real.rpow_nonneg (by linarith) _)
  calc (∫⁻ s in Ioo 0 u, ENNReal.ofReal (s ^ (p - 1)) *
          μ {x | ENNReal.ofReal s < ‖signedTruncAbove (2 * u) f x‖ₑ}) +
        (∫⁻ s in Ioi u, ENNReal.ofReal (s ^ (p - 1)) *
          μ {x | ENNReal.ofReal s < ‖signedTruncAbove (2 * u) f x‖ₑ})
      ≤ ENNReal.ofReal (truncAboveRpowConst p) *
          ((∫⁻ w in Ioo u (2 * u), ENNReal.ofReal (w ^ (p - 1)) *
              μ {x | ENNReal.ofReal w < ‖f x‖ₑ}) +
            (∫⁻ w in Ioi (3 * u), ENNReal.ofReal (w ^ (p - 1)) *
              μ {x | ENNReal.ofReal w < ‖f x‖ₑ})) := by
        rw [mul_add]; exact add_le_add hlow hhigh
    _ = ENNReal.ofReal (truncAboveRpowConst p) *
          ∫⁻ w in Ioo u (2 * u) ∪ Ioi (3 * u),
            ENNReal.ofReal (w ^ (p - 1)) * μ {x | ENNReal.ofReal w < ‖f x‖ₑ} := by
        rw [lintegral_union measurableSet_Ioi
          (disjoint_iff_inf_le.2 fun w hw ↦ by linarith [hw.1.2, mem_Ioi.1 hw.2])]
    _ ≤ ENNReal.ofReal (truncAboveRpowConst p) *
          ∫⁻ w in Ioi u, ENNReal.ofReal (w ^ (p - 1)) * μ {x | ENNReal.ofReal w < ‖f x‖ₑ} := by
        refine mul_le_mul_of_nonneg_left (lintegral_mono_set fun w hw ↦ ?_) zero_le
        rcases hw with hw1 | hw2
        · exact hw1.1
        · exact mem_Ioi.2 (by linarith [mem_Ioi.1 hw2])

end ThresholdAndTruncations

section TopEndpointBounds

/-- Endpoint bound when `q = ∞` and `p = ∞` (`γ = 0`) at threshold `2 · u(t)`. -/
theorem essSup_op_truncBelow_top_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {T : (α → ℝ) → (β → ℝ)} {D : Set (α → ℝ)}
    (hT : IsSublinearOn T D ν)
    {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ) {ε M K : ℝ}
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ (0 : ℝ))
    (hweak : HasWeakType T D μ ν ∞ ∞ M)
    {f : α → ℝ} (hf_mem : ∀ u : ℝ, 0 < u → signedTruncBelow u f ∈ D)
    (hf_meas : AEStronglyMeasurable f μ) (hMK : 2 * M ≤ K) {t : ℝ} (ht : 0 < t) :
    ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} = 0 := by
  have hu_pos : 0 < 2 * thresh Φ Ψ ε t := mul_pos zero_lt_two (thresh_pos hΦ hΨ ε ht)
  have hu_eq : 2 * thresh Φ Ψ ε t = 2 * t := by
    rw [thresh_eq_mul_rpow_neg hΨ hinv ht, neg_zero, Real.rpow_zero, mul_one]
  have hmeas_b : AEStronglyMeasurable (signedTruncBelow (2 * thresh Φ Ψ ε t) f) μ :=
    aestronglyMeasurable_signedTruncBelow _ hf_meas
  have hess : eLpNormEssSup (signedTruncBelow (2 * thresh Φ Ψ ε t) f) μ ≤
      ENNReal.ofReal (2 * t) := by
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
    rw [enorm_signedTruncBelow_eq hu_pos, hu_eq]
    split_ifs with hle
    · exact ENNReal.ofReal_le_ofReal hle
    · exact le_rfl
  have hlp : MemLp (signedTruncBelow (2 * thresh Φ Ψ ε t) f) ∞ μ := by
    rw [MemLp, eLpNorm_exponent_top]
    · exact hess.trans_lt ENNReal.ofReal_lt_top
    · exact hmeas_b
  have hw := hweak.2 (hf_mem _ hu_pos) hlp
  simp only [↓reduceIte] at hw
  rw [eLpNorm_exponent_top (hT.aestronglyMeasurable (hf_mem _ hu_pos)),
    eLpNorm_exponent_top hmeas_b] at hw
  have hbound : eLpNormEssSup (T (signedTruncBelow (2 * thresh Φ Ψ ε t) f)) ν ≤
      ENNReal.ofReal (K * t) := by
    calc eLpNormEssSup (T (signedTruncBelow (2 * thresh Φ Ψ ε t) f)) ν
        ≤ ENNReal.ofReal M * eLpNormEssSup (signedTruncBelow (2 * thresh Φ Ψ ε t) f) μ := hw
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * t) := mul_le_mul' le_rfl hess
      _ = ENNReal.ofReal (2 * M * t) := by
          rw [← ENNReal.ofReal_mul hweak.1]; congr 1; ring
      _ ≤ ENNReal.ofReal (K * t) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMK ht.le)
  rw [eLpNormEssSup_eq_essSup_eNorm] at hbound
  have hae : ∀ᵐ y ∂ν, ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ ≤
      ENNReal.ofReal (K * t) := by
    filter_upwards [ae_le_essSup (μ := ν)
      (f := fun y ↦ ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ)] with y hy
    exact hy.trans hbound
  simpa [not_le] using ae_iff.1 hae

/-- Endpoint bound when `q = ∞` and `0 < p < ∞` with `Φ(s) / s^p` monotone, at threshold
`2 · u(t)`. -/
theorem essSup_op_truncAbove_le_of_pos_slope {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {T : (α → ℝ) → (β → ℝ)}
    {D : Set (α → ℝ)} (hT : IsSublinearOn T D ν)
    {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {p M ε γ K : ℝ} (hp : 0 < p) (hline : (0 : ℝ) = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    (hmono : MonotoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0))
    (hweak : HasWeakType T D μ ν (ENNReal.ofReal p) ∞ M)
    {f : α → ℝ} (hf_mem : ∀ u : ℝ, 0 < u → signedTruncAbove u f ∈ D)
    (hf_meas : AEStronglyMeasurable f μ)
    (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1)
    (hMK : 2 * M ≤ K) {t : ℝ} (ht : 0 < t) :
    ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ} = 0 := by
  have hu0 : 0 < thresh Φ Ψ ε t := thresh_pos hΦ hΨ ε ht
  have hu_pos : 0 < 2 * thresh Φ Ψ ε t := mul_pos zero_lt_two hu0
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hppos : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hratio : (2 * thresh Φ Ψ ε t) ^ p / Φ (2 * thresh Φ Ψ ε t) ≤ (2 * t) ^ p := by
    have hΦ_le : Φ (thresh Φ Ψ ε t) ≤ Φ (2 * thresh Φ Ψ ε t) :=
      hΦ.strictMonoOn_Ici.monotoneOn (mem_Ici.2 hu0.le) (mem_Ici.2 hu_pos.le) (by linarith)
    have hΦu : Φ (thresh Φ Ψ ε t) = Ψ t ^ ε := by
      rw [thresh_of_pos Φ Ψ ε ht, hΦ.apply_nFunctionInv (Real.rpow_nonneg (hΨ.nonneg t) _)]
    have hu_eq : thresh Φ Ψ ε t = t * Ψ t ^ (-γ) := thresh_eq_mul_rpow_neg hΨ hinv ht
    have hΨt : 0 < Ψ t := hΨ.pos_of_ne_zero ht.ne'
    have hγ : -γ * p = ε := by
      have := congrArg (fun z ↦ z * p) hline
      field_simp at this ⊢; linarith
    have hr0 : thresh Φ Ψ ε t ^ p / Φ (thresh Φ Ψ ε t) = t ^ p := by
      rw [hΦu, hu_eq, Real.mul_rpow ht.le (Real.rpow_nonneg hΨt.le _),
        ← Real.rpow_mul hΨt.le, hγ, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hΨt ε).ne']
    calc (2 * thresh Φ Ψ ε t) ^ p / Φ (2 * thresh Φ Ψ ε t)
        ≤ (2 * thresh Φ Ψ ε t) ^ p / Φ (thresh Φ Ψ ε t) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le p) (hΦ.pos_of_ne_zero hu0.ne') hΦ_le
      _ = 2 ^ p * (thresh Φ Ψ ε t ^ p / Φ (thresh Φ Ψ ε t)) := by
          rw [Real.mul_rpow zero_le_two hu0.le, mul_div_assoc]
      _ = (2 * t) ^ p := by rw [hr0, Real.mul_rpow zero_le_two ht.le]
  have hlp_le : eLpNorm (signedTruncAbove (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * t) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hppos hptop, ENNReal.toReal_ofReal hp.le]
    · calc (∫⁻ x, ‖signedTruncAbove (2 * thresh Φ Ψ ε t) f x‖ₑ ^ p ∂μ) ^ (1 / p)
          ≤ ENNReal.ofReal ((2 * thresh Φ Ψ ε t) ^ p / Φ (2 * thresh Φ Ψ ε t)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (lintegral_signedTruncAbove_rpow_le hΦ hp hmono hu_pos hmod)
              (one_div_nonneg.2 hp.le)
        _ ≤ ENNReal.ofReal ((2 * t) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) (one_div_nonneg.2 hp.le)
        _ = ENNReal.ofReal (2 * t) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) p)
              (one_div_nonneg.2 hp.le), ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hp.ne', Real.rpow_one]
    · exact aestronglyMeasurable_signedTruncAbove _ hf_meas
  have hlp : MemLp (signedTruncAbove (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ :=
    hlp_le.trans_lt ENNReal.ofReal_lt_top
  have hw := hweak.2 (hf_mem _ hu_pos) hlp
  simp only [↓reduceIte] at hw
  rw [eLpNorm_exponent_top (hT.aestronglyMeasurable (hf_mem _ hu_pos))] at hw
  have hbound : eLpNormEssSup (T (signedTruncAbove (2 * thresh Φ Ψ ε t) f)) ν ≤
      ENNReal.ofReal (K * t) := by
    calc eLpNormEssSup (T (signedTruncAbove (2 * thresh Φ Ψ ε t) f)) ν
        ≤ ENNReal.ofReal M *
            eLpNorm (signedTruncAbove (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ := hw
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * t) := mul_le_mul' le_rfl hlp_le
      _ = ENNReal.ofReal (2 * M * t) := by
          rw [← ENNReal.ofReal_mul hweak.1]; congr 1; ring
      _ ≤ ENNReal.ofReal (K * t) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMK ht.le)
  rw [eLpNormEssSup_eq_essSup_eNorm] at hbound
  have hae : ∀ᵐ y ∂ν, ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ ≤
      ENNReal.ofReal (K * t) := by
    filter_upwards [ae_le_essSup (μ := ν)
      (f := fun y ↦ ‖T (signedTruncAbove (2 * thresh Φ Ψ ε t) f) y‖ₑ)] with y hy
    exact hy.trans hbound
  simpa [not_le] using ae_iff.1 hae

/-- Endpoint bound when `q = ∞` and `0 < p < ∞` with `Φ(s) / s^p` antitone, at threshold
`2 · u(t)`. -/
theorem essSup_op_truncBelow_le_of_neg_slope {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {T : (α → ℝ) → (β → ℝ)}
    {D : Set (α → ℝ)} (hT : IsSublinearOn T D ν)
    {Φ Ψ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hΨ : IsNFunction Ψ)
    {p M ε γ K : ℝ} (hp : 0 < p) (hline : (0 : ℝ) = ε / p + γ)
    (hinv : ∀ t : ℝ, 0 < t → nFunctionInv Ψ t = nFunctionInv Φ (t ^ ε) * t ^ γ)
    (hanti : AntitoneOn (fun s : ℝ ↦ Φ s / s ^ p) (Ioi 0))
    (hweak : HasWeakType T D μ ν (ENNReal.ofReal p) ∞ M)
    {f : α → ℝ} (hf_mem : ∀ u : ℝ, 0 < u → signedTruncBelow u f ∈ D)
    (hf_meas : AEStronglyMeasurable f μ)
    (hmod : ∫⁻ x, ENNReal.ofReal (Φ |f x|) ∂μ ≤ 1)
    (hMK : 2 * M ≤ K) {t : ℝ} (ht : 0 < t) :
    ν {y | ENNReal.ofReal (K * t) < ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ} = 0 := by
  have hu0 : 0 < thresh Φ Ψ ε t := thresh_pos hΦ hΨ ε ht
  have hu_pos : 0 < 2 * thresh Φ Ψ ε t := mul_pos zero_lt_two hu0
  have hptop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hppos : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hratio : (2 * thresh Φ Ψ ε t) ^ p / Φ (2 * thresh Φ Ψ ε t) ≤ (2 * t) ^ p := by
    have hΦ_le : Φ (thresh Φ Ψ ε t) ≤ Φ (2 * thresh Φ Ψ ε t) :=
      hΦ.strictMonoOn_Ici.monotoneOn (mem_Ici.2 hu0.le) (mem_Ici.2 hu_pos.le) (by linarith)
    have hΦu : Φ (thresh Φ Ψ ε t) = Ψ t ^ ε := by
      rw [thresh_of_pos Φ Ψ ε ht, hΦ.apply_nFunctionInv (Real.rpow_nonneg (hΨ.nonneg t) _)]
    have hu_eq : thresh Φ Ψ ε t = t * Ψ t ^ (-γ) := thresh_eq_mul_rpow_neg hΨ hinv ht
    have hΨt : 0 < Ψ t := hΨ.pos_of_ne_zero ht.ne'
    have hγ : -γ * p = ε := by
      have := congrArg (fun z ↦ z * p) hline
      field_simp at this ⊢; linarith
    have hr0 : thresh Φ Ψ ε t ^ p / Φ (thresh Φ Ψ ε t) = t ^ p := by
      rw [hΦu, hu_eq, Real.mul_rpow ht.le (Real.rpow_nonneg hΨt.le _),
        ← Real.rpow_mul hΨt.le, hγ, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hΨt ε).ne']
    calc (2 * thresh Φ Ψ ε t) ^ p / Φ (2 * thresh Φ Ψ ε t)
        ≤ (2 * thresh Φ Ψ ε t) ^ p / Φ (thresh Φ Ψ ε t) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hu_pos.le p) (hΦ.pos_of_ne_zero hu0.ne') hΦ_le
      _ = 2 ^ p * (thresh Φ Ψ ε t ^ p / Φ (thresh Φ Ψ ε t)) := by
          rw [Real.mul_rpow zero_le_two hu0.le, mul_div_assoc]
      _ = (2 * t) ^ p := by rw [hr0, Real.mul_rpow zero_le_two ht.le]
  have hlp_le : eLpNorm (signedTruncBelow (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * t) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hppos hptop, ENNReal.toReal_ofReal hp.le]
    · calc (∫⁻ x, ‖signedTruncBelow (2 * thresh Φ Ψ ε t) f x‖ₑ ^ p ∂μ) ^ (1 / p)
          ≤ ENNReal.ofReal ((2 * thresh Φ Ψ ε t) ^ p / Φ (2 * thresh Φ Ψ ε t)) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (lintegral_signedTruncBelow_rpow_le hΦ hp hanti hu_pos hmod)
              (one_div_nonneg.2 hp.le)
        _ ≤ ENNReal.ofReal ((2 * t) ^ p) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hratio) (one_div_nonneg.2 hp.le)
        _ = ENNReal.ofReal (2 * t) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) p)
              (one_div_nonneg.2 hp.le), ← Real.rpow_mul (by positivity),
              mul_one_div_cancel hp.ne', Real.rpow_one]
    · exact aestronglyMeasurable_signedTruncBelow _ hf_meas
  have hlp : MemLp (signedTruncBelow (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ :=
    hlp_le.trans_lt ENNReal.ofReal_lt_top
  have hw := hweak.2 (hf_mem _ hu_pos) hlp
  simp only [↓reduceIte] at hw
  rw [eLpNorm_exponent_top (hT.aestronglyMeasurable (hf_mem _ hu_pos))] at hw
  have hbound : eLpNormEssSup (T (signedTruncBelow (2 * thresh Φ Ψ ε t) f)) ν ≤
      ENNReal.ofReal (K * t) := by
    calc eLpNormEssSup (T (signedTruncBelow (2 * thresh Φ Ψ ε t) f)) ν
        ≤ ENNReal.ofReal M *
            eLpNorm (signedTruncBelow (2 * thresh Φ Ψ ε t) f) (ENNReal.ofReal p) μ := hw
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * t) := mul_le_mul' le_rfl hlp_le
      _ = ENNReal.ofReal (2 * M * t) := by
          rw [← ENNReal.ofReal_mul hweak.1]; congr 1; ring
      _ ≤ ENNReal.ofReal (K * t) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMK ht.le)
  rw [eLpNormEssSup_eq_essSup_eNorm] at hbound
  have hae : ∀ᵐ y ∂ν, ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ ≤
      ENNReal.ofReal (K * t) := by
    filter_upwards [ae_le_essSup (μ := ν)
      (f := fun y ↦ ‖T (signedTruncBelow (2 * thresh Φ Ψ ε t) f) y‖ₑ)] with y hy
    exact hy.trans hbound
  simpa [not_le] using ae_iff.1 hae

end TopEndpointBounds

end Papers.arxiv_2610_38455
