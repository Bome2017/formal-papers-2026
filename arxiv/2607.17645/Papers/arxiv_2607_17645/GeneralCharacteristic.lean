module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Bîrdac, Alexandru Fikl, Eva
   Kaslik, Raluca Mureșan, "Macroscopic Multistability and Bifurcations in Theta-Neuron
   Networks with Distributed Delays", arXiv:2607.17645, https://arxiv.org/abs/2607.17645.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2607_17645.KernelExamples
public import Papers.arxiv_2607_17645.Kernels
public import Papers.arxiv_2607_17645.Model

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.ImplicitFunction

/-!
# General Characteristic Equation, D-Partition Homotopy, and Dirac Kernel Crossings

This module formalizes the general spectral analysis of the scalar characteristic equation
`Δ_p(s, τ) = s^p + a - b L(τ s) = 0` (`p ≥ 1`, `a, b ∈ ℝ`) for admissible delay kernels `L`,
together with the explicit imaginary-axis crossings, transversality conditions, non-switching, and
stability-switching results in the discrete Dirac kernel case `L(ξ) = exp (-ξ)`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_17645.charDelta_zero_eq_zero_iff`,
  `Papers.arxiv_2607_17645.charDelta_zero_simple_iff`: characterization and simplicity of the
  zero root `s = 0` for admissible delay kernels.
* `Papers.arxiv_2607_17645.exists_pos_real_root_charDelta_of_lt`,
  `Papers.arxiv_2607_17645.isSpectrallyUnstable_charDelta_of_lt`: existence of a positive real
  root whenever `a < b`.
* `Papers.arxiv_2607_17645.norm_pow_le_of_charDelta_eq_zero`,
  `Papers.arxiv_2607_17645.isSpectrallyAsympStable_charDelta_of_Icc_no_imag`,
  `Papers.arxiv_2607_17645.isSpectrallyUnstable_charDelta_of_Ioo_no_imag`: uniform closed right
  half-plane root bounds and D-partition interval persistence lemmas.
* `Papers.arxiv_2607_17645.diracCritDelay1`,
  `Papers.arxiv_2607_17645.charDelta_one_dirac_imag_eq_zero_iff`,
  `Papers.arxiv_2607_17645.exists_branch_charDelta_one_dirac_transverse`,
  `Papers.arxiv_2607_17645.isSpectrallyAsympStable_charDelta_one_dirac_of_lt_crit`,
  `Papers.arxiv_2607_17645.isSpectrallyUnstable_charDelta_one_dirac_of_gt_crit`: critical
  delays, transversality, initial stability, and non-switching for the `p = 1` Dirac equation.
* `Papers.arxiv_2607_17645.diracCritFreq2`, `Papers.arxiv_2607_17645.diracCritDelay2`,
  `Papers.arxiv_2607_17645.charDelta_two_dirac_imag_eq_zero_iff`,
  `Papers.arxiv_2607_17645.exists_branch_charDelta_two_dirac_transverse`: critical frequencies,
  critical delays, and alternating transversality for the `p = 2` Dirac equation.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 3.2,
  Appendix A,
  Section 4.3,
  Section 5.4.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Complex

namespace Papers.arxiv_2607_17645

/-! ### Basic properties and zero-root characterization for admissible kernels -/

/-- Conjugate symmetry of `charDelta` for any Borel delay reference measure `μ`. -/
theorem charDelta_conj (p : ℕ) (a b : ℝ) (μ : Measure ℝ) (s : ℂ) (τ : ℝ) :
    charDelta p a b (laplaceStieltjes μ) (starRingEnd ℂ s) τ =
      starRingEnd ℂ (charDelta p a b (laplaceStieltjes μ) s τ) := by
  simp only [charDelta_apply, map_sub, map_add, map_pow, map_mul, Complex.conj_ofReal]
  rw [← laplaceStieltjes_conj μ ((τ : ℂ) * s), map_mul, Complex.conj_ofReal]

/-- Conjugate symmetry of `charDelta` for the Dirac Laplace–Stieltjes transform `exp (-ξ)`. -/
theorem charDelta_dirac_conj (p : ℕ) (a b : ℝ) (s : ℂ) (τ : ℝ) :
    charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) (starRingEnd ℂ s) τ =
      starRingEnd ℂ (charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) s τ) := by
  simp only [charDelta_apply, map_sub, map_add, map_pow, map_mul, Complex.conj_ofReal,
    ← Complex.exp_conj, map_neg]

/-- Equivalence between `laplaceStieltjes diracRefMeasure` and `exp (-ξ)` inside `charDelta`. -/
theorem charDelta_laplaceStieltjes_diracRef (p : ℕ) (a b : ℝ) (s : ℂ) (τ : ℝ) :
    charDelta p a b (laplaceStieltjes diracRefMeasure) s τ =
      charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) s τ := by
  simp only [charDelta_apply, laplaceStieltjes_diracRef]

/-- Value of `Δ_p(0, τ) = a - b` for an admissible delay kernel and `p ≥ 1`. -/
theorem charDelta_zero {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) (a b τ : ℝ) :
    charDelta p a b (laplaceStieltjes μ) 0 τ = ((a - b : ℝ) : ℂ) := by
  rw [charDelta_apply, zero_pow (Nat.one_le_iff_ne_zero.mp hp), zero_add, mul_zero,
    h.laplaceStieltjes_zero, mul_one, Complex.ofReal_sub]

/-- Zero-root characterization: for `p ≥ 1`, `s = 0` is a root iff `a = b`. -/
theorem charDelta_zero_eq_zero_iff {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) (a b τ : ℝ) :
    charDelta p a b (laplaceStieltjes μ) 0 τ = 0 ↔ a = b := by
  rw [charDelta_zero h hp, Complex.ofReal_eq_zero, sub_eq_zero]

/-- Complex derivative of `s ↦ Δ_p(s, τ)` wherever `-σ < τ * Re s`. -/
theorem hasDerivAt_charDelta {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (p : ℕ) (a b τ : ℝ) {s : ℂ} (hs : -σ < τ * s.re) :
    HasDerivAt (fun z : ℂ ↦ charDelta p a b (laplaceStieltjes μ) z τ)
      ((p : ℂ) * s ^ (p - 1) +
        (b : ℂ) * (τ : ℂ) * ∫ u, (u : ℂ) * Complex.exp (-((τ : ℂ) * s) * (u : ℂ)) ∂μ) s := by
  have hξ : -σ < ((τ : ℂ) * s).re := by simpa [Complex.re_ofReal_mul] using hs
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ p + (a : ℂ)) ((p : ℂ) * s ^ (p - 1)) s := by
    simpa using (hasDerivAt_pow p s).add_const (a : ℂ)
  have hmul : HasDerivAt (fun z : ℂ ↦ (τ : ℂ) * z) (τ : ℂ) s := by
    simpa using (hasDerivAt_id s).const_mul (τ : ℂ)
  have hL : HasDerivAt (fun z : ℂ ↦ laplaceStieltjes μ ((τ : ℂ) * z))
      ((-∫ u, (u : ℂ) * Complex.exp (-((τ : ℂ) * s) * (u : ℂ)) ∂μ) * (τ : ℂ)) s :=
    (h.hasDerivAt_laplaceStieltjes hξ).comp s hmul
  convert hpow.sub (hL.const_mul (b : ℂ)) using 1
  · ext z; rw [charDelta_apply]; rfl
  · ring

private lemma hasDerivAt_charDelta_zero_aux {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (p : ℕ) (a b τ : ℝ) :
    HasDerivAt (fun s : ℂ ↦ charDelta p a b (laplaceStieltjes μ) s τ)
      ((p : ℂ) * (0 : ℂ) ^ (p - 1) + (b : ℂ) * (τ : ℂ)) 0 := by
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ p + (a : ℂ)) ((p : ℂ) * (0 : ℂ) ^ (p - 1)) 0 := by
    simpa using (hasDerivAt_pow p (0 : ℂ)).add_const (a : ℂ)
  have hmul : HasDerivAt (fun z : ℂ ↦ (τ : ℂ) * z) (τ : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (τ : ℂ)
  have hL0 : HasDerivAt (laplaceStieltjes μ) (-1) ((τ : ℂ) * (0 : ℂ)) := by
    simpa [mul_zero] using h.hasDerivAt_laplaceStieltjes_zero
  convert hpow.sub ((hL0.comp (0 : ℂ) hmul).const_mul (b : ℂ)) using 1
  · ext z; rw [charDelta_apply]; rfl
  · ring

/-- Complex derivative of `s ↦ Δ₁(s, τ)` at `s = 0` equals `1 + b τ`. -/
theorem hasDerivAt_charDelta_zero_one {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (a b τ : ℝ) :
    HasDerivAt (fun s : ℂ ↦ charDelta 1 a b (laplaceStieltjes μ) s τ)
      ((1 + b * τ : ℝ) : ℂ) 0 := by
  convert hasDerivAt_charDelta_zero_aux h 1 a b τ using 1
  push_cast; simp

/-- Complex derivative of `s ↦ Δ_p(s, τ)` at `s = 0` equals `b τ` for `p ≥ 2`. -/
theorem hasDerivAt_charDelta_zero_ge_two {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 2 ≤ p) (a b τ : ℝ) :
    HasDerivAt (fun s : ℂ ↦ charDelta p a b (laplaceStieltjes μ) s τ) ((b * τ : ℝ) : ℂ) 0 := by
  have hp1 : p - 1 ≠ 0 := by omega
  convert hasDerivAt_charDelta_zero_aux h p a b τ using 1
  push_cast; simp [zero_pow hp1]

/-- Value of `deriv (fun s ↦ Δ₁(s, τ)) 0 = 1 + b τ`. -/
theorem deriv_charDelta_zero_one {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (a b τ : ℝ) :
    deriv (fun s : ℂ ↦ charDelta 1 a b (laplaceStieltjes μ) s τ) 0 = ((1 + b * τ : ℝ) : ℂ) :=
  (hasDerivAt_charDelta_zero_one h a b τ).deriv

/-- Value of `deriv (fun s ↦ Δ_p(s, τ)) 0 = b τ` for `p ≥ 2`. -/
theorem deriv_charDelta_zero_ge_two {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 2 ≤ p) (a b τ : ℝ) :
    deriv (fun s : ℂ ↦ charDelta p a b (laplaceStieltjes μ) s τ) 0 = ((b * τ : ℝ) : ℂ) :=
  (hasDerivAt_charDelta_zero_ge_two h hp a b τ).deriv

/-- Simplicity characterization of the zero root `s = 0` for an admissible delay kernel when
`p ≥ 1`, `b ≠ 0`, and `τ ≥ 0`. -/
theorem charDelta_zero_simple_iff {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) {a b τ : ℝ}
    (hb : b ≠ 0) (hτ : 0 ≤ τ) :
    (charDelta p a b (laplaceStieltjes μ) 0 τ = 0 ∧
        deriv (fun s : ℂ ↦ charDelta p a b (laplaceStieltjes μ) s τ) 0 ≠ 0) ↔
      a = b ∧ ((p = 1 ∧ 1 + b * τ ≠ 0) ∨ (2 ≤ p ∧ 0 < τ)) := by
  rw [charDelta_zero_eq_zero_iff h hp]
  rcases eq_or_lt_of_le hp with rfl | hp2
  · rw [deriv_charDelta_zero_one h a b τ]
    simp only [ne_eq, Complex.ofReal_eq_zero, true_and, show ¬ (2 ≤ 1) by omega, false_and,
      or_false]
  · have hp2' : 2 ≤ p := hp2
    rw [deriv_charDelta_zero_ge_two h hp2' a b τ]
    simp only [ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, hb, false_or,
      show p ≠ 1 by omega, false_and, hp2', true_and, false_or]
    exact ⟨fun ⟨hab, hne⟩ ↦ ⟨hab, lt_of_le_of_ne hτ (Ne.symm hne)⟩,
      fun ⟨hab, hpos⟩ ↦ ⟨hab, ne_of_gt hpos⟩⟩

/-! ### Existence of a positive real root for `a < b` -/

/-- For any admissible delay kernel, `p ≥ 1`, `τ ≥ 0`, and `a < b`, the characteristic equation
has at least one strictly positive real root. -/
theorem exists_pos_real_root_charDelta_of_lt {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) {a b τ : ℝ}
    (hτ : 0 ≤ τ) (hab : a < b) :
    ∃ x : ℝ, 0 < x ∧ charDelta p a b (laplaceStieltjes μ) (x : ℂ) τ = 0 := by
  let f : ℝ → ℝ := fun x ↦ x ^ p + a - b * (laplaceStieltjes μ ((τ * x : ℝ) : ℂ)).re
  have hf_eq : ∀ x : ℝ, 0 ≤ x →
      charDelta p a b (laplaceStieltjes μ) (x : ℂ) τ = (f x : ℂ) := by
    intro x hx
    have hL := h.laplaceStieltjes_ofReal_pos_le_one (mul_nonneg hτ hx)
    rw [charDelta_apply, show ((τ : ℂ) * (x : ℂ)) = ((τ * x : ℝ) : ℂ) from
      (Complex.ofReal_mul τ x).symm]
    apply Complex.ext
    · simp only [f, Complex.sub_re, Complex.add_re, ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
    · simp only [f, Complex.sub_im, Complex.add_im, ← Complex.ofReal_pow, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, hL.1, mul_zero, zero_mul, add_zero, sub_zero]
  have hf_cont : ContinuousOn f (Ici 0) := by
    have hmap : MapsTo (fun x : ℝ ↦ ((τ * x : ℝ) : ℂ)) (Ici 0) {ξ : ℂ | -σ < ξ.re} := by
      intro x hx
      simp only [mem_ofPred_eq, Complex.ofReal_re]
      linarith [mul_nonneg hτ (mem_Ici.mp hx), h.sigma_pos]
    have hL_cont : ContinuousOn (fun x : ℝ ↦ (laplaceStieltjes μ ((τ * x : ℝ) : ℂ)).re) (Ici 0) :=
      Complex.continuous_re.comp_continuousOn
        (h.continuousOn_laplaceStieltjes.comp
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn hmap)
    exact ((continuous_pow p).continuousOn.add continuousOn_const).sub
      (continuousOn_const.mul hL_cont)
  have hf0 : f 0 < 0 := by
    simp only [f, zero_pow (Nat.one_le_iff_ne_zero.mp hp), zero_add, mul_zero,
      Complex.ofReal_zero, h.laplaceStieltjes_zero, Complex.one_re, mul_one]
    linarith
  let R : ℝ := max 1 (max b 0 - a + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hfR : 0 < f R := by
    have hL := h.laplaceStieltjes_ofReal_pos_le_one (mul_nonneg hτ hR_pos.le)
    have hble : b * (laplaceStieltjes μ ((τ * R : ℝ) : ℂ)).re ≤ max b 0 := by
      rcases le_total 0 b with hb | hb
      · exact (mul_le_mul_of_nonneg_left hL.2.2 hb).trans (by rw [mul_one]; exact le_max_left _ _)
      · exact (mul_nonpos_of_nonpos_of_nonneg hb hL.2.1.le).trans (le_max_right _ _)
    have hpow : R ≤ R ^ p := by simpa using pow_le_pow_right₀ hR1 hp
    have hR2 : max b 0 - a + 1 ≤ R := le_max_right _ _
    dsimp only [f]; linarith
  obtain ⟨x, hx_Icc, hfx⟩ := intermediate_value_Icc hR_pos.le
    (hf_cont.mono Icc_subset_Ici_self) ⟨hf0.le, hfR.le⟩
  refine ⟨x, lt_of_le_of_ne hx_Icc.1 ?_, by rw [hf_eq x hx_Icc.1, hfx, Complex.ofReal_zero]⟩
  rintro rfl; linarith

/-- Whenever `a < b`, the characteristic equation is spectrally unstable for every `τ ≥ 0`. -/
theorem isSpectrallyUnstable_charDelta_of_lt {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) {a b τ : ℝ}
    (hτ : 0 ≤ τ) (hab : a < b) :
    IsSpectrallyUnstable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ) := by
  rw [isSpectrallyUnstable_iff]
  obtain ⟨x, hx_pos, hx_zero⟩ := exists_pos_real_root_charDelta_of_lt h hp hτ hab
  exact ⟨(x : ℂ), hx_zero, by simpa using hx_pos⟩

/-! ### Compactness and D-partition homotopy lemmas for admissible kernels -/

/-- Uniform norm-power bound `‖s‖^p ≤ |a| + |b|` for closed right-half-plane roots of `Δ_p`. -/
theorem norm_pow_le_of_charDelta_eq_zero {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} {a b τ : ℝ} {s : ℂ}
    (hτ : 0 ≤ τ) (hs_re : 0 ≤ s.re) (hzero : charDelta p a b (laplaceStieltjes μ) s τ = 0) :
    ‖s‖ ^ p ≤ |a| + |b| := by
  have heq : s ^ p = (b : ℂ) * laplaceStieltjes μ ((τ : ℂ) * s) - (a : ℂ) := by
    rw [charDelta_apply] at hzero; linear_combination hzero
  have hL : ‖laplaceStieltjes μ ((τ : ℂ) * s)‖ ≤ 1 :=
    h.norm_laplaceStieltjes_le_one (by simpa [Complex.re_ofReal_mul] using mul_nonneg hτ hs_re)
  calc
    ‖s‖ ^ p = ‖s ^ p‖ := (norm_pow s p).symm
    _ = ‖(b : ℂ) * laplaceStieltjes μ ((τ : ℂ) * s) - (a : ℂ)‖ := by rw [heq]
    _ ≤ ‖(b : ℂ) * laplaceStieltjes μ ((τ : ℂ) * s)‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
    _ = |b| * ‖laplaceStieltjes μ ((τ : ℂ) * s)‖ + |a| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |b| * 1 + |a| := by gcongr
    _ = |a| + |b| := by ring

/-- Uniform norm bound `‖s‖ ≤ max 1 (|a| + |b|)` for closed right-half-plane roots (`p ≥ 1`). -/
theorem norm_le_of_charDelta_eq_zero {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) {a b τ : ℝ} {s : ℂ}
    (hτ : 0 ≤ τ) (hs_re : 0 ≤ s.re) (hzero : charDelta p a b (laplaceStieltjes μ) s τ = 0) :
    ‖s‖ ≤ max 1 (|a| + |b|) := by
  by_cases h1 : ‖s‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · push Not at h1
    have hpow : ‖s‖ ≤ ‖s‖ ^ p := by simpa using pow_le_pow_right₀ h1.le hp
    exact (hpow.trans (norm_pow_le_of_charDelta_eq_zero h hτ hs_re hzero)).trans
      (le_max_right _ _)

/-- Joint continuity of `(τ, s) ↦ Δ_p(s, τ)` on the open set `{(τ, s) | -σ < τ * Re s}`. -/
theorem continuousOn_charDelta {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (p : ℕ) (a b : ℝ) :
    ContinuousOn (fun q : ℝ × ℂ ↦ charDelta p a b (laplaceStieltjes μ) q.2 q.1)
      {q : ℝ × ℂ | -σ < q.1 * q.2.re} := by
  have hmap : MapsTo (fun q : ℝ × ℂ ↦ (q.1 : ℂ) * q.2) {q : ℝ × ℂ | -σ < q.1 * q.2.re}
      {ξ : ℂ | -σ < ξ.re} := fun q hq ↦ by simpa [Complex.re_ofReal_mul] using hq
  have hL : ContinuousOn (fun q : ℝ × ℂ ↦ laplaceStieltjes μ ((q.1 : ℂ) * q.2))
      {q : ℝ × ℂ | -σ < q.1 * q.2.re} :=
    h.continuousOn_laplaceStieltjes.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn hmap
  have heq : (fun q : ℝ × ℂ ↦ charDelta p a b (laplaceStieltjes μ) q.2 q.1) =
      fun q : ℝ × ℂ ↦ q.2 ^ p + (a : ℂ) - (b : ℂ) * laplaceStieltjes μ ((q.1 : ℂ) * q.2) := by
    ext q; rw [charDelta_apply]
  rw [heq]
  exact (((continuous_snd.pow p).add continuous_const).continuousOn).sub
    (continuousOn_const.mul hL)

/-- Holomorphy of `s ↦ Δ_p(s, τ)` on the open right half-plane for `τ ≥ 0`. -/
theorem differentiableOn_charDelta {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (p : ℕ) (a b : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    DifferentiableOn ℂ (fun s : ℂ ↦ charDelta p a b (laplaceStieltjes μ) s τ)
      {s : ℂ | 0 < s.re} := fun s hs ↦ by
  have hs' : 0 < s.re := hs
  exact (hasDerivAt_charDelta h p a b τ
    (by linarith [mul_nonneg hτ hs'.le, h.sigma_pos])).differentiableAt.differentiableWithinAt

private lemma tendstoLocallyUniformlyOn_of_continuousAt_uncurry {q : ℝ → ℂ → ℂ} {τ₀ : ℝ}
    {Ω : Set ℂ} (hcont : ∀ z ∈ Ω, ContinuousAt (Function.uncurry q) (τ₀, z))
    {ι : Type*} {l : Filter ι} {τs : ι → ℝ} (hτs : Tendsto τs l (𝓝 τ₀)) :
    TendstoLocallyUniformlyOn (fun i z ↦ q (τs i) z) (q τ₀) l Ω := by
  rw [tendstoLocallyUniformlyOn_iff_filter]
  intro z hz
  rw [Metric.tendstoUniformlyOnFilter_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont z hz) (ε / 2) (half_pos hε)
  refine Filter.eventually_prod_iff.mpr ⟨_, hτs (Metric.ball_mem_nhds τ₀ hδ),
    _, nhdsWithin_le_nhds (Metric.ball_mem_nhds z hδ), @fun i hi w hw ↦ ?_⟩
  have h1 : dist (τs i, w) (τ₀, z) < δ := by rw [Prod.dist_eq]; exact max_lt hi hw
  have h2 : dist (τ₀, w) (τ₀, z) < δ := by rw [Prod.dist_eq, dist_self]; exact max_lt hδ hw
  calc
    dist (q τ₀ w) (q (τs i) w) ≤ dist (q τ₀ w) (q τ₀ z) + dist (q τ₀ z) (q (τs i) w) :=
      dist_triangle _ _ _
    _ = dist (q τ₀ w) (q τ₀ z) + dist (q (τs i) w) (q τ₀ z) := by rw [dist_comm (q τ₀ z)]
    _ < ε / 2 + ε / 2 := add_lt_add (hball h2) (hball h1)
    _ = ε := add_halves ε

private lemma isPreconnected_rhp : IsPreconnected {z : ℂ | 0 < z.re} := by
  have hconv : Convex ℝ {z : ℂ | 0 < z.re} := fun x hx y hy c d hc hd hcd ↦ by
    change 0 < (c • x + d • y).re
    rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [show d = 1 by linarith, zero_mul, zero_add, one_mul]; exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hc_pos hx) (mul_nonneg hd hy.le)
  exact hconv.isPreconnected

private lemma isCompact_rhp_closedBall (R : ℝ) : IsCompact {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} :=
  (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le continuous_norm continuous_const))
    (fun _ hz ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2)

private lemma imag_ne_zero_of_nonneg {p : ℕ} {a b τ : ℝ} {μ : Measure ℝ}
    (himag : ∀ ω : ℝ, 0 ≤ ω → charDelta p a b (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) τ ≠ 0) :
    ∀ ω : ℝ, charDelta p a b (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) τ ≠ 0 := by
  intro ω
  rcases le_total 0 ω with hω | hω
  · exact himag ω hω
  · intro hzero
    have hconj := charDelta_conj p a b μ (Complex.I * (ω : ℂ)) τ
    have hstar : starRingEnd ℂ (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) := by
      simp [mul_comm]
    rw [hstar, hzero, map_zero] at hconj
    exact himag (-ω) (neg_nonneg.mpr hω) hconj

private lemma tendsto_sub_div_add_two (a b : ℝ) :
    Tendsto (fun k : ℕ ↦ b - a / ((k : ℝ) + 2)) atTop (𝓝 b) := by
  have hdiv : Tendsto (fun k : ℕ ↦ a / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [sub_zero] using tendsto_const_nhds.sub hdiv

/-- D-partition stability persistence on a closed interval `[τ₁, τ₂] ⊆ [0, ∞)`: if `Δ_p` has no
purely imaginary roots for `τ ∈ [τ₁, τ₂]` and is spectrally asymptotically stable at one point
`τ₀ ∈ [τ₁, τ₂]`, then it is spectrally asymptotically stable on all of `[τ₁, τ₂]`. -/
theorem isSpectrallyAsympStable_charDelta_of_Icc_no_imag
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) {a b τ₁ τ₂ τ₀ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₀ : τ₀ ∈ Icc τ₁ τ₂)
    (hstab₀ : IsSpectrallyAsympStable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ₀))
    (himag : ∀ τ ∈ Icc τ₁ τ₂, ∀ ω : ℝ, 0 ≤ ω →
      charDelta p a b (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) τ ≠ 0) :
    ∀ τ ∈ Icc τ₁ τ₂,
      IsSpectrallyAsympStable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ) := by
  rw [isSpectrallyAsympStable_iff] at hstab₀
  intro τ hτ
  rw [isSpectrallyAsympStable_iff]
  intro s hs
  by_contra hge; push Not at hge
  let γ : ℝ → ℝ := fun t ↦ (1 - t) * τ₀ + t * τ
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Icc τ₁ τ₂ := fun t ht ↦
    ⟨by dsimp [γ]; nlinarith [ht.1, ht.2, hτ₀.1, hτ.1],
      by dsimp [γ]; nlinarith [ht.1, ht.2, hτ₀.2, hτ.2]⟩
  have hγ_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ γ t := fun t ht ↦ hτ₁.trans (hγ_mem t ht).1
  let q : ℝ → ℂ → ℂ := fun t z ↦ charDelta p a b (laplaceStieltjes μ) z (γ t)
  let R : ℝ := max 1 (|a| + |b|)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ z : ℂ, 0 ≤ z.re ∧ q t z = 0}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, s, hge, by simpa [q, γ] using hs⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let ts : ℝ := sInf S
  have hts_mem : ts ∈ Icc (0 : ℝ) 1 :=
    ⟨le_csInf hS_ne fun _ ht ↦ ht.1.1, csInf_le hS_bdd ⟨⟨zero_le_one, le_rfl⟩, s, hge,
      by simpa [q, γ] using hs⟩⟩
  obtain ⟨u, _, hu_tend, hu_mem⟩ := exists_seq_tendsto_sInf hS_ne hS_bdd
  choose zs hzs_re hzs_eq using fun n ↦ (hu_mem n).2
  have hzs_K : ∀ n, zs n ∈ {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R} := fun n ↦
    ⟨hzs_re n, norm_le_of_charDelta_eq_zero h hp (hγ_nonneg (u n) (hu_mem n).1) (hzs_re n)
      (hzs_eq n)⟩
  obtain ⟨z₀, hz₀_K, φ, hφ_mono, hφ_tend⟩ := (isCompact_rhp_closedBall R).isSeqCompact hzs_K
  have hopen_U : IsOpen {p : ℝ × ℂ | -σ < p.1 * p.2.re} :=
    isOpen_lt continuous_const (continuous_fst.mul (Complex.continuous_re.comp continuous_snd))
  have hq_contAt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, 0 ≤ z.re →
      ContinuousAt (Function.uncurry q) (t, z) := fun t ht z hz ↦ by
    have hmem : (γ t, z) ∈ {p : ℝ × ℂ | -σ < p.1 * p.2.re} := by
      simp only [mem_ofPred_eq]; linarith [mul_nonneg (hγ_nonneg t ht) hz, h.sigma_pos]
    have hγ_cont : Continuous (fun p : ℝ × ℂ ↦ (γ p.1, p.2)) :=
      (((continuous_const.sub continuous_fst).mul continuous_const).add
        (continuous_fst.mul continuous_const)).prodMk continuous_snd
    exact ((continuousOn_charDelta h p a b).continuousAt (hopen_U.mem_nhds hmem)).comp_of_eq
      hγ_cont.continuousAt rfl
  have hz₀_eq : q ts z₀ = 0 := by
    have hpair : Tendsto (fun k ↦ (u (φ k), zs (φ k))) atTop (𝓝 (ts, z₀)) := by
      rw [nhds_prod_eq]
      exact (hu_tend.comp hφ_mono.tendsto_atTop).prodMk hφ_tend
    exact tendsto_nhds_unique ((hq_contAt ts hts_mem z₀ hz₀_K.1).tendsto.comp hpair)
      (tendsto_const_nhds.congr fun k ↦ (hzs_eq (φ k)).symm)
  have hts_pos : 0 < ts := lt_of_le_of_ne hts_mem.1 fun h0eq ↦ by
    linarith [hz₀_K.1, hstab₀ z₀ (by simpa [q, γ, ← h0eq] using hz₀_eq)]
  have hz₀_re_pos : 0 < z₀.re := lt_of_le_of_ne hz₀_K.1 fun hre0 ↦ by
    have hzim : z₀ = Complex.I * (z₀.im : ℂ) := by apply Complex.ext <;> simp [hre0.symm]
    exact imag_ne_zero_of_nonneg (himag (γ ts) (hγ_mem ts hts_mem)) z₀.im (hzim ▸ hz₀_eq)
  let tseq : ℕ → ℝ := fun k ↦ ts - ts / ((k : ℝ) + 2)
  have htseq_mem : ∀ k : ℕ, tseq k ∈ Ico (0 : ℝ) ts := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    refine ⟨?_, by dsimp [tseq]; linarith [div_pos hts_pos (by linarith : (0 : ℝ) < k + 2)]⟩
    dsimp [tseq]; linarith [div_le_div_of_nonneg_left hts_pos.le (by norm_num) hk2]
  let Ω : Set ℂ := {z : ℂ | 0 < z.re}
  have hF : ∀ᶠ k in atTop, DifferentiableOn ℂ (q (tseq k)) Ω := Eventually.of_forall fun k ↦
    differentiableOn_charDelta h p a b (hγ_nonneg _ ⟨(htseq_mem k).1,
      (htseq_mem k).2.le.trans hts_mem.2⟩)
  have hconv : TendstoLocallyUniformlyOn (fun k z ↦ q (tseq k) z) (q ts) atTop Ω :=
    tendstoLocallyUniformlyOn_of_continuousAt_uncurry
      (fun z hz ↦ hq_contAt ts hts_mem z (le_of_lt hz)) (tendsto_sub_div_add_two ts ts)
  have hnc : ¬ ∀ z ∈ Ω, q ts z = 0 := fun hall ↦ by
    have hle := norm_le_of_charDelta_eq_zero h hp (hγ_nonneg ts hts_mem)
      (by simp only [Complex.ofReal_re]; positivity)
      (hall ((R + 1 : ℝ) : ℂ) (by simp only [Ω, mem_ofPred_eq, Complex.ofReal_re]; positivity))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle; linarith
  obtain ⟨k, ⟨z, ⟨hz_re, _⟩, hz_eq⟩⟩ := (TauCeti.hurwitz_eventually_exists_eq_zero
    (isOpen_lt continuous_const Complex.continuous_re) isPreconnected_rhp hF hconv
    hz₀_re_pos hz₀_eq hnc zero_lt_one).exists
  exact absurd (csInf_le hS_bdd ⟨⟨(htseq_mem k).1, (htseq_mem k).2.le.trans hts_mem.2⟩,
    z, hz_re.le, hz_eq⟩) (not_le.mpr (htseq_mem k).2)

private lemma isSpectrallyAsympStable_of_not_unstable_of_no_imag {p : ℕ} {a b τ : ℝ}
    {μ : Measure ℝ}
    (hnot : ¬ IsSpectrallyUnstable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ))
    (himag : ∀ ω : ℝ, 0 ≤ ω → charDelta p a b (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) τ ≠ 0) :
    IsSpectrallyAsympStable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ) := by
  rw [isSpectrallyAsympStable_iff]
  intro s hs
  have hle : s.re ≤ 0 := by
    by_contra hpos; push Not at hpos
    exact hnot ((isSpectrallyUnstable_iff _).mpr ⟨s, hs, hpos⟩)
  refine lt_of_le_of_ne hle fun hre0 ↦ ?_
  have hzim : s = Complex.I * (s.im : ℂ) := by apply Complex.ext <;> simp [hre0]
  exact imag_ne_zero_of_nonneg himag s.im (hzim ▸ hs)

/-- D-partition instability persistence on an open interval `(τ₁, τ₂) ⊆ (0, ∞)` without purely
imaginary roots. -/
theorem isSpectrallyUnstable_charDelta_of_Ioo_no_imag
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) {a b τ₁ τ₂ τ₀ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₀ : τ₀ ∈ Ioo τ₁ τ₂)
    (hunstab₀ : IsSpectrallyUnstable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ₀))
    (himag : ∀ τ ∈ Ioo τ₁ τ₂, ∀ ω : ℝ, 0 ≤ ω →
      charDelta p a b (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) τ ≠ 0) :
    ∀ τ ∈ Ioo τ₁ τ₂, IsSpectrallyUnstable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ) := by
  intro τ hτ
  by_contra hnot
  have hstab := isSpectrallyAsympStable_of_not_unstable_of_no_imag hnot (himag τ hτ)
  have hsub : Icc (min τ τ₀) (max τ τ₀) ⊆ Ioo τ₁ τ₂ := fun t ht ↦
    ⟨lt_of_lt_of_le (lt_min hτ.1 hτ₀.1) ht.1, lt_of_le_of_lt ht.2 (max_lt hτ.2 hτ₀.2)⟩
  have hstab₀ := isSpectrallyAsympStable_charDelta_of_Icc_no_imag h hp
    (hτ₁.trans (lt_min hτ.1 hτ₀.1).le) ⟨min_le_left _ _, le_max_left _ _⟩ hstab
    (fun t ht ↦ himag t (hsub ht)) τ₀ ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨s₀, hs₀_zero, hs₀_pos⟩ := (isSpectrallyUnstable_iff _).mp hunstab₀
  linarith [(isSpectrallyAsympStable_iff _).mp hstab₀ s₀ hs₀_zero]

/-- D-partition instability persistence on a closed interval `[τ₁, τ₂] ⊆ [0, ∞)` without purely
imaginary roots. -/
theorem isSpectrallyUnstable_charDelta_of_Icc_no_imag
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) {p : ℕ} (hp : 1 ≤ p) {a b τ₁ τ₂ τ₀ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₀ : τ₀ ∈ Icc τ₁ τ₂)
    (hunstab₀ : IsSpectrallyUnstable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ₀))
    (himag : ∀ τ ∈ Icc τ₁ τ₂, ∀ ω : ℝ, 0 ≤ ω →
      charDelta p a b (laplaceStieltjes μ) (Complex.I * (ω : ℂ)) τ ≠ 0) :
    ∀ τ ∈ Icc τ₁ τ₂, IsSpectrallyUnstable (fun s ↦ charDelta p a b (laplaceStieltjes μ) s τ) := by
  intro τ hτ
  by_contra hnot
  have hstab := isSpectrallyAsympStable_of_not_unstable_of_no_imag hnot (himag τ hτ)
  have hstab₀ := isSpectrallyAsympStable_charDelta_of_Icc_no_imag h hp hτ₁ hτ hstab himag τ₀ hτ₀
  obtain ⟨s₀, hs₀_zero, hs₀_pos⟩ := (isSpectrallyUnstable_iff _).mp hunstab₀
  linarith [(isSpectrallyAsympStable_iff _).mp hstab₀ s₀ hs₀_zero]

/-! ### Implicit root branch helper for the Dirac characteristic equation -/

/-- Complex derivative of the Dirac characteristic function `s ↦ s^p + a - b exp (-τ s)`. -/
theorem hasDerivAt_charDelta_dirac (p : ℕ) (a b τ : ℝ) (s : ℂ) :
    HasDerivAt (fun z : ℂ ↦ charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) z τ)
      ((p : ℂ) * s ^ (p - 1) + (b : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * s)) s := by
  have hpow : HasDerivAt (fun z : ℂ ↦ z ^ p + (a : ℂ)) ((p : ℂ) * s ^ (p - 1)) s := by
    simpa using (hasDerivAt_pow p s).add_const (a : ℂ)
  have hexp : HasDerivAt (fun z : ℂ ↦ Complex.exp (-((τ : ℂ) * z)))
      (Complex.exp (-((τ : ℂ) * s)) * (-(τ : ℂ))) s := by
    have hlin : HasDerivAt (fun z : ℂ ↦ -((τ : ℂ) * z)) (-(τ : ℂ)) s := by
      have h0 : HasDerivAt (fun z : ℂ ↦ -(τ : ℂ) * z) (-(τ : ℂ)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(τ : ℂ))
      convert h0 using 1; ext z; ring
    exact hlin.cexp
  convert hpow.sub (hexp.const_mul (b : ℂ)) using 1
  · ext z; rw [charDelta_apply]; rfl
  · ring_nf

private lemma exists_dirac_implicit_branch (p : ℕ) (a b τ₀ : ℝ) (z₀ : ℂ)
    (hzero : charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) z₀ τ₀ = 0)
    (hdz : (p : ℂ) * z₀ ^ (p - 1) + (b : ℂ) * (τ₀ : ℂ) * Complex.exp (-(τ₀ : ℂ) * z₀) ≠ 0) :
    ∃ s : ℝ → ℂ, s τ₀ = z₀ ∧
      (∀ᶠ τ in 𝓝 τ₀, charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) (s τ) τ = 0) ∧
      HasDerivAt s
        (-(((b : ℂ) * z₀ * Complex.exp (-(τ₀ : ℂ) * z₀)) /
          ((p : ℂ) * z₀ ^ (p - 1) + (b : ℂ) * (τ₀ : ℂ) * Complex.exp (-(τ₀ : ℂ) * z₀)))) τ₀ ∧
      (∃ r > 0, ∃ δ > 0, ∀ τ : ℝ, |τ - τ₀| < δ → ∀ z ∈ Metric.ball z₀ r,
        charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) z τ = 0 ↔ z = s τ) := by
  let G : ℂ × ℂ → ℂ := fun q ↦ q.2 ^ p + (a : ℂ) - (b : ℂ) * Complex.exp (-q.1 * q.2)
  let dz : ℂ := (p : ℂ) * z₀ ^ (p - 1) + (b : ℂ) * (τ₀ : ℂ) * Complex.exp (-(τ₀ : ℂ) * z₀)
  let dτ : ℂ := (b : ℂ) * z₀ * Complex.exp (-(τ₀ : ℂ) * z₀)
  have hG_diff : ∀ q : ℂ × ℂ, DifferentiableAt ℂ G q := fun q ↦
    ((differentiableAt_snd.pow p).add (differentiableAt_const _)).sub
      ((differentiableAt_const _).mul (differentiableAt_fst.neg.mul differentiableAt_snd).cexp)
  have hG_zero : G ((τ₀ : ℂ), z₀) = 0 := by simpa [G, charDelta_apply, neg_mul] using hzero
  have hG_z : HasDerivAt (fun z : ℂ ↦ G ((τ₀ : ℂ), z)) dz z₀ := by
    simpa [G, dz, charDelta_apply, neg_mul] using hasDerivAt_charDelta_dirac p a b τ₀ z₀
  have hG_w : HasDerivAt (fun w : ℂ ↦ G (w, z₀)) dτ (τ₀ : ℂ) := by
    have hlin : HasDerivAt (fun w : ℂ ↦ -w * z₀) (-z₀) (τ₀ : ℂ) := by
      simpa using (hasDerivAt_id (τ₀ : ℂ)).neg.mul_const z₀
    convert (hasDerivAt_const (τ₀ : ℂ) (z₀ ^ p + (a : ℂ))).sub
      (hlin.cexp.const_mul (b : ℂ)) using 1
    dsimp [dτ]; ring
  let mulDz : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) dz
  let invDz : ℂ →L[ℂ] ℂ := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) dz⁻¹
  let equivDz : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.equivOfInverse mulDz invDz
    (fun w ↦ by
      simp only [mulDz, invDz, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        smul_eq_mul]
      rw [mul_assoc, mul_inv_cancel₀ hdz, mul_one])
    (fun w ↦ by
      simp only [mulDz, invDz, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ hdz, mul_one])
  have hfd_inr : (equivDz : ℂ →L[ℂ] ℂ) =
      fderiv ℂ G ((τ₀ : ℂ), z₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ :=
    (((hG_diff ((τ₀ : ℂ), z₀)).hasFDerivAt.comp z₀
      (hasFDerivAt_prodMk_right (τ₀ : ℂ) z₀)).unique hG_z.hasFDerivAt).symm
  obtain ⟨ψ, hψ_ana, hψ0, hψ_eq, hψ_iff⟩ :=
    TauCeti.exists_jointImplicitFunction_of_eventually_differentiableAt
      (Eventually.of_forall hG_diff) ⟨equivDz, hfd_inr⟩
  rw [hG_zero] at hψ_ana hψ0 hψ_eq hψ_iff
  let s : ℝ → ℂ := fun τ ↦ ψ ((τ : ℂ), 0)
  have hs0 : s τ₀ = z₀ := hψ0
  have hs_ev : ∀ᶠ τ in 𝓝 τ₀, charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) (s τ) τ = 0 :=
    ((Complex.continuous_ofReal.prodMk continuous_const).continuousAt.eventually hψ_eq).mono
      fun τ hτ ↦ by simpa [G, s, charDelta_apply, neg_mul] using hτ
  have hs_diff : DifferentiableAt ℝ s τ₀ :=
    ((hψ_ana.self_of_nhds).differentiableAt.restrictScalars ℝ).comp τ₀
      (Complex.ofRealCLM.differentiableAt.prodMk (differentiableAt_const (0 : ℂ)))
  have hs_deriv : HasDerivAt s (-(dτ / dz)) τ₀ := by
    have hL : HasDerivAt s (deriv s τ₀) τ₀ := hs_diff.hasDerivAt
    have hpair : HasDerivAt (fun τ : ℝ ↦ ((τ : ℂ), s τ)) ((1 : ℂ), deriv s τ₀) τ₀ :=
      (Complex.ofRealCLM.hasDerivAt).prodMk hL
    have hfd_G' : HasFDerivAt G ((fderiv ℂ G ((τ₀ : ℂ), z₀)).restrictScalars ℝ)
        ((τ₀ : ℂ), s τ₀) := hs0.symm ▸ (hG_diff ((τ₀ : ℂ), z₀)).hasFDerivAt.restrictScalars ℝ
    have hcomp : HasDerivAt (fun τ : ℝ ↦ G ((τ : ℂ), s τ))
        (fderiv ℂ G ((τ₀ : ℂ), z₀) ((1 : ℂ), deriv s τ₀)) τ₀ :=
      hfd_G'.comp_hasDerivAt τ₀ hpair
    have hzero_d : HasDerivAt (fun τ : ℝ ↦ G ((τ : ℂ), s τ)) 0 τ₀ :=
      (hasDerivAt_const τ₀ (0 : ℂ)).congr_of_eventuallyEq
        (hs_ev.mono fun τ hτ ↦ by simpa [G, charDelta_apply, neg_mul] using hτ)
    have hsum0 : fderiv ℂ G ((τ₀ : ℂ), z₀) ((1 : ℂ), deriv s τ₀) = 0 := hcomp.unique hzero_d
    have hinl : fderiv ℂ G ((τ₀ : ℂ), z₀) ((1 : ℂ), 0) = dτ := by
      have h1 : HasDerivAt (fun w : ℂ ↦ G (w, z₀))
          ((fderiv ℂ G ((τ₀ : ℂ), z₀) ∘L ContinuousLinearMap.inl ℂ ℂ ℂ) 1) (τ₀ : ℂ) :=
        ((hG_diff ((τ₀ : ℂ), z₀)).hasFDerivAt.comp (τ₀ : ℂ)
          (hasFDerivAt_prodMk_left (τ₀ : ℂ) z₀)).hasDerivAt
      exact h1.unique hG_w
    have hinr : fderiv ℂ G ((τ₀ : ℂ), z₀) (0, deriv s τ₀) = deriv s τ₀ * dz := by
      change (fderiv ℂ G ((τ₀ : ℂ), z₀) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) (deriv s τ₀) =
        mulDz (deriv s τ₀)
      exact congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T (deriv s τ₀)) hfd_inr.symm
    have hsplit : fderiv ℂ G ((τ₀ : ℂ), z₀) ((1 : ℂ), deriv s τ₀) =
        fderiv ℂ G ((τ₀ : ℂ), z₀) ((1 : ℂ), 0) + fderiv ℂ G ((τ₀ : ℂ), z₀) (0, deriv s τ₀) := by
      rw [← map_add]; congr 1; ext <;> simp
    rw [hsplit, hinl, hinr] at hsum0
    have heq : deriv s τ₀ = -(dτ / dz) := by
      rw [← neg_div, eq_div_iff hdz]; linear_combination hsum0
    exact heq ▸ hL
  have huniq : ∃ r > 0, ∃ δ > 0, ∀ τ : ℝ, |τ - τ₀| < δ → ∀ z ∈ Metric.ball z₀ r,
      charDelta p a b (fun ξ ↦ Complex.exp (-ξ)) z τ = 0 ↔ z = s τ := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hψ_iff
    refine ⟨ε, hε, ε, hε, fun τ hτ z hz ↦ ?_⟩
    have hdist : dist (((τ : ℂ), z), (0 : ℂ)) (((τ₀ : ℂ), z₀), (0 : ℂ)) < ε := by
      rw [Prod.dist_eq, dist_self]
      refine max_lt ?_ hε
      rw [Prod.dist_eq, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      exact max_lt hτ (mem_ball.mp hz)
    simpa [G, s, charDelta_apply, neg_mul, eq_comm] using hball hdist
  exact ⟨s, hs0, hs_ev, hs_deriv, huniq⟩

/-! ### Dirac kernel case `p = 1`: critical delays, transversality, and non-switching -/

/-- Critical delays `τ_n = (arccos (a / b) + 2 n π) / √(b² - a²)` (`n ∈ ℕ`) for the `p = 1`
Dirac characteristic equation `s + a - b exp (-τ s) = 0`. -/
noncomputable def diracCritDelay1 (a b : ℝ) (n : ℕ) : ℝ :=
  (Real.arccos (a / b) + 2 * (n : ℝ) * Real.pi) / Real.sqrt (b ^ 2 - a ^ 2)

lemma diracCritDelay1_def (a b : ℝ) :
    diracCritDelay1 a b =
      fun n : ℕ ↦ (Real.arccos (a / b) + 2 * (n : ℝ) * Real.pi) / Real.sqrt (b ^ 2 - a ^ 2) := by
  rfl

@[simp]
lemma diracCritDelay1_apply (a b : ℝ) (n : ℕ) :
    diracCritDelay1 a b n =
      (Real.arccos (a / b) + 2 * (n : ℝ) * Real.pi) / Real.sqrt (b ^ 2 - a ^ 2) := by
  rfl

private lemma dirac1_b_neg_and_div_mem {a b : ℝ} (hab : b < a) (habs : |a| < |b|) :
    b < 0 ∧ -1 < a / b ∧ a / b < 1 ∧ 0 < b ^ 2 - a ^ 2 := by
  have hsq : a ^ 2 < b ^ 2 := sq_lt_sq.mpr habs
  have hb_neg : b < 0 := by
    by_contra hge; push Not at hge
    have ha_pos : 0 < a := lt_of_le_of_lt hge hab
    nlinarith
  have hdiv1 : -1 < a / b := by
    rw [lt_div_iff_of_neg hb_neg]
    linarith [abs_lt.mp ((abs_of_neg hb_neg) ▸ habs)]
  exact ⟨hb_neg, hdiv1, (div_lt_iff_of_neg hb_neg).mpr (by linarith), by linarith⟩

/-- Positivity of `diracCritDelay1 a b n` whenever `b < a` and `|a| < |b|`. -/
theorem diracCritDelay1_pos {a b : ℝ} (hab : b < a) (habs : |a| < |b|) (n : ℕ) :
    0 < diracCritDelay1 a b n := by
  obtain ⟨_, _, hdiv2, hsq⟩ := dirac1_b_neg_and_div_mem hab habs
  have harccos : 0 < Real.arccos (a / b) := Real.arccos_pos.mpr hdiv2
  exact div_pos (by positivity) (Real.sqrt_pos.mpr hsq)

/-- The sequence of `p = 1` Dirac critical delays is strictly increasing when `|a| < |b|`. -/
theorem diracCritDelay1_strictMono {a b : ℝ} (habs : |a| < |b|) :
    StrictMono (diracCritDelay1 a b) := fun m n hmn ↦ by
  have hden : 0 < Real.sqrt (b ^ 2 - a ^ 2) := Real.sqrt_pos.mpr (by linarith [sq_lt_sq.mpr habs])
  rw [diracCritDelay1_apply, diracCritDelay1_apply, div_lt_div_iff_of_pos_right hden]
  have hmn' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  nlinarith [Real.pi_pos]

private lemma exp_neg_mul_I_mul (τ ω : ℝ) :
    Complex.exp (-((τ : ℂ) * (Complex.I * (ω : ℂ)))) =
      (Real.cos (ω * τ) : ℂ) - Complex.I * (Real.sin (ω * τ) : ℂ) := by
  have harg : -((τ : ℂ) * (Complex.I * (ω : ℂ))) = ((-(ω * τ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Purely imaginary root characterization for the `p = 1` Dirac characteristic equation when
`b < a`, `ω > 0`, and `τ ≥ 0`. -/
theorem charDelta_one_dirac_imag_eq_zero_iff {a b ω τ : ℝ} (hab : b < a) (hω : 0 < ω)
    (hτ : 0 ≤ τ) :
    charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) (Complex.I * (ω : ℂ)) τ = 0 ↔
      |a| < |b| ∧ ω = Real.sqrt (b ^ 2 - a ^ 2) ∧ ∃ n : ℕ, τ = diracCritDelay1 a b n := by
  have hiff_re_im : charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) (Complex.I * (ω : ℂ)) τ = 0 ↔
      b * Real.cos (ω * τ) = a ∧ b * Real.sin (ω * τ) = -ω := by
    rw [charDelta_apply, pow_one, exp_neg_mul_I_mul, Complex.ext_iff]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.zero_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hiff_re_im]
  constructor
  · rintro ⟨hcos, hsin⟩
    have hsq : a ^ 2 + ω ^ 2 = b ^ 2 := by
      have ha2 : a ^ 2 = b ^ 2 * Real.cos (ω * τ) ^ 2 := by rw [← hcos]; ring
      have hω2 : ω ^ 2 = b ^ 2 * Real.sin (ω * τ) ^ 2 := by
        have h1 : (-ω) ^ 2 = (b * Real.sin (ω * τ)) ^ 2 := by rw [hsin]
        nlinarith
      rw [ha2, hω2, ← mul_add, add_comm (Real.cos _ ^ 2), Real.sin_sq_add_cos_sq, mul_one]
    have habs : |a| < |b| := sq_lt_sq.mp (by nlinarith)
    have hω_eq : ω = Real.sqrt (b ^ 2 - a ^ 2) := by
      rw [show b ^ 2 - a ^ 2 = ω ^ 2 by linarith, Real.sqrt_sq hω.le]
    obtain ⟨hb_neg, hdiv1, hdiv2, _⟩ := dirac1_b_neg_and_div_mem hab habs
    have hcos_eq : Real.cos (ω * τ) = Real.cos (Real.arccos (a / b)) := by
      rw [Real.cos_arccos hdiv1.le hdiv2.le, ← hcos, mul_div_cancel_left₀ _ hb_neg.ne]
    have hsin_pos : 0 < Real.sin (ω * τ) := by
      rw [show Real.sin (ω * τ) = -ω / b by rw [← hsin, mul_div_cancel_left₀ _ hb_neg.ne]]
      exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hω) hb_neg
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos_eq.symm
    · have hk_nonneg : (0 : ℤ) ≤ k := by
        by_contra hlt; push Not at hlt
        have hk_real : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        have := Real.arccos_lt_pi.mpr hdiv1
        nlinarith [mul_nonneg hω.le hτ, Real.pi_pos]
      lift k to ℕ using hk_nonneg
      refine ⟨habs, hω_eq, k, ?_⟩
      rw [diracCritDelay1_apply, ← hω_eq, eq_div_iff hω.ne', mul_comm]
      push_cast at hk; linarith
    · exfalso
      have hsin_neg : Real.sin (ω * τ) = -Real.sin (Real.arccos (a / b)) := by
        rw [show ω * τ = -Real.arccos (a / b) + (k : ℝ) * (2 * Real.pi) by linarith,
          Real.sin_add_int_mul_two_pi, Real.sin_neg]
      linarith [Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.mpr hdiv2)
        (Real.arccos_lt_pi.mpr hdiv1)]
  · rintro ⟨habs, rfl, n, rfl⟩
    obtain ⟨hb_neg, hdiv1, hdiv2, hsq⟩ := dirac1_b_neg_and_div_mem hab habs
    have hprod : Real.sqrt (b ^ 2 - a ^ 2) * diracCritDelay1 a b n =
        Real.arccos (a / b) + (n : ℝ) * (2 * Real.pi) := by
      rw [diracCritDelay1_apply, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hsq).ne']; ring
    rw [hprod, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
      Real.cos_arccos hdiv1.le hdiv2.le, Real.sin_arccos]
    refine ⟨mul_div_cancel₀ a hb_neg.ne, ?_⟩
    rw [show 1 - (a / b) ^ 2 = (b ^ 2 - a ^ 2) / b ^ 2 by field_simp [hb_neg.ne],
      Real.sqrt_div (le_of_lt hsq), Real.sqrt_sq_eq_abs, abs_of_neg hb_neg]
    field_simp [hb_neg.ne]

/-- Simplicity of the purely imaginary root `i ω` at each `p = 1` Dirac critical delay `τ_n`. -/
theorem deriv_charDelta_one_dirac_crit_ne_zero {a b : ℝ} (hab : b < a) (habs : |a| < |b|)
    (n : ℕ) :
    deriv (fun s : ℂ ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s (diracCritDelay1 a b n))
        (Complex.I * (Real.sqrt (b ^ 2 - a ^ 2) : ℂ)) ≠ 0 := by
  set ω : ℝ := Real.sqrt (b ^ 2 - a ^ 2)
  set τ : ℝ := diracCritDelay1 a b n
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith [sq_lt_sq.mpr habs])
  have hτ_pos : 0 < τ := diracCritDelay1_pos hab habs n
  have hzero :=
    (charDelta_one_dirac_imag_eq_zero_iff hab hω_pos hτ_pos.le).mpr ⟨habs, rfl, n, rfl⟩
  have hbexp : (b : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) =
      Complex.I * (ω : ℂ) + (a : ℂ) := by
    rw [charDelta_apply, pow_one, ← neg_mul] at hzero; linear_combination -hzero
  have hd : deriv (fun s : ℂ ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s τ)
      (Complex.I * (ω : ℂ)) = ((1 + a * τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ) := by
    rw [(hasDerivAt_charDelta_dirac 1 a b τ (Complex.I * (ω : ℂ))).deriv]
    rw [show (b : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) =
      (τ : ℂ) * ((b : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ)))) by ring, hbexp]
    push_cast; ring
  rw [hd]
  intro h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.zero_im, zero_mul, one_mul, zero_add] at him
  linarith [mul_pos hω_pos hτ_pos]

private lemma exists_branch_charDelta_one_dirac_full {a b : ℝ} (hab : b < a) (habs : |a| < |b|)
    (n : ℕ) :
    let ω := Real.sqrt (b ^ 2 - a ^ 2)
    let τ := diracCritDelay1 a b n
    ∃ s : ℝ → ℂ, ∃ v : ℂ,
      s τ = Complex.I * (ω : ℂ) ∧
      (∀ᶠ t in 𝓝 τ, charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) (s t) t = 0) ∧
      HasDerivAt s v τ ∧
      v.re = ω ^ 2 / ((1 + a * τ) ^ 2 + (ω * τ) ^ 2) ∧
      0 < v.re ∧
      (∃ r > 0, ∃ δ > 0, ∀ t : ℝ, |t - τ| < δ → ∀ z ∈ Metric.ball (Complex.I * (ω : ℂ)) r,
        charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z t = 0 ↔ z = s t) := by
  intro ω τ
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by linarith [sq_lt_sq.mpr habs])
  have hτ_pos : 0 < τ := diracCritDelay1_pos hab habs n
  have hzero :=
    (charDelta_one_dirac_imag_eq_zero_iff hab hω_pos hτ_pos.le).mpr ⟨habs, rfl, n, rfl⟩
  have hdz_ne : ((1 : ℕ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 - 1) +
      (b : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) ≠ 0 := by
    have h1 := deriv_charDelta_one_dirac_crit_ne_zero hab habs n
    rwa [(hasDerivAt_charDelta_dirac 1 a b τ (Complex.I * (ω : ℂ))).deriv] at h1
  obtain ⟨s, hs0, hs_ev, hs_deriv, huniq⟩ :=
    exists_dirac_implicit_branch 1 a b τ (Complex.I * (ω : ℂ)) hzero hdz_ne
  set v : ℂ := -(((b : ℂ) * (Complex.I * (ω : ℂ)) *
    Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ)))) /
    (((1 : ℕ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 - 1) +
      (b : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ)))))
  have hbexp : (b : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) =
      Complex.I * (ω : ℂ) + (a : ℂ) := by
    rw [charDelta_apply, pow_one, ← neg_mul] at hzero; linear_combination -hzero
  have hnum : -((b : ℂ) * (Complex.I * (ω : ℂ)) *
      Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ)))) =
      ((ω ^ 2 : ℝ) : ℂ) - Complex.I * ((a * ω : ℝ) : ℂ) := by
    rw [show (b : ℂ) * (Complex.I * (ω : ℂ)) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) =
      (Complex.I * (ω : ℂ)) * ((b : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ)))) by ring,
      hbexp]
    push_cast; linear_combination -(ω : ℂ) ^ 2 * Complex.I_sq
  have hden : ((1 : ℕ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (1 - 1) +
      (b : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) =
      ((1 + a * τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ) := by
    rw [show (b : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) =
      (τ : ℂ) * ((b : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ)))) by ring, hbexp]
    push_cast; ring
  have hv_re : v.re = ω ^ 2 / ((1 + a * τ) ^ 2 + (ω * τ) ^ 2) := by
    have hv_eq : v = (((ω ^ 2 : ℝ) : ℂ) - Complex.I * ((a * ω : ℝ) : ℂ)) /
        (((1 + a * τ : ℝ) : ℂ) + Complex.I * ((ω * τ : ℝ) : ℂ)) := by
      dsimp [v]; rw [← neg_div, hnum, hden]
    rw [hv_eq, Complex.div_re]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.normSq_apply]
    ring
  have hv_pos : 0 < v.re := hv_re ▸ div_pos (sq_pos_of_pos hω_pos)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hω_pos hτ_pos)))
  exact ⟨s, v, hs0, hs_ev, hs_deriv, hv_re, hv_pos, huniq⟩

/-- Implicit root curve and positive transversality `Re s'(τ_n) > 0` at every `p = 1` Dirac
critical delay `τ_n`. -/
theorem exists_branch_charDelta_one_dirac_transverse {a b : ℝ} (hab : b < a) (habs : |a| < |b|)
    (n : ℕ) :
    let ω := Real.sqrt (b ^ 2 - a ^ 2)
    let τ := diracCritDelay1 a b n
    ∃ s : ℝ → ℂ, ∃ v : ℂ,
      s τ = Complex.I * (ω : ℂ) ∧
      (∀ᶠ t in 𝓝 τ, charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) (s t) t = 0) ∧
      HasDerivAt s v τ ∧
      v.re = ω ^ 2 / ((1 + a * τ) ^ 2 + (ω * τ) ^ 2) ∧
      0 < v.re := by
  obtain ⟨s, v, h1, h2, h3, h4, h5, _⟩ := exists_branch_charDelta_one_dirac_full hab habs n
  exact ⟨s, v, h1, h2, h3, h4, h5⟩

private lemma isSpectrallyAsympStable_charDelta_one_dirac_zero {a b : ℝ} (hab : b < a) :
    IsSpectrallyAsympStable
      (fun s ↦ charDelta 1 a b (laplaceStieltjes diracRefMeasure) s 0) := by
  rw [isSpectrallyAsympStable_iff]
  intro s hs
  rw [charDelta_laplaceStieltjes_diracRef, charDelta_apply, pow_one, Complex.ofReal_zero,
    zero_mul, neg_zero, Complex.exp_zero, mul_one] at hs
  have hre := congrArg Complex.re hs
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
  linarith

private lemma isSpectrallyAsympStable_charDelta_one_dirac_of_no_imag {a b τ : ℝ} (hab : b < a)
    (hτ : 0 ≤ τ)
    (himag : ∀ t ∈ Icc (0 : ℝ) τ, ∀ ω : ℝ, 0 ≤ ω →
      charDelta 1 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) t ≠ 0) :
    IsSpectrallyAsympStable (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s τ) := by
  have hres := isSpectrallyAsympStable_charDelta_of_Icc_no_imag
    (isAdmissibleDelayKernel_dirac zero_lt_one) le_rfl le_rfl ⟨le_rfl, hτ⟩
    (isSpectrallyAsympStable_charDelta_one_dirac_zero hab) himag τ ⟨hτ, le_rfl⟩
  rw [isSpectrallyAsympStable_iff] at hres ⊢
  exact fun s hs ↦ hres s (by rwa [charDelta_laplaceStieltjes_diracRef])

/-- Delay-independent spectral asymptotic stability for the `p = 1` Dirac equation when `b < a`
and `|b| ≤ |a|`. -/
theorem isSpectrallyAsympStable_charDelta_one_dirac_of_abs_le {a b τ : ℝ} (hab : b < a)
    (habs : |b| ≤ |a|) (hτ : 0 ≤ τ) :
    IsSpectrallyAsympStable (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s τ) := by
  refine isSpectrallyAsympStable_charDelta_one_dirac_of_no_imag hab hτ fun t ht ω hω hzero ↦ ?_
  rw [charDelta_laplaceStieltjes_diracRef] at hzero
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · rw [← charDelta_laplaceStieltjes_diracRef, Complex.ofReal_zero, mul_zero,
      charDelta_zero_eq_zero_iff (isAdmissibleDelayKernel_dirac zero_lt_one) le_rfl] at hzero
    linarith
  · linarith [((charDelta_one_dirac_imag_eq_zero_iff hab hω_pos ht.1).mp hzero).1]

/-- Initial spectral asymptotic stability on `[0, τ₀)` for the `p = 1` Dirac equation when
`b < a` and `|a| < |b|`. -/
theorem isSpectrallyAsympStable_charDelta_one_dirac_of_lt_crit {a b τ : ℝ} (hab : b < a)
    (habs : |a| < |b|) (hτ : 0 ≤ τ) (hτ_lt : τ < diracCritDelay1 a b 0) :
    IsSpectrallyAsympStable (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s τ) := by
  refine isSpectrallyAsympStable_charDelta_one_dirac_of_no_imag hab hτ fun t ht ω hω hzero ↦ ?_
  rw [charDelta_laplaceStieltjes_diracRef] at hzero
  rcases eq_or_lt_of_le hω with rfl | hω_pos
  · rw [← charDelta_laplaceStieltjes_diracRef, Complex.ofReal_zero, mul_zero,
      charDelta_zero_eq_zero_iff (isAdmissibleDelayKernel_dirac zero_lt_one) le_rfl] at hzero
    linarith
  · obtain ⟨_, _, n, rfl⟩ := (charDelta_one_dirac_imag_eq_zero_iff hab hω_pos ht.1).mp hzero
    linarith [(diracCritDelay1_strictMono habs).monotone (Nat.zero_le n), ht.2]

private lemma isSpectrallyUnstable_charDelta_one_dirac_at_crit {a b : ℝ} (hab : b < a)
    (habs : |a| < |b|) (m : ℕ)
    (hleft : ∀ τ ∈ Ioo (diracCritDelay1 a b m) (diracCritDelay1 a b (m + 1)),
      IsSpectrallyUnstable (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s τ)) :
    IsSpectrallyUnstable
      (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s (diracCritDelay1 a b (m + 1))) := by
  rw [isSpectrallyUnstable_iff]
  have hadm := isAdmissibleDelayKernel_dirac zero_lt_one
  set ω : ℝ := Real.sqrt (b ^ 2 - a ^ 2)
  set τ_prev : ℝ := diracCritDelay1 a b m
  set τ_cur : ℝ := diracCritDelay1 a b (m + 1)
  have hτ_prev_pos : 0 < τ_prev := diracCritDelay1_pos hab habs m
  have hlt : τ_prev < τ_cur := diracCritDelay1_strictMono habs (Nat.lt_succ_self m)
  let tseq : ℕ → ℝ := fun k ↦ τ_cur - (τ_cur - τ_prev) / ((k : ℝ) + 2)
  have htseq_mem : ∀ k : ℕ, tseq k ∈ Ioo τ_prev τ_cur := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith
    refine ⟨?_, ?_⟩ <;> dsimp [tseq]
    · linarith [div_le_div_of_nonneg_left (sub_pos.mpr hlt).le (by norm_num) hk2]
    · linarith [div_pos (sub_pos.mpr hlt) (by linarith : (0 : ℝ) < (k : ℝ) + 2)]
  have htseq_tend : Tendsto tseq atTop (𝓝 τ_cur) :=
    tendsto_sub_div_add_two (τ_cur - τ_prev) τ_cur
  choose zs hzs_zero hzs_pos using fun k ↦
    (isSpectrallyUnstable_iff _).mp (hleft (tseq k) (htseq_mem k))
  have hzs_K : ∀ k, zs k ∈ {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ max 1 (|a| + |b|)} := fun k ↦
    ⟨(hzs_pos k).le, norm_le_of_charDelta_eq_zero hadm le_rfl
      (hτ_prev_pos.trans (htseq_mem k).1).le
      (hzs_pos k).le (by rw [charDelta_laplaceStieltjes_diracRef]; exact hzs_zero k)⟩
  obtain ⟨z₀, hz₀_K, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_rhp_closedBall (max 1 (|a| + |b|))).isSeqCompact hzs_K
  have hcont : Continuous
      (fun q : ℝ × ℂ ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) q.2 q.1) := by
    have heq : (fun q : ℝ × ℂ ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) q.2 q.1) =
        fun q : ℝ × ℂ ↦ q.2 ^ 1 + (a : ℂ) -
          (b : ℂ) * Complex.exp (-((q.1 : ℂ) * q.2)) := by ext q; rw [charDelta_apply]
    rw [heq]; fun_prop
  have hz₀_zero : charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z₀ τ_cur = 0 := by
    have hpair : Tendsto (fun k ↦ (tseq (φ k), zs (φ k))) atTop (𝓝 (τ_cur, z₀)) := by
      rw [nhds_prod_eq]
      exact (htseq_tend.comp hφ_mono.tendsto_atTop).prodMk hφ_tend
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hpair)
      (tendsto_const_nhds.congr fun k ↦ (hzs_zero (φ k)).symm)
  refine ⟨z₀, hz₀_zero, lt_of_le_of_ne hz₀_K.1 fun hre0 ↦ ?_⟩
  obtain ⟨s, v, hs0, _, hs_deriv, _, hv_pos, ⟨r, hr, δ, hδ, huniq⟩⟩ :=
    exists_branch_charDelta_one_dirac_full hab habs (m + 1)
  have hre_deriv : HasDerivAt (fun τ ↦ (s τ).re) v.re τ_cur :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ_cur hs_deriv
  have hre_neg : ∀ᶠ τ in 𝓝[<] τ_cur, (s τ).re < 0 := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hre_deriv).mono_left
      (nhdsWithin_mono τ_cur fun _ ht ↦ ne_of_lt (mem_Iio.mp ht))
    filter_upwards [hslope.eventually (Ioi_mem_nhds hv_pos), self_mem_nhdsWithin] with τ hτs hτlt
    have hsub : τ - τ_cur < 0 := sub_neg.mpr (mem_Iio.mp hτlt)
    have hsre0 : (s τ_cur).re = 0 := by rw [hs0]; simp
    rw [slope_def_field, hsre0, sub_zero] at hτs
    have hprod := mul_neg_of_pos_of_neg hτs hsub
    rwa [div_mul_cancel₀ _ hsub.ne] at hprod
  have ht_left : Tendsto (fun k ↦ tseq (φ k)) atTop (𝓝[<] τ_cur) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (htseq_tend.comp hφ_mono.tendsto_atTop) (Eventually.of_forall fun k ↦ (htseq_mem (φ k)).2)
  have hz₀_pm : z₀ = Complex.I * (ω : ℂ) ∨ z₀ = starRingEnd ℂ (Complex.I * (ω : ℂ)) := by
    have hzim : z₀ = Complex.I * (z₀.im : ℂ) := by apply Complex.ext <;> simp [hre0.symm]
    rcases lt_trichotomy z₀.im 0 with him_neg | him_zero | him_pos
    · right
      have hconj := charDelta_dirac_conj 1 a b z₀ τ_cur
      rw [hz₀_zero, map_zero] at hconj
      rw [show starRingEnd ℂ z₀ = Complex.I * ((-z₀.im : ℝ) : ℂ) by
        apply Complex.ext <;> simp [hre0.symm]] at hconj
      have hω_eq := ((charDelta_one_dirac_imag_eq_zero_iff hab (neg_pos.mpr him_neg)
        (hτ_prev_pos.trans hlt).le).mp hconj).2.1
      apply Complex.ext <;> simp [hre0.symm]; linarith
    · exfalso
      have hz0 : z₀ = 0 := by apply Complex.ext <;> simp [hre0.symm, him_zero]
      rw [hz0, ← charDelta_laplaceStieltjes_diracRef, charDelta_zero_eq_zero_iff hadm le_rfl]
        at hz₀_zero
      linarith
    · left
      rw [hzim] at hz₀_zero
      have hω_eq := ((charDelta_one_dirac_imag_eq_zero_iff hab him_pos
        (hτ_prev_pos.trans hlt).le).mp hz₀_zero).2.1
      rw [hzim, hω_eq]
  have h1 : ∀ᶠ k in atTop, |tseq (φ k) - τ_cur| < δ :=
    ((htseq_tend.comp hφ_mono.tendsto_atTop).eventually (Metric.ball_mem_nhds τ_cur hδ)).mono
      fun k hk ↦ by simpa [Real.dist_eq] using hk
  have h3 : ∀ᶠ k in atTop, dist (zs (φ k)) z₀ < r :=
    (hφ_tend.eventually (Metric.ball_mem_nhds z₀ hr)).mono fun k hk ↦ mem_ball.mp hk
  obtain ⟨k, hkδ, hks, hkz⟩ := (h1.and ((ht_left.eventually hre_neg).and h3)).exists
  rcases hz₀_pm with rfl | rfl
  · linarith [hzs_pos (φ k),
      (huniq (tseq (φ k)) hkδ (zs (φ k)) (mem_ball.mpr hkz)).mp (hzs_zero (φ k)) ▸ hks]
  · have hconj_mem : starRingEnd ℂ (zs (φ k)) ∈ Metric.ball (Complex.I * (ω : ℂ)) r := by
      rw [mem_ball, Complex.dist_eq, show starRingEnd ℂ (zs (φ k)) - Complex.I * (ω : ℂ) =
        starRingEnd ℂ (zs (φ k) - starRingEnd ℂ (Complex.I * (ω : ℂ))) by
          rw [map_sub, Complex.conj_conj], RCLike.norm_conj]
      rwa [← Complex.dist_eq]
    have hconj_zero :
        charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ))
          (starRingEnd ℂ (zs (φ k))) (tseq (φ k)) = 0 := by
      rw [charDelta_dirac_conj, hzs_zero (φ k), map_zero]
    have hre_eq : (zs (φ k)).re = (s (tseq (φ k))).re := by
      simpa using congrArg Complex.re
        ((huniq (tseq (φ k)) hkδ _ hconj_mem).mp hconj_zero)
    linarith [hzs_pos (φ k), hre_eq ▸ hks]

private lemma isSpectrallyUnstable_charDelta_one_dirac_Ioo_of_witness {a b : ℝ} (hab : b < a)
    (habs : |a| < |b|) (m : ℕ) {t₀ : ℝ}
    (ht₀_mem : t₀ ∈ Ioo (diracCritDelay1 a b m) (diracCritDelay1 a b (m + 1)))
    (hw : IsSpectrallyUnstable (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s t₀))
    (hno_imag : ∀ t ∈ Ioo (diracCritDelay1 a b m) (diracCritDelay1 a b (m + 1)), ∀ ω : ℝ, 0 ≤ ω →
      charDelta 1 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) t ≠ 0) :
    ∀ t ∈ Ioo (diracCritDelay1 a b m) (diracCritDelay1 a b (m + 1)),
      IsSpectrallyUnstable (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s t) := by
  have hw' : IsSpectrallyUnstable
      (fun s ↦ charDelta 1 a b (laplaceStieltjes diracRefMeasure) s t₀) := by
    obtain ⟨z, hz0, hzpos⟩ := (isSpectrallyUnstable_iff _).mp hw
    exact (isSpectrallyUnstable_iff _).mpr
      ⟨z, by rwa [charDelta_laplaceStieltjes_diracRef], hzpos⟩
  have hres := isSpectrallyUnstable_charDelta_of_Ioo_no_imag
    (isAdmissibleDelayKernel_dirac zero_lt_one) le_rfl (diracCritDelay1_pos hab habs m).le
    ht₀_mem hw' hno_imag
  intro t ht
  rw [isSpectrallyUnstable_iff]
  obtain ⟨z, hz0, hzpos⟩ := (isSpectrallyUnstable_iff _).mp (hres t ht)
  exact ⟨z, by rwa [← charDelta_laplaceStieltjes_diracRef], hzpos⟩

/-- Non-switching instability for the `p = 1` Dirac equation: whenever `b < a` and `|a| < |b|`,
the equation is spectrally unstable for EVERY `τ > diracCritDelay1 a b 0`. -/
theorem isSpectrallyUnstable_charDelta_one_dirac_of_gt_crit {a b τ : ℝ} (hab : b < a)
    (habs : |a| < |b|) (hτ : diracCritDelay1 a b 0 < τ) :
    IsSpectrallyUnstable (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s τ) := by
  have hadm := isAdmissibleDelayKernel_dirac zero_lt_one
  have hno_imag : ∀ m : ℕ, ∀ t ∈ Ioo (diracCritDelay1 a b m) (diracCritDelay1 a b (m + 1)),
      ∀ ω : ℝ, 0 ≤ ω →
        charDelta 1 a b (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) t ≠ 0 := by
    intro m t ht ω hω hzero
    rw [charDelta_laplaceStieltjes_diracRef] at hzero
    rcases eq_or_lt_of_le hω with rfl | hω_pos
    · rw [← charDelta_laplaceStieltjes_diracRef, Complex.ofReal_zero, mul_zero,
        charDelta_zero_eq_zero_iff hadm le_rfl] at hzero
      linarith
    · obtain ⟨_, _, k, hk⟩ := (charDelta_one_dirac_imag_eq_zero_iff hab hω_pos
        ((diracCritDelay1_pos hab habs m).trans ht.1).le).mp hzero
      have hmono := diracCritDelay1_strictMono habs
      have h1 : m < k := hmono.lt_iff_lt.mp (hk ▸ ht.1)
      have h2 : k < m + 1 := hmono.lt_iff_lt.mp (hk ▸ ht.2)
      omega
  have hind : ∀ n : ℕ, ∀ t ∈ Ioc (diracCritDelay1 a b n) (diracCritDelay1 a b (n + 1)),
      IsSpectrallyUnstable (fun s ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) s t) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨s, v, hs0, hs_ev, hs_deriv, _, hv_pos⟩ :=
        exists_branch_charDelta_one_dirac_transverse hab habs 0
      have hlt01 := diracCritDelay1_strictMono habs zero_lt_one
      have hre_deriv : HasDerivAt (fun t ↦ (s t).re) v.re (diracCritDelay1 a b 0) :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hs_deriv
      have hre_pos : ∀ᶠ t in 𝓝[>] diracCritDelay1 a b 0, 0 < (s t).re := by
        have hslope := (hasDerivAt_iff_tendsto_slope.mp hre_deriv).mono_left
          (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
        filter_upwards [hslope.eventually (Ioi_mem_nhds hv_pos),
          self_mem_nhdsWithin] with t hts hgt
        have hsre0 : (s (diracCritDelay1 a b 0)).re = 0 := by rw [hs0]; simp
        rw [slope_def_field, hsre0, sub_zero,
          div_pos_iff_of_pos_right (sub_pos.mpr (mem_Ioi.mp hgt))] at hts
        exact hts
      obtain ⟨t₀, ht₀_re, ht₀_eq, ht₀_mem⟩ :=
        (hre_pos.and ((hs_ev.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hlt01))).exists
      have hIoo := isSpectrallyUnstable_charDelta_one_dirac_Ioo_of_witness hab habs 0 ht₀_mem
        ((isSpectrallyUnstable_iff _).mpr ⟨s t₀, ht₀_eq, ht₀_re⟩) (hno_imag 0)
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact isSpectrallyUnstable_charDelta_one_dirac_at_crit hab habs 0 hIoo
      · exact hIoo t ⟨ht.1, hlt⟩
    | succ m ih =>
      set τ_cur : ℝ := diracCritDelay1 a b (m + 1)
      set τ_nxt : ℝ := diracCritDelay1 a b (m + 2)
      have hlt_prev := diracCritDelay1_strictMono habs (Nat.lt_succ_self m)
      have hlt_nxt := diracCritDelay1_strictMono habs (Nat.lt_succ_self (m + 1))
      obtain ⟨z₀, hz₀_zero, hz₀_pos⟩ :=
        (isSpectrallyUnstable_iff _).mp (ih τ_cur ⟨hlt_prev, le_rfl⟩)
      let Ω : Set ℂ := {z : ℂ | 0 < z.re}
      have hcont : Continuous (Function.uncurry fun t z ↦
          charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z t) := by
        have heq : Function.uncurry (fun t z ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z t) =
            fun q : ℝ × ℂ ↦ q.2 ^ 1 + (a : ℂ) -
              (b : ℂ) * Complex.exp (-((q.1 : ℂ) * q.2)) := by
          ext ⟨t, z⟩; simp [charDelta_apply]
        rw [heq]; fun_prop
      have hconv : TendstoLocallyUniformlyOn
          (fun t z ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z t)
          (fun z ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z τ_cur) (𝓝[>] τ_cur) Ω :=
        tendstoLocallyUniformlyOn_of_continuousAt_uncurry
          (q := fun t z ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z t)
          (fun z _ ↦ hcont.continuousAt) nhdsWithin_le_nhds
      have hF : ∀ᶠ t in 𝓝[>] τ_cur,
          DifferentiableOn ℂ (fun z ↦ charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z t) Ω :=
        Eventually.of_forall fun t z _ ↦
          (hasDerivAt_charDelta_dirac 1 a b t z).differentiableAt.differentiableWithinAt
      have hnc : ¬ ∀ z ∈ Ω, charDelta 1 a b (fun ξ ↦ Complex.exp (-ξ)) z τ_cur = 0 := by
        intro hall
        let R : ℝ := max 1 (|a| + |b|)
        have hR1 : (0 : ℝ) < R + 1 := by positivity
        have hle := norm_le_of_charDelta_eq_zero hadm le_rfl (s := ((R + 1 : ℝ) : ℂ))
          (diracCritDelay1_pos hab habs (m + 1)).le (by simpa using hR1.le)
          (by rw [charDelta_laplaceStieltjes_diracRef]
              exact hall ((R + 1 : ℝ) : ℂ) (by change 0 < ((R + 1 : ℝ) : ℂ).re; simpa using hR1))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR1] at hle; linarith
      have hev := TauCeti.hurwitz_eventually_exists_eq_zero
        (isOpen_lt continuous_const Complex.continuous_re) isPreconnected_rhp hF hconv
        hz₀_pos hz₀_zero hnc zero_lt_one
      obtain ⟨t₀, ⟨z₁, ⟨hz₁_re, _⟩, hz₁_zero⟩, ht₀_mem⟩ :=
        (hev.and (Ioo_mem_nhdsGT hlt_nxt)).exists
      have hIoo := isSpectrallyUnstable_charDelta_one_dirac_Ioo_of_witness hab habs (m + 1)
        ht₀_mem ((isSpectrallyUnstable_iff _).mpr ⟨z₁, hz₁_zero, hz₁_re⟩) (hno_imag (m + 1))
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact isSpectrallyUnstable_charDelta_one_dirac_at_crit hab habs (m + 1) hIoo
      · exact hIoo t ⟨ht.1, hlt⟩
  have hω_pos : 0 < Real.sqrt (b ^ 2 - a ^ 2) :=
    Real.sqrt_pos.mpr (by linarith [sq_lt_sq.mpr habs])
  have hex : ∃ k : ℕ, τ ≤ diracCritDelay1 a b k := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((τ * Real.sqrt (b ^ 2 - a ^ 2) - Real.arccos (a / b)) /
      (2 * Real.pi))
    refine ⟨k, ?_⟩
    rw [diracCritDelay1_apply, le_div_iff₀ hω_pos]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)] at hk
    linarith
  classical
  let k := Nat.find hex
  have hk_le : τ ≤ diracCritDelay1 a b k := Nat.find_spec hex
  have hk_pos : 1 ≤ k := by
    by_contra h0
    rw [show k = 0 by omega] at hk_le
    linarith
  have hk_prev : diracCritDelay1 a b (k - 1) < τ := not_le.mp (Nat.find_min hex (by omega))
  exact hind (k - 1) τ ⟨hk_prev, (show k - 1 + 1 = k by omega).symm ▸ hk_le⟩

/-! ### Dirac kernel case `p = 2`: critical delays and alternating transversality -/

/-- Critical frequency `ω_n = √(a - (-1)^n b)` for the `p = 2` Dirac characteristic equation. -/
noncomputable def diracCritFreq2 (a b : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (a - (-1 : ℝ) ^ n * b)

lemma diracCritFreq2_def (a b : ℝ) :
    diracCritFreq2 a b = fun n : ℕ ↦ Real.sqrt (a - (-1 : ℝ) ^ n * b) := by
  rfl

@[simp]
lemma diracCritFreq2_apply (a b : ℝ) (n : ℕ) :
    diracCritFreq2 a b n = Real.sqrt (a - (-1 : ℝ) ^ n * b) := by
  rfl

/-- Critical delays `τ_n = n π / √(a - (-1)^n b)` (`n ≥ 1`) for the `p = 2` Dirac characteristic
equation `s² + a - b exp (-τ s) = 0`. -/
noncomputable def diracCritDelay2 (a b : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * Real.pi / Real.sqrt (a - (-1 : ℝ) ^ n * b)

lemma diracCritDelay2_def (a b : ℝ) :
    diracCritDelay2 a b = fun n : ℕ ↦ (n : ℝ) * Real.pi / Real.sqrt (a - (-1 : ℝ) ^ n * b) := by
  rfl

@[simp]
lemma diracCritDelay2_apply (a b : ℝ) (n : ℕ) :
    diracCritDelay2 a b n = (n : ℝ) * Real.pi / Real.sqrt (a - (-1 : ℝ) ^ n * b) := by
  rfl

/-- Positivity of `diracCritDelay2 a b n` whenever `1 ≤ n` and `0 < a - (-1)^n b`. -/
theorem diracCritDelay2_pos {a b : ℝ} {n : ℕ} (hn : 1 ≤ n) (hpos : 0 < a - (-1 : ℝ) ^ n * b) :
    0 < diracCritDelay2 a b n := by
  rw [diracCritDelay2_apply]
  exact div_pos (mul_pos (Nat.cast_pos.mpr hn) Real.pi_pos) (Real.sqrt_pos.mpr hpos)

/-- At `τ = 0`, the roots of the `p = 2` Dirac characteristic equation when `b < a` are exactly
`± i √(a - b)`. -/
theorem charDelta_two_dirac_zero_eq_zero_iff {a b : ℝ} (hab : b < a) (s : ℂ) :
    charDelta 2 a b (fun ξ ↦ Complex.exp (-ξ)) s 0 = 0 ↔
      s = Complex.I * (Real.sqrt (a - b) : ℂ) ∨ s = -(Complex.I * (Real.sqrt (a - b) : ℂ)) := by
  have hsq : (Complex.I * (Real.sqrt (a - b) : ℂ)) ^ 2 = -((a - b : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (sub_pos.mpr hab).le]; ring
  rw [charDelta_apply, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one]
  have hiff : s ^ 2 + (a : ℂ) - (b : ℂ) = 0 ↔
      s ^ 2 = (Complex.I * (Real.sqrt (a - b) : ℂ)) ^ 2 := by
    rw [hsq, Complex.ofReal_sub]; constructor <;> intro h <;> linear_combination h
  rw [hiff, sq_eq_sq_iff_eq_or_eq_neg]

/-- Purely imaginary root characterization for the `p = 2` Dirac characteristic equation when
`b ≠ 0`, `ω > 0`, and `τ > 0`. -/
theorem charDelta_two_dirac_imag_eq_zero_iff {a b ω τ : ℝ} (hb : b ≠ 0) (hω : 0 < ω)
    (hτ : 0 < τ) :
    charDelta 2 a b (fun ξ ↦ Complex.exp (-ξ)) (Complex.I * (ω : ℂ)) τ = 0 ↔
      ∃ n : ℕ, 1 ≤ n ∧ 0 < a - (-1 : ℝ) ^ n * b ∧
        ω = diracCritFreq2 a b n ∧ τ = diracCritDelay2 a b n := by
  have hiff_re_im : charDelta 2 a b (fun ξ ↦ Complex.exp (-ξ)) (Complex.I * (ω : ℂ)) τ = 0 ↔
      -(ω ^ 2) + a - b * Real.cos (ω * τ) = 0 ∧ b * Real.sin (ω * τ) = 0 := by
    rw [charDelta_apply, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, exp_neg_mul_I_mul,
      Complex.ext_iff]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.one_im,
      Complex.zero_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero, neg_zero]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hiff_re_im]
  constructor
  · rintro ⟨hre, him⟩
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp him).resolve_left hb)
    have hk_pos : (0 : ℤ) < k := by
      exact_mod_cast pos_of_mul_pos_left (hk.symm ▸ mul_pos hω hτ) Real.pi_pos.le
    lift k to ℕ using hk_pos.le
    have hcos : Real.cos (ω * τ) = (-1 : ℝ) ^ k := by
      rw [← hk]; simpa using Real.cos_nat_mul_pi k
    rw [hcos] at hre
    have hpos : 0 < a - (-1 : ℝ) ^ k * b := by nlinarith
    have hω_eq : ω = diracCritFreq2 a b k := by
      rw [diracCritFreq2_apply, show a - (-1 : ℝ) ^ k * b = ω ^ 2 by linarith, Real.sqrt_sq hω.le]
    have hτ_eq : τ = diracCritDelay2 a b k := by
      rw [diracCritDelay2_apply, ← diracCritFreq2_apply, ← hω_eq, eq_div_iff hω.ne', mul_comm]
      exact_mod_cast hk.symm
    exact ⟨k, by exact_mod_cast hk_pos, hpos, hω_eq, hτ_eq⟩
  · rintro ⟨n, _, hpos, rfl, rfl⟩
    have hprod : diracCritFreq2 a b n * diracCritDelay2 a b n = (n : ℝ) * Real.pi := by
      rw [diracCritFreq2_apply, diracCritDelay2_apply,
        mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
    rw [hprod, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, mul_zero, diracCritFreq2_apply,
      Real.sq_sqrt hpos.le]
    exact ⟨by ring, rfl⟩

/-- Simplicity of the purely imaginary root `i ω_n` at each `p = 2` Dirac critical delay `τ_n`. -/
theorem deriv_charDelta_two_dirac_crit_ne_zero {a b : ℝ} {n : ℕ}
    (hpos : 0 < a - (-1 : ℝ) ^ n * b) :
    deriv (fun s : ℂ ↦ charDelta 2 a b (fun ξ ↦ Complex.exp (-ξ)) s (diracCritDelay2 a b n))
        (Complex.I * (diracCritFreq2 a b n : ℂ)) ≠ 0 := by
  set ω : ℝ := diracCritFreq2 a b n
  set τ : ℝ := diracCritDelay2 a b n
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hpos
  have hprod : ω * τ = (n : ℝ) * Real.pi := by
    dsimp [ω, τ]
    rw [diracCritFreq2_apply, diracCritDelay2_apply,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
  have hexp : Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [neg_mul, exp_neg_mul_I_mul, hprod, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; simp
  rw [(hasDerivAt_charDelta_dirac 2 a b τ (Complex.I * (ω : ℂ))).deriv, hexp]
  intro h0
  have him := congrArg Complex.im h0
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, one_mul, mul_zero, add_zero, zero_add] at him
  linarith

/-- Implicit root curve and alternating transversality sign
`sign (Re s'(τ_n)) = (-1)^{n+1} sign b` at every `p = 2` Dirac critical delay `τ_n`. -/
theorem exists_branch_charDelta_two_dirac_transverse {a b : ℝ} {n : ℕ} (hb : b ≠ 0) (hn : 1 ≤ n)
    (hpos : 0 < a - (-1 : ℝ) ^ n * b) :
    let ω := diracCritFreq2 a b n
    let τ := diracCritDelay2 a b n
    ∃ s : ℝ → ℂ, ∃ v : ℂ,
      s τ = Complex.I * (ω : ℂ) ∧
      (∀ᶠ t in 𝓝 τ, charDelta 2 a b (fun ξ ↦ Complex.exp (-ξ)) (s t) t = 0) ∧
      HasDerivAt s v τ ∧
      v.re = -2 * b * ω ^ 2 * (-1 : ℝ) ^ n / ((b * τ) ^ 2 + 4 * ω ^ 2) ∧
      Real.sign v.re = (-1 : ℝ) ^ (n + 1) * Real.sign b := by
  intro ω τ
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hpos
  have hτ_pos : 0 < τ := diracCritDelay2_pos hn hpos
  have hzero :=
    (charDelta_two_dirac_imag_eq_zero_iff hb hω_pos hτ_pos).mpr ⟨n, hn, hpos, rfl, rfl⟩
  have hdz_ne : ((2 : ℕ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (2 - 1) +
      (b : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) ≠ 0 := by
    have h1 := deriv_charDelta_two_dirac_crit_ne_zero hpos
    rwa [(hasDerivAt_charDelta_dirac 2 a b τ (Complex.I * (ω : ℂ))).deriv] at h1
  obtain ⟨s, hs0, hs_ev, hs_deriv, _⟩ :=
    exists_dirac_implicit_branch 2 a b τ (Complex.I * (ω : ℂ)) hzero hdz_ne
  set v : ℂ := -(((b : ℂ) * (Complex.I * (ω : ℂ)) *
    Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ)))) /
    (((2 : ℕ) : ℂ) * (Complex.I * (ω : ℂ)) ^ (2 - 1) +
      (b : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ)))))
  have hprod : ω * τ = (n : ℝ) * Real.pi := by
    dsimp [ω, τ]
    rw [diracCritFreq2_apply, diracCritDelay2_apply,
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']
  have hexp : Complex.exp (-(τ : ℂ) * (Complex.I * (ω : ℂ))) = (((-1 : ℝ) ^ n : ℝ) : ℂ) := by
    rw [neg_mul, exp_neg_mul_I_mul, hprod, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]; simp
  have hv_re : v.re = -2 * b * ω ^ 2 * (-1 : ℝ) ^ n / ((b * τ) ^ 2 + 4 * ω ^ 2) := by
    have hv_eq : v = (Complex.I * ((-b * ω * (-1 : ℝ) ^ n : ℝ) : ℂ)) /
        (((b * τ * (-1 : ℝ) ^ n : ℝ) : ℂ) + Complex.I * ((2 * ω : ℝ) : ℂ)) := by
      dsimp [v]; rw [← neg_div, hexp]; congr 1 <;> push_cast <;> ring
    rw [hv_eq, Complex.div_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.normSq_apply,
      zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero]
    have hsq1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hden : b * τ * (-1 : ℝ) ^ n * (b * τ * (-1 : ℝ) ^ n) + 2 * ω * (2 * ω) =
        (b * τ) ^ 2 + 4 * ω ^ 2 := by
      calc
        b * τ * (-1 : ℝ) ^ n * (b * τ * (-1 : ℝ) ^ n) + 2 * ω * (2 * ω)
            = (b * τ) ^ 2 * ((-1 : ℝ) ^ n) ^ 2 + 4 * ω ^ 2 := by ring
        _ = (b * τ) ^ 2 + 4 * ω ^ 2 := by rw [hsq1, mul_one]
    rw [hden]; ring
  have hsign : Real.sign v.re = (-1 : ℝ) ^ (n + 1) * Real.sign b := by
    have hfac : 0 < 2 * ω ^ 2 / ((b * τ) ^ 2 + 4 * ω ^ 2) :=
      div_pos (by positivity) (by positivity)
    rw [show v.re = ((-1 : ℝ) ^ (n + 1) * b) * (2 * ω ^ 2 / ((b * τ) ^ 2 + 4 * ω ^ 2)) by
      rw [hv_re, pow_succ]; ring]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (-1 : ℝ) ^ (k + k + 1) = -1 by
        rw [show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]; norm_num, neg_one_mul]
      rcases lt_or_gt_of_ne hb with hbn | hbp
      · rw [Real.sign_of_neg hbn, Real.sign_of_pos (mul_pos (neg_pos.mpr hbn) hfac)]; ring
      · rw [Real.sign_of_pos hbp,
          Real.sign_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hbp) hfac)]; ring
    · rw [show (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 by
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]; norm_num, one_mul, one_mul]
      rcases lt_or_gt_of_ne hb with hbn | hbp
      · rw [Real.sign_of_neg hbn, Real.sign_of_neg (mul_neg_of_neg_of_pos hbn hfac)]
      · rw [Real.sign_of_pos hbp, Real.sign_of_pos (mul_pos hbp hfac)]
  exact ⟨s, v, hs0, hs_ev, hs_deriv, hv_re, hsign⟩

end Papers.arxiv_2607_17645
