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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2607_17645.GeneralCharacteristic
public import Papers.arxiv_2607_17645.KernelExamples
public import Papers.arxiv_2607_17645.Type1DelayFree

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delayed Stability and Hopf Bifurcations of Lower-Semicircle Type 1 Equilibria

This module formalizes the delay-dependent stability and Hopf bifurcation analysis of type 1
equilibria on the lower semicircle `φ⋆ ∈ (-π, 0)` under standard Lean axioms:

* Delay-independent asymptotic stability and instability for `κ < 0` across all admissible delay
  kernels, together with necessity of the fourth quadrant `κ > 0, η < 0` for delay-induced
  destabilization of a delay-free stable type 1 equilibrium.
* Parametric Hopf curves `Γ_{H, n}^{(1)}(l_τ)` for phase-regular delay kernels, the sign dichotomy
  between even and odd branch indices `n`, the converse fourth-quadrant purely imaginary root
  characterization, and concrete specializations to weak Gamma, strong Gamma (including the sharp
  global lower bound `κ ≥ 27 / 4`), and Dirac delay kernels.
* Complete Hopf bifurcation, transversality, and non-switching stability classification in the
  discrete Dirac delay case across the open fourth-quadrant Hopf region bounded by `Γ_H^{(1)}`.

## Main declarations

* `Papers.arxiv_2607_17645.type1_delayIndep_asympStable`,
  `Papers.arxiv_2607_17645.type1_delayIndep_unstable`,
  `Papers.arxiv_2607_17645.type1_destabilization_fourthQuadrant_necessary`.
* `Papers.arxiv_2607_17645.type1CharDelta_imag_eq_zero_iff`,
  `Papers.arxiv_2607_17645.type1CharDelta_imag_eq_zero_angle`,
  `Papers.arxiv_2607_17645.type1PhaseInterval`,
  `Papers.arxiv_2607_17645.type1HopfKappa`, `Papers.arxiv_2607_17645.type1HopfEta`,
  `Papers.arxiv_2607_17645.type1Hopf_valid`,
  `Papers.arxiv_2607_17645.type1Hopf_sign_dichotomy`,
  `Papers.arxiv_2607_17645.type1CharDelta_fourthQuadrant_imag_iff`,
  `Papers.arxiv_2607_17645.dirac_type1Hopf_odd_branch_counterexample`.
* `Papers.arxiv_2607_17645.weakGamma_type1_no_imag_roots`,
  `Papers.arxiv_2607_17645.weakGamma_type1_asympStable`,
  `Papers.arxiv_2607_17645.strongGammaType1HopfKappa`,
  `Papers.arxiv_2607_17645.strongGammaType1HopfEta`,
  `Papers.arxiv_2607_17645.strongGammaType1Hopf_eq`,
  `Papers.arxiv_2607_17645.strongGammaType1HopfKappa_ge`,
  `Papers.arxiv_2607_17645.strongGammaType1HopfKappa_min_attained`,
  `Papers.arxiv_2607_17645.strongGammaType1Hopf_notMem_window`,
  `Papers.arxiv_2607_17645.diracType1HopfKappa`, `Papers.arxiv_2607_17645.diracType1HopfEta`,
  `Papers.arxiv_2607_17645.diracType1Hopf_eq`.
* `Papers.arxiv_2607_17645.type1DiracHopfBoundKappa`,
  `Papers.arxiv_2607_17645.type1DiracHopfBoundEta`,
  `Papers.arxiv_2607_17645.type1DiracHopfCurve`,
  `Papers.arxiv_2607_17645.type1DiracHopfParam`,
  `Papers.arxiv_2607_17645.type1DiracHopfRegion`,
  `Papers.arxiv_2607_17645.type1DiracCritDelay`,
  `Papers.arxiv_2607_17645.type1_dirac_exists_imag_root_iff`,
  `Papers.arxiv_2607_17645.type1_dirac_asympStable_of_notMem_hopfRegion`,
  `Papers.arxiv_2607_17645.type1_dirac_crit_simple_and_transverse`,
  `Papers.arxiv_2607_17645.type1_dirac_asympStable_iff`,
  `Papers.arxiv_2607_17645.type1_dirac_unstable_of_gt_first_crit`.

## Source correspondence

* `article_theta.tex` (`arXiv:2607.17645`):
  Section 4.2 (`\label{prop:stab.type1}`, fourth-quadrant necessity remark),
  Section 4.3,
  Section 4.4.

## Formalization Notes

* In Section 4.3 (`\label{eq:kappa.eta.system}` and `\label{eq:kappa.eta.dirac}`), `tan (a ν) < 0`
  gives intervals `I_n` for all `n ∈ ℕ`, but the separate signs of `cos (a ν)` and `sin (a ν)` in
  `\label{eq:real.imag.parts}` place the curve in the fourth quadrant `κ > 0, η < 0` only for even
  indices `n = 2 m`; odd indices `n = 2 m + 1` yield `κ < 0`. See `type1Hopf_sign_dichotomy`,
  `type1CharDelta_fourthQuadrant_imag_iff`, and `dirac_type1Hopf_odd_branch_counterexample`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Complex

namespace Papers.arxiv_2607_17645

/-! ### Private trigonometric, algebraic, and spectral helper lemmas -/

private lemma half_angle_tan_identities {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    let t := Real.tan (φ / 2)
    Real.sin φ = 2 * t / (1 + t ^ 2) ∧
      1 - Real.cos φ = 2 * t ^ 2 / (1 + t ^ 2) ∧
      1 + Real.cos φ = 2 / (1 + t ^ 2) ∧
      (1 - Real.cos φ) / (1 + Real.cos φ) = t ^ 2 := by
  intro t
  have hc : Real.cos (φ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2]⟩).ne'
  have h1t : 1 + t ^ 2 = (Real.cos (φ / 2) ^ 2)⁻¹ := by
    dsimp [t]; rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc]
    linarith [Real.sin_sq_add_cos_sq (φ / 2)]
  have hsin2 : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.sin_two_mul (φ / 2)
  have hcos2 : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using Real.cos_two_mul' (φ / 2)
  have hsin : Real.sin φ = 2 * t / (1 + t ^ 2) := by
    rw [hsin2, h1t]; dsimp [t]; rw [Real.tan_eq_sin_div_cos]; field_simp [hc]
  have hcos : Real.cos φ = (1 - t ^ 2) / (1 + t ^ 2) := by
    rw [hcos2, h1t]; dsimp [t]; rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hc]
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have h1m : 1 - Real.cos φ = 2 * t ^ 2 / (1 + t ^ 2) := by rw [hcos]; field_simp [hden]; ring
  have h1p : 1 + Real.cos φ = 2 / (1 + t ^ 2) := by rw [hcos]; field_simp [hden]; ring
  exact ⟨hsin, h1m, h1p, by rw [h1m, h1p]; field_simp [hden]⟩

private lemma tan_half_neg_of_lower {φ : ℝ} (hφ : φ ∈ Ioo (-Real.pi) 0) :
    Real.tan (φ / 2) < 0 := by
  have hs := (s1Root_neg_of_mem_Ioo hφ).1; rw [s1Root_apply] at hs; linarith

private lemma polarCharDet_type1_asympStable_iff {η κ φ : ℝ} {L : ℂ → ℂ} {τ : ℝ}
    (heq : IsType1Equilibrium η κ φ) (hφ : φ ∈ Ioo (-Real.pi) 0) :
    IsSpectrallyAsympStable (fun s ↦ polarCharDet η κ 1 φ L s τ) ↔
      IsSpectrallyAsympStable (fun s ↦ type1CharDelta κ φ L s τ) := by
  have hs1 : s1Root φ < 0 := (s1Root_neg_of_mem_Ioo hφ).1
  rw [isSpectrallyAsympStable_iff, isSpectrallyAsympStable_iff]
  refine ⟨fun h s hs ↦ h s ((polarCharDet_type1_eq_zero_iff heq L s τ).mpr (Or.inr hs)),
    fun h s hs ↦ ?_⟩
  rcases (polarCharDet_type1_eq_zero_iff heq L s τ).mp hs with rfl | hdelta
  · rw [Complex.ofReal_re]; exact hs1
  · exact h s hdelta

private lemma polarCharDet_type1_unstable_iff {η κ φ : ℝ} {L : ℂ → ℂ} {τ : ℝ}
    (heq : IsType1Equilibrium η κ φ) (hφ : φ ∈ Ioo (-Real.pi) 0) :
    IsSpectrallyUnstable (fun s ↦ polarCharDet η κ 1 φ L s τ) ↔
      IsSpectrallyUnstable (fun s ↦ type1CharDelta κ φ L s τ) := by
  have hs1 : s1Root φ < 0 := (s1Root_neg_of_mem_Ioo hφ).1
  rw [isSpectrallyUnstable_iff, isSpectrallyUnstable_iff]
  refine ⟨fun ⟨s, hs, hre⟩ ↦ ?_, fun ⟨s, hd, hre⟩ ↦
    ⟨s, (polarCharDet_type1_eq_zero_iff heq L s τ).mpr (Or.inr hd), hre⟩⟩
  rcases (polarCharDet_type1_eq_zero_iff heq L s τ).mp hs with rfl | hdelta
  · rw [Complex.ofReal_re] at hre; linarith
  · exact ⟨s, hdelta, hre⟩

private lemma type1CharDelta_zero_eq_of_admissible {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (κ φ : ℝ) (s : ℂ) :
    type1CharDelta κ φ (laplaceStieltjes μ) s 0 = s + ((a1Coeff φ - b1Coeff κ φ : ℝ) : ℂ) := by
  rw [type1CharDelta_apply, Complex.ofReal_zero, zero_mul, h.laplaceStieltjes_zero, mul_one,
    Complex.ofReal_sub]; ring

private lemma phase_quadrant_trig {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Ioo (Real.pi / 2 + (n : ℝ) * Real.pi) (Real.pi + (n : ℝ) * Real.pi)) :
    Real.tan θ < 0 ∧ Real.sin θ ≠ 0 ∧ Real.cos θ ≠ 0 ∧
      (Even n → 0 < Real.sin θ ∧ Real.cos θ < 0) ∧
      (Odd n → Real.sin θ < 0 ∧ 0 < Real.cos θ) := by
  set θ₀ : ℝ := θ - (n : ℝ) * Real.pi
  have hθ₀ : θ₀ ∈ Ioo (Real.pi / 2) Real.pi := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hsin₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1, Real.pi_pos]) hθ₀.2
  have hcos₀ : Real.cos θ₀ < 0 := by
    have hpos : 0 < Real.sin (θ₀ - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ₀.1]) (by linarith [hθ₀.2, Real.pi_pos])
    linarith [Real.sin_sub_pi_div_two θ₀]
  have hθ_eq : θ = θ₀ + (n : ℝ) * Real.pi := by dsimp [θ₀]; ring
  have heven : Even n → 0 < Real.sin θ ∧ Real.cos θ < 0 := by
    rintro ⟨m, rfl⟩
    have hshift : θ = θ₀ + (m : ℝ) * (2 * Real.pi) := by rw [hθ_eq]; push_cast; ring
    rw [hshift, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]; exact ⟨hsin₀, hcos₀⟩
  have hodd : Odd n → Real.sin θ < 0 ∧ 0 < Real.cos θ := by
    rintro ⟨m, rfl⟩
    have hshift : θ = (θ₀ + Real.pi) + (m : ℝ) * (2 * Real.pi) := by rw [hθ_eq]; push_cast; ring
    rw [hshift, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
      Real.sin_add_pi, Real.cos_add_pi]
    exact ⟨by linarith, by linarith⟩
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨hs, hc⟩ := heven hn
    exact ⟨by rw [Real.tan_eq_sin_div_cos]; exact div_neg_of_pos_of_neg hs hc,
      hs.ne', hc.ne, heven, fun ho ↦ (Nat.not_even_iff_odd.mpr ho hn).elim⟩
  · obtain ⟨hs, hc⟩ := hodd hn
    exact ⟨by rw [Real.tan_eq_sin_div_cos]; exact div_neg_of_neg_of_pos hs hc,
      hs.ne, hc.ne', fun he ↦ (Nat.not_even_iff_odd.mpr hn he).elim, hodd⟩

private lemma exists_even_phase_of_sin_pos_cos_neg {θ : ℝ} (hθ : 0 < θ)
    (hsin : 0 < Real.sin θ) (hcos : Real.cos θ < 0) :
    ∃ m : ℕ, θ ∈ Ioo (Real.pi / 2 + ((2 * m : ℕ) : ℝ) * Real.pi)
      (Real.pi + ((2 * m : ℕ) : ℝ) * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let m : ℕ := Nat.floor (θ / (2 * Real.pi))
  have hm_le := (le_div_iff₀ h2pi).mp (Nat.floor_le (div_nonneg hθ.le h2pi.le))
  have hm_lt := (div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one (θ / (2 * Real.pi)))
  set θ₀ : ℝ := θ - (m : ℝ) * (2 * Real.pi)
  have hθ_eq : θ = θ₀ + (m : ℝ) * (2 * Real.pi) := by dsimp [θ₀]; ring
  have hsin₀ : 0 < Real.sin θ₀ := by rwa [hθ_eq, Real.sin_add_nat_mul_two_pi] at hsin
  have hcos₀ : Real.cos θ₀ < 0 := by rwa [hθ_eq, Real.cos_add_nat_mul_two_pi] at hcos
  have hlt_pi : θ₀ < Real.pi := by
    by_contra hge; push Not at hge
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by dsimp [θ₀]; linarith : θ₀ - Real.pi ≤ Real.pi)
    rw [Real.sin_sub_pi] at hnn; linarith
  have hgt_half : Real.pi / 2 < θ₀ := by
    by_contra hle; push Not at hle
    have hnn := Real.cos_nonneg_of_mem_Icc
      ⟨by dsimp [θ₀]; linarith [Real.pi_pos], hle⟩
    linarith
  refine ⟨m, ?_, ?_⟩ <;> push_cast <;> dsimp [θ₀] at hgt_half hlt_pi <;> linarith

private lemma hopf_angle_trig_eval {φ τ ν T : ℝ} (hφ : φ ∈ Ioo (-Real.pi) Real.pi)
    (hτ : 0 < τ) (hT : T ≠ 0) (htan : Real.tan (φ / 2) = ν / (2 * τ * T)) :
    let Q := 4 * τ ^ 2 * T ^ 2 + ν ^ 2
    Real.sin φ = 4 * τ * ν * T / Q ∧
      1 - Real.cos φ = 2 * ν ^ 2 / Q ∧
      (1 - Real.cos φ) / (1 + Real.cos φ) = ν ^ 2 / (4 * τ ^ 2 * T ^ 2) := by
  intro Q
  obtain ⟨hsin, h1m, _, hfrac⟩ := half_angle_tan_identities hφ
  have hQ_ne : Q ≠ 0 := by
    have : 0 < 4 * τ ^ 2 * T ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hT)
    dsimp [Q]; positivity
  have h1t : 1 + (ν / (2 * τ * T)) ^ 2 = Q / (4 * τ ^ 2 * T ^ 2) := by
    dsimp [Q]; field_simp [hτ.ne', hT]; ring
  refine ⟨?_, ?_, by rw [hfrac, htan]; ring⟩
  · rw [hsin, htan, h1t]; field_simp [hτ.ne', hT, hQ_ne]
  · rw [h1m, htan, h1t]; field_simp [hτ.ne', hT, hQ_ne]; ring

/-! ### Delay-independent stability for `κ < 0` and fourth-quadrant necessity -/

/-- For `κ < 0` and any lower-semicircle angle `φ ∈ (-π, 0)`, both scalar type 1 characteristic
coefficients `a₁(φ)` and `b₁(κ, φ)` are strictly positive. -/
theorem a1Coeff_pos_and_b1Coeff_pos_of_neg_kappa {κ φ : ℝ} (hκ : κ < 0)
    (hφ : φ ∈ Ioo (-Real.pi) 0) :
    0 < a1Coeff φ ∧ 0 < b1Coeff κ φ := by
  have hsin : Real.sin φ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hφ.2 hφ.1
  have hsin3 : Real.sin φ ^ 3 < 0 := by
    rw [show Real.sin φ ^ 3 = Real.sin φ * Real.sin φ ^ 2 by ring]
    exact mul_neg_of_neg_of_pos hsin (sq_pos_of_ne_zero hsin.ne)
  exact ⟨(s1Root_neg_of_mem_Ioo hφ).2, by rw [b1Coeff_apply]; nlinarith⟩

/-- For any admissible delay kernel and type 1 equilibrium, delay-free spectral asymptotic
stability at `τ = 0` coincides with `IsDelayFreeType1AsympStable`. -/
theorem isDelayFreeType1AsympStable_iff_polarCharDet_zero
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ η κ φ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (heq : IsType1Equilibrium η κ φ) :
    IsDelayFreeType1AsympStable η κ φ ↔
      IsSpectrallyAsympStable (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes μ) s 0) := by
  rw [isDelayFreeType1AsympStable_iff_spectrallyAsympStable heq,
    isSpectrallyAsympStable_iff, isSpectrallyAsympStable_iff]
  have hfn : ∀ s : ℂ, polarCharDet η κ 1 φ (laplaceStieltjes μ) s 0 =
      polarCharDet η κ 1 φ (fun _ ↦ 1) s 0 := fun s ↦ by
    rw [polarCharDet_type1_eq heq, polarCharDet_type1_eq heq, type1CharDelta_apply,
      type1CharDelta_apply, Complex.ofReal_zero, zero_mul, h.laplaceStieltjes_zero]
  simp only [hfn]

/-- For a lower-semicircle type 1 equilibrium and any admissible delay kernel, delay-free spectral
instability at `τ = 0` is equivalent to `a₁(φ) < b₁(κ, φ)`. -/
theorem isSpectrallyUnstable_type1_zero_iff
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ η κ φ : ℝ}
    (h : IsAdmissibleDelayKernel l μ σ) (heq : IsType1Equilibrium η κ φ)
    (hφ : φ ∈ Ioo (-Real.pi) 0) :
    IsSpectrallyUnstable (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes μ) s 0) ↔
      a1Coeff φ < b1Coeff κ φ := by
  rw [polarCharDet_type1_unstable_iff heq hφ, isSpectrallyUnstable_iff]
  simp only [type1CharDelta_zero_eq_of_admissible h]
  refine ⟨fun ⟨s, hs, hre⟩ ↦ ?_, fun hlt ↦ ⟨((b1Coeff κ φ - a1Coeff φ : ℝ) : ℂ),
    by push_cast; ring, by rw [Complex.ofReal_re]; linarith⟩⟩
  have hse : s = ((b1Coeff κ φ - a1Coeff φ : ℝ) : ℂ) := by
    push_cast at hs ⊢; linear_combination hs
  rw [hse, Complex.ofReal_re] at hre; linarith

/-- Delay-independent asymptotic stability for lower-semicircle type 1 equilibria with `κ < 0`:
delay-free asymptotic stability persists for every admissible delay kernel and every `τ ≥ 0`. -/
theorem type1_delayIndep_asympStable
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ η κ φ τ : ℝ}
    (hκ : κ < 0) (hφ : φ ∈ Ioo (-Real.pi) 0) (heq : IsType1Equilibrium η κ φ)
    (h : IsAdmissibleDelayKernel l μ σ) (hstab : IsDelayFreeType1AsympStable η κ φ)
    (hτ : 0 ≤ τ) :
    IsSpectrallyAsympStable (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes μ) s τ) ∧
      IsSpectrallyAsympStable (fun s ↦ type1CharDelta κ φ (laplaceStieltjes μ) s τ) := by
  obtain ⟨_, hb1_pos⟩ := a1Coeff_pos_and_b1Coeff_pos_of_neg_kappa hκ hφ
  have hba : b1Coeff κ φ < a1Coeff φ := ((isDelayFreeType1AsympStable_iff _ _ _).mp hstab).2.2
  have hdelta :
      IsSpectrallyAsympStable (fun s ↦ type1CharDelta κ φ (laplaceStieltjes μ) s τ) := by
    rw [isSpectrallyAsympStable_iff]
    intro s hs; by_contra hge; push Not at hge
    have hL : ‖laplaceStieltjes μ ((τ : ℂ) * s)‖ ≤ 1 :=
      h.norm_laplaceStieltjes_le_one (by simpa [Complex.re_ofReal_mul] using mul_nonneg hτ hge)
    have hsum : s + (a1Coeff φ : ℂ) = (b1Coeff κ φ : ℂ) * laplaceStieltjes μ ((τ : ℂ) * s) := by
      rw [type1CharDelta_apply] at hs; linear_combination hs
    have hupper : ‖s + (a1Coeff φ : ℂ)‖ ≤ b1Coeff κ φ := by
      rw [hsum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb1_pos]
      simpa using mul_le_mul_of_nonneg_left hL hb1_pos.le
    have hlower : a1Coeff φ ≤ ‖s + (a1Coeff φ : ℂ)‖ := by
      calc a1Coeff φ ≤ s.re + a1Coeff φ := by linarith
        _ = (s + (a1Coeff φ : ℂ)).re := by rw [Complex.add_re, Complex.ofReal_re]
        _ ≤ ‖s + (a1Coeff φ : ℂ)‖ := Complex.re_le_norm _
    linarith
  exact ⟨(polarCharDet_type1_asympStable_iff heq hφ).mpr hdelta, hdelta⟩

/-- Delay-independent instability for lower-semicircle type 1 equilibria with `κ < 0`:
delay-free spectral instability persists for every admissible delay kernel and every `τ ≥ 0`. -/
theorem type1_delayIndep_unstable
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ η κ φ τ : ℝ}
    (_hκ : κ < 0) (hφ : φ ∈ Ioo (-Real.pi) 0) (heq : IsType1Equilibrium η κ φ)
    (h : IsAdmissibleDelayKernel l μ σ)
    (hunstab : IsSpectrallyUnstable (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes μ) s 0))
    (hτ : 0 ≤ τ) :
    IsSpectrallyUnstable (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes μ) s τ) ∧
      IsSpectrallyUnstable (fun s ↦ type1CharDelta κ φ (laplaceStieltjes μ) s τ) := by
  have hab := (isSpectrallyUnstable_type1_zero_iff h heq hφ).mp hunstab
  have hdelta : IsSpectrallyUnstable (fun s ↦ type1CharDelta κ φ (laplaceStieltjes μ) s τ) := by
    rw [type1CharDelta_def]; exact isSpectrallyUnstable_charDelta_of_lt h le_rfl hτ hab
  exact ⟨(polarCharDet_type1_unstable_iff heq hφ).mpr hdelta, hdelta⟩

/-- Fourth-quadrant necessity for delay-induced destabilization of type 1 equilibria: if a
delay-free asymptotically stable type 1 equilibrium loses spectral asymptotic stability for some
admissible delay kernel and delay `τ > 0`, then necessarily `κ > 0` and `η < 0`. -/
theorem type1_destabilization_fourthQuadrant_necessary
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ η κ φ τ : ℝ}
    (heq : IsType1Equilibrium η κ φ) (hstab : IsDelayFreeType1AsympStable η κ φ)
    (h : IsAdmissibleDelayKernel l μ σ) (hτ : 0 < τ)
    (hdestab : ¬ IsSpectrallyAsympStable
      (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes μ) s τ)) :
    0 < κ ∧ η < 0 := by
  have hφ : φ ∈ Ioo (-Real.pi) 0 :=
    ((isDelayFreeType1AsympStable_iff_lower_and_deriv_pos heq).mp hstab).1
  have hκ_pos : 0 < κ := by
    rcases lt_trichotomy κ 0 with hneg | rfl | hpos
    · exact (hdestab (type1_delayIndep_asympStable hneg hφ heq h hstab hτ.le).1).elim
    · exfalso; apply hdestab
      rw [polarCharDet_type1_asympStable_iff heq hφ, isSpectrallyAsympStable_iff]
      intro s hs; rw [type1CharDelta_apply, b1Coeff_apply] at hs
      have hse : s = -(a1Coeff φ : ℂ) := by
        simp only [mul_zero, zero_mul, Complex.ofReal_zero, sub_zero] at hs; linear_combination hs
      rw [hse, Complex.neg_re, Complex.ofReal_re]; linarith [(s1Root_neg_of_mem_Ioo hφ).2]
    · exact hpos
  have hφ_Ioo : φ ∈ Ioo (-Real.pi) Real.pi := ⟨hφ.1, lt_trans hφ.2 Real.pi_pos⟩
  obtain ⟨_, h1m, _, hfrac⟩ := half_angle_tan_identities hφ_Ioo
  have hFn := (isType1Equilibrium_iff_type1EquilFn hφ_Ioo hφ.2.ne).mp heq
  have ht2 : 0 < Real.tan (φ / 2) ^ 2 := sq_pos_of_ne_zero (tan_half_neg_of_lower hφ).ne
  have h1m_pos : 0 < 1 - Real.cos φ := by rw [h1m]; positivity
  have hη_neg : η < 0 := by
    rw [← hFn, type1EquilFn_apply, hfrac]
    have : 0 < κ * (1 - Real.cos φ) ^ 2 := by positivity
    linarith
  exact ⟨hκ_pos, hη_neg⟩

/-! ### Hopf curves for phase-regular delay kernels -/

/-- Separation of `Δ₁(i ν / τ, τ) = 0` into real and imaginary parts for a phase-regular delay
kernel with `τ > 0` and `ν ≥ 0`. -/
theorem type1CharDelta_imag_eq_zero_iff
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ} {r a : ℝ → ℝ}
    (hp : IsPhaseRegularKernel l μ σ r a) {κ φ τ ν : ℝ} (hτ : 0 < τ) (hν : 0 ≤ ν) :
    type1CharDelta κ φ (laplaceStieltjes μ) (Complex.I * ((ν / τ : ℝ) : ℂ)) τ = 0 ↔
      κ * Real.sin φ ^ 3 * r ν * Real.cos (a ν) = -Real.tan (φ / 2) ∧
        κ * Real.sin φ ^ 3 * r ν * Real.sin (a ν) = -ν / (2 * τ) := by
  have harg : (τ : ℂ) * (Complex.I * ((ν / τ : ℝ) : ℂ)) = Complex.I * (ν : ℂ) := by
    calc (τ : ℂ) * (Complex.I * ((ν / τ : ℝ) : ℂ))
        = Complex.I * ((τ * (ν / τ) : ℝ) : ℂ) := by push_cast; ring
      _ = Complex.I * (ν : ℂ) := by rw [mul_div_cancel₀ ν hτ.ne']
  rw [type1CharDelta_apply, harg, a1Coeff_apply, b1Coeff_apply, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.zero_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, add_zero,
    hp.re_laplace_I_mul hν, hp.im_laplace_I_mul hν]
  constructor <;> rintro ⟨hre, him⟩ <;> refine ⟨by linarith, ?_⟩
  · have : 2 * τ * (κ * Real.sin φ ^ 3 * r ν * Real.sin (a ν)) = -ν := by
      have h1 : κ * Real.sin φ ^ 3 * r ν * Real.sin (a ν) = -(ν / τ) / 2 := by linarith
      rw [h1]; field_simp [hτ.ne']
    rw [eq_div_iff (by positivity : (2 : ℝ) * τ ≠ 0)]; linarith
  · have h2 : -ν / (2 * τ) = -(ν / τ) / 2 := by field_simp [hτ.ne']
    linarith

/-- Angle and tangent relations forced by a purely imaginary root `i ν / τ` (`ν > 0, τ > 0`) of
`Δ₁` at a lower-semicircle angle `φ ∈ (-π, 0)` for a phase-regular delay kernel. -/
theorem type1CharDelta_imag_eq_zero_angle
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ} {r a : ℝ → ℝ}
    (hp : IsPhaseRegularKernel l μ σ r a) {κ φ τ ν : ℝ}
    (hτ : 0 < τ) (hν : 0 < ν) (hφ : φ ∈ Ioo (-Real.pi) 0)
    (hzero : type1CharDelta κ φ (laplaceStieltjes μ) (Complex.I * ((ν / τ : ℝ) : ℂ)) τ = 0) :
    κ ≠ 0 ∧ Real.cos (a ν) ≠ 0 ∧ Real.tan (a ν) < 0 ∧
      Real.tan (a ν) / ν = 1 / (2 * τ) * (Real.tan (φ / 2))⁻¹ ∧
      φ = 2 * Real.arctan (ν / (2 * τ) * (Real.tan (a ν))⁻¹) := by
  obtain ⟨hre, him⟩ := (type1CharDelta_imag_eq_zero_iff hp hτ hν.le).mp hzero
  have htan_neg : Real.tan (φ / 2) < 0 := tan_half_neg_of_lower hφ
  have hcos_ne : Real.cos (a ν) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hre; linarith
  have hκ_ne : κ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_mul, zero_mul] at hre; linarith
  have hsin_ne : Real.sin φ ≠ 0 := (Real.sin_neg_of_neg_of_neg_pi_lt hφ.2 hφ.1).ne
  have hr_ne : r ν ≠ 0 := (hp.r_pos hν.le).ne'
  have htan_eq : Real.tan (a ν) = ν / (2 * τ * Real.tan (φ / 2)) := by
    rw [Real.tan_eq_sin_div_cos, show Real.sin (a ν) / Real.cos (a ν) =
      (κ * Real.sin φ ^ 3 * r ν * Real.sin (a ν)) /
        (κ * Real.sin φ ^ 3 * r ν * Real.cos (a ν)) by
          field_simp [hκ_ne, hsin_ne, hr_ne, hcos_ne], him, hre]
    field_simp [hτ.ne', htan_neg.ne]
  have htan_a_neg : Real.tan (a ν) < 0 :=
    htan_eq ▸ div_neg_of_pos_of_neg hν (mul_neg_of_pos_of_neg (by positivity) htan_neg)
  have htan_phi : Real.tan (φ / 2) = ν / (2 * τ) * (Real.tan (a ν))⁻¹ := by
    rw [htan_eq]; field_simp [hν.ne', hτ.ne', htan_neg.ne]
  refine ⟨hκ_ne, hcos_ne, htan_a_neg,
    by rw [htan_eq]; field_simp [hν.ne', hτ.ne', htan_neg.ne], ?_⟩
  rw [← htan_phi, Real.arctan_tan (by linarith [hφ.1]) (by linarith [hφ.2, Real.pi_pos])]; ring

/-- Candidate frequency interval `I_n = {ν > 0 | a(ν) ∈ (π / 2 + n π, π + n π)}` for the `n`-th
parametric type 1 Hopf curve of a phase-regular delay kernel. -/
def type1PhaseInterval (a : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  {ν : ℝ | 0 < ν ∧ a ν ∈ Ioo (Real.pi / 2 + (n : ℝ) * Real.pi) (Real.pi + (n : ℝ) * Real.pi)}

lemma type1PhaseInterval_def (a : ℝ → ℝ) (n : ℕ) :
    type1PhaseInterval a n =
      {ν : ℝ | 0 < ν ∧
        a ν ∈ Ioo (Real.pi / 2 + (n : ℝ) * Real.pi) (Real.pi + (n : ℝ) * Real.pi)} := by rfl

@[simp]
lemma mem_type1PhaseInterval_iff (a : ℝ → ℝ) (n : ℕ) (ν : ℝ) :
    ν ∈ type1PhaseInterval a n ↔
      0 < ν ∧ a ν ∈ Ioo (Real.pi / 2 + (n : ℝ) * Real.pi) (Real.pi + (n : ℝ) * Real.pi) := by rfl

/-- Parametric `κ`-coordinate of the candidate type 1 Hopf curve for a phase-regular delay kernel
with modulus `r` and phase `a`. -/
noncomputable def type1HopfKappa (r a : ℝ → ℝ) (τ ν : ℝ) : ℝ :=
  -(4 * τ ^ 2 * Real.tan (a ν) ^ 2 + ν ^ 2) ^ 3 /
    (128 * τ ^ 4 * ν ^ 2 * Real.tan (a ν) ^ 3 * r ν * Real.sin (a ν))

lemma type1HopfKappa_def (r a : ℝ → ℝ) :
    type1HopfKappa r a = fun τ ν ↦
      -(4 * τ ^ 2 * Real.tan (a ν) ^ 2 + ν ^ 2) ^ 3 /
        (128 * τ ^ 4 * ν ^ 2 * Real.tan (a ν) ^ 3 * r ν * Real.sin (a ν)) := by rfl

@[simp]
lemma type1HopfKappa_apply (r a : ℝ → ℝ) (τ ν : ℝ) :
    type1HopfKappa r a τ ν =
      -(4 * τ ^ 2 * Real.tan (a ν) ^ 2 + ν ^ 2) ^ 3 /
        (128 * τ ^ 4 * ν ^ 2 * Real.tan (a ν) ^ 3 * r ν * Real.sin (a ν)) := by rfl

/-- Parametric `η`-coordinate of the candidate type 1 Hopf curve for a phase-regular delay kernel
with modulus `r` and phase `a`. -/
noncomputable def type1HopfEta (r a : ℝ → ℝ) (τ ν : ℝ) : ℝ :=
  ν ^ 2 / (4 * τ ^ 2 * Real.tan (a ν) ^ 2) *
    ((4 * τ ^ 2 * Real.tan (a ν) ^ 2 + ν ^ 2) /
      (8 * τ ^ 2 * Real.tan (a ν) * r ν * Real.sin (a ν)) - 1)

lemma type1HopfEta_def (r a : ℝ → ℝ) :
    type1HopfEta r a = fun τ ν ↦
      ν ^ 2 / (4 * τ ^ 2 * Real.tan (a ν) ^ 2) *
        ((4 * τ ^ 2 * Real.tan (a ν) ^ 2 + ν ^ 2) /
          (8 * τ ^ 2 * Real.tan (a ν) * r ν * Real.sin (a ν)) - 1) := by rfl

@[simp]
lemma type1HopfEta_apply (r a : ℝ → ℝ) (τ ν : ℝ) :
    type1HopfEta r a τ ν =
      ν ^ 2 / (4 * τ ^ 2 * Real.tan (a ν) ^ 2) *
        ((4 * τ ^ 2 * Real.tan (a ν) ^ 2 + ν ^ 2) /
          (8 * τ ^ 2 * Real.tan (a ν) * r ν * Real.sin (a ν)) - 1) := by rfl

/-- Algebraic validity of the parametric Hopf curve on every candidate interval `I_n`: for every
`n : ℕ` and `ν ∈ I_n` (`τ > 0`), the angle `φ = 2 arctan (ν / (2 τ tan (a ν)))` defines a
lower-semicircle type 1 equilibrium at `(κ(ν), η(ν))` with purely imaginary root `i ν / τ`. -/
theorem type1Hopf_valid
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ} {r a : ℝ → ℝ}
    (hp : IsPhaseRegularKernel l μ σ r a) {τ ν : ℝ} {n : ℕ}
    (hτ : 0 < τ) (hν : ν ∈ type1PhaseInterval a n) :
    let φ := 2 * Real.arctan (ν / (2 * τ * Real.tan (a ν)))
    φ ∈ Ioo (-Real.pi) 0 ∧
      IsType1Equilibrium (type1HopfEta r a τ ν) (type1HopfKappa r a τ ν) φ ∧
      type1CharDelta (type1HopfKappa r a τ ν) φ (laplaceStieltjes μ)
        (Complex.I * ((ν / τ : ℝ) : ℂ)) τ = 0 := by
  intro φ
  obtain ⟨hν_pos, ha_mem⟩ := (mem_type1PhaseInterval_iff a n ν).mp hν
  obtain ⟨htan_neg, hsin_ne, hcos_ne, _, _⟩ := phase_quadrant_trig ha_mem
  have hr_pos : 0 < r ν := hp.r_pos hν_pos.le
  set T : ℝ := Real.tan (a ν)
  set Q : ℝ := 4 * τ ^ 2 * T ^ 2 + ν ^ 2
  have hQ_pos : 0 < Q := by positivity
  have harg_neg : ν / (2 * τ * T) < 0 :=
    div_neg_of_pos_of_neg hν_pos (mul_neg_of_pos_of_neg (by positivity) htan_neg)
  have hφ_mem : φ ∈ Ioo (-Real.pi) 0 := by
    have hhi : Real.arctan (ν / (2 * τ * T)) < 0 := by
      have := Real.arctan_pos.mpr (neg_pos.mpr harg_neg); rw [Real.arctan_neg] at this; linarith
    dsimp [φ]; exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan (ν / (2 * τ * T))], by linarith⟩
  have hφ_Ioo : φ ∈ Ioo (-Real.pi) Real.pi := ⟨hφ_mem.1, lt_trans hφ_mem.2 Real.pi_pos⟩
  have htan_half : Real.tan (φ / 2) = ν / (2 * τ * T) := by
    dsimp [φ]; rw [mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), Real.tan_arctan]
  obtain ⟨hsin_phi, h1m_cos, hfrac_cos⟩ := hopf_angle_trig_eval hφ_Ioo hτ htan_neg.ne htan_half
  have hequil : IsType1Equilibrium (type1HopfEta r a τ ν) (type1HopfKappa r a τ ν) φ := by
    rw [isType1Equilibrium_iff_type1EquilFn hφ_Ioo hφ_mem.2.ne, type1EquilFn_apply, hfrac_cos,
      h1m_cos, type1HopfKappa_apply, type1HopfEta_apply]
    change -(-(Q ^ 3) / (128 * τ ^ 4 * ν ^ 2 * T ^ 3 * r ν * Real.sin (a ν))) *
        (2 * ν ^ 2 / Q) ^ 2 - ν ^ 2 / (4 * τ ^ 2 * T ^ 2) =
      ν ^ 2 / (4 * τ ^ 2 * T ^ 2) * (Q / (8 * τ ^ 2 * T * r ν * Real.sin (a ν)) - 1)
    field_simp [hτ.ne', hν_pos.ne', htan_neg.ne, hr_pos.ne', hsin_ne, hQ_pos.ne']; ring
  have hdelta : type1CharDelta (type1HopfKappa r a τ ν) φ (laplaceStieltjes μ)
      (Complex.I * ((ν / τ : ℝ) : ℂ)) τ = 0 := by
    rw [type1CharDelta_imag_eq_zero_iff hp hτ hν_pos.le, hsin_phi, htan_half,
      type1HopfKappa_apply]
    have hcos_eq : Real.cos (a ν) = Real.sin (a ν) / T := by
      dsimp [T]; rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, mul_div_cancel_left₀ _ hsin_ne]
    refine ⟨?_, ?_⟩
    · rw [hcos_eq]
      change -(Q ^ 3) / (128 * τ ^ 4 * ν ^ 2 * T ^ 3 * r ν * Real.sin (a ν)) *
          (4 * τ * ν * T / Q) ^ 3 * r ν * (Real.sin (a ν) / T) = -(ν / (2 * τ * T))
      field_simp [hτ.ne', hν_pos.ne', htan_neg.ne, hr_pos.ne', hsin_ne, hQ_pos.ne']; ring
    · change -(Q ^ 3) / (128 * τ ^ 4 * ν ^ 2 * T ^ 3 * r ν * Real.sin (a ν)) *
          (4 * τ * ν * T / Q) ^ 3 * r ν * Real.sin (a ν) = -ν / (2 * τ)
      field_simp [hτ.ne', hν_pos.ne', htan_neg.ne, hr_pos.ne', hsin_ne, hQ_pos.ne']; ring
  exact ⟨hφ_mem, hequil, hdelta⟩

/-- Fourth-quadrant sign dichotomy for the parametric Hopf branches: even indices `n = 2 m` land
in the fourth quadrant `κ > 0, η < 0` with `φ = lowerType1Equil η κ`, whereas odd indices
`n = 2 m + 1` yield `κ < 0` strictly outside the fourth quadrant. -/
theorem type1Hopf_sign_dichotomy
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ} {r a : ℝ → ℝ}
    (hp : IsPhaseRegularKernel l μ σ r a) {τ ν : ℝ} {n : ℕ}
    (hτ : 0 < τ) (hν : ν ∈ type1PhaseInterval a n) :
    (Even n →
      0 < type1HopfKappa r a τ ν ∧
        type1HopfEta r a τ ν < 0 ∧
        2 * Real.arctan (ν / (2 * τ * Real.tan (a ν))) =
          lowerType1Equil (type1HopfEta r a τ ν) (type1HopfKappa r a τ ν)) ∧
    (Odd n → type1HopfKappa r a τ ν < 0) := by
  obtain ⟨hν_pos, ha_mem⟩ := (mem_type1PhaseInterval_iff a n ν).mp hν
  obtain ⟨htan_neg, _, _, heven_trig, hodd_trig⟩ := phase_quadrant_trig ha_mem
  have hr_pos : 0 < r ν := hp.r_pos hν_pos.le
  have hQ_pos : 0 < 4 * τ ^ 2 * Real.tan (a ν) ^ 2 + ν ^ 2 := by positivity
  have htan3_neg : Real.tan (a ν) ^ 3 < 0 := by
    rw [show Real.tan (a ν) ^ 3 = Real.tan (a ν) * Real.tan (a ν) ^ 2 by ring]
    exact mul_neg_of_neg_of_pos htan_neg (sq_pos_of_ne_zero htan_neg.ne)
  have hfac_pos : 0 < 128 * τ ^ 4 * ν ^ 2 := by positivity
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨hsin_pos, _⟩ := heven_trig hn
    have hκ_pos : 0 < type1HopfKappa r a τ ν := by
      rw [type1HopfKappa_apply]
      have hden_neg : 128 * τ ^ 4 * ν ^ 2 * Real.tan (a ν) ^ 3 * r ν * Real.sin (a ν) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg hfac_pos htan3_neg) hr_pos) hsin_pos
      exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hQ_pos 3)) hden_neg
    have hη_neg : type1HopfEta r a τ ν < 0 := by
      rw [type1HopfEta_apply]
      have hpre : 0 < ν ^ 2 / (4 * τ ^ 2 * Real.tan (a ν) ^ 2) :=
        div_pos (sq_pos_of_pos hν_pos) (mul_pos (by positivity) (sq_pos_of_ne_zero htan_neg.ne))
      have hden_neg : 8 * τ ^ 2 * Real.tan (a ν) * r ν * Real.sin (a ν) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by positivity) htan_neg) hr_pos) hsin_pos
      exact mul_neg_of_pos_of_neg hpre (by linarith [div_neg_of_pos_of_neg hQ_pos hden_neg])
    obtain ⟨hφ_mem, hequil, _⟩ := type1Hopf_valid hp hτ hν
    exact ⟨hκ_pos, hη_neg, lowerType1Equil_unique hκ_pos hη_neg hφ_mem hequil⟩
  · obtain ⟨hsin_neg, _⟩ := hodd_trig hn
    rw [type1HopfKappa_apply]
    have hden_pos : 0 < 128 * τ ^ 4 * ν ^ 2 * Real.tan (a ν) ^ 3 * r ν * Real.sin (a ν) := by
      have h1 : 0 < Real.tan (a ν) ^ 3 * Real.sin (a ν) :=
        mul_pos_of_neg_of_neg htan3_neg hsin_neg
      rw [show 128 * τ ^ 4 * ν ^ 2 * Real.tan (a ν) ^ 3 * r ν * Real.sin (a ν) =
        (128 * τ ^ 4 * ν ^ 2 * r ν) * (Real.tan (a ν) ^ 3 * Real.sin (a ν)) by ring]; positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hQ_pos 3)) hden_pos

/-- Converse fourth-quadrant Hopf curve characterization: for `κ > 0`, `η < 0`, `τ > 0`, `ν > 0`,
and a phase-regular delay kernel, `i ν / τ` is a root of `Δ₁` at `lowerType1Equil η κ` if and
only if `ν` lies in an even-index interval `I_{2 m}` and `(κ, η)` equals the parametric Hopf
curve point at `ν`. -/
theorem type1CharDelta_fourthQuadrant_imag_iff
    {l : ℝ → Measure ℝ} {μ : Measure ℝ} {σ : ℝ} {r a : ℝ → ℝ}
    (hp : IsPhaseRegularKernel l μ σ r a) {η κ τ ν : ℝ}
    (hκ : 0 < κ) (hη : η < 0) (hτ : 0 < τ) (hν : 0 < ν) :
    type1CharDelta κ (lowerType1Equil η κ) (laplaceStieltjes μ)
        (Complex.I * ((ν / τ : ℝ) : ℂ)) τ = 0 ↔
      (∃ m : ℕ, ν ∈ type1PhaseInterval a (2 * m)) ∧
        κ = type1HopfKappa r a τ ν ∧ η = type1HopfEta r a τ ν := by
  set φ : ℝ := lowerType1Equil η κ
  obtain ⟨hφ_mem, heq_phi, _, _, _, _⟩ := lowerType1Equil_spec hκ hη
  constructor
  · intro hzero
    obtain ⟨hre, him⟩ := (type1CharDelta_imag_eq_zero_iff hp hτ hν.le).mp hzero
    obtain ⟨_, _, htan_neg, _, hφ_eq⟩ :=
      type1CharDelta_imag_eq_zero_angle hp hτ hν hφ_mem hzero
    change φ = _ at hφ_eq
    have hsin_phi := Real.sin_neg_of_neg_of_neg_pi_lt hφ_mem.2 hφ_mem.1
    have hsin3 : Real.sin φ ^ 3 < 0 := by
      rw [show Real.sin φ ^ 3 = Real.sin φ * Real.sin φ ^ 2 by ring]
      exact mul_neg_of_neg_of_pos hsin_phi (sq_pos_of_ne_zero hsin_phi.ne)
    have hcoeff_neg : κ * Real.sin φ ^ 3 * r ν < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hκ hsin3) (hp.r_pos hν.le)
    have hcos_a_neg : Real.cos (a ν) < 0 := by
      by_contra hge; push Not at hge; linarith [tan_half_neg_of_lower hφ_mem,
        mul_nonpos_of_nonpos_of_nonneg hcoeff_neg.le hge]
    have hsin_a_pos : 0 < Real.sin (a ν) := by
      by_contra hle; push Not at hle
      have hneg : -ν / (2 * τ) < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
      linarith [mul_nonneg_of_nonpos_of_nonpos hcoeff_neg.le hle]
    obtain ⟨m, hm_mem⟩ := exists_even_phase_of_sin_pos_cos_neg (hp.a_pos hν) hsin_a_pos hcos_a_neg
    have hν_mem : ν ∈ type1PhaseInterval a (2 * m) := ⟨hν, hm_mem⟩
    have hφ_Ioo : φ ∈ Ioo (-Real.pi) Real.pi := ⟨hφ_mem.1, lt_trans hφ_mem.2 Real.pi_pos⟩
    set T : ℝ := Real.tan (a ν)
    set Q : ℝ := 4 * τ ^ 2 * T ^ 2 + ν ^ 2
    have hQ_pos : 0 < Q := by positivity
    have htan_half : Real.tan (φ / 2) = ν / (2 * τ * T) := by
      rw [hφ_eq, mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)), Real.tan_arctan]
      field_simp [hτ.ne', htan_neg.ne]
    obtain ⟨hsin_eq, _, _⟩ := hopf_angle_trig_eval hφ_Ioo hτ htan_neg.ne htan_half
    have hκ_eq : κ = type1HopfKappa r a τ ν := by
      rw [hsin_eq, div_pow] at him
      field_simp [hQ_pos.ne', hτ.ne'] at him
      rw [type1HopfKappa_apply]
      change κ = -(Q ^ 3) / (128 * τ ^ 4 * ν ^ 2 * T ^ 3 * r ν * Real.sin (a ν))
      have hden : 128 * τ ^ 4 * ν ^ 2 * T ^ 3 * r ν * Real.sin (a ν) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (pow_ne_zero 4 hτ.ne')) (pow_ne_zero 2 hν.ne')) (pow_ne_zero 3 htan_neg.ne))
          (hp.r_pos hν.le).ne') hsin_a_pos.ne'
      rw [eq_div_iff hden]; linear_combination him
    have hη_eq : η = type1HopfEta r a τ ν := by
      obtain ⟨_, heq_valid, _⟩ := type1Hopf_valid hp hτ hν_mem
      have hφ_v : 2 * Real.arctan (ν / (2 * τ * T)) = φ := by
        rw [hφ_eq]; congr 1; field_simp [hτ.ne', htan_neg.ne]
      rw [hφ_v, ← hκ_eq] at heq_valid
      linarith [(isType1Equilibrium_iff_type1EquilFn hφ_Ioo hφ_mem.2.ne).mp heq_phi,
        (isType1Equilibrium_iff_type1EquilFn hφ_Ioo hφ_mem.2.ne).mp heq_valid]
    exact ⟨⟨m, hν_mem⟩, hκ_eq, hη_eq⟩
  · rintro ⟨⟨m, hν_mem⟩, hκ_eq, hη_eq⟩
    obtain ⟨_, _, hdelta⟩ := type1Hopf_valid hp hτ hν_mem
    obtain ⟨_, _, hφ_eq⟩ := (type1Hopf_sign_dichotomy hp hτ hν_mem).1 ⟨m, by omega⟩
    rwa [hφ_eq, ← hκ_eq, ← hη_eq] at hdelta

/-- Concrete odd-branch counterexample for the Dirac delay kernel (`τ = 1`, `n = 1`,
`ν = 7 π / 4`): the frequency lies in `I₁`, yet the parametric Hopf formula yields `κ < 0`
strictly outside the fourth quadrant. -/
theorem dirac_type1Hopf_odd_branch_counterexample :
    7 * Real.pi / 4 ∈ type1PhaseInterval id 1 ∧
      type1HopfKappa (fun _ ↦ 1) id 1 (7 * Real.pi / 4) < 0 := by
  have hmem : 7 * Real.pi / 4 ∈ type1PhaseInterval id 1 := by
    rw [mem_type1PhaseInterval_iff]
    simp only [id_eq, Nat.cast_one, one_mul, mem_Ioo]
    exact ⟨by positivity, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  exact ⟨hmem, (type1Hopf_sign_dichotomy isPhaseRegularKernel_dirac zero_lt_one hmem).2 ⟨0, rfl⟩⟩

/-! ### Concrete delay kernel examples: weak Gamma, strong Gamma, and Dirac -/

/-- For the weak Gamma kernel, every candidate Hopf frequency interval `I_n` is empty. -/
theorem type1PhaseInterval_weakGamma (n : ℕ) :
    type1PhaseInterval weakGammaPhase n = ∅ := by
  ext ν
  simp only [mem_type1PhaseInterval_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
  intro hν hlo _
  have hn : 0 ≤ (n : ℝ) * Real.pi := by positivity
  linarith [(weakGammaPhase_mem_Ioo hν).2]

/-- For the weak Gamma kernel, `lowerType1Equil η κ` in the fourth quadrant has no purely
imaginary characteristic roots for any `τ ≥ 0`. -/
theorem weakGamma_type1_no_imag_roots {η κ τ : ℝ} (hκ : 0 < κ) (hη : η < 0) (hτ : 0 ≤ τ)
    (ω : ℝ) :
    polarCharDet η κ 1 (lowerType1Equil η κ) (laplaceStieltjes weakGammaRefMeasure)
        (Complex.I * (ω : ℂ)) τ ≠ 0 ∧
      type1CharDelta κ (lowerType1Equil η κ) (laplaceStieltjes weakGammaRefMeasure)
        (Complex.I * (ω : ℂ)) τ ≠ 0 := by
  set φ : ℝ := lowerType1Equil η κ
  obtain ⟨hφ_mem, heq, _, _, _, hba⟩ := lowerType1Equil_spec hκ hη
  have hadm := isAdmissibleDelayKernel_weakGamma (σ := 1 / 2) (by norm_num) (by norm_num)
  have hpos_case : ∀ ω' : ℝ, 0 < ω' →
      type1CharDelta κ φ (laplaceStieltjes weakGammaRefMeasure) (Complex.I * (ω' : ℂ)) τ ≠ 0 := by
    intro ω' hω' hzero
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · rw [type1CharDelta_zero_eq_of_admissible hadm] at hzero
      have hre := congrArg Complex.re hzero
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul] at hre
      linarith
    · rw [← mul_div_cancel_right₀ ω' hτ_pos.ne'] at hzero
      obtain ⟨⟨m, hm⟩, _, _⟩ := (type1CharDelta_fourthQuadrant_imag_iff
        isPhaseRegularKernel_weakGamma hκ hη hτ_pos (mul_pos hω' hτ_pos)).mp hzero
      rw [type1PhaseInterval_weakGamma] at hm; exact hm
  have hdelta_ne : type1CharDelta κ φ (laplaceStieltjes weakGammaRefMeasure)
      (Complex.I * (ω : ℂ)) τ ≠ 0 := by
    rcases lt_trichotomy ω 0 with hneg | rfl | hpos
    · intro hzero
      have hconj := charDelta_conj 1 (a1Coeff φ) (b1Coeff κ φ) weakGammaRefMeasure
        (Complex.I * (ω : ℂ)) τ
      rw [type1CharDelta_def] at hzero
      rw [show starRingEnd ℂ (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) by
        simp [mul_comm], hzero, map_zero] at hconj
      exact hpos_case (-ω) (neg_pos.mpr hneg) (by rw [type1CharDelta_def]; exact hconj)
    · intro hzero
      rw [Complex.ofReal_zero, mul_zero, type1CharDelta_def,
        charDelta_zero_eq_zero_iff hadm le_rfl] at hzero; linarith
    · exact hpos_case ω hpos
  refine ⟨fun hdet ↦ ?_, hdelta_ne⟩
  rcases (polarCharDet_type1_eq_zero_iff heq _ _ _).mp hdet with hs1 | hdelta
  · have hre := congrArg Complex.re hs1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self] at hre
    linarith [(s1Root_neg_of_mem_Ioo hφ_mem).1]
  · exact hdelta_ne hdelta

/-- For the weak Gamma kernel, the unique fourth-quadrant lower type 1 equilibrium is spectrally
asymptotically stable for every delay `τ ≥ 0`. -/
theorem weakGamma_type1_asympStable {η κ τ : ℝ} (hκ : 0 < κ) (hη : η < 0) (hτ : 0 ≤ τ) :
    IsSpectrallyAsympStable
        (fun s ↦ polarCharDet η κ 1 (lowerType1Equil η κ)
          (laplaceStieltjes weakGammaRefMeasure) s τ) ∧
      IsSpectrallyAsympStable
        (fun s ↦ type1CharDelta κ (lowerType1Equil η κ)
          (laplaceStieltjes weakGammaRefMeasure) s τ) := by
  set φ : ℝ := lowerType1Equil η κ
  obtain ⟨hφ_mem, heq, hstab, _, _, _⟩ := lowerType1Equil_spec hκ hη
  have hadm := isAdmissibleDelayKernel_weakGamma (σ := 1 / 2) (by norm_num) (by norm_num)
  have hstab0 : IsSpectrallyAsympStable (fun s ↦ charDelta 1 (a1Coeff φ) (b1Coeff κ φ)
      (laplaceStieltjes weakGammaRefMeasure) s 0) := by
    have hd0 := (polarCharDet_type1_asympStable_iff heq hφ_mem).mp
      ((isDelayFreeType1AsympStable_iff_polarCharDet_zero hadm heq).mp hstab)
    rwa [type1CharDelta_def] at hd0
  have hdelta : IsSpectrallyAsympStable
      (fun s ↦ type1CharDelta κ φ (laplaceStieltjes weakGammaRefMeasure) s τ) := by
    rw [type1CharDelta_def]
    refine isSpectrallyAsympStable_charDelta_of_Icc_no_imag hadm le_rfl le_rfl ⟨le_rfl, hτ⟩
      hstab0 (fun t ht ω _ ↦ ?_) τ ⟨hτ, le_rfl⟩
    have hne := (weakGamma_type1_no_imag_roots hκ hη ht.1 ω).2
    rwa [type1CharDelta_def] at hne
  exact ⟨(polarCharDet_type1_asympStable_iff heq hφ_mem).mpr hdelta, hdelta⟩

/-- For the strong Gamma kernel, the `n = 0` candidate Hopf frequency interval is `(2, ∞)`. -/
theorem type1PhaseInterval_strongGamma_zero :
    type1PhaseInterval strongGammaPhase 0 = Ioi 2 := by
  ext ν
  simp only [mem_type1PhaseInterval_iff, Nat.cast_zero, zero_mul, add_zero, mem_Ioo, mem_Ioi]
  refine ⟨fun ⟨_, hlo, _⟩ ↦ ?_, fun hν ↦ ⟨by linarith, strongGammaPhase_mem_Ioo hν⟩⟩
  rw [strongGammaPhase_apply] at hlo
  have h2 := Real.arctan_strictMono.lt_iff_lt.mp (by rw [Real.arctan_one]; linarith :
    Real.arctan 1 < Real.arctan (ν / 2))
  linarith

/-- For the strong Gamma kernel, all candidate Hopf frequency intervals with `n ≥ 1` are empty. -/
theorem type1PhaseInterval_strongGamma_succ (n : ℕ) :
    type1PhaseInterval strongGammaPhase (n + 1) = ∅ := by
  ext ν
  simp only [mem_type1PhaseInterval_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
  intro _ hlo _
  have hn : 0 ≤ (n : ℝ) * Real.pi := by positivity
  push_cast at hlo; linarith [strongGammaPhase_lt_pi ν, Real.pi_pos]

/-- Explicit `κ`-coordinate of the strong Gamma type 1 Hopf curve for `ν > 2`. -/
noncomputable def strongGammaType1HopfKappa (τ ν : ℝ) : ℝ :=
  -((4 + ν ^ 2) ^ 2 * (64 * τ ^ 2 + (4 - ν ^ 2) ^ 2) ^ 3) /
    ((2 : ℝ) ^ 17 * τ ^ 4 * (4 - ν ^ 2) ^ 3)

lemma strongGammaType1HopfKappa_def :
    strongGammaType1HopfKappa = fun τ ν ↦
      -((4 + ν ^ 2) ^ 2 * (64 * τ ^ 2 + (4 - ν ^ 2) ^ 2) ^ 3) /
        ((2 : ℝ) ^ 17 * τ ^ 4 * (4 - ν ^ 2) ^ 3) := by rfl

@[simp]
lemma strongGammaType1HopfKappa_apply (τ ν : ℝ) :
    strongGammaType1HopfKappa τ ν =
      -((4 + ν ^ 2) ^ 2 * (64 * τ ^ 2 + (4 - ν ^ 2) ^ 2) ^ 3) /
        ((2 : ℝ) ^ 17 * τ ^ 4 * (4 - ν ^ 2) ^ 3) := by rfl

/-- Explicit `η`-coordinate of the strong Gamma type 1 Hopf curve for `ν > 2`. -/
noncomputable def strongGammaType1HopfEta (τ ν : ℝ) : ℝ :=
  ((4 - ν ^ 2) / (8 * τ)) ^ 2 *
    ((4 + ν ^ 2) ^ 2 * (64 * τ ^ 2 + (4 - ν ^ 2) ^ 2) /
      ((2 : ℝ) ^ 9 * τ ^ 2 * (4 - ν ^ 2)) - 1)

lemma strongGammaType1HopfEta_def :
    strongGammaType1HopfEta = fun τ ν ↦
      ((4 - ν ^ 2) / (8 * τ)) ^ 2 *
        ((4 + ν ^ 2) ^ 2 * (64 * τ ^ 2 + (4 - ν ^ 2) ^ 2) /
          ((2 : ℝ) ^ 9 * τ ^ 2 * (4 - ν ^ 2)) - 1) := by rfl

@[simp]
lemma strongGammaType1HopfEta_apply (τ ν : ℝ) :
    strongGammaType1HopfEta τ ν =
      ((4 - ν ^ 2) / (8 * τ)) ^ 2 *
        ((4 + ν ^ 2) ^ 2 * (64 * τ ^ 2 + (4 - ν ^ 2) ^ 2) /
          ((2 : ℝ) ^ 9 * τ ^ 2 * (4 - ν ^ 2)) - 1) := by rfl

private lemma strongGammaPhase_sin_cos_tan {ν : ℝ} (hν : 2 < ν) :
    Real.sin (strongGammaPhase ν) = 4 * ν / (4 + ν ^ 2) ∧
      Real.cos (strongGammaPhase ν) = (4 - ν ^ 2) / (4 + ν ^ 2) ∧
      Real.tan (strongGammaPhase ν) = 4 * ν / (4 - ν ^ 2) := by
  have hpos : 0 < 1 + (ν / 2) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (ν / 2) ^ 2) ^ 2 = 1 + (ν / 2) ^ 2 := Real.sq_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (1 + (ν / 2) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h4p : 4 + ν ^ 2 ≠ 0 := by positivity
  have h4m : 4 - ν ^ 2 ≠ 0 := by nlinarith
  have hsin : Real.sin (strongGammaPhase ν) = 4 * ν / (4 + ν ^ 2) := by
    rw [strongGammaPhase_apply, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    calc 2 * (ν / 2 / Real.sqrt (1 + (ν / 2) ^ 2)) * (1 / Real.sqrt (1 + (ν / 2) ^ 2))
        = ν / Real.sqrt (1 + (ν / 2) ^ 2) ^ 2 := by field_simp [hsqrt_ne]
      _ = 4 * ν / (4 + ν ^ 2) := by rw [hsq]; field_simp [hpos.ne', h4p]; ring
  have hcos : Real.cos (strongGammaPhase ν) = (4 - ν ^ 2) / (4 + ν ^ 2) := by
    rw [strongGammaPhase_apply, Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan]
    have hc2 : (1 / Real.sqrt (1 + (ν / 2) ^ 2)) ^ 2 = 1 / (1 + (ν / 2) ^ 2) := by
      rw [div_pow, one_pow, hsq]
    have hs2 : (ν / 2 / Real.sqrt (1 + (ν / 2) ^ 2)) ^ 2 = (ν / 2) ^ 2 / (1 + (ν / 2) ^ 2) := by
      rw [div_pow, hsq]
    rw [hc2, hs2]; field_simp [hpos.ne', h4p]; ring
  exact ⟨hsin, hcos, by rw [Real.tan_eq_sin_div_cos, hsin, hcos]; field_simp [h4p, h4m]⟩

/-- Equivalence of the general parametric Hopf formulas with the explicit rational strong Gamma
formulas for all `τ > 0` and `ν > 2`. -/
theorem strongGammaType1Hopf_eq {τ ν : ℝ} (hτ : 0 < τ) (hν : 2 < ν) :
    type1HopfKappa strongGammaRadius strongGammaPhase τ ν = strongGammaType1HopfKappa τ ν ∧
      type1HopfEta strongGammaRadius strongGammaPhase τ ν = strongGammaType1HopfEta τ ν := by
  obtain ⟨hsin, _, htan⟩ := strongGammaPhase_sin_cos_tan hν
  have hν_ne : ν ≠ 0 := by linarith
  have h4p : 4 + ν ^ 2 ≠ 0 := by positivity
  have h4m : 4 - ν ^ 2 ≠ 0 := by nlinarith
  constructor
  · rw [type1HopfKappa_apply, strongGammaType1HopfKappa_apply, strongGammaRadius_apply,
      hsin, htan]
    field_simp [hτ.ne', hν_ne, h4p, h4m]; ring
  · rw [type1HopfEta_apply, strongGammaType1HopfEta_apply, strongGammaRadius_apply, hsin, htan]
    field_simp [hτ.ne', hν_ne, h4p, h4m]; ring

/-- Exact global lower bound `27 / 4 ≤ κ` along the strong Gamma type 1 Hopf curve for all
`τ > 0` and `ν > 2`. -/
theorem strongGammaType1HopfKappa_ge {τ ν : ℝ} (hτ : 0 < τ) (hν : 2 < ν) :
    27 / 4 ≤ strongGammaType1HopfKappa τ ν := by
  rw [strongGammaType1HopfKappa_apply]
  set y : ℝ := ν ^ 2 - 4
  set x : ℝ := 64 * τ ^ 2
  have hy_pos : 0 < y := by dsimp [y]; nlinarith
  have hx_pos : 0 < x := by positivity
  have hrew : -((4 + ν ^ 2) ^ 2 * (64 * τ ^ 2 + (4 - ν ^ 2) ^ 2) ^ 3) /
      ((2 : ℝ) ^ 17 * τ ^ 4 * (4 - ν ^ 2) ^ 3) =
      (y + 8) ^ 2 * (x + y ^ 2) ^ 3 / (32 * x ^ 2 * y ^ 3) := by
    rw [show 4 - ν ^ 2 = -y by dsimp [y]; ring, show 4 + ν ^ 2 = y + 8 by dsimp [y]; ring,
      show (2 : ℝ) ^ 17 * τ ^ 4 = 32 * x ^ 2 by dsimp [x]; ring, show 64 * τ ^ 2 = x from rfl]
    field_simp [hx_pos.ne', hy_pos.ne']
  rw [hrew, le_div_iff₀ (by positivity : (0 : ℝ) < 32 * x ^ 2 * y ^ 3)]
  have h1 : 27 * x ^ 2 * y ^ 2 ≤ 4 * (x + y ^ 2) ^ 3 := by
    nlinarith [sq_nonneg (x - 2 * y ^ 2), show 0 < 4 * x + y ^ 2 by positivity]
  have h2 : 32 * y ≤ (y + 8) ^ 2 := by nlinarith [sq_nonneg (y - 8)]
  linarith [mul_le_mul h1 h2 (by positivity) (by positivity)]

/-- Sharpness of the strong Gamma lower bound: `κ = 27 / 4` is attained at `τ = √2`, `ν = 2 √3`.
-/
theorem strongGammaType1HopfKappa_min_attained :
    0 < Real.sqrt 2 ∧ 2 < 2 * Real.sqrt 3 ∧
      strongGammaType1HopfKappa (Real.sqrt 2) (2 * Real.sqrt 3) = 27 / 4 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < 2 * Real.sqrt 3 := by
    have : 1 < Real.sqrt 3 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨Real.sqrt_pos.mpr (by norm_num), h2, ?_⟩
  rw [strongGammaType1HopfKappa_apply,
    show (2 * Real.sqrt 3) ^ 2 = 12 by rw [mul_pow, hs3]; norm_num,
    hs2, show Real.sqrt 2 ^ 4 = 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hs2]; norm_num]
  norm_num

/-- Every point on the strong Gamma type 1 Hopf curve lies outside the parameter window
`[-5, 5] × [-1, 1]`. -/
theorem strongGammaType1Hopf_notMem_window {τ ν : ℝ} (hτ : 0 < τ) (hν : 2 < ν) :
    (strongGammaType1HopfKappa τ ν, strongGammaType1HopfEta τ ν) ∉
      Icc (-5 : ℝ) 5 ×ˢ Icc (-1 : ℝ) 1 := fun hmem ↦ by
  linarith [hmem.1.2, strongGammaType1HopfKappa_ge hτ hν]

/-- For the Dirac delay kernel, the `n`-th candidate Hopf frequency interval is
`(π / 2 + n π, π + n π)`. -/
theorem type1PhaseInterval_dirac (n : ℕ) :
    type1PhaseInterval id n =
      Ioo (Real.pi / 2 + (n : ℝ) * Real.pi) (Real.pi + (n : ℝ) * Real.pi) := by
  ext ν; simp only [mem_type1PhaseInterval_iff, id_eq, mem_Ioo, and_iff_right_iff_imp]
  intro hmem
  have : 0 ≤ (n : ℝ) * Real.pi := by positivity
  linarith [hmem.1, Real.pi_pos]

/-- Explicit cotangent-form `κ`-coordinate of the Dirac type 1 Hopf curve. -/
noncomputable def diracType1HopfKappa (τ ν : ℝ) : ℝ :=
  -(4 * τ ^ 2 + ν ^ 2 * (Real.tan ν)⁻¹ ^ 2) ^ 3 /
    (128 * τ ^ 4 * ν ^ 2 * (Real.tan ν)⁻¹ ^ 3 * Real.sin ν)

lemma diracType1HopfKappa_def :
    diracType1HopfKappa = fun τ ν ↦
      -(4 * τ ^ 2 + ν ^ 2 * (Real.tan ν)⁻¹ ^ 2) ^ 3 /
        (128 * τ ^ 4 * ν ^ 2 * (Real.tan ν)⁻¹ ^ 3 * Real.sin ν) := by rfl

@[simp]
lemma diracType1HopfKappa_apply (τ ν : ℝ) :
    diracType1HopfKappa τ ν =
      -(4 * τ ^ 2 + ν ^ 2 * (Real.tan ν)⁻¹ ^ 2) ^ 3 /
        (128 * τ ^ 4 * ν ^ 2 * (Real.tan ν)⁻¹ ^ 3 * Real.sin ν) := by rfl

/-- Explicit cotangent-form `η`-coordinate of the Dirac type 1 Hopf curve. -/
noncomputable def diracType1HopfEta (τ ν : ℝ) : ℝ :=
  ν ^ 2 * (Real.tan ν)⁻¹ ^ 2 / (4 * τ ^ 2) *
    ((4 * τ ^ 2 + ν ^ 2 * (Real.tan ν)⁻¹ ^ 2) / (8 * τ ^ 2 * Real.cos ν) - 1)

lemma diracType1HopfEta_def :
    diracType1HopfEta = fun τ ν ↦
      ν ^ 2 * (Real.tan ν)⁻¹ ^ 2 / (4 * τ ^ 2) *
        ((4 * τ ^ 2 + ν ^ 2 * (Real.tan ν)⁻¹ ^ 2) / (8 * τ ^ 2 * Real.cos ν) - 1) := by rfl

@[simp]
lemma diracType1HopfEta_apply (τ ν : ℝ) :
    diracType1HopfEta τ ν =
      ν ^ 2 * (Real.tan ν)⁻¹ ^ 2 / (4 * τ ^ 2) *
        ((4 * τ ^ 2 + ν ^ 2 * (Real.tan ν)⁻¹ ^ 2) / (8 * τ ^ 2 * Real.cos ν) - 1) := by rfl

/-- Equivalence of the general parametric Hopf formulas with the cotangent-form Dirac formulas on
every candidate interval `I_n`. -/
theorem diracType1Hopf_eq {τ ν : ℝ} {n : ℕ} (hτ : 0 < τ) (hν : ν ∈ type1PhaseInterval id n) :
    type1HopfKappa (fun _ ↦ 1) id τ ν = diracType1HopfKappa τ ν ∧
      type1HopfEta (fun _ ↦ 1) id τ ν = diracType1HopfEta τ ν := by
  obtain ⟨hν_pos, hmem⟩ := (mem_type1PhaseInterval_iff id n ν).mp hν
  obtain ⟨htan_neg, hsin_ne, _, _, _⟩ := phase_quadrant_trig hmem
  simp only [id_eq] at htan_neg hsin_ne
  have hcos_eq : Real.cos ν = Real.sin ν / Real.tan ν := by
    rw [Real.tan_eq_sin_div_cos, div_div_eq_mul_div, mul_div_cancel_left₀ _ hsin_ne]
  constructor
  · rw [type1HopfKappa_apply, diracType1HopfKappa_apply]; simp only [id_eq]
    field_simp [hτ.ne', hν_pos.ne', htan_neg.ne, hsin_ne]
  · rw [type1HopfEta_apply, diracType1HopfEta_apply]; simp only [id_eq]
    rw [hcos_eq]; field_simp [hτ.ne', hν_pos.ne', htan_neg.ne, hsin_ne]

/-! ### Dirac kernel Hopf bifurcation boundary, critical delays, and non-switching -/

/-- Parametric `κ`-coordinate `(1 + u)³ / (8 u)` (`u > 0`) of the Dirac type 1 Hopf boundary curve
`Γ_H^{(1)}`. -/
noncomputable def type1DiracHopfBoundKappa (u : ℝ) : ℝ := (1 + u) ^ 3 / (8 * u)

lemma type1DiracHopfBoundKappa_def :
    type1DiracHopfBoundKappa = fun u ↦ (1 + u) ^ 3 / (8 * u) := by rfl

@[simp]
lemma type1DiracHopfBoundKappa_apply (u : ℝ) :
    type1DiracHopfBoundKappa u = (1 + u) ^ 3 / (8 * u) := by rfl

/-- Parametric `η`-coordinate `-u (u + 3) / 2` (`u > 0`) of the Dirac type 1 Hopf boundary curve
`Γ_H^{(1)}`. -/
noncomputable def type1DiracHopfBoundEta (u : ℝ) : ℝ := -u * (u + 3) / 2

lemma type1DiracHopfBoundEta_def :
    type1DiracHopfBoundEta = fun u ↦ -u * (u + 3) / 2 := by rfl

@[simp]
lemma type1DiracHopfBoundEta_apply (u : ℝ) :
    type1DiracHopfBoundEta u = -u * (u + 3) / 2 := by rfl

/-- The Dirac type 1 Hopf boundary curve `Γ_H^{(1)} ⊆ ℝ × ℝ`. -/
def type1DiracHopfCurve : Set (ℝ × ℝ) :=
  {p | ∃ u > 0, p = (type1DiracHopfBoundKappa u, type1DiracHopfBoundEta u)}

lemma type1DiracHopfCurve_def :
    type1DiracHopfCurve =
      {p | ∃ u > 0, p = (type1DiracHopfBoundKappa u, type1DiracHopfBoundEta u)} := by rfl

@[simp]
lemma mem_type1DiracHopfCurve_iff (p : ℝ × ℝ) :
    p ∈ type1DiracHopfCurve ↔
      ∃ u > 0, p = (type1DiracHopfBoundKappa u, type1DiracHopfBoundEta u) := by rfl

/-- Inverse parameter `u_H(η) = (-3 + √(9 - 8 η)) / 2` solving `type1DiracHopfBoundEta u = η` for
`η < 0`. -/
noncomputable def type1DiracHopfParam (η : ℝ) : ℝ := (-3 + Real.sqrt (9 - 8 * η)) / 2

lemma type1DiracHopfParam_def :
    type1DiracHopfParam = fun η ↦ (-3 + Real.sqrt (9 - 8 * η)) / 2 := by rfl

@[simp]
lemma type1DiracHopfParam_apply (η : ℝ) :
    type1DiracHopfParam η = (-3 + Real.sqrt (9 - 8 * η)) / 2 := by rfl

/-- Open fourth-quadrant Hopf region bounded by `Γ_H^{(1)}` not containing the origin. -/
def type1DiracHopfRegion : Set (ℝ × ℝ) :=
  {p | p.2 < 0 ∧ type1DiracHopfBoundKappa (type1DiracHopfParam p.2) < p.1}

lemma type1DiracHopfRegion_def :
    type1DiracHopfRegion =
      {p | p.2 < 0 ∧ type1DiracHopfBoundKappa (type1DiracHopfParam p.2) < p.1} := by rfl

@[simp]
lemma mem_type1DiracHopfRegion_iff (p : ℝ × ℝ) :
    p ∈ type1DiracHopfRegion ↔
      p.2 < 0 ∧ type1DiracHopfBoundKappa (type1DiracHopfParam p.2) < p.1 := by rfl

/-- Sequence of Dirac critical delays `τ_n^{(1)}` at the fourth-quadrant lower type 1 equilibrium
`lowerType1Equil η κ`. -/
noncomputable def type1DiracCritDelay (η κ : ℝ) (n : ℕ) : ℝ :=
  diracCritDelay1 (a1Coeff (lowerType1Equil η κ)) (b1Coeff κ (lowerType1Equil η κ)) n

lemma type1DiracCritDelay_def (η κ : ℝ) :
    type1DiracCritDelay η κ =
      diracCritDelay1 (a1Coeff (lowerType1Equil η κ)) (b1Coeff κ (lowerType1Equil η κ)) := by rfl

@[simp]
lemma type1DiracCritDelay_apply (η κ : ℝ) (n : ℕ) :
    type1DiracCritDelay η κ n =
      diracCritDelay1 (a1Coeff (lowerType1Equil η κ)) (b1Coeff κ (lowerType1Equil η κ)) n := by
  rfl

/-- Positivity of `type1DiracHopfParam η` for `η < 0`. -/
theorem type1DiracHopfParam_pos {η : ℝ} (hη : η < 0) : 0 < type1DiracHopfParam η := by
  rw [type1DiracHopfParam_apply]
  have hsq : 3 < Real.sqrt (9 - 8 * η) := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  linarith

/-- Right-inverse identity `type1DiracHopfBoundEta (type1DiracHopfParam η) = η` for `η < 0`. -/
theorem type1DiracHopfBoundEta_param {η : ℝ} (hη : η < 0) :
    type1DiracHopfBoundEta (type1DiracHopfParam η) = η := by
  rw [type1DiracHopfBoundEta_apply, type1DiracHopfParam_apply]
  nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 9 - 8 * η)]

/-- Left-inverse identity `type1DiracHopfParam (type1DiracHopfBoundEta u) = u` for `u > 0`. -/
theorem type1DiracHopfParam_boundEta {u : ℝ} (hu : 0 < u) :
    type1DiracHopfParam (type1DiracHopfBoundEta u) = u := by
  rw [type1DiracHopfParam_apply, type1DiracHopfBoundEta_apply,
    show 9 - 8 * (-u * (u + 3) / 2) = (2 * u + 3) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring

/-- Graph characterization of the Dirac Hopf boundary curve `Γ_H^{(1)}`. -/
theorem mem_type1DiracHopfCurve_iff_param (κ η : ℝ) :
    (κ, η) ∈ type1DiracHopfCurve ↔
      η < 0 ∧ κ = type1DiracHopfBoundKappa (type1DiracHopfParam η) := by
  rw [mem_type1DiracHopfCurve_iff]
  refine ⟨fun ⟨u, hu, hp⟩ ↦ ?_, fun ⟨hη, hκ⟩ ↦
    ⟨type1DiracHopfParam η, type1DiracHopfParam_pos hη,
      Prod.ext hκ (type1DiracHopfBoundEta_param hη).symm⟩⟩
  have hκ : κ = type1DiracHopfBoundKappa u := congrArg Prod.fst hp
  have hη : η = type1DiracHopfBoundEta u := congrArg Prod.snd hp
  exact ⟨by rw [hη, type1DiracHopfBoundEta_apply]; nlinarith,
    by rw [hκ, hη, type1DiracHopfParam_boundEta hu]⟩

/-- Every point of `type1DiracHopfRegion` lies strictly inside the fourth quadrant `κ > 0, η < 0`.
-/
theorem mem_type1DiracHopfRegion_fourthQuadrant {κ η : ℝ}
    (h : (κ, η) ∈ type1DiracHopfRegion) : 0 < κ ∧ η < 0 := by
  obtain ⟨hη, hκ_gt⟩ := (mem_type1DiracHopfRegion_iff (κ, η)).mp h
  have hu := type1DiracHopfParam_pos hη
  have hpos : 0 < type1DiracHopfBoundKappa (type1DiracHopfParam η) := by
    rw [type1DiracHopfBoundKappa_apply]; positivity
  exact ⟨lt_trans hpos hκ_gt, hη⟩

/-- The origin `(0, 0)` does not belong to `type1DiracHopfRegion`. -/
theorem zero_notMem_type1DiracHopfRegion : ((0 : ℝ), (0 : ℝ)) ∉ type1DiracHopfRegion := by
  simp [mem_type1DiracHopfRegion_iff]

/-- The Dirac type 1 Hopf region is an open subset of `ℝ × ℝ`. -/
theorem isOpen_type1DiracHopfRegion : IsOpen type1DiracHopfRegion := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨κ, η⟩ hmem
  obtain ⟨hη, hκ⟩ := (mem_type1DiracHopfRegion_iff (κ, η)).mp hmem
  have hu_ne : 8 * type1DiracHopfParam η ≠ 0 := by linarith [type1DiracHopfParam_pos hη]
  have hcont_p : ContinuousAt (fun p : ℝ × ℝ ↦ type1DiracHopfParam p.2) (κ, η) := by
    rw [show (fun p : ℝ × ℝ ↦ type1DiracHopfParam p.2) =
      fun p ↦ (-3 + Real.sqrt (9 - 8 * p.2)) / 2
      from funext fun _ ↦ type1DiracHopfParam_apply _]; fun_prop
  have houter : ContinuousAt type1DiracHopfBoundKappa (type1DiracHopfParam η) := by
    rw [type1DiracHopfBoundKappa_def]; fun_prop (disch := exact hu_ne)
  have hcont_b : ContinuousAt
      (fun p : ℝ × ℝ ↦ type1DiracHopfBoundKappa (type1DiracHopfParam p.2)) (κ, η) :=
    ContinuousAt.comp_of_eq houter hcont_p rfl
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (κ, η), p.2 < 0 :=
    continuous_snd.continuousAt.eventually (Iio_mem_nhds hη)
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (κ, η), type1DiracHopfBoundKappa (type1DiracHopfParam p.2) < p.1 :=
    (continuous_fst.continuousAt.sub hcont_b).eventually (Ioi_mem_nhds (sub_pos.mpr hκ)) |>.mono
      fun _ hp ↦ sub_pos.mp hp
  exact (h1.and h2).mono fun p hp ↦ (mem_type1DiracHopfRegion_iff p).mpr hp

/-- Parameterization of `a₁(φ⋆)` and `b₁(κ, φ⋆)` in terms of `u = tan²(φ⋆ / 2) > 0` for the
unique fourth-quadrant lower type 1 equilibrium. -/
theorem type1_a1_b1_tanSq {η κ : ℝ} (hκ : 0 < κ) (hη : η < 0) :
    let φ := lowerType1Equil η κ
    let u := Real.tan (φ / 2) ^ 2
    0 < u ∧ a1Coeff φ = 2 * Real.sqrt u ∧
      b1Coeff κ φ = -16 * κ * u * Real.sqrt u / (1 + u) ^ 3 := by
  intro φ u
  obtain ⟨hφ_mem, _, _, _, _, _⟩ := lowerType1Equil_spec hκ hη
  have hφ_Ioo : φ ∈ Ioo (-Real.pi) Real.pi := ⟨hφ_mem.1, lt_trans hφ_mem.2 Real.pi_pos⟩
  have htan_neg : Real.tan (φ / 2) < 0 := tan_half_neg_of_lower hφ_mem
  have hu_pos : 0 < u := sq_pos_of_ne_zero htan_neg.ne
  have hsqrt_u : Real.sqrt u = -Real.tan (φ / 2) := by
    dsimp [u]; rw [Real.sqrt_sq_eq_abs, abs_of_neg htan_neg]
  have hsin := (half_angle_tan_identities hφ_Ioo).1
  refine ⟨hu_pos, by rw [a1Coeff_apply, hsqrt_u]; ring, ?_⟩
  rw [b1Coeff_apply, hsin]
  change 2 * κ * (2 * Real.tan (φ / 2) / (1 + u)) ^ 3 = _
  rw [show Real.tan (φ / 2) = -Real.sqrt u by linarith, div_pow]
  have hsq3 : Real.sqrt u ^ 3 = u * Real.sqrt u := by rw [pow_succ, Real.sq_sqrt hu_pos.le]
  calc 2 * κ * ((2 * -Real.sqrt u) ^ 3 / (1 + u) ^ 3)
      = -16 * κ * Real.sqrt u ^ 3 / (1 + u) ^ 3 := by ring
    _ = -16 * κ * u * Real.sqrt u / (1 + u) ^ 3 := by rw [hsq3]; ring

private lemma type1_dirac_neg_b1_sub_a1_identity {η κ : ℝ} (hκ : 0 < κ) (hη : η < 0) :
    let φ := lowerType1Equil η κ
    let u := Real.tan (φ / 2) ^ 2
    (-b1Coeff κ φ - a1Coeff φ =
        4 * Real.sqrt u / (u * (1 + u)) *
          (type1DiracHopfBoundEta u - type1DiracHopfBoundEta (type1DiracHopfParam η))) ∧
      η = -4 * κ * u ^ 2 / (1 + u) ^ 2 - u := by
  intro φ u
  obtain ⟨hφ_mem, heq, _, _, _, _⟩ := lowerType1Equil_spec hκ hη
  obtain ⟨hu_pos, ha1, hb1⟩ := type1_a1_b1_tanSq hκ hη
  change 0 < u at hu_pos; change a1Coeff φ = 2 * Real.sqrt u at ha1
  change b1Coeff κ φ = -16 * κ * u * Real.sqrt u / (1 + u) ^ 3 at hb1
  have hφ_Ioo : φ ∈ Ioo (-Real.pi) Real.pi := ⟨hφ_mem.1, lt_trans hφ_mem.2 Real.pi_pos⟩
  obtain ⟨_, h1m, _, hfrac⟩ := half_angle_tan_identities hφ_Ioo
  have h1u : 1 + u ≠ 0 := by positivity
  have hη_eq : η = -4 * κ * u ^ 2 / (1 + u) ^ 2 - u := by
    rw [← (isType1Equilibrium_iff_type1EquilFn hφ_Ioo hφ_mem.2.ne).mp heq, type1EquilFn_apply,
      hfrac, h1m]; change -κ * (2 * u / (1 + u)) ^ 2 - u = _; field_simp [h1u]; ring
  refine ⟨?_, hη_eq⟩
  rw [ha1, hb1, type1DiracHopfBoundEta_param hη, type1DiracHopfBoundEta_apply]
  have haux : -(-16 * κ * u * Real.sqrt u / (1 + u) ^ 3) - 2 * Real.sqrt u =
      4 * Real.sqrt u / (u * (1 + u)) *
        (-u * (u + 3) / 2 - (-4 * κ * u ^ 2 / (1 + u) ^ 2 - u)) := by
    field_simp [hu_pos.ne', h1u]; ring
  rwa [← hη_eq] at haux

private lemma strictAntiOn_diracEquilG {κ : ℝ} (hκ : 0 < κ) :
    StrictAntiOn (fun v : ℝ ↦ -4 * κ * v ^ 2 / (1 + v) ^ 2 - v) (Ioi 0) := by
  intro x hx y hy hxy
  have h1x : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
  have h1y : 0 < 1 + y := by linarith [mem_Ioi.mp hy]
  have hfrac : x / (1 + x) < y / (1 + y) := (div_lt_div_iff₀ h1x h1y).mpr (by nlinarith)
  have h0 : 0 < x / (1 + x) := div_pos hx h1x
  change -4 * κ * y ^ 2 / (1 + y) ^ 2 - y < -4 * κ * x ^ 2 / (1 + x) ^ 2 - x
  rw [show -4 * κ * x ^ 2 / (1 + x) ^ 2 = -4 * κ * (x / (1 + x)) ^ 2 by rw [div_pow]; ring,
    show -4 * κ * y ^ 2 / (1 + y) ^ 2 = -4 * κ * (y / (1 + y)) ^ 2 by rw [div_pow]; ring]
  have hsq : (x / (1 + x)) ^ 2 < (y / (1 + y)) ^ 2 := by nlinarith
  nlinarith

private lemma type1_dirac_param_order_iff {η κ : ℝ} (hκ : 0 < κ) (hη : η < 0) :
    let u := Real.tan (lowerType1Equil η κ / 2) ^ 2
    let uH := type1DiracHopfParam η
    let κH := type1DiracHopfBoundKappa uH
    (κ = κH ↔ u = uH) ∧ (κH < κ ↔ u < uH) := by
  intro u uH κH
  obtain ⟨hu_pos, _, _⟩ := type1_a1_b1_tanSq hκ hη
  have huH_pos : 0 < uH := type1DiracHopfParam_pos hη
  have hη_u := (type1_dirac_neg_b1_sub_a1_identity hκ hη).2
  have hη_uH : η = -4 * κH * uH ^ 2 / (1 + uH) ^ 2 - uH := by
    have h1 := type1DiracHopfBoundEta_param hη; rw [type1DiracHopfBoundEta_apply] at h1
    dsimp [κH, type1DiracHopfBoundKappa]
    have h1uH : 1 + uH ≠ 0 := by positivity
    rw [← h1]; field_simp [huH_pos.ne', h1uH]; ring
  have hG_anti := strictAntiOn_diracEquilG hκ
  have hc : 0 < 4 * uH ^ 2 / (1 + uH) ^ 2 := by positivity
  have hdiff : (-4 * κ * uH ^ 2 / (1 + uH) ^ 2 - uH) - (-4 * κ * u ^ 2 / (1 + u) ^ 2 - u) =
      (κH - κ) * (4 * uH ^ 2 / (1 + uH) ^ 2) := by
    rw [← hη_u, hη_uH]; ring
  have hlt_imp : κH < κ → u < uH := fun hlt ↦ by
    have hGlt : -4 * κ * uH ^ 2 / (1 + uH) ^ 2 - uH < -4 * κ * u ^ 2 / (1 + u) ^ 2 - u := by
      nlinarith
    by_contra hge; push Not at hge
    rcases hge.eq_or_lt with heq | hgt
    · rw [heq] at hGlt; exact lt_irrefl _ hGlt
    · exact lt_asymm hGlt (hG_anti huH_pos hu_pos hgt)
  have heq_imp : κ = κH → u = uH := fun heq ↦
    hG_anti.injOn hu_pos huH_pos (by rw [← hη_u, heq, ← hη_uH])
  have hgt_imp : κ < κH → uH < u := fun hgt ↦ by
    have hGlt : -4 * κ * u ^ 2 / (1 + u) ^ 2 - u < -4 * κ * uH ^ 2 / (1 + uH) ^ 2 - uH := by
      nlinarith
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hGlt; exact lt_irrefl _ hGlt
    · exact lt_asymm hGlt (hG_anti hu_pos huH_pos hlt)
  refine ⟨⟨heq_imp, fun hu ↦ ?_⟩, ⟨hlt_imp, fun hu ↦ ?_⟩⟩
  · rcases lt_trichotomy κ κH with h | h | h
    · exact (ne_of_gt (hgt_imp h) hu).elim
    · exact h
    · exact (ne_of_lt (hlt_imp h) hu).elim
  · rcases lt_trichotomy κ κH with h | h | h
    · exact (lt_asymm hu (hgt_imp h)).elim
    · exact (ne_of_lt hu (heq_imp h)).elim
    · exact h

/-- In the fourth quadrant `κ > 0, η < 0`, membership on the Dirac Hopf boundary curve `Γ_H^{(1)}`
is equivalent to `a₁(φ⋆) = -b₁(κ, φ⋆)`. -/
theorem mem_type1DiracHopfCurve_iff_a1_eq_neg_b1 {η κ : ℝ} (hκ : 0 < κ) (hη : η < 0) :
    (κ, η) ∈ type1DiracHopfCurve ↔
      a1Coeff (lowerType1Equil η κ) = -b1Coeff κ (lowerType1Equil η κ) := by
  set u : ℝ := Real.tan (lowerType1Equil η κ / 2) ^ 2
  set uH : ℝ := type1DiracHopfParam η
  obtain ⟨hu_pos, _, _⟩ := type1_a1_b1_tanSq hκ hη
  have huH_pos : 0 < uH := type1DiracHopfParam_pos hη
  have hid := (type1_dirac_neg_b1_sub_a1_identity hκ hη).1
  have hfac : 0 < 4 * Real.sqrt u / (u * (1 + u)) :=
    div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hu_pos)) (by positivity)
  have hdiff : type1DiracHopfBoundEta u - type1DiracHopfBoundEta uH =
      -(u - uH) * (u + uH + 3) / 2 := by simp only [type1DiracHopfBoundEta_apply]; ring
  rw [mem_type1DiracHopfCurve_iff_param, (type1_dirac_param_order_iff hκ hη).1]
  simp only [hη, true_and]
  refine ⟨fun hu_eq ↦ ?_, fun hab ↦ ?_⟩
  · have h0 : -b1Coeff κ (lowerType1Equil η κ) - a1Coeff (lowerType1Equil η κ) = 0 := by
      rw [hid, hu_eq, sub_self, mul_zero]
    linarith
  · have h0 : 4 * Real.sqrt u / (u * (1 + u)) *
        (type1DiracHopfBoundEta u - type1DiracHopfBoundEta uH) = 0 := by rw [← hid]; linarith
    have hsub := (mul_eq_zero.mp h0).resolve_left hfac.ne'
    rw [hdiff] at hsub
    have hmul0 : (u - uH) * (u + uH + 3) = 0 := by linarith
    linarith [(mul_eq_zero.mp hmul0).resolve_right (by linarith : u + uH + 3 ≠ 0)]

/-- In the fourth quadrant `κ > 0, η < 0`, membership in the open Dirac Hopf region is equivalent
to `a₁(φ⋆) < -b₁(κ, φ⋆)`. -/
theorem mem_type1DiracHopfRegion_iff_a1_lt_neg_b1 {η κ : ℝ} (hκ : 0 < κ) (hη : η < 0) :
    (κ, η) ∈ type1DiracHopfRegion ↔
      a1Coeff (lowerType1Equil η κ) < -b1Coeff κ (lowerType1Equil η κ) := by
  set u : ℝ := Real.tan (lowerType1Equil η κ / 2) ^ 2
  set uH : ℝ := type1DiracHopfParam η
  obtain ⟨hu_pos, _, _⟩ := type1_a1_b1_tanSq hκ hη
  have huH_pos : 0 < uH := type1DiracHopfParam_pos hη
  have hid := (type1_dirac_neg_b1_sub_a1_identity hκ hη).1
  have hfac : 0 < 4 * Real.sqrt u / (u * (1 + u)) :=
    div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hu_pos)) (by positivity)
  have hdiff : type1DiracHopfBoundEta u - type1DiracHopfBoundEta uH =
      (uH - u) * (u + uH + 3) / 2 := by simp only [type1DiracHopfBoundEta_apply]; ring
  have hsum : 0 < u + uH + 3 := by linarith
  rw [mem_type1DiracHopfRegion_iff, (type1_dirac_param_order_iff hκ hη).2]
  simp only [hη, true_and]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have : 0 < -b1Coeff κ (lowerType1Equil η κ) - a1Coeff (lowerType1Equil η κ) := by
      rw [hid, hdiff]; exact mul_pos hfac (div_pos (mul_pos (sub_pos.mpr hlt) hsum) (by norm_num))
    linarith
  · have hpos : 0 < 4 * Real.sqrt u / (u * (1 + u)) * ((uH - u) * (u + uH + 3) / 2) := by
      rw [← hdiff, ← hid]; linarith
    have h2 := pos_of_mul_pos_right hpos hfac.le
    linarith [pos_of_mul_pos_left (by linarith : 0 < (uH - u) * (u + uH + 3)) hsum.le]

/-- Positive-frequency purely imaginary root characterization in the fourth quadrant for the Dirac
delay kernel. -/
theorem type1_dirac_imag_root_iff {η κ ω τ : ℝ} (hκ : 0 < κ) (hη : η < 0)
    (hω : 0 < ω) (hτ : 0 ≤ τ) :
    polarCharDet η κ 1 (lowerType1Equil η κ) (laplaceStieltjes diracRefMeasure)
        (Complex.I * (ω : ℂ)) τ = 0 ↔
      (κ, η) ∈ type1DiracHopfRegion ∧
        ω = Real.sqrt (b1Coeff κ (lowerType1Equil η κ) ^ 2 -
          a1Coeff (lowerType1Equil η κ) ^ 2) ∧
        ∃ n : ℕ, τ = type1DiracCritDelay η κ n := by
  obtain ⟨hφ_mem, heq, _, ha1_pos, hb1_neg, hba⟩ := lowerType1Equil_spec hκ hη
  have hne_s1 : Complex.I * (ω : ℂ) ≠ (s1Root (lowerType1Equil η κ) : ℂ) := by
    intro h0; have hre := congrArg Complex.re h0
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_self] at hre
    linarith [(s1Root_neg_of_mem_Ioo hφ_mem).1]
  rw [polarCharDet_type1_eq_zero_iff heq, or_iff_right hne_s1, type1CharDelta_def,
    charDelta_laplaceStieltjes_diracRef, charDelta_one_dirac_imag_eq_zero_iff hba hω hτ,
    abs_of_pos ha1_pos, abs_of_neg hb1_neg, ← mem_type1DiracHopfRegion_iff_a1_lt_neg_b1 hκ hη]
  simp only [type1DiracCritDelay_apply]

/-- Purely imaginary roots of the Dirac type 1 characteristic equation exist at delay `τ ≥ 0` if
and only if `(κ, η)` lies in `type1DiracHopfRegion` and `τ` equals some critical delay
`type1DiracCritDelay η κ n`. -/
theorem type1_dirac_exists_imag_root_iff {η κ τ : ℝ} (hκ : 0 < κ) (hη : η < 0) (hτ : 0 ≤ τ) :
    (∃ ω : ℝ, polarCharDet η κ 1 (lowerType1Equil η κ) (laplaceStieltjes diracRefMeasure)
        (Complex.I * (ω : ℂ)) τ = 0) ↔
      (κ, η) ∈ type1DiracHopfRegion ∧ ∃ n : ℕ, τ = type1DiracCritDelay η κ n := by
  set φ : ℝ := lowerType1Equil η κ
  obtain ⟨hφ_mem, heq, _, ha1_pos, hb1_neg, hba⟩ := lowerType1Equil_spec hκ hη
  constructor
  · rintro ⟨ω, hdet⟩
    rcases lt_trichotomy ω 0 with hneg | rfl | hpos
    · have hne_s1 : Complex.I * (ω : ℂ) ≠ (s1Root φ : ℂ) := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_self] at hre
        linarith [(s1Root_neg_of_mem_Ioo hφ_mem).1]
      have hdelta := (polarCharDet_type1_eq_zero_iff heq _ _ _).mp hdet |>.resolve_left hne_s1
      rw [type1CharDelta_def] at hdelta
      have hconj := charDelta_conj 1 (a1Coeff φ) (b1Coeff κ φ) diracRefMeasure
        (Complex.I * (ω : ℂ)) τ
      rw [show starRingEnd ℂ (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) by
        simp [mul_comm], hdelta, map_zero] at hconj
      have hdet' := (polarCharDet_type1_eq_zero_iff heq _ _ _).mpr
        (Or.inr (by rw [type1CharDelta_def]; exact hconj))
      obtain ⟨hreg, _, hn⟩ := (type1_dirac_imag_root_iff hκ hη (neg_pos.mpr hneg) hτ).mp hdet'
      exact ⟨hreg, hn⟩
    · exfalso
      rw [Complex.ofReal_zero, mul_zero, polarCharDet_type1_eq_zero_iff heq] at hdet
      rcases hdet with hs1 | hdelta
      · have hre := congrArg Complex.re hs1
        simp only [Complex.zero_re, Complex.ofReal_re] at hre
        linarith [(s1Root_neg_of_mem_Ioo hφ_mem).1]
      · rw [type1CharDelta_def, charDelta_zero_eq_zero_iff
          (isAdmissibleDelayKernel_dirac zero_lt_one) le_rfl] at hdelta; linarith
    · obtain ⟨hreg, _, hn⟩ := (type1_dirac_imag_root_iff hκ hη hpos hτ).mp hdet; exact ⟨hreg, hn⟩
  · rintro ⟨hreg, n, rfl⟩
    have hlt := (mem_type1DiracHopfRegion_iff_a1_lt_neg_b1 hκ hη).mp hreg
    have hω_pos : 0 < Real.sqrt (b1Coeff κ φ ^ 2 - a1Coeff φ ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith)
    exact ⟨_, (type1_dirac_imag_root_iff hκ hη hω_pos hτ).mpr ⟨hreg, rfl, n, rfl⟩⟩

/-- Delay-independent spectral asymptotic stability outside the open Dirac Hopf region (including
on the boundary curve `Γ_H^{(1)}`) for all `τ ≥ 0`. -/
theorem type1_dirac_asympStable_of_notMem_hopfRegion {η κ τ : ℝ}
    (hκ : 0 < κ) (hη : η < 0) (hnot : (κ, η) ∉ type1DiracHopfRegion) (hτ : 0 ≤ τ) :
    IsSpectrallyAsympStable
        (fun s ↦ polarCharDet η κ 1 (lowerType1Equil η κ)
          (laplaceStieltjes diracRefMeasure) s τ) ∧
      IsSpectrallyAsympStable
        (fun s ↦ type1CharDelta κ (lowerType1Equil η κ)
          (laplaceStieltjes diracRefMeasure) s τ) := by
  set φ : ℝ := lowerType1Equil η κ
  obtain ⟨hφ_mem, heq, _, ha1_pos, hb1_neg, hba⟩ := lowerType1Equil_spec hκ hη
  have habs : |b1Coeff κ φ| ≤ |a1Coeff φ| := by
    rw [abs_of_neg hb1_neg, abs_of_pos ha1_pos]
    by_contra hlt; push Not at hlt
    exact hnot ((mem_type1DiracHopfRegion_iff_a1_lt_neg_b1 hκ hη).mpr hlt)
  have hdelta : IsSpectrallyAsympStable
      (fun s ↦ type1CharDelta κ φ (laplaceStieltjes diracRefMeasure) s τ) := by
    have hdir := isSpectrallyAsympStable_charDelta_one_dirac_of_abs_le hba habs hτ
    rw [isSpectrallyAsympStable_iff] at hdir ⊢
    exact fun s hs ↦
      hdir s (by rwa [type1CharDelta_def, charDelta_laplaceStieltjes_diracRef] at hs)
  exact ⟨(polarCharDet_type1_asympStable_iff heq hφ_mem).mpr hdelta, hdelta⟩

private lemma deriv_polarCharDet_type1_dirac_ne_zero {η κ τ : ℝ} {z : ℂ}
    (hκ : 0 < κ) (hη : η < 0) (hz_re : z.re = 0)
    (hzero : charDelta 1 (a1Coeff (lowerType1Equil η κ)) (b1Coeff κ (lowerType1Equil η κ))
      (fun ξ ↦ Complex.exp (-ξ)) z τ = 0)
    (hd_ne : deriv (fun s : ℂ ↦ charDelta 1 (a1Coeff (lowerType1Equil η κ))
      (b1Coeff κ (lowerType1Equil η κ)) (fun ξ ↦ Complex.exp (-ξ)) s τ) z ≠ 0) :
    deriv (fun s : ℂ ↦ polarCharDet η κ 1 (lowerType1Equil η κ)
      (laplaceStieltjes diracRefMeasure) s τ) z ≠ 0 := by
  set φ : ℝ := lowerType1Equil η κ
  obtain ⟨hφ_mem, heq, _, _, _, _⟩ := lowerType1Equil_spec hκ hη
  have hfn : (fun s : ℂ ↦ polarCharDet η κ 1 φ (laplaceStieltjes diracRefMeasure) s τ) =
      fun s : ℂ ↦ (s - (s1Root φ : ℂ)) *
        charDelta 1 (a1Coeff φ) (b1Coeff κ φ) (fun ξ ↦ Complex.exp (-ξ)) s τ :=
    funext fun s ↦ by
      rw [polarCharDet_type1_eq heq, type1CharDelta_def, charDelta_laplaceStieltjes_diracRef]
  rw [hfn]
  have hd1 : HasDerivAt (fun s : ℂ ↦ s - (s1Root φ : ℂ)) 1 z := by
    simpa using (hasDerivAt_id z).sub_const (s1Root φ : ℂ)
  have hd2 := hasDerivAt_charDelta_dirac 1 (a1Coeff φ) (b1Coeff κ φ) τ z
  rw [(hd1.fun_mul hd2).deriv, hzero, mul_zero, zero_add, ← hd2.deriv]
  refine mul_ne_zero (fun hsub ↦ ?_) hd_ne
  have hre := congrArg Complex.re hsub
  simp only [Complex.sub_re, hz_re, Complex.ofReal_re, Complex.zero_re, zero_sub,
    neg_eq_zero] at hre
  linarith [(s1Root_neg_of_mem_Ioo hφ_mem).1]

/-- Simplicity of the conjugate pair `± i √(b₁² - a₁²)` and positive crossing speed
`Re s'(τ_n^{(1)}) > 0` at every Dirac critical delay inside `type1DiracHopfRegion`. -/
theorem type1_dirac_crit_simple_and_transverse {η κ : ℝ}
    (hreg : (κ, η) ∈ type1DiracHopfRegion) (n : ℕ) :
    let φ := lowerType1Equil η κ
    let ω := Real.sqrt (b1Coeff κ φ ^ 2 - a1Coeff φ ^ 2)
    let τ := type1DiracCritDelay η κ n
    0 < ω ∧ 0 < τ ∧
      polarCharDet η κ 1 φ (laplaceStieltjes diracRefMeasure) (Complex.I * (ω : ℂ)) τ = 0 ∧
      deriv (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes diracRefMeasure) s τ)
        (Complex.I * (ω : ℂ)) ≠ 0 ∧
      polarCharDet η κ 1 φ (laplaceStieltjes diracRefMeasure) (-(Complex.I * (ω : ℂ))) τ = 0 ∧
      deriv (fun s ↦ polarCharDet η κ 1 φ (laplaceStieltjes diracRefMeasure) s τ)
        (-(Complex.I * (ω : ℂ))) ≠ 0 ∧
      ∃ s : ℝ → ℂ,
        s τ = Complex.I * (ω : ℂ) ∧
        (∀ᶠ t in 𝓝 τ, polarCharDet η κ 1 φ (laplaceStieltjes diracRefMeasure) (s t) t = 0) ∧
        DifferentiableAt ℝ s τ ∧
        0 < (deriv s τ).re := by
  intro φ ω τ
  obtain ⟨hκ, hη⟩ := mem_type1DiracHopfRegion_fourthQuadrant hreg
  obtain ⟨_, heq, _, ha1_pos, hb1_neg, hba⟩ := lowerType1Equil_spec hκ hη
  have hlt := (mem_type1DiracHopfRegion_iff_a1_lt_neg_b1 hκ hη).mp hreg
  have habs : |a1Coeff φ| < |b1Coeff κ φ| := by
    rw [abs_of_pos ha1_pos, abs_of_neg hb1_neg]; exact hlt
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by nlinarith)
  have hτ_pos : 0 < τ := diracCritDelay1_pos hba habs n
  have hzero_pos := (charDelta_one_dirac_imag_eq_zero_iff hba hω_pos hτ_pos.le).mpr
    ⟨habs, rfl, n, rfl⟩
  have hzero_neg : charDelta 1 (a1Coeff φ) (b1Coeff κ φ) (fun ξ ↦ Complex.exp (-ξ))
      (-(Complex.I * (ω : ℂ))) τ = 0 := by
    have hconj := charDelta_dirac_conj 1 (a1Coeff φ) (b1Coeff κ φ) (Complex.I * (ω : ℂ)) τ
    rwa [show starRingEnd ℂ (Complex.I * (ω : ℂ)) = -(Complex.I * (ω : ℂ)) by simp,
      hzero_pos, map_zero] at hconj
  have hd_neg : deriv (fun s : ℂ ↦ charDelta 1 (a1Coeff φ) (b1Coeff κ φ)
      (fun ξ ↦ Complex.exp (-ξ)) s τ) (-(Complex.I * (ω : ℂ))) ≠ 0 := by
    rw [(hasDerivAt_charDelta_dirac 1 (a1Coeff φ) (b1Coeff κ φ) τ (-(Complex.I * (ω : ℂ)))).deriv]
    have hbexp : (b1Coeff κ φ : ℂ) * Complex.exp (-(τ : ℂ) * -(Complex.I * (ω : ℂ))) =
        -(Complex.I * (ω : ℂ)) + (a1Coeff φ : ℂ) := by
      have h0 := hzero_neg
      rw [charDelta_apply, pow_one, show -((τ : ℂ) * -(Complex.I * (ω : ℂ))) =
        -(τ : ℂ) * -(Complex.I * (ω : ℂ)) by ring] at h0
      linear_combination -h0
    rw [show ((1 : ℕ) : ℂ) * (-(Complex.I * (ω : ℂ))) ^ (1 - 1) +
        (b1Coeff κ φ : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * -(Complex.I * (ω : ℂ))) =
        ((1 + a1Coeff φ * τ : ℝ) : ℂ) - Complex.I * ((ω * τ : ℝ) : ℂ) by
      rw [show (b1Coeff κ φ : ℂ) * (τ : ℂ) * Complex.exp (-(τ : ℂ) * -(Complex.I * (ω : ℂ))) =
        (τ : ℂ) * ((b1Coeff κ φ : ℂ) * Complex.exp (-(τ : ℂ) * -(Complex.I * (ω : ℂ)))) by ring,
        hbexp]; push_cast; ring]
    intro h0; have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.zero_im, zero_mul, one_mul, zero_add, zero_sub,
      neg_eq_zero] at him
    linarith [mul_pos hω_pos hτ_pos]
  obtain ⟨s, v, hs0, hs_ev, hs_deriv, _, hv_pos⟩ :=
    exists_branch_charDelta_one_dirac_transverse hba habs n
  refine ⟨hω_pos, hτ_pos,
    (polarCharDet_type1_eq_zero_iff heq _ _ _).mpr
      (Or.inr (by rw [type1CharDelta_def, charDelta_laplaceStieltjes_diracRef]; exact hzero_pos)),
    deriv_polarCharDet_type1_dirac_ne_zero hκ hη (by simp) hzero_pos
      (deriv_charDelta_one_dirac_crit_ne_zero hba habs n),
    (polarCharDet_type1_eq_zero_iff heq _ _ _).mpr
      (Or.inr (by rw [type1CharDelta_def, charDelta_laplaceStieltjes_diracRef]; exact hzero_neg)),
    deriv_polarCharDet_type1_dirac_ne_zero hκ hη (by simp) hzero_neg hd_neg,
    s, hs0, hs_ev.mono fun t ht ↦ (polarCharDet_type1_eq_zero_iff heq _ _ _).mpr
      (Or.inr (by rw [type1CharDelta_def, charDelta_laplaceStieltjes_diracRef]; exact ht)),
    hs_deriv.differentiableAt, hs_deriv.deriv ▸ hv_pos⟩

/-- Non-switching instability in the open Dirac Hopf region: for every delay `τ > τ_0^{(1)}`, the
unique fourth-quadrant lower type 1 equilibrium is spectrally unstable. -/
theorem type1_dirac_unstable_of_gt_first_crit {η κ τ : ℝ}
    (hreg : (κ, η) ∈ type1DiracHopfRegion) (hτ : type1DiracCritDelay η κ 0 < τ) :
    IsSpectrallyUnstable
        (fun s ↦ polarCharDet η κ 1 (lowerType1Equil η κ)
          (laplaceStieltjes diracRefMeasure) s τ) ∧
      IsSpectrallyUnstable
        (fun s ↦ type1CharDelta κ (lowerType1Equil η κ)
          (laplaceStieltjes diracRefMeasure) s τ) := by
  set φ : ℝ := lowerType1Equil η κ
  obtain ⟨hκ, hη⟩ := mem_type1DiracHopfRegion_fourthQuadrant hreg
  obtain ⟨hφ_mem, heq, _, ha1_pos, hb1_neg, hba⟩ := lowerType1Equil_spec hκ hη
  have habs : |a1Coeff φ| < |b1Coeff κ φ| := by
    rw [abs_of_pos ha1_pos, abs_of_neg hb1_neg]
    exact (mem_type1DiracHopfRegion_iff_a1_lt_neg_b1 hκ hη).mp hreg
  obtain ⟨z, hz0, hzre⟩ := (isSpectrallyUnstable_iff _).mp
    (isSpectrallyUnstable_charDelta_one_dirac_of_gt_crit hba habs hτ)
  have hdelta : IsSpectrallyUnstable
      (fun s ↦ type1CharDelta κ φ (laplaceStieltjes diracRefMeasure) s τ) :=
    (isSpectrallyUnstable_iff _).mpr
      ⟨z, by rw [type1CharDelta_def, charDelta_laplaceStieltjes_diracRef]; exact hz0, hzre⟩
  exact ⟨(polarCharDet_type1_unstable_iff heq hφ_mem).mpr hdelta, hdelta⟩

/-- Sharp stability interval characterization in the open Dirac Hopf region: for `τ ≥ 0`, the
unique fourth-quadrant lower type 1 equilibrium is spectrally asymptotically stable if and only if
`τ ∈ [0, τ_0^{(1)})`. -/
theorem type1_dirac_asympStable_iff {η κ τ : ℝ}
    (hreg : (κ, η) ∈ type1DiracHopfRegion) (hτ : 0 ≤ τ) :
    IsSpectrallyAsympStable
        (fun s ↦ polarCharDet η κ 1 (lowerType1Equil η κ)
          (laplaceStieltjes diracRefMeasure) s τ) ↔
      τ ∈ Ico 0 (type1DiracCritDelay η κ 0) := by
  set φ : ℝ := lowerType1Equil η κ
  obtain ⟨hκ, hη⟩ := mem_type1DiracHopfRegion_fourthQuadrant hreg
  obtain ⟨hφ_mem, heq, _, ha1_pos, hb1_neg, hba⟩ := lowerType1Equil_spec hκ hη
  have habs : |a1Coeff φ| < |b1Coeff κ φ| := by
    rw [abs_of_pos ha1_pos, abs_of_neg hb1_neg]
    exact (mem_type1DiracHopfRegion_iff_a1_lt_neg_b1 hκ hη).mp hreg
  refine ⟨fun hstab ↦ ⟨hτ, ?_⟩, fun ⟨_, hlt⟩ ↦ ?_⟩
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · obtain ⟨_, _, hroot, _, _, _, _⟩ := type1_dirac_crit_simple_and_transverse hreg 0
      have hre := (isSpectrallyAsympStable_iff _).mp hstab _ hroot
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_self, lt_self_iff_false] at hre
    · obtain ⟨z, hz0, hzre⟩ :=
        (isSpectrallyUnstable_iff _).mp (type1_dirac_unstable_of_gt_first_crit hreg hgt).1
      linarith [(isSpectrallyAsympStable_iff _).mp hstab z hz0]
  · have hdir := isSpectrallyAsympStable_charDelta_one_dirac_of_lt_crit hba habs hτ hlt
    rw [polarCharDet_type1_asympStable_iff heq hφ_mem, isSpectrallyAsympStable_iff]
    exact fun s hs ↦ (isSpectrallyAsympStable_iff _).mp hdir s
      (by rwa [type1CharDelta_def, charDelta_laplaceStieltjes_diracRef] at hs)

end Papers.arxiv_2607_17645
