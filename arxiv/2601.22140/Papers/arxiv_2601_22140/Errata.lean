module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Jain, "Quantum fluctuations in
   hydrodynamics and quantum long-time tails", arXiv:2601.22140 (v1),
   https://arxiv.org/abs/2601.22140, DOI: https://doi.org/10.21468/SciPostPhys.21.4.083.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2601_22140.ClassicalAction
public import Papers.arxiv_2601_22140.Defs
public import Papers.arxiv_2601_22140.FeynmanVertices
public import Papers.arxiv_2601_22140.FrequencyContour
public import Papers.arxiv_2601_22140.FrequencyIntegrability
public import Papers.arxiv_2601_22140.KMSOperators
public import Papers.arxiv_2601_22140.OneLoopDiagrams
public import Papers.arxiv_2601_22140.OneLoopGGL
public import Papers.arxiv_2601_22140.Operators
public import Papers.arxiv_2601_22140.WavevectorIntegrals
public import Papers.arxiv_2601_22140.WavevectorInvolution

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Source Discrepancy Disproofs and Standing-Hypothesis Non-Vacuity

Formalizes standard-Lean-axiom counterexample disproofs for all eight mathematical discrepancies
identified in `arXiv:2601.22140v1` (`main.tex`) together with a
joint non-vacuity theorem verifying all standing hypotheses simultaneously on a genuine
non-degenerate diffusion model.

## Discrepancies disproved

1. `eq234_missing_f_disproof` (`main.tex:234`): printed `-\dow_t^3 g` omits `f` and differentiates
   the wrong factor vs `D2_op_coeff_four` (`-\dow_t^3 f\, g`).
2. `eq1567_rarr_sign_disproof` (`main.tex:1567, 1580`): printed `+ D k^2 (i \chi_1 \omega' + ...)`
   has the wrong sign vs `- D k^2 (...)` (`corr3x3RarrIntegrand_eq_eq1562`).
3. `eq1657_corr4_rr_unexpanded_ne_zero` (`main.tex:1632, 1657`): without polynomial truncation of
   $\mathfrak{D}(\omega')$, `∫ ω', corr4RRGGLIntegrand` can be nonzero even for $N = 2$.
4. `eq1705_coth_sign_disproof` (`main.tex:1704–1705`): printed minus sign between `coth` terms
   makes `freqIntegrandPaper` non-integrable (`not_integrable_freqIntegrandPaper`).
5. `eq1749_freqIntegral_arc_disproof` (`main.tex:1749–1761`), together with
   `integrable_freqIntegral_repaired_d1` and `not_integrable_freqIntegralPaper_d1`: missing
   $-i\hbar\beta\omega/(2\pi)$ `-i∞` arc contribution causes divergence of the $d = 1$ wavevector
   integral without the repair, while the repaired expression is $O(q^{-2})$ and integrable.
6. `tab2_d4_label_erratum` (`main.tex:1858`): row 4 of Table 2 (`tab:cB-functions`) prints `$d=3$`
   instead of `$d=4$`.
7. `eq1949_denominator_D_erratum` (`main.tex:1949`): printed $D$ in the denominator of
   $(\hbar\beta\mathcal{M}/(8\pi D))^{n+1}$ differs from the repaired numerator factor
   $(\hbar\beta D\mathcal{M}/(8\pi))^{n+1}$ (`eq1949_printed_ne_repaired_real`).
8. `appA_three_vertex_errata` (`main.tex:2177, 2191, 2203`): three Appendix A typos in `Eaaar`,
   `Eaaaa`, and `EaarEr` compared with `vertex4_Eaaar`, `vertex4_Eaaaa`, and `vertex4_EaarEr`.

## Non-vacuity

* `paper_hypotheses_joint_nonvacuous`: genuine non-degenerate 3D witness satisfying all standing
  assumptions simultaneously.
-/

namespace Papers.arxiv_2601_22140

open Complex Filter MeasureTheory Polynomial Set
open scoped BigOperators Nat Real Topology

public section

private noncomputable def e0Vec (d : ℕ) [NeZero d] : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single 0 1

private lemma norm_e0Vec (d : ℕ) [NeZero d] : ‖e0Vec d‖ = 1 := by
  simp [e0Vec]

private lemma e0Vec_ne_zero (d : ℕ) [NeZero d] : e0Vec d ≠ 0 := by
  intro h
  have := congrArg norm h
  rw [norm_e0Vec, norm_zero] at this
  exact one_ne_zero this

private lemma inner_e0Vec_self (d : ℕ) [NeZero d] : inner ℝ (e0Vec d) (e0Vec d) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e0Vec, one_pow]

/-! ### 1. Eq (234): Missing factor `f` in `D2_op` $\hbar^4$ expansion (`main.tex:234`) -/

/-- Counterexample disproof of `main.tex:234`: the printed term `-\dow_t^3 g` omits `f` and
differentiates the wrong factor compared to `D2_op_coeff_four` (`-\dow_t^3 f\, g`). -/
theorem eq234_missing_f_disproof (d : ℕ) :
    ∃ (β : ℂ) (f₀ g₀ : SmoothField d),
      PowerSeries.coeff 4 (D2_op β (liftField f₀) (liftField g₀)) ≠
        (β ^ 4 / 720) • (f₀ * (dt ^ 3) g₀ - dt f₀ * (dt ^ 2) g₀ +
          (dt ^ 2) f₀ * dt g₀ - (dt ^ 3) g₀) := by
  let L : Spacetime d →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d)))
  let tField : SmoothField d := ⟨L, L.contDiff⟩
  let f₀ : SmoothField d := tField ^ 3
  let g₀ : SmoothField d := algebraMap ℂ (SmoothField d) 2
  have hdt_t : dt tField = 1 := by
    ext p
    change dt tField p = (1 : SmoothField d) p
    rw [dt_apply, SmoothField.coe_mk, L.fderiv, SmoothField.one_apply]
    simp [L]
  have hdt_sq : dt (tField ^ 2) = (2 : ℂ) • tField := by
    rw [sq, dt_mul, hdt_t, one_mul, mul_one, two_smul]
  have hdt_f1 : dt f₀ = (3 : ℂ) • tField ^ 2 := by
    change dt (tField ^ 3) = (3 : ℂ) • tField ^ 2
    rw [pow_succ', dt_mul, hdt_t, one_mul, hdt_sq, mul_smul_comm, ← sq,
      show (3 : ℂ) = 1 + 2 by norm_num, add_smul, one_smul]
  have hdt_f2 : (dt ^ 2) f₀ = (6 : ℂ) • tField := by
    rw [pow_two, mul_apply_eq_comp, hdt_f1, map_smul, hdt_sq, smul_smul]
    norm_num
  have hdt_f3 : (dt ^ 3) f₀ = (6 : ℂ) • (1 : SmoothField d) := by
    rw [pow_succ', mul_apply_eq_comp, hdt_f2, map_smul, hdt_t]
  have hdt_g1 : dt g₀ = 0 := dt_algebraMap 2
  have hdt_g2 : (dt ^ 2) g₀ = 0 := by
    rw [pow_two, mul_apply_eq_comp, hdt_g1, map_zero]
  have hdt_g3 : (dt ^ 3) g₀ = 0 := by
    rw [pow_succ', mul_apply_eq_comp, hdt_g2, map_zero]
  refine ⟨1, f₀, g₀, fun h ↦ ?_⟩
  rw [D2_op_coeff_four 1 f₀ g₀, hdt_f3, hdt_g1, hdt_g2, hdt_g3] at h
  have h0 := congrArg (fun u : SmoothField d ↦ u 0) h
  simp only [mul_zero, sub_zero, add_zero, zero_sub, SmoothField.neg_apply,
    SmoothField.smul_apply, SmoothField.mul_apply, SmoothField.one_apply,
    SmoothField.zero_apply, one_pow, mul_one] at h0
  have hg0 : g₀ 0 = 2 := SmoothField.algebraMap_apply 2 0
  rw [hg0] at h0
  norm_num at h0

/-! ### 2. Eq (1567, 1580): Wrong sign on $D \mathbf{k}^2$ term in `corr3x3-rarr` -/

/-- Counterexample disproof of `main.tex:1567, 1580`: the printed `+ D k^2 (i \chi_1 \omega' + ...)`
differs from the true `corr3x3RarrIntegrand` sign `- D k^2 (...)`
(`corr3x3RarrIntegrand_eq_eq1562`). -/
theorem eq1567_rarr_sign_disproof :
    ∃ (χ₀ σ₀ χ₁ σ₁ β ħ D : ℂ) (p p₁ p₂ : FourMomentum 3),
      σ₀ = D * χ₀ ∧ χ₀ ≠ 0 ∧ β ≠ 0 ∧ p₁ + p₂ = p ∧
      (p.1 : ℂ) ≠ 0 ∧ (p₁.1 : ℂ) ≠ 0 ∧ (p₂.1 : ℂ) ≠ 0 ∧
      diffusiveDenom D p ≠ 0 ∧ diffusiveDenom D p₁ ≠ 0 ∧ diffusiveSymDenom D p₁ ≠ 0 ∧
      diffusiveDenom D p₂ ≠ 0 ∧ diffusiveSymDenom D p₂ ≠ 0 ∧
      corr3x3RarrIntegrand χ₀ σ₀ χ₁ σ₁ β ħ D p p₁ p₂ ≠
        -((‖p.2‖ ^ 2 : ℂ) * (χ₁ * D - σ₁) / (2 * β * χ₀ ^ 2 * diffusiveDenom D p ^ 2)) *
          ((Complex.I * (p.1 : ℂ) * kDot p p₁ * σ₁ +
              D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₁.1 : ℂ) + σ₁ * kDot p₁ p₂)) *
              (2 * D * (‖p₂.2‖ ^ 2 : ℂ) * freqD (ħ * β) (p₂.1 : ℂ) /
                (diffusiveDenom D p₁ * diffusiveSymDenom D p₂)) +
            (Complex.I * (p.1 : ℂ) * kDot p p₂ * σ₁ +
              D * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * χ₁ * (p₂.1 : ℂ) + σ₁ * kDot p₂ p₁)) *
              (2 * D * (‖p₁.2‖ ^ 2 : ℂ) * freqD (ħ * β) (p₁.1 : ℂ) /
                (diffusiveDenom D p₂ * diffusiveSymDenom D p₁))) := by
  let p : FourMomentum 3 := ((1 : ℝ), (2 : ℝ) • e0Vec 3)
  let p₁ : FourMomentum 3 := ((2 : ℝ), e0Vec 3)
  let p₂ : FourMomentum 3 := ((-1 : ℝ), e0Vec 3)
  have hp : p₁ + p₂ = p := by
    ext <;> simp only [p, p₁, p₂, Prod.fst_add, Prod.snd_add, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    · norm_num
    · rw [← two_smul ℝ]; rfl
  have hnp : ‖p.2‖ = 2 := by
    simp [p, norm_smul, norm_e0Vec]
  have hnp1 : ‖p₁.2‖ = 1 := norm_e0Vec 3
  have hnp2 : ‖p₂.2‖ = 1 := norm_e0Vec 3
  have hΔ : diffusiveDenom 1 p ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [diffusiveDenom_def, p, ← Complex.ofReal_pow] at him
  have hΔ₁ : diffusiveDenom 1 p₁ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [diffusiveDenom_def, p₁, ← Complex.ofReal_pow] at him
  have hΔ₂ : diffusiveDenom 1 p₂ ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [diffusiveDenom_def, p₂, ← Complex.ofReal_pow] at him
  have hΔS₁ : diffusiveSymDenom 1 p₁ ≠ 0 := by
    rw [diffusiveSymDenom_def, hnp1]
    simp [p₁]; norm_num
  have hΔS₂ : diffusiveSymDenom 1 p₂ ≠ 0 := by
    rw [diffusiveSymDenom_def, hnp2]
    simp [p₂]
  refine ⟨1, 1, 1, 0, 1, 0, 1, p, p₁, p₂, by norm_num, one_ne_zero, one_ne_zero, hp,
    by simp [p], by simp [p₁], by simp [p₂], hΔ, hΔ₁, hΔS₁, hΔ₂, hΔS₂, fun h ↦ ?_⟩
  rw [corr3x3RarrIntegrand_eq_eq1562 (by norm_num) one_ne_zero one_ne_zero hp
    (by simp [p]) (by simp [p₁]) (by simp [p₂]) hΔ hΔ₁ hΔS₁ hΔ₂ hΔS₂] at h
  have hneg :
      -((‖p.2‖ ^ 2 : ℂ) * (1 * 1 - 0) / (2 * 1 * 1 ^ 2 * diffusiveDenom 1 p ^ 2)) *
          ((Complex.I * (p.1 : ℂ) * kDot p p₁ * 0 -
              1 * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * 1 * (p₁.1 : ℂ) + 0 * kDot p₁ p₂)) *
              (2 * 1 * (‖p₂.2‖ ^ 2 : ℂ) * freqD (0 * 1) (p₂.1 : ℂ) /
                (diffusiveDenom 1 p₁ * diffusiveSymDenom 1 p₂)) +
            (Complex.I * (p.1 : ℂ) * kDot p p₂ * 0 -
              1 * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * 1 * (p₂.1 : ℂ) + 0 * kDot p₂ p₁)) *
              (2 * 1 * (‖p₁.2‖ ^ 2 : ℂ) * freqD (0 * 1) (p₁.1 : ℂ) /
                (diffusiveDenom 1 p₂ * diffusiveSymDenom 1 p₁))) =
        -(-((‖p.2‖ ^ 2 : ℂ) * (1 * 1 - 0) / (2 * 1 * 1 ^ 2 * diffusiveDenom 1 p ^ 2)) *
          ((Complex.I * (p.1 : ℂ) * kDot p p₁ * 0 +
              1 * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * 1 * (p₁.1 : ℂ) + 0 * kDot p₁ p₂)) *
              (2 * 1 * (‖p₂.2‖ ^ 2 : ℂ) * freqD (0 * 1) (p₂.1 : ℂ) /
                (diffusiveDenom 1 p₁ * diffusiveSymDenom 1 p₂)) +
            (Complex.I * (p.1 : ℂ) * kDot p p₂ * 0 +
              1 * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * 1 * (p₂.1 : ℂ) + 0 * kDot p₂ p₁)) *
              (2 * 1 * (‖p₁.2‖ ^ 2 : ℂ) * freqD (0 * 1) (p₁.1 : ℂ) /
                (diffusiveDenom 1 p₂ * diffusiveSymDenom 1 p₁)))) := by ring
  rw [hneg] at h
  have hzero :
      ((Complex.I * (p.1 : ℂ) * kDot p p₁ * 0 +
          1 * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * 1 * (p₁.1 : ℂ) + 0 * kDot p₁ p₂)) *
          (2 * 1 * (‖p₂.2‖ ^ 2 : ℂ) * freqD (0 * 1) (p₂.1 : ℂ) /
            (diffusiveDenom 1 p₁ * diffusiveSymDenom 1 p₂)) +
        (Complex.I * (p.1 : ℂ) * kDot p p₂ * 0 +
          1 * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * 1 * (p₂.1 : ℂ) + 0 * kDot p₂ p₁)) *
          (2 * 1 * (‖p₁.2‖ ^ 2 : ℂ) * freqD (0 * 1) (p₁.1 : ℂ) /
            (diffusiveDenom 1 p₂ * diffusiveSymDenom 1 p₁))) = 0 := by
    have h2 : -((‖p.2‖ ^ 2 : ℂ) * (1 * 1 - 0) /
        (2 * 1 * 1 ^ 2 * diffusiveDenom 1 p ^ 2)) ≠ 0 := by
      rw [hnp]
      exact neg_ne_zero.mpr (div_ne_zero (by norm_num)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hΔ)))
    have hdouble : (2 : ℂ) * (-((‖p.2‖ ^ 2 : ℂ) * (1 * 1 - 0) /
        (2 * 1 * 1 ^ 2 * diffusiveDenom 1 p ^ 2)) *
        ((Complex.I * (p.1 : ℂ) * kDot p p₁ * 0 +
            1 * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * 1 * (p₁.1 : ℂ) + 0 * kDot p₁ p₂)) *
            (2 * 1 * (‖p₂.2‖ ^ 2 : ℂ) * freqD (0 * 1) (p₂.1 : ℂ) /
              (diffusiveDenom 1 p₁ * diffusiveSymDenom 1 p₂)) +
          (Complex.I * (p.1 : ℂ) * kDot p p₂ * 0 +
            1 * (‖p.2‖ ^ 2 : ℂ) * (Complex.I * 1 * (p₂.1 : ℂ) + 0 * kDot p₂ p₁)) *
            (2 * 1 * (‖p₁.2‖ ^ 2 : ℂ) * freqD (0 * 1) (p₁.1 : ℂ) /
              (diffusiveDenom 1 p₂ * diffusiveSymDenom 1 p₁)))) = 0 := by
      linear_combination -h
    have hprod := (mul_eq_zero.mp hdouble).resolve_left two_ne_zero
    exact (mul_eq_zero.mp hprod).resolve_left h2
  simp only [hnp, hnp1, zero_mul, freqD_hb_zero, diffusiveDenom_def, diffusiveSymDenom_def,
    p, p₁, p₂] at hzero
  norm_num at hzero
  have hd1 : (1 : ℂ) - Complex.I * 2 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this
  have hd2 : (1 : ℂ) + Complex.I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this
  field_simp [hd1, hd2] at hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re] at hre
  norm_num at hre

/-! ### 3. Eq (1657): Nonvanishing of unexpanded `corr4-rr` GGL integral (`main.tex:1632, 1657`) -/

private lemma mulCoth_sub_abs_le_one (u : ℝ) : Real.mulCoth u - |u| ≤ 1 := by
  wlog hu : 0 ≤ u generalizing u
  · simpa [Real.mulCoth_neg, abs_neg] using this (-u) (by linarith)
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · rw [abs_of_pos hpos, Real.mulCoth_sub_self_eq_two_mul_exp_div_expChordTwo,
      Real.expChordTwo_of_ne_zero hpos.ne', div_div_eq_mul_div]
    have hexp_lt : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    rw [div_le_one (sub_pos.mpr hexp_lt)]
    have hadd := Real.add_one_le_exp (2 * u)
    have hmul := mul_le_mul_of_nonneg_right hadd (Real.exp_pos (-2 * u)).le
    rw [← Real.exp_add, show 2 * u + -2 * u = 0 by ring, Real.exp_zero] at hmul
    linarith

private lemma abs_one_sub_three_sq_div_le (x : ℝ) :
    |1 - 3 * x ^ 2| / (1 + x ^ 2) ^ 3 ≤ 3 * (1 + x ^ 2)⁻¹ := by
  have hnum : |1 - 3 * x ^ 2| ≤ 3 * (1 + x ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have h1 : |1 - 3 * x ^ 2| / (1 + x ^ 2) ^ 3 ≤ 3 / (1 + x ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc |1 - 3 * x ^ 2| * (1 + x ^ 2) ^ 2
        ≤ 3 * (1 + x ^ 2) * (1 + x ^ 2) ^ 2 := by gcongr
      _ = 3 * (1 + x ^ 2) ^ 3 := by ring
  have h2 : 3 / (1 + x ^ 2) ^ 2 ≤ 3 * (1 + x ^ 2)⁻¹ := by
    rw [div_eq_mul_inv, mul_le_mul_iff_right₀ (by positivity)]
    exact inv_anti₀ (by positivity) (by
      calc (1 + x ^ 2 : ℝ) = (1 + x ^ 2) * 1 := (mul_one _).symm
        _ ≤ (1 + x ^ 2) * (1 + x ^ 2) := by gcongr; linarith [sq_nonneg x]
        _ = (1 + x ^ 2) ^ 2 := by ring)
  exact h1.trans h2

private lemma integrable_x_one_sub_three_sq :
    Integrable (fun x : ℝ ↦ x * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3) := by
  have hg_cont : Continuous fun x : ℝ ↦ x * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3 :=
    Continuous.div (by fun_prop) (by fun_prop) (fun x ↦ by positivity)
  refine (integrable_inv_one_add_sq.const_mul 3).mono' hg_cont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have h1 : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_div,
    abs_of_pos (by positivity : 0 < (1 + x ^ 2) ^ 3)]
  have hnum : |1 - 3 * x ^ 2| ≤ 3 * (1 + x ^ 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have hquot : |1 - 3 * x ^ 2| / (1 + x ^ 2) ^ 3 ≤ 3 / (1 + x ^ 2) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg x]
  refine (mul_le_mul h1 hquot (by positivity) (by positivity)).trans_eq ?_
  field_simp [show (1 + x ^ 2 : ℝ) ≠ 0 by positivity]

private lemma integral_Ioi_x_one_sub_three_sq :
    ∫ x in Set.Ioi (0 : ℝ), x * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3 = -(1 / 2) := by
  let F : ℝ → ℝ := fun x ↦ 3 / (2 * (1 + x ^ 2)) - 1 / (1 + x ^ 2) ^ 2
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (x * (1 - 3 * x ^ 2) / (1 + x ^ 2) ^ 3) x := fun x _ ↦ by
    have hq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ ↦ 3 / (2 * (1 + t ^ 2)))
        (-(3 * (2 * (2 * x))) / (2 * (1 + x ^ 2)) ^ 2) x :=
      ((hasDerivAt_const x (3 : ℝ)).div (hq.const_mul 2) (by positivity)).congr_deriv
        (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / (1 + t ^ 2) ^ 2)
        (-(2 * (1 + x ^ 2) * (2 * x)) / ((1 + x ^ 2) ^ 2) ^ 2) x := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ 2) (2 * (1 + x ^ 2) * (2 * x)) x := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (1 + x ^ 2)).comp x hq
      exact ((hasDerivAt_const x (1 : ℝ)).div hsq (by positivity)).congr_deriv
        (by field_simp [hpos]; ring)
    exact (hd1.sub hd2).congr_deriv (by field_simp [hpos]; ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun x : ℝ ↦ 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num))
    have ht1 : Tendsto (fun x : ℝ ↦ 3 / (2 * (1 + x ^ 2))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_inv_atTop_zero.comp (hsq.const_mul_atTop (by positivity : (0 : ℝ) < 2))).const_mul
          3)
    have ht2 : Tendsto (fun x : ℝ ↦ 1 / (1 + x ^ 2) ^ 2) atTop (𝓝 0) := by
      simpa only [one_div, inv_pow, Function.comp_apply, zero_pow two_ne_zero] using
        (tendsto_inv_atTop_zero.comp hsq).pow 2
    simpa [F] using ht1.sub ht2
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrable_x_one_sub_three_sq.integrableOn
    htend]
  dsimp [F]; norm_num

/-- Counterexample disproof of `main.tex:1632, 1657`: without polynomial truncation of
$\mathfrak{D}$, `corr4RRGGLIntegrand` can have a strictly nonzero frequency integral even at
$N = 2$. -/
theorem eq1657_corr4_rr_unexpanded_ne_zero :
    ∃ (d : ℕ) (χ₀ σ₀ χ₂ σ₂ β ħ D Λ : ℝ) (N : ℕ) (p : FourMomentum d)
      (k' : EuclideanSpace ℝ (Fin d)),
      1 ≤ d ∧ 0 < χ₀ ∧ 0 < β ∧ 0 < ħ ∧ 0 < D ∧ 0 < Λ ∧ σ₀ = D * χ₀ ∧ 2 ≤ N ∧
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ k' ≠ 0 ∧
      ∫ ω' : ℝ, corr4RRGGLIntegrand χ₀ σ₀ χ₂ σ₂ β ħ D Λ N p (ω', k') ≠ 0 := by
  let p : FourMomentum 3 := ((1 : ℝ), e0Vec 3)
  let k' : EuclideanSpace ℝ (Fin 3) := e0Vec 3
  let g₁ : ℝ → ℝ := fun ω' ↦ 15 * |ω'| * (1 - 3 * ω' ^ 2) / (1 + ω' ^ 2) ^ 3
  let g₂ : ℝ → ℝ := fun ω' ↦
    (Real.mulCoth (15 * ω') - 15 * |ω'|) * (1 - 3 * ω' ^ 2) / (1 + ω' ^ 2) ^ 3
  have hg₁_int : Integrable g₁ := by
    have hcomp : g₁ = fun ω' ↦ 15 * (|ω'| * (1 - 3 * ω' ^ 2) / (1 + ω' ^ 2) ^ 3) := by
      ext ω'; dsimp [g₁]; ring
    have hg₁_cont : Continuous fun ω' : ℝ ↦ |ω'| * (1 - 3 * ω' ^ 2) / (1 + ω' ^ 2) ^ 3 :=
      Continuous.div (by fun_prop) (by fun_prop) (fun ω' ↦ by positivity)
    rw [hcomp]
    refine Integrable.const_mul ?_ 15
    refine ((integrable_inv_one_add_sq.const_mul 3).mono' hg₁_cont.aestronglyMeasurable
      (ae_of_all _ fun ω' ↦ ?_))
    have h1 : |ω'| ≤ 1 + ω' ^ 2 := by nlinarith [sq_abs ω', sq_nonneg (|ω'| - 1)]
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_abs, abs_div,
      abs_of_pos (by positivity : 0 < (1 + ω' ^ 2) ^ 3)]
    have hnum : |1 - 3 * ω' ^ 2| ≤ 3 * (1 + ω' ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ω']
    have hquot : |1 - 3 * ω' ^ 2| / (1 + ω' ^ 2) ^ 3 ≤ 3 / (1 + ω' ^ 2) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ω']
    refine (mul_le_mul h1 hquot (by positivity) (by positivity)).trans_eq ?_
    field_simp [show (1 + ω' ^ 2 : ℝ) ≠ 0 by positivity]
  have hg₂_bd : ∀ ω' : ℝ, ‖g₂ ω'‖ ≤ 3 * (1 + ω' ^ 2)⁻¹ := fun ω' ↦ by
    have h0 : 0 ≤ Real.mulCoth (15 * ω') - 15 * |ω'| := by
      simpa [abs_mul] using Real.mulCoth_sub_abs_pos (15 * ω') |>.le
    have h1 : Real.mulCoth (15 * ω') - 15 * |ω'| ≤ 1 := by
      simpa [abs_mul] using mulCoth_sub_abs_le_one (15 * ω')
    dsimp only [g₂]
    rw [Real.norm_eq_abs, mul_div_assoc, abs_mul, abs_of_nonneg h0, abs_div,
      abs_of_pos (by positivity : 0 < (1 + ω' ^ 2) ^ 3)]
    exact (mul_le_mul h1 (abs_one_sub_three_sq_div_le ω') (by positivity) zero_le_one).trans_eq
      (one_mul _)
  have hg₂_cont : Continuous g₂ := by
    dsimp only [g₂]
    exact Continuous.div
      (((Real.continuous_mulCoth.comp (continuous_const.mul continuous_id)).sub
        (continuous_const.mul continuous_abs)).mul (by fun_prop))
      (by fun_prop) (fun ω' ↦ by positivity)
  have hg₂_int : Integrable g₂ :=
    (integrable_inv_one_add_sq.const_mul 3).mono'
      hg₂_cont.aestronglyMeasurable (ae_of_all _ hg₂_bd)
  have hg₁_val : ∫ ω' : ℝ, g₁ ω' = -15 := by
    have heven : ∀ ω' : ℝ, g₁ (-ω') = g₁ ω' := fun ω' ↦ by simp [g₁]
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hg₁_int.integrableOn
        hg₁_int.integrableOn]
    have hleft : ∫ ω' in Set.Iic (0 : ℝ), g₁ ω' = ∫ ω' in Set.Ioi (0 : ℝ), g₁ ω' := by
      rw [show ∫ ω' in Set.Iic (0 : ℝ), g₁ ω' = ∫ ω' in Set.Iic (0 : ℝ), g₁ (-ω') by
          simp_rw [heven],
        integral_comp_neg_Iic, neg_zero]
    have hright : ∫ ω' in Set.Ioi (0 : ℝ), g₁ ω' = -(15 / 2) := by
      have hcongr : Set.EqOn g₁ (fun ω' ↦ 15 * (ω' * (1 - 3 * ω' ^ 2) / (1 + ω' ^ 2) ^ 3))
          (Set.Ioi 0) := fun ω' hω' ↦ by
        dsimp [g₁]; rw [abs_of_pos hω']; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_Ioi_x_one_sub_three_sq]
      ring
    rw [hleft, hright]; ring
  have hg₂_le : ∫ ω' : ℝ, g₂ ω' ≤ 3 * Real.pi := by
    have hmono := integral_mono hg₂_int (integrable_inv_one_add_sq.const_mul 3) fun ω' ↦
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hg₂_bd ω')
    rwa [integral_const_mul, integral_univ_inv_one_add_sq] at hmono
  have hg_lt : ∫ ω' : ℝ, (g₁ ω' + g₂ ω') < 0 := by
    rw [integral_add hg₁_int hg₂_int, hg₁_val]
    linarith [Real.pi_lt_four]
  have hae : (fun ω' : ℝ ↦ corr4RRGGLIntegrand 1 1 1 1 1 30 1 1 2 p (ω', k')) =ᵐ[volume]
      fun ω' : ℝ ↦ ((1 - Complex.I)⁻¹ : ℂ) * (((g₁ ω' + g₂ ω' : ℝ) : ℂ)) := by
    filter_upwards [ae_iff.mpr (by simp : volume {ω' : ℝ | ¬ ω' ≠ 0} = 0)] with ω' hω'
    rw [corr4RRGGLIntegrand_eq (mul_one (1 : ℝ)).symm one_ne_zero one_ne_zero one_pos
      one_ne_zero 2 (by simp [p]) k' (e0Vec_ne_zero 3) ω' hω']
    have hnp : ‖p.2‖ = 1 := norm_e0Vec 3
    have hnk : ‖k'‖ = 1 := norm_e0Vec 3
    have hden : diffusiveDenom (1 : ℂ) p = 1 - Complex.I := by
      simp [diffusiveDenom_def, p, hnp]
    have hkSq : kSqSigmaOverDeltaSymGGL 1 1 1 1 2 (ω', k') =
        (((1 - 3 * ω' ^ 2) / (1 + ω' ^ 2) ^ 3 : ℝ) : ℂ) := by
      rw [kSqSigmaOverDeltaSymGGL_def, hnk]
      dsimp only
      have hZ : (1 - Complex.I * (ω' : ℂ) / (1 : ℂ)) ^ 2 =
          ((1 - ω' ^ 2 : ℝ) : ℂ) + ((-2 * ω' : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination ((ω' : ℂ) ^ 2) * Complex.I_sq
      have hre : ((1 - Complex.I * (ω' : ℂ) / (1 : ℂ)) ^ 2).re = 1 - ω' ^ 2 := by
        rw [hZ]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
          mul_zero, add_zero]
      have him : ((1 - Complex.I * (ω' : ℂ) / (1 : ℂ)) ^ 2).im = -2 * ω' := by
        rw [hZ]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add]
      have hdnorm : ‖deltaGGL (1 : ℂ) (1 : ℂ) 2 (ω', k')‖ ^ 2 = (1 + ω' ^ 2) ^ 3 := by
        rw [deltaGGL_def, diffusiveDenom_def, hnk]
        dsimp only
        have hbase : ‖1 - Complex.I * (ω' : ℂ)‖ ^ 2 = 1 + ω' ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp; ring
        simp only [Complex.ofReal_one, one_pow, mul_one, div_one, ← pow_succ', norm_pow]
        rw [← pow_mul, mul_comm 3 2, pow_mul, hbase]
      simp only [Complex.ofReal_one]
      rw [hre, him, hdnorm]
      simp only [one_pow, one_mul, mul_one]
      push_cast; ring
    have hfD : freqD ((30 * 1 : ℝ) : ℂ) (ω' : ℂ) = ((Real.mulCoth (15 * ω') : ℝ) : ℂ) := by
      rw [freqD_def, show ((30 * 1 : ℝ) : ℂ) * (ω' : ℂ) / 2 = ((15 * ω' : ℝ) : ℂ) by
        push_cast; ring, Complex.mulCoth_ofReal]
    have hp1 : (p.1 : ℂ) = 1 := by simp [p]
    simp only [Complex.ofReal_one]
    rw [hnp, hden, hkSq, hfD, hp1]
    have h1I : (1 : ℂ) - Complex.I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this
    have hg_sum : g₁ ω' + g₂ ω' = Real.mulCoth (15 * ω') * (1 - 3 * ω' ^ 2) / (1 + ω' ^ 2) ^ 3 := by
      dsimp [g₁, g₂]; ring
    rw [hg_sum]
    push_cast
    field_simp [h1I]
  refine ⟨3, 1, 1, 1, 1, 1, 30, 1, 1, 2, p, k', by norm_num, one_pos, one_pos, by norm_num,
    one_pos, one_pos, (mul_one (1 : ℝ)).symm, le_rfl, by simp [p], e0Vec_ne_zero 3,
    e0Vec_ne_zero 3, fun h ↦ ?_⟩
  rw [integral_congr_ae hae, integral_const_mul] at h
  change ((1 - Complex.I)⁻¹ : ℂ) * ∫ ω' : ℝ, (RCLike.ofReal (g₁ ω' + g₂ ω') : ℂ) = 0 at h
  rw [integral_ofReal] at h
  have h1I : ((1 - Complex.I)⁻¹ : ℂ) ≠ 0 := inv_ne_zero fun h0 ↦ by
    have := congrArg Complex.im h0; simp at this
  have h0' := mul_eq_zero.mp h |>.resolve_left h1I
  change ((∫ ω' : ℝ, (g₁ ω' + g₂ ω') : ℝ) : ℂ) = 0 at h0'
  have h0R : ∫ ω' : ℝ, (g₁ ω' + g₂ ω') = 0 := Complex.ofReal_eq_zero.mp h0'
  linarith

/-! ### 4. Eq (1704–1705): Wrong minus sign in `freqIntegrandPaper` -/

/-- Counterexample disproof of `main.tex:1704–1705`: the as-printed minus sign between `coth`
terms makes `freqIntegrandPaper` non-integrable on `ℝ`. -/
theorem eq1705_coth_sign_disproof {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) (ω : ℝ) :
    ¬ Integrable (fun ω' : ℝ ↦ freqIntegrandPaper a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) :=
  not_integrable_freqIntegrandPaper hhb ha₁ ha₂ ω

/-! ### 5. Eq (1749–1761): Missing `-i∞` arc contribution and $d = 1$ divergence -/

/-- Counterexample disproof of `main.tex:1749–1761`: `freqIntegralPaper` omits `-i ħ β ω / (2π)`. -/
theorem eq1749_freqIntegral_arc_disproof {a₁ a₂ : ℂ} {hb : ℝ} (hhb : 0 < hb)
    (ha₁ : 0 < a₁.re) (ha₂ : 0 < a₂.re) {ω : ℝ} (hω : ω ≠ 0) :
    (∫ ω' : ℝ, freqIntegrandD a₁ a₂ (hb : ℂ) (ω : ℂ) (ω' : ℂ)) / (2 * Real.pi) ≠
      freqIntegralPaper a₁ a₂ (hb : ℂ) (ω : ℂ) :=
  freqIntegral_ne_paper hhb ha₁ ha₂ hω

private lemma norm_digamma_diff_sub_inv_le {x w : ℝ} (hx : 1 ≤ x) (hw : 2 * |w| ≤ x) :
    ‖Complex.digamma (x : ℂ) - Complex.digamma ((x : ℂ) - Complex.I * (w : ℂ)) -
        Complex.I * (w : ℂ) / (x : ℂ)‖ ≤
      (4 + |w| / 2 + |w| ^ 2) / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hxw : (x : ℂ) - Complex.I * (w : ℂ) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hnorm_x : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0.le]
  have hx_le_norm : x ≤ ‖(x : ℂ) - Complex.I * (w : ℂ)‖ := by
    have := Complex.re_le_norm ((x : ℂ) - Complex.I * (w : ℂ))
    simpa using this
  have harg1 : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
    simp [hx0.le]
  have harg2 : |((x : ℂ) - Complex.I * (w : ℂ)).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
    simp [hx0.le]
  have hd1 : ‖Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖ ≤ 2 / x ^ 2 := by
    have h := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
      (by positivity : 0 < Real.pi / 2) (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi) harg1
    simpa [Real.cos_pi_div_two, hnorm_x] using h
  have hd2 : ‖Complex.digamma ((x : ℂ) - Complex.I * (w : ℂ)) -
      Complex.log ((x : ℂ) - Complex.I * (w : ℂ)) +
      (2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹‖ ≤ 2 / x ^ 2 := by
    have h := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
      (by positivity : 0 < Real.pi / 2) (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi) harg2
    simp only [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at h
    exact h.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hx0.le hx_le_norm 2))
  have hinv_diff : ‖(2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹ - (2 * (x : ℂ))⁻¹‖ ≤
      (|w| / 2) / x ^ 2 := by
    rw [inv_sub_inv (mul_ne_zero two_ne_zero hxw) (mul_ne_zero two_ne_zero hxC),
      show 2 * (x : ℂ) - 2 * ((x : ℂ) - Complex.I * (w : ℂ)) = 2 * Complex.I * (w : ℂ) by ring]
    simp only [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, hnorm_x]
    have hden : 4 * x ^ 2 ≤ 2 * ‖(x : ℂ) - Complex.I * (w : ℂ)‖ * (2 * x) := by
      have := mul_le_mul_of_nonneg_left hx_le_norm (by positivity : 0 ≤ 4 * x)
      linarith
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * |w|)
      (by positivity : 0 < 4 * x ^ 2) hden
    exact h1.trans_eq (by field_simp [hx0.ne']; ring)
  let u : ℂ := -Complex.I * (w : ℂ) / (x : ℂ)
  have hu_norm : ‖u‖ = |w| / x := by
    simp [u, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hnorm_x]
  have hu_le : ‖u‖ ≤ 1 / 2 := by
    rw [hu_norm, div_le_iff₀ hx0]; linarith
  have hu_lt : ‖u‖ < 1 := lt_of_le_of_lt hu_le (by norm_num)
  have hlog : ‖Complex.log (x : ℂ) - Complex.log ((x : ℂ) - Complex.I * (w : ℂ)) -
      Complex.I * (w : ℂ) / (x : ℂ)‖ ≤ |w| ^ 2 / x ^ 2 := by
    have h1u : 1 + u ≠ 0 := fun h ↦ by
      have : ‖u‖ = 1 := by
        have h' : u = -1 := eq_neg_of_add_eq_zero_right h
        rw [h', norm_neg, norm_one]
      linarith
    have hprod : (x : ℂ) - Complex.I * (w : ℂ) = (x : ℂ) * (1 + u) := by
      dsimp [u]; field_simp [hxC]; ring
    have hlogx : Complex.log (x : ℂ) = (Real.log x : ℂ) := by
      simpa using Complex.log_ofReal_mul hx0 (one_ne_zero : (1 : ℂ) ≠ 0)
    rw [hprod, Complex.log_ofReal_mul hx0 h1u, hlogx]
    have heq : ((Real.log x : ℂ) - ((Real.log x : ℂ) + Complex.log (1 + u)) -
        Complex.I * (w : ℂ) / (x : ℂ)) = -(Complex.log (1 + u) - u) := by
      dsimp [u]; ring
    rw [heq, norm_neg]
    have hlb := Complex.norm_log_one_add_sub_self_le hu_lt
    have hinv_le : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    calc ‖Complex.log (1 + u) - u‖
        ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := hlb
      _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
      _ = |w| ^ 2 / x ^ 2 := by rw [hu_norm, div_pow]; ring
  have hsplit :
      Complex.digamma (x : ℂ) - Complex.digamma ((x : ℂ) - Complex.I * (w : ℂ)) -
          Complex.I * (w : ℂ) / (x : ℂ) =
        (Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹) -
          (Complex.digamma ((x : ℂ) - Complex.I * (w : ℂ)) -
            Complex.log ((x : ℂ) - Complex.I * (w : ℂ)) +
            (2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹) +
          ((2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹ - (2 * (x : ℂ))⁻¹) +
          (Complex.log (x : ℂ) - Complex.log ((x : ℂ) - Complex.I * (w : ℂ)) -
            Complex.I * (w : ℂ) / (x : ℂ)) := by ring
  rw [hsplit]
  have htri1 := norm_add_le
    ((Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹) -
      (Complex.digamma ((x : ℂ) - Complex.I * (w : ℂ)) -
        Complex.log ((x : ℂ) - Complex.I * (w : ℂ)) +
        (2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹) +
      ((2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹ - (2 * (x : ℂ))⁻¹))
    (Complex.log (x : ℂ) - Complex.log ((x : ℂ) - Complex.I * (w : ℂ)) -
      Complex.I * (w : ℂ) / (x : ℂ))
  have htri2 := norm_add_le
    ((Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹) -
      (Complex.digamma ((x : ℂ) - Complex.I * (w : ℂ)) -
        Complex.log ((x : ℂ) - Complex.I * (w : ℂ)) +
        (2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹))
    ((2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹ - (2 * (x : ℂ))⁻¹)
  have htri3 := norm_sub_le
    (Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹)
    (Complex.digamma ((x : ℂ) - Complex.I * (w : ℂ)) -
      Complex.log ((x : ℂ) - Complex.I * (w : ℂ)) +
      (2 * ((x : ℂ) - Complex.I * (w : ℂ)))⁻¹)
  linarith [show (4 + |w| / 2 + |w| ^ 2) / x ^ 2 =
    2 / x ^ 2 + 2 / x ^ 2 + (|w| / 2) / x ^ 2 + |w| ^ 2 / x ^ 2 by ring]

private lemma norm_mul_digamma_of_nonneg_le {X : ℝ} (hX : 1 ≤ X) {x : ℝ} (hx0 : 0 ≤ x)
    (hxX : x ≤ X) : ‖(x : ℂ) * Complex.digamma (x : ℂ)‖ ≤ 4 + X * (X + 1) := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp; nlinarith
  · rw [Complex.digamma_ofReal, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos hpos]
    by_cases hx1 : x ≤ 1
    · have hne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m h ↦ by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
      have hrec := Real.digamma_apply_add_one hne
      have hx1_pos : 0 < x + 1 := by linarith
      have hlog := Real.abs_digamma_sub_log_le hx1_pos
      have hlog_le : |Real.log (x + 1)| ≤ 2 := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact (Real.log_le_sub_one_of_pos hx1_pos).trans (by linarith)
      have hdig1 : |Real.digamma (x + 1)| ≤ 3 := by
        have := abs_sub_abs_le_abs_sub (Real.digamma (x + 1)) (Real.log (x + 1))
        have hinv1 : 1 / (x + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith
      have heq : x * Real.digamma x = x * Real.digamma (x + 1) - 1 := by
        have h0 : Real.digamma x = Real.digamma (x + 1) - 1 / x := by linarith
        rw [h0, mul_sub, mul_one_div_cancel hpos.ne']
      calc x * |Real.digamma x| = |x * Real.digamma x| := by rw [abs_mul, abs_of_pos hpos]
        _ = |x * Real.digamma (x + 1) - 1| := by rw [heq]
        _ ≤ |x * Real.digamma (x + 1)| + 1 := by
            simpa using abs_sub (x * Real.digamma (x + 1)) 1
        _ = x * |Real.digamma (x + 1)| + 1 := by rw [abs_mul, abs_of_pos hpos]
        _ ≤ 1 * 3 + 1 := by gcongr
        _ = 4 := by norm_num
        _ ≤ 4 + X * (X + 1) := by nlinarith
    · push Not at hx1
      have hlog := Real.abs_digamma_sub_log_le hpos
      have hlog_le : |Real.log x| ≤ x := by
        rw [abs_of_nonneg (Real.log_nonneg hx1.le)]
        exact (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      have hdig : |Real.digamma x| ≤ X + 1 := by
        have := abs_sub_abs_le_abs_sub (Real.digamma x) (Real.log x)
        have hinv1 : 1 / x ≤ 1 := div_le_one_of_le₀ hx1.le (by positivity)
        linarith
      calc x * |Real.digamma x| ≤ X * (X + 1) := by gcongr
        _ ≤ 4 + X * (X + 1) := by linarith

private lemma continuousOn_digamma_sub_imag {w : ℝ} (hw : w ≠ 0) :
    ContinuousOn (fun s : ℝ ↦ Complex.digamma ((s : ℂ) - Complex.I * (w : ℂ))) Set.univ := by
  intro s _
  have hne : ∀ m : ℕ, (s : ℂ) - Complex.I * (w : ℂ) ≠ -(m : ℂ) := fun m h ↦ by
    have him : -w = 0 := by
      have h0 : ((s : ℂ) - Complex.I * (w : ℂ)).im = -w := by
        rw [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub]
      have h1 : (-(m : ℂ)).im = 0 := by rw [Complex.neg_im, Complex.natCast_im, neg_zero]
      exact h0.symm.trans ((congrArg Complex.im h).trans h1)
    exact hw (neg_eq_zero.mp him)
  have han : ContinuousAt Complex.digamma ((s : ℂ) - Complex.I * (w : ℂ)) :=
    (Complex.analyticAt_polygamma 0 fun k hk ↦
      hne k (eq_neg_of_add_eq_zero_left hk)).continuousAt.congr
        (Eventually.of_forall fun _ ↦ Complex.polygamma_zero _)
  have hsub : ContinuousAt (fun t : ℝ ↦ (t : ℂ) - Complex.I * (w : ℂ)) s := by fun_prop
  have hcomp : ContinuousAt (fun t : ℝ ↦ Complex.digamma ((t : ℂ) - Complex.I * (w : ℂ))) s :=
    han.comp (f := fun t : ℝ ↦ (t : ℂ) - Complex.I * (w : ℂ)) hsub
  exact hcomp.continuousWithinAt

private lemma freqIntegralPaper_d1_bound {D hb ω : ℝ} (hD : 0 < D) (hhb : 0 < hb)
    (hω : ω ≠ 0) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ,
      ‖freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
          ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi)‖ ≤ C * (1 + q ^ 2)⁻¹ := by
  let c : ℝ := hb / (2 * Real.pi)
  let w : ℝ := c * ω
  let a₁ : ℝ → ℝ := fun q ↦ D * (q + k / 2) ^ 2
  let a₂ : ℝ → ℝ := fun q ↦ D * (q - k / 2) ^ 2
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hS_ne (q : ℝ) : (a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero, zero_sub,
      Complex.zero_im] at him
    exact hω (neg_eq_zero.mp him)
  have hS_im_ge (q : ℝ) : |ω| ≤ ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖ := by
    simpa [abs_neg] using (Complex.abs_im_le_norm ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)))
  have hS_re_ge (q : ℝ) : a₁ q + a₂ q ≤ ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖ := by
    simpa using Complex.re_le_norm ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))
  let Q₀ : ℝ := |k| + Real.sqrt (4 * max 1 (2 * |w|) / (c * D)) + Real.sqrt (4 * |ω| / D) + 1
  have hQ₀_pos : 0 < Q₀ := by dsimp [Q₀]; positivity
  let Xmax : ℝ := c * D * (Q₀ + |k| / 2) ^ 2 + 1
  have hXmax : 1 ≤ Xmax := by
    dsimp [Xmax]
    have hnn : 0 ≤ c * D * (Q₀ + |k| / 2) ^ 2 := by positivity
    linarith
  obtain ⟨Mdig, hMdig⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Xmax)).exists_bound_of_continuousOn
    ((continuousOn_digamma_sub_imag (mul_ne_zero hc_pos.ne' hω)).mono (subset_univ _))
  let C_R : ℝ := 4 + |w| / 2 + |w| ^ 2
  let C_tail : ℝ :=
    2 * (c * ω ^ 2 + |ω|) / D + 2 * C_R / (c * D) * 8 + 2 * C_R / (c * D) * 8
  let Amax : ℝ := D * (Q₀ + |k| / 2) ^ 2
  let M0 : ℝ :=
    2 * (c * ((4 + Xmax * (Xmax + 1)) / c + Amax * |Mdig|) * (Amax + |ω|) / |ω|) +
      (|ω| / |ω|) + c * |ω|
  refine ⟨max (2 * C_tail) (M0 * (1 + Q₀ ^ 2)), by positivity, fun q ↦ ?_⟩
  have hk_sym (q : ℝ) : (k / 2 - q) ^ 2 = (q - k / 2) ^ 2 := by ring
  have ha1_eq (q : ℝ) : (D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ) = (a₁ q : ℂ) := by
    dsimp [a₁]; push_cast; rfl
  have ha2_eq (q : ℝ) : (D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ) = (a₂ q : ℂ) := by
    dsimp [a₂]; rw [hk_sym]; push_cast; rfl
  rw [ha1_eq, ha2_eq]
  have hsq1 : 0 ≤ Real.sqrt (4 * max 1 (2 * |w|) / (c * D)) := Real.sqrt_nonneg _
  have hsq2 : 0 ≤ Real.sqrt (4 * |ω| / D) := Real.sqrt_nonneg _
  by_cases hq : Q₀ ≤ |q|
  · have hq1 : 1 ≤ |q| := by dsimp [Q₀] at hq; linarith [abs_nonneg k]
    have hq_pos : 0 < |q| := by linarith
    have hq_sq_pos : 0 < q ^ 2 := by nlinarith [sq_abs q]
    have h1_le_2q : 1 + q ^ 2 ≤ 2 * q ^ 2 := by
      have : 1 ≤ q ^ 2 := by nlinarith [sq_abs q]
      linarith
    have hdiv_q : (q ^ 2)⁻¹ ≤ 2 * (1 + q ^ 2)⁻¹ := by
      rw [← one_div, ← one_div, mul_one_div, div_le_div_iff₀ hq_sq_pos (by positivity)]
      linarith
    have hq_half1 : |q| / 2 ≤ |q + k / 2| := by
      have := abs_sub_abs_le_abs_sub q (-(k / 2))
      rw [sub_neg_eq_add, abs_neg, abs_div, abs_two] at this
      linarith
    have hq_half2 : |q| / 2 ≤ |q - k / 2| := by
      have := abs_sub_abs_le_abs_sub q (k / 2)
      rw [abs_div, abs_two] at this
      linarith
    have ha1_lb : D * q ^ 2 / 4 ≤ a₁ q := by
      dsimp [a₁]
      have hsq := pow_le_pow_left₀ (by positivity) hq_half1 2
      rw [div_pow, sq_abs, sq_abs] at hsq
      nlinarith
    have ha2_lb : D * q ^ 2 / 4 ≤ a₂ q := by
      dsimp [a₂]
      have hsq := pow_le_pow_left₀ (by positivity) hq_half2 2
      rw [div_pow, sq_abs, sq_abs] at hsq
      nlinarith
    have ha1_pos : 0 < a₁ q := lt_of_lt_of_le (by positivity) ha1_lb
    have ha2_pos : 0 < a₂ q := lt_of_lt_of_le (by positivity) ha2_lb
    have hS_lb : D * q ^ 2 / 2 ≤ ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖ :=
      le_trans (by linarith) (hS_re_ge q)
    have hS_pos : 0 < ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖ :=
      lt_of_lt_of_le (by positivity) hS_lb
    have hω_le_a : ∀ a : ℝ, D * q ^ 2 / 4 ≤ a → |ω| ≤ a := fun a ha ↦ by
      have hsq : 4 * |ω| / D ≤ q ^ 2 := by
        have h1 : Real.sqrt (4 * |ω| / D) ≤ |q| := by
          dsimp [Q₀] at hq; linarith [abs_nonneg k, hsq1]
        have h2 := pow_le_pow_left₀ hsq2 h1 2
        rwa [Real.sq_sqrt (by positivity), sq_abs] at h2
      have : |ω| ≤ D * q ^ 2 / 4 := by
        rw [div_le_iff₀ hD] at hsq; linarith
      linarith
    have hx_lb : ∀ a : ℝ, D * q ^ 2 / 4 ≤ a → 1 ≤ c * a ∧ 2 * |w| ≤ c * a := fun a ha ↦ by
      have hsq : 4 * max 1 (2 * |w|) / (c * D) ≤ q ^ 2 := by
        have h1 : Real.sqrt (4 * max 1 (2 * |w|) / (c * D)) ≤ |q| := by
          dsimp [Q₀] at hq; linarith [abs_nonneg k, hsq2]
        have h2 := pow_le_pow_left₀ hsq1 h1 2
        rwa [Real.sq_sqrt (by positivity), sq_abs] at h2
      have hca : max 1 (2 * |w|) ≤ c * (D * q ^ 2 / 4) := by
        rw [div_le_iff₀ (mul_pos hc_pos hD)] at hsq; linarith
      have hca' : max 1 (2 * |w|) ≤ c * a := hca.trans (by gcongr)
      exact ⟨(le_max_left _ _).trans hca', (le_max_right _ _).trans hca'⟩
    let x₁ := c * a₁ q; let x₂ := c * a₂ q
    let R₁ := Complex.digamma (x₁ : ℂ) - Complex.digamma ((x₁ : ℂ) - Complex.I * (w : ℂ)) -
      Complex.I * (w : ℂ) / (x₁ : ℂ)
    let R₂ := Complex.digamma (x₂ : ℂ) - Complex.digamma ((x₂ : ℂ) - Complex.I * (w : ℂ)) -
      Complex.I * (w : ℂ) / (x₂ : ℂ)
    have hx1_pos : 0 < x₁ := mul_pos hc_pos ha1_pos
    have hx2_pos : 0 < x₂ := mul_pos hc_pos ha2_pos
    have hdig_split :
        freqIntegralPaper (a₁ q : ℂ) (a₂ q : ℂ) (hb : ℂ) (ω : ℂ) -
            Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi) =
          (((c * ω ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)) /
              ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)) +
            (c : ℂ) * ((a₁ q : ℂ) * ((a₁ q : ℂ) - Complex.I * (ω : ℂ)) /
              ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))) * R₁ +
            (c : ℂ) * ((a₂ q : ℂ) * ((a₂ q : ℂ) - Complex.I * (ω : ℂ)) /
              ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))) * R₂ := by
      have harg1 : (hb : ℂ) / (2 * Real.pi) * (a₁ q : ℂ) = (x₁ : ℂ) := by
        dsimp [x₁, c]; push_cast; ring
      have harg1' : (hb : ℂ) / (2 * Real.pi) * ((a₁ q : ℂ) - Complex.I * (ω : ℂ)) =
          (x₁ : ℂ) - Complex.I * (w : ℂ) := by
        dsimp [x₁, w, c]; push_cast; ring
      have harg2 : (hb : ℂ) / (2 * Real.pi) * (a₂ q : ℂ) = (x₂ : ℂ) := by
        dsimp [x₂, c]; push_cast; ring
      have harg2' : (hb : ℂ) / (2 * Real.pi) * ((a₂ q : ℂ) - Complex.I * (ω : ℂ)) =
          (x₂ : ℂ) - Complex.I * (w : ℂ) := by
        dsimp [x₂, w, c]; push_cast; ring
      have hd1_eq : Complex.digamma (x₁ : ℂ) - Complex.digamma ((x₁ : ℂ) - Complex.I * (w : ℂ)) =
          Complex.I * (w : ℂ) / (x₁ : ℂ) + R₁ := by dsimp [R₁]; ring
      have hd2_eq : Complex.digamma (x₂ : ℂ) - Complex.digamma ((x₂ : ℂ) - Complex.I * (w : ℂ)) =
          Complex.I * (w : ℂ) / (x₂ : ℂ) + R₂ := by dsimp [R₂]; ring
      rw [freqIntegralPaper_def, harg1, harg1', harg2, harg2', hd1_eq, hd2_eq]
      have hx1C : (x₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx1_pos.ne'
      have hx2C : (x₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx2_pos.ne'
      have hhbC : (hb : ℂ) = 2 * (Real.pi : ℂ) * (c : ℂ) := by
        dsimp [c]; push_cast; field_simp [hpi]
      have hwC : (w : ℂ) = (c : ℂ) * (ω : ℂ) := by dsimp [w]; push_cast; rfl
      have ha1x1 : (x₁ : ℂ) = (c : ℂ) * (a₁ q : ℂ) := by dsimp [x₁]; push_cast; rfl
      have ha2x2 : (x₂ : ℂ) = (c : ℂ) * (a₂ q : ℂ) := by dsimp [x₂]; push_cast; rfl
      have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hcw : ((c * ω ^ 2 : ℝ) : ℂ) = (c : ℂ) * (ω : ℂ) ^ 2 := by push_cast; rfl
      field_simp [hS_ne q, hpi, hx1C, hx2C, hc_ne]
      rw [hhbC, hwC, ha1x1, ha2x2, hcw]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hrem_bd : ∀ a : ℝ, D * q ^ 2 / 4 ≤ a →
        ∀ R : ℂ, ‖R‖ ≤ C_R / (c * a) ^ 2 →
        ‖(c : ℂ) * ((a : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ)) /
          ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))) * R‖ ≤
        (2 * C_R / (c * D) * 8) / q ^ 2 := fun a ha R hR ↦ by
      have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
      have ha_diff : ‖(a : ℂ) - Complex.I * (ω : ℂ)‖ ≤ 2 * a := by
        calc ‖(a : ℂ) - Complex.I * (ω : ℂ)‖
            ≤ ‖(a : ℂ)‖ + ‖Complex.I * (ω : ℂ)‖ := norm_sub_le _ _
          _ = a + |ω| := by
            rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le, norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 2 * a := by linarith [hω_le_a a ha]
      have hc_norm : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      have ha_norm : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      rw [norm_mul, norm_mul, hc_norm, norm_div, norm_mul, ha_norm]
      have h1 : c * (a * ‖(a : ℂ) - Complex.I * (ω : ℂ)‖ /
            ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖) * ‖R‖ ≤
          c * (a * (2 * a) / (D * q ^ 2 / 2)) * (C_R / (c * a) ^ 2) := by
        have hS_inv : ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖⁻¹ ≤ (D * q ^ 2 / 2)⁻¹ :=
          inv_anti₀ (by positivity) hS_lb
        have hnum_le : a * ‖(a : ℂ) - Complex.I * (ω : ℂ)‖ /
            ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖ ≤ a * (2 * a) / (D * q ^ 2 / 2) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left ha_diff ha_pos.le) hS_inv
            (inv_nonneg.mpr hS_pos.le) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hnum_le hc_pos.le) hR
          (norm_nonneg _) (by positivity)
      have h2 : c * (a * (2 * a) / (D * q ^ 2 / 2)) * (C_R / (c * a) ^ 2) =
          (4 * C_R / (c * D)) / q ^ 2 := by
        field_simp [hc_pos.ne', hD.ne', ha_pos.ne', hq_pos.ne']; ring
      have h3 : (4 * C_R / (c * D)) / q ^ 2 ≤ (2 * C_R / (c * D) * 8) / q ^ 2 := by
        have hCR : 0 ≤ C_R := by dsimp [C_R]; positivity
        rw [show 2 * C_R / (c * D) * 8 = 16 * C_R / (c * D) by ring]
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (mul_pos hc_pos hD).le) hq_sq_pos.le
      exact h1.trans (h2 ▸ h3)
    have ht0 : ‖(((c * ω ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)) /
        ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))‖ ≤
        (2 * (c * ω ^ 2 + |ω|) / D) / q ^ 2 := by
      rw [norm_div]
      have hnum : ‖((c * ω ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)‖ ≤ c * ω ^ 2 + |ω| := by
        calc ‖((c * ω ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)‖
            ≤ ‖((c * ω ^ 2 : ℝ) : ℂ)‖ + ‖Complex.I * (ω : ℂ)‖ := norm_sub_le _ _
          _ = c * ω ^ 2 + |ω| := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_I,
              one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hS_lb
      refine hdiv.trans_eq ?_
      field_simp [hD.ne', hq_pos.ne']
    have hR1 := hrem_bd (a₁ q) ha1_lb R₁
      (norm_digamma_diff_sub_inv_le (hx_lb (a₁ q) ha1_lb).1 (hx_lb (a₁ q) ha1_lb).2)
    have hR2 := hrem_bd (a₂ q) ha2_lb R₂
      (norm_digamma_diff_sub_inv_le (hx_lb (a₂ q) ha2_lb).1 (hx_lb (a₂ q) ha2_lb).2)
    rw [hdig_split]
    have hbd_q : ‖(((c * ω ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)) /
          ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)) +
          (c : ℂ) * ((a₁ q : ℂ) * ((a₁ q : ℂ) - Complex.I * (ω : ℂ)) /
            ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))) * R₁ +
          (c : ℂ) * ((a₂ q : ℂ) * ((a₂ q : ℂ) - Complex.I * (ω : ℂ)) /
            ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))) * R₂‖ ≤ C_tail / q ^ 2 := by
      refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
      dsimp [C_tail]
      linarith [show (2 * (c * ω ^ 2 + |ω|) / D + 2 * C_R / (c * D) * 8 +
        2 * C_R / (c * D) * 8) / q ^ 2 = (2 * (c * ω ^ 2 + |ω|) / D) / q ^ 2 +
        (2 * C_R / (c * D) * 8) / q ^ 2 + (2 * C_R / (c * D) * 8) / q ^ 2 by ring]
    have hC_tail_nn : 0 ≤ C_tail := by dsimp [C_tail]; positivity
    calc ‖(((c * ω ^ 2 : ℝ) : ℂ) - Complex.I * (ω : ℂ)) /
            ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)) +
          (c : ℂ) * ((a₁ q : ℂ) * ((a₁ q : ℂ) - Complex.I * (ω : ℂ)) /
            ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))) * R₁ +
          (c : ℂ) * ((a₂ q : ℂ) * ((a₂ q : ℂ) - Complex.I * (ω : ℂ)) /
            ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))) * R₂‖
        ≤ C_tail / q ^ 2 := hbd_q
      _ = C_tail * (q ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ C_tail * (2 * (1 + q ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hdiv_q hC_tail_nn
      _ = (2 * C_tail) * (1 + q ^ 2)⁻¹ := by ring
      _ ≤ max (2 * C_tail) (M0 * (1 + Q₀ ^ 2)) * (1 + q ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hq
    have hq_le : |q| ≤ Q₀ := hq.le
    have ha_bd : ∀ s : ℝ, |s| ≤ Q₀ + |k| / 2 → D * s ^ 2 ≤ Amax := fun s hs ↦ by
      dsimp [Amax]
      have := pow_le_pow_left₀ (abs_nonneg s) hs 2
      rw [sq_abs] at this
      exact mul_le_mul_of_nonneg_left this hD.le
    have ha1_le : a₁ q ≤ Amax := ha_bd (q + k / 2) <|
      (abs_add_le q (k / 2)).trans (by rw [abs_div, abs_two]; linarith)
    have ha2_le : a₂ q ≤ Amax := ha_bd (q - k / 2) <|
      (abs_sub q (k / 2)).trans (by rw [abs_div, abs_two]; linarith)
    have ha_term_bd : ∀ a : ℝ, 0 ≤ a → a ≤ Amax →
        ‖(c : ℂ) * ((a : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ)) /
          ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)) *
          (Complex.digamma ((c : ℂ) * (a : ℂ)) -
            Complex.digamma ((c : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ)))))‖ ≤
        c * ((4 + Xmax * (Xmax + 1)) / c + Amax * |Mdig|) * (Amax + |ω|) / |ω| := by
      intro a ha0 ha_le
      have hca_le : c * a ≤ Xmax := by dsimp [Xmax, Amax] at *; nlinarith
      have hx_dig1 : ‖(a : ℂ) * Complex.digamma ((c : ℂ) * (a : ℂ))‖ ≤
          (4 + Xmax * (Xmax + 1)) / c := by
        have h1 := norm_mul_digamma_of_nonneg_le hXmax (mul_nonneg hc_pos.le ha0) hca_le
        rw [Complex.ofReal_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, mul_assoc] at h1
        rw [norm_mul, le_div_iff₀ hc_pos, mul_comm _ c]
        exact h1
      have hx_dig2 : ‖Complex.digamma ((c : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ)))‖ ≤ |Mdig| := by
        have hmem : c * a ∈ Set.Icc (0 : ℝ) Xmax := ⟨mul_nonneg hc_pos.le ha0, hca_le⟩
        have heq : (c : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ)) =
            ((c * a : ℝ) : ℂ) - Complex.I * (w : ℂ) := by
          dsimp [w]; push_cast; ring
        rw [heq]
        exact (hMdig (c * a) hmem).trans (le_abs_self _)
      have hdig_mul : ‖(a : ℂ) * (Complex.digamma ((c : ℂ) * (a : ℂ)) -
          Complex.digamma ((c : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ))))‖ ≤
          (4 + Xmax * (Xmax + 1)) / c + Amax * |Mdig| := by
        rw [mul_sub]
        refine (norm_sub_le _ _).trans (add_le_add hx_dig1 ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
        exact mul_le_mul ha_le hx_dig2 (norm_nonneg _) (by dsimp [Amax]; positivity)
      have ha_diff : ‖(a : ℂ) - Complex.I * (ω : ℂ)‖ ≤ Amax + |ω| := by
        calc ‖(a : ℂ) - Complex.I * (ω : ℂ)‖
            ≤ ‖(a : ℂ)‖ + ‖Complex.I * (ω : ℂ)‖ := norm_sub_le _ _
          _ = a + |ω| := by
            rw [Complex.norm_real, Real.norm_of_nonneg ha0, norm_mul, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
          _ ≤ Amax + |ω| := by linarith
      have hden_inv : ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖⁻¹ ≤ |ω|⁻¹ :=
        inv_anti₀ (abs_pos.mpr hω) (hS_im_ge q)
      rw [show (c : ℂ) * ((a : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ)) /
            ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)) *
            (Complex.digamma ((c : ℂ) * (a : ℂ)) -
              Complex.digamma ((c : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ))))) =
          (c : ℂ) * ((a : ℂ) * (Complex.digamma ((c : ℂ) * (a : ℂ)) -
            Complex.digamma ((c : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ))))) *
            (((a : ℂ) - Complex.I * (ω : ℂ)) /
              ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))) by ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, norm_div]
      calc c * ‖(a : ℂ) * (Complex.digamma ((c : ℂ) * (a : ℂ)) -
            Complex.digamma ((c : ℂ) * ((a : ℂ) - Complex.I * (ω : ℂ))))‖ *
            (‖(a : ℂ) - Complex.I * (ω : ℂ)‖ /
              ‖(a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ)‖)
          ≤ c * ((4 + Xmax * (Xmax + 1)) / c + Amax * |Mdig|) * ((Amax + |ω|) / |ω|) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hdig_mul hc_pos.le) ?_
              (by positivity) (by positivity)
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul ha_diff hden_inv (by positivity) (by dsimp [Amax]; positivity)
        _ = c * ((4 + Xmax * (Xmax + 1)) / c + Amax * |Mdig|) * (Amax + |ω|) / |ω| := by ring
    have ha1_nn : 0 ≤ a₁ q := by dsimp [a₁]; positivity
    have ha2_nn : 0 ≤ a₂ q := by dsimp [a₂]; positivity
    have hcC : (c : ℂ) = (hb : ℂ) / (2 * Real.pi) := by dsimp [c]; push_cast; rfl
    have hS_inv : ‖Complex.I * (ω : ℂ) / ((a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ))‖ ≤
        |ω| / |ω| := by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (abs_pos.mpr hω) (hS_im_ge q)) (abs_nonneg _)
    have hsub_arc : ‖Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi)‖ = c * |ω| := by
      rw [show Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi) =
          Complex.I * ((c : ℂ) * (ω : ℂ)) by dsimp [c]; push_cast; ring,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le, Complex.norm_real, Real.norm_eq_abs]
    have hM0 :
        ‖freqIntegralPaper (a₁ q : ℂ) (a₂ q : ℂ) (hb : ℂ) (ω : ℂ) -
            Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi)‖ ≤ M0 := by
      rw [freqIntegralPaper_def, ← hcC, mul_add]
      have hbd1 := ha_term_bd (a₁ q) ha1_nn ha1_le
      have hbd2 := ha_term_bd (a₂ q) ha2_nn ha2_le
      have htri := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hbd1 hbd2)) hS_inv)) hsub_arc.le)
      exact htri.trans_eq (by dsimp [M0]; ring)
    have h1q : 1 + q ^ 2 ≤ 1 + Q₀ ^ 2 := by
      have : q ^ 2 ≤ Q₀ ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) hq_le 2
      linarith
    calc ‖freqIntegralPaper (a₁ q : ℂ) (a₂ q : ℂ) (hb : ℂ) (ω : ℂ) -
          Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi)‖
        ≤ M0 := hM0
      _ = M0 * ((1 + q ^ 2) * (1 + q ^ 2)⁻¹) := by
          rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ M0 * (1 + Q₀ ^ 2) * (1 + q ^ 2)⁻¹ := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1q (by positivity)) ?_
          dsimp [M0]; positivity
      _ ≤ max (2 * C_tail) (M0 * (1 + Q₀ ^ 2)) * (1 + q ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma continuousOn_freqIntegralPaper_d1 {D hb ω : ℝ} (hD : 0 < D) (hhb : 0 < hb)
    (hω : ω ≠ 0) (k : ℝ) :
    ContinuousOn
      (fun q : ℝ ↦
        freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
          ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi))
      ({-(k / 2), k / 2}ᶜ : Set ℝ) := by
  let a₁ : ℝ → ℝ := fun q ↦ D * (q + k / 2) ^ 2
  let a₂ : ℝ → ℝ := fun q ↦ D * (k / 2 - q) ^ 2
  have hc_pos : 0 < hb / (2 * Real.pi) := by positivity
  have hS_ne (q : ℝ) : (a₁ q : ℂ) + (a₂ q : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, add_zero, zero_sub,
      Complex.zero_im] at him
    exact hω (neg_eq_zero.mp him)
  have hdig_re_pos : ∀ {z : ℂ}, 0 < z.re → ContinuousAt Complex.digamma z := fun {z} hz ↦
    (Complex.analyticAt_polygamma 0 fun m hm ↦ by
      have := congrArg Complex.re hm
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.congr
      (Eventually.of_forall fun _ ↦ Complex.polygamma_zero _)
  intro q hq
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
  have ha1_pos : 0 < a₁ q := mul_pos hD (sq_pos_of_ne_zero fun h ↦ hq.1 (by linarith))
  have ha2_pos : 0 < a₂ q := mul_pos hD (sq_pos_of_ne_zero fun h ↦ hq.2 (by linarith))
  have h1c : ContinuousAt (fun t : ℝ ↦ (a₁ t : ℂ)) q := by fun_prop
  have h2c : ContinuousAt (fun t : ℝ ↦ (a₂ t : ℂ)) q := by fun_prop
  have hre_c : (hb : ℂ) / (2 * Real.pi) = ((hb / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  have hd11 : ContinuousAt (fun t : ℝ ↦ Complex.digamma ((hb : ℂ) / (2 * Real.pi) * (a₁ t : ℂ)))
      q := by
    refine (hdig_re_pos ?_).comp (by fun_prop)
    rw [hre_c, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos hc_pos ha1_pos
  have hd12 : ContinuousAt
      (fun t : ℝ ↦ Complex.digamma ((hb : ℂ) / (2 * Real.pi) * ((a₁ t : ℂ) - Complex.I * (ω : ℂ))))
      q := by
    refine (hdig_re_pos ?_).comp (by fun_prop)
    rw [hre_c, Complex.re_ofReal_mul]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hc_pos ha1_pos
  have hd21 : ContinuousAt (fun t : ℝ ↦ Complex.digamma ((hb : ℂ) / (2 * Real.pi) * (a₂ t : ℂ)))
      q := by
    refine (hdig_re_pos ?_).comp (by fun_prop)
    rw [hre_c, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos hc_pos ha2_pos
  have hd22 : ContinuousAt
      (fun t : ℝ ↦ Complex.digamma ((hb : ℂ) / (2 * Real.pi) * ((a₂ t : ℂ) - Complex.I * (ω : ℂ))))
      q := by
    refine (hdig_re_pos ?_).comp (by fun_prop)
    rw [hre_c, Complex.re_ofReal_mul]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hc_pos ha2_pos
  have hS_cont : ContinuousAt (fun t : ℝ ↦ (a₁ t : ℂ) + (a₂ t : ℂ) - Complex.I * (ω : ℂ)) q := by
    fun_prop
  have hfull : ContinuousAt
      (fun t : ℝ ↦
        freqIntegralPaper ((D : ℂ) * (((t + k / 2) ^ 2 : ℝ) : ℂ))
          ((D : ℂ) * (((k / 2 - t) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi)) q := by
    have heq : (fun t : ℝ ↦
        freqIntegralPaper ((D : ℂ) * (((t + k / 2) ^ 2 : ℝ) : ℂ))
          ((D : ℂ) * (((k / 2 - t) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi)) =
        fun t : ℝ ↦ freqIntegralPaper (a₁ t : ℂ) (a₂ t : ℂ) (hb : ℂ) (ω : ℂ) -
          Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi) := by
      ext t; dsimp [a₁, a₂]; push_cast; rfl
    rw [heq]
    simp only [freqIntegralPaper_def]
    exact ((((((h1c.mul (h1c.sub continuousAt_const)).div hS_cont (hS_ne q)).mul
        (hd11.sub hd12)).add
      (((h2c.mul (h2c.sub continuousAt_const)).div hS_cont (hS_ne q)).mul
        (hd21.sub hd22))).const_mul _).sub
      (continuousAt_const.div hS_cont (hS_ne q))).sub continuousAt_const
  exact hfull.continuousWithinAt

/-- The repaired frequency integral (including the `-i∞` arc term `-i ħ β ω / (2π)`) is $O(q^{-2})$
and therefore Lebesgue integrable over wavevector $q \in \mathbb{R}$ in $d = 1$. -/
theorem integrable_freqIntegral_repaired_d1 {D hb : ℝ} (hD : 0 < D) (hhb : 0 < hb)
    (ω k : ℝ) :
    Integrable fun q : ℝ ↦
      freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
          ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi) := by
  by_cases hω : ω = 0
  · subst hω
    have hcomp : ({-(k / 2), k / 2}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite _).measure_zero volume
    have hae : (fun q : ℝ ↦
        freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
            ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) ((0 : ℝ) : ℂ) -
          Complex.I * (hb : ℂ) * ((0 : ℝ) : ℂ) / (2 * Real.pi)) =ᵐ[volume] 0 := by
      filter_upwards [hcomp] with q hq
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
      let a₁ : ℂ := (D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ)
      let a₂ : ℂ := (D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)
      have ha₁ : 0 < a₁.re := by
        dsimp [a₁]
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_pos hD (sq_pos_of_ne_zero fun h ↦ hq.1 (by linarith))
      have ha₂ : 0 < a₂.re := by
        dsimp [a₂]
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
        exact mul_pos hD (sq_pos_of_ne_zero fun h ↦ hq.2 (by linarith))
      have hsum : a₁ + a₂ ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, Complex.zero_re] at hre
        linarith
      have hre_pos {u : ℂ} (hu : 0 < u.re) (m : ℕ) :
          (hb : ℂ) / (2 * Real.pi) * u + (m : ℂ) ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h
        rw [Complex.add_re, Complex.natCast_re, Complex.zero_re,
          show (hb : ℂ) / (2 * Real.pi) * u = ((hb / (2 * Real.pi) : ℝ) : ℂ) * u by
            push_cast; rfl,
          Complex.re_ofReal_mul] at hre
        linarith [mul_pos (div_pos hhb Real.two_pi_pos) hu, Nat.cast_nonneg (α := ℝ) m]
      change freqIntegralPaper a₁ a₂ (hb : ℂ) ((0 : ℝ) : ℂ) -
          Complex.I * (hb : ℂ) * ((0 : ℝ) : ℂ) / (2 * Real.pi) = 0
      rw [Complex.ofReal_zero, freqIntegralPaper_zero a₁ a₂ (hb : ℂ) hsum
        (hre_pos ha₁) (hre_pos ha₂)]
      simp only [mul_zero, zero_div, sub_self]
    exact (integrable_zero ℝ ℂ volume).congr hae.symm
  obtain ⟨C, _, hC⟩ := freqIntegralPaper_d1_bound hD hhb hω k
  have hmeas : AEStronglyMeasurable
      (fun q : ℝ ↦
        freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
          ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi)) := by
    have hcomp : ({-(k / 2), k / 2}ᶜ : Set ℝ) ∈ ae (volume : Measure ℝ) := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite _).measure_zero volume
    have hm : MeasurableSet ({-(k / 2), k / 2}ᶜ : Set ℝ) :=
      (isClosed_singleton.union isClosed_singleton).isOpen_compl.measurableSet
    have hres : (volume : Measure ℝ).restrict ({-(k / 2), k / 2}ᶜ : Set ℝ) = volume :=
      Measure.restrict_eq_self_of_ae_mem hcomp
    rw [← hres]
    exact (continuousOn_freqIntegralPaper_d1 hD hhb hω k).aestronglyMeasurable hm
  exact (integrable_inv_one_add_sq.const_mul C).mono' hmeas (ae_of_all _ hC)

/-- Without subtracting the `-i∞` arc term `-i ħ β ω / (2π)`, the printed `eq (1749–1761)`
diverges as a $d = 1$ wavevector integral (`main.tex:1749–1761`). -/
theorem not_integrable_freqIntegralPaper_d1 {D hb : ℝ} (hD : 0 < D) (hhb : 0 < hb)
    {ω : ℝ} (hω : ω ≠ 0) (k : ℝ) :
    ¬ Integrable fun q : ℝ ↦
      freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
        ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ) := by
  intro hint
  obtain ⟨C, _, hC⟩ := freqIntegralPaper_d1_bound hD hhb hω k
  let c₀ : ℝ := hb * |ω| / (2 * Real.pi)
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  have hinv_lim : Tendsto (fun q : ℝ ↦ C * (1 + q ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by norm_num)))).const_mul C
  have herr_lim : Tendsto (fun q : ℝ ↦
      freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
          ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ) -
        Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hC hinv_lim
  have hlim : Tendsto (fun q : ℝ ↦
      freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
        ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ))
      atTop (𝓝 (Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi))) := by
    simpa using herr_lim.add_const (Complex.I * (hb : ℂ) * (ω : ℂ) / (2 * Real.pi))
  have hnorm_lim : Tendsto (fun q : ℝ ↦
      ‖freqIntegralPaper ((D : ℂ) * (((q + k / 2) ^ 2 : ℝ) : ℂ))
        ((D : ℂ) * (((k / 2 - q) ^ 2 : ℝ) : ℂ)) (hb : ℂ) (ω : ℂ)‖) atTop (𝓝 c₀) := by
    have hnorm := hlim.norm
    rwa [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hhb.le, Complex.norm_real, Real.norm_eq_abs,
      show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le] at hnorm
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hnorm_lim.eventually (Ioi_mem_nhds (half_lt_self hc₀_pos)))
  have hioi : IntegrableOn (fun _ : ℝ ↦ c₀ / 2) (Ici M) :=
    hint.norm.integrableOn.mono' aestronglyMeasurable_const <| by
      filter_upwards [ae_restrict_mem measurableSet_Ici] with q (hq : M ≤ q)
      rw [Real.norm_of_nonneg (half_pos hc₀_pos).le]; exact (hM q hq).le
  rw [integrableOn_const_iff, eNorm_eq_zero] at hioi
  rcases hioi with h0 | hfin
  · linarith
  · exact (Real.volume_Ici (a := M)).not_lt hfin

/-! ### 6. Table 2 (`main.tex:1858`): Row 4 `$d=3$` label typo -/

/-- Counterexample disproof for Table 2 (`tab:cB-functions`, `main.tex:1858`): row 4 prints `$d=3$`
instead of `$d=4$`; its polynomial entries match `polyP 4 *` and differ from `polyP 3 *`. -/
theorem tab2_d4_label_erratum :
    (polyP 4 1 = 1 - X + X ^ 2 ∧
      polyP 4 3 = 1 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + X ^ 4) ∧
    polyP 3 1 ≠ 1 - X + X ^ 2 ∧
    polyP 3 3 ≠ 1 - 6 * X + 4 * X ^ 2 - 6 * X ^ 3 + X ^ 4 := by
  have ⟨_, _, h3, h4⟩ := table2_entries
  refine ⟨⟨h4.2.1, h4.2.2.2.1⟩, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) (h3.2.1.symm.trans heq)
    simp at hc; norm_num at hc
  · have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) (h3.2.2.2.1.symm.trans heq)
    simp at hc; norm_num at hc

/-! ### 7. Eq (1949): Misplaced diffusivity $D$ in denominator -/

/-- Counterexample disproof of `main.tex:1949`: the printed $(\hbar\beta\mathcal{M}/(8\pi D))^{n+1}$
with $D$ in the denominator differs from the repaired numerator factor
$(\hbar\beta D\mathcal{M}/(8\pi))^{n+1}$ required to recover `eq (290)`. -/
theorem eq1949_denominator_D_erratum {hb M : ℂ} (hhb : hb ≠ 0) (hM : M ≠ 0)
    {D : ℝ} (hDpos : 0 < D) (hD1 : D ≠ 1) (n : ℕ) :
    (hb * M / (8 * Real.pi * (D : ℂ))) ^ (n + 1) ≠
      (hb * (D : ℂ) * M / (8 * Real.pi)) ^ (n + 1) :=
  eq1949_printed_ne_repaired_real hhb hM hDpos hD1 n

/-! ### 8. Appendix A (`main.tex:2177, 2191, 2203`): Three four-point vertex typos -/

private lemma mulCoth_one_lt_mulCoth_five : Real.mulCoth 1 < Real.mulCoth 5 := by
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp1 : 0 < Real.exp 1 - Real.exp (-1) := by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hm1 : Real.mulCoth 1 < 2 := by
    rw [Real.mulCoth_of_ne_zero one_ne_zero, one_mul, Real.coth_def, Real.cosh_eq, Real.sinh_eq]
    rw [div_div_div_cancel_right₀ two_ne_zero, div_lt_iff₀ hexp1]
    have hmul := mul_lt_mul_of_pos_right hexp2 (Real.exp_pos (-1))
    rw [← Real.exp_add, show (2 : ℝ) + -1 = 1 by norm_num] at hmul
    linarith
  have hm5 : 5 < Real.mulCoth 5 := by
    rw [Real.mulCoth_of_ne_zero (by norm_num)]
    have hc := Real.one_lt_coth_of_pos (show (0 : ℝ) < 5 by norm_num)
    linarith
  linarith

private lemma sinh_real_guard (r : ℝ) : (r : ℂ) ≠ 0 → Complex.sinh ((r : ℂ) / 2) ≠ 0 := by
  intro hr
  rw [show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sinh,
    Complex.ofReal_ne_zero]
  exact Real.sinh_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mp hr) two_ne_zero)

/-- Counterexample disproof of all three Appendix A four-point vertex typos
(`main.tex:2177, 2191, 2203`):
(1) `Eaaar` (`main.tex:2177` prints `kDot q₃ q₄` instead of `kDot q₂ q₄`),
(2) `Eaaaa` (`main.tex:2191` prints `-ħ²σ₂/(48β)` instead of `-ħ²σ₂/(24β)`), and
(3) `EaarEr` (`main.tex:2203` prints an extraneous `ω₁` factor). -/
theorem appA_three_vertex_errata :
    (∃ (χ₂ σ₂ β ħ : ℂ) (q₁ q₂ q₃ q₄ : FourMomentum 3),
      q₁ + q₂ + q₃ + q₄ = 0 ∧
      vertex4 χ₂ σ₂ β ħ ![.Ea, .a, .a, .r] ![q₁, q₂, q₃, q₄] ≠
        (Complex.I * ħ ^ 2 * χ₂ / 8) * (q₂.1 : ℂ) * (q₃.1 : ℂ) * (q₄.1 : ℂ) -
          (ħ ^ 2 * σ₂ / 8) * (q₄.1 : ℂ) * ((q₂.1 : ℂ) * kDot q₃ q₄ + (q₃.1 : ℂ) * kDot q₃ q₄) +
          (ħ ^ 2 * σ₂ / 8) * (q₄.1 : ℂ) * ((q₂.1 : ℂ) + (q₃.1 : ℂ)) * kDot q₂ q₃) ∧
    (∃ (χ₂ σ₂ β ħ : ℂ) (q₁ q₂ q₃ q₄ : FourMomentum 3),
      q₁ + q₂ + q₃ + q₄ = 0 ∧
      vertex4 χ₂ σ₂ β ħ ![.Ea, .a, .a, .a] ![q₁, q₂, q₃, q₄] ≠
        -(ħ ^ 2 * σ₂ / (48 * β)) *
          ((q₂.1 : ℂ) * (kDot q₃ q₄ * freqD (ħ * β) (q₄.1 : ℂ) +
              kDot q₄ q₃ * freqD (ħ * β) (q₃.1 : ℂ)) +
            (q₃.1 : ℂ) * (kDot q₂ q₄ * freqD (ħ * β) (q₄.1 : ℂ) +
              kDot q₄ q₂ * freqD (ħ * β) (q₂.1 : ℂ)) +
            (q₄.1 : ℂ) * (kDot q₂ q₃ * freqD (ħ * β) (q₃.1 : ℂ) +
              kDot q₃ q₂ * freqD (ħ * β) (q₂.1 : ℂ)))) ∧
    (∃ (χ₂ σ₂ β ħ : ℂ) (q₁ q₂ q₃ q₄ : FourMomentum 3),
      q₁ + q₂ + q₃ + q₄ = 0 ∧
      vertex4 χ₂ σ₂ β ħ ![.Ea, .a, .r, .Er] ![q₁, q₂, q₃, q₄] ≠
        -(Complex.I * σ₂ / β) * (q₁.1 : ℂ) * kDot q₂ q₃ *
          (freqD (ħ * β) (q₂.1 : ℂ) - freqD (ħ * β) ((q₂.1 : ℂ) + (q₃.1 : ℂ)))) := by
  refine ⟨?_, ?_, ?_⟩
  · let q₁ : FourMomentum 3 := ((0 : ℝ), (-2 : ℝ) • e0Vec 3)
    let q₂ : FourMomentum 3 := ((1 : ℝ), e0Vec 3)
    let q₃ : FourMomentum 3 := ((1 : ℝ), 0)
    let q₄ : FourMomentum 3 := ((-2 : ℝ), e0Vec 3)
    have hq : q₁ + q₂ + q₃ + q₄ = 0 := by
      ext <;> simp only [q₁, q₂, q₃, q₄, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, add_zero] <;> ring
    refine ⟨0, 1, 1, 1, q₁, q₂, q₃, q₄, hq, fun h ↦ ?_⟩
    rw [vertex4_Eaaar 0 1 1 1 hq] at h
    simp only [q₂, q₃, q₄, kDot_def, inner_zero_left, inner_zero_right, inner_e0Vec_self] at h
    norm_num at h
  · let q₁ : FourMomentum 3 := ((1 : ℝ), 0)
    let q₂ : FourMomentum 3 := ((1 : ℝ), 0)
    let q₃ : FourMomentum 3 := ((-1 : ℝ), e0Vec 3)
    let q₄ : FourMomentum 3 := ((-1 : ℝ), -e0Vec 3)
    have hq : q₁ + q₂ + q₃ + q₄ = 0 := by
      ext <;> simp only [q₁, q₂, q₃, q₄, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
        PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply, add_zero] <;> ring
    refine ⟨0, 1, 1, 1, q₁, q₂, q₃, q₄, hq, fun h ↦ ?_⟩
    have hsh₂ : (1 : ℂ) * 1 * (q₂.1 : ℂ) ≠ 0 →
        Complex.sinh ((1 : ℂ) * 1 * (q₂.1 : ℂ) / 2) ≠ 0 := by
      rw [show (1 : ℂ) * 1 * (q₂.1 : ℂ) = ((1 : ℝ) : ℂ) by dsimp [q₂]; norm_num]
      exact sinh_real_guard 1
    have hsh₃ : (1 : ℂ) * 1 * (q₃.1 : ℂ) ≠ 0 →
        Complex.sinh ((1 : ℂ) * 1 * (q₃.1 : ℂ) / 2) ≠ 0 := by
      rw [show (1 : ℂ) * 1 * (q₃.1 : ℂ) = ((-1 : ℝ) : ℂ) by dsimp [q₃]; push_cast; norm_num]
      exact sinh_real_guard (-1)
    have hsh₄ : (1 : ℂ) * 1 * (q₄.1 : ℂ) ≠ 0 →
        Complex.sinh ((1 : ℂ) * 1 * (q₄.1 : ℂ) / 2) ≠ 0 := by
      rw [show (1 : ℂ) * 1 * (q₄.1 : ℂ) = ((-1 : ℝ) : ℂ) by dsimp [q₄]; push_cast; norm_num]
      exact sinh_real_guard (-1)
    rw [vertex4_Eaaaa 0 1 1 1 hq one_ne_zero hsh₂ hsh₃ hsh₄] at h
    simp only [q₂, q₃, q₄, kDot_def, inner_zero_left, inner_zero_right, inner_neg_left,
      inner_neg_right, inner_e0Vec_self] at h
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, freqD_neg, one_pow,
      one_mul, mul_one, neg_mul] at h
    have hf : freqD 1 1 ≠ 0 := by
      rw [freqD_def, show (1 : ℂ) * 1 / 2 = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
        Complex.mulCoth_ofReal, Complex.ofReal_ne_zero]
      exact (Real.mulCoth_pos _).ne'
    have h12 : ((1 / 12 : ℂ) - 1 / 24) * freqD 1 1 = 0 := by linear_combination h
    rcases mul_eq_zero.mp h12 with hnum | hfd
    · norm_num at hnum
    · exact hf hfd
  · let q₁ : FourMomentum 3 := ((0 : ℝ), (-2 : ℝ) • e0Vec 3)
    let q₂ : FourMomentum 3 := ((1 : ℝ), e0Vec 3)
    let q₃ : FourMomentum 3 := ((4 : ℝ), e0Vec 3)
    let q₄ : FourMomentum 3 := ((-5 : ℝ), 0)
    have hq : q₁ + q₂ + q₃ + q₄ = 0 := by
      ext <;> simp only [q₁, q₂, q₃, q₄, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
        PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, add_zero] <;> ring
    refine ⟨0, 1, 1, 2, q₁, q₂, q₃, q₄, hq, fun h ↦ ?_⟩
    have hsh₂ : (2 : ℂ) * 1 * (q₂.1 : ℂ) ≠ 0 →
        Complex.sinh ((2 : ℂ) * 1 * (q₂.1 : ℂ) / 2) ≠ 0 := by
      rw [show (2 : ℂ) * 1 * (q₂.1 : ℂ) = ((2 * 1 : ℝ) : ℂ) by dsimp [q₂]; push_cast; norm_num]
      exact sinh_real_guard (2 * 1)
    have hsh₂₃ : (2 : ℂ) * 1 * ((q₂.1 : ℂ) + (q₃.1 : ℂ)) ≠ 0 →
        Complex.sinh ((2 : ℂ) * 1 * ((q₂.1 : ℂ) + (q₃.1 : ℂ)) / 2) ≠ 0 := by
      rw [show (2 : ℂ) * 1 * ((q₂.1 : ℂ) + (q₃.1 : ℂ)) = ((2 * (1 + 4) : ℝ) : ℂ) by
        dsimp [q₂, q₃]; push_cast; norm_num]
      exact sinh_real_guard (2 * (1 + 4))
    rw [vertex4_EaarEr 0 1 1 2 hq one_ne_zero hsh₂ hsh₂₃] at h
    simp only [q₁, q₂, q₃, kDot_def, inner_e0Vec_self, Complex.ofReal_zero, Complex.ofReal_one,
      Complex.ofReal_ofNat, mul_zero, zero_mul, div_one, mul_one] at h
    have hf2 : freqD 2 1 = ((Real.mulCoth 1 : ℝ) : ℂ) := by
      rw [freqD_def, show (2 : ℂ) * 1 / 2 = ((1 : ℝ) : ℂ) by norm_num, Complex.mulCoth_ofReal]
    have hf23 : freqD 2 (1 + 4) = ((Real.mulCoth 5 : ℝ) : ℂ) := by
      rw [freqD_def, show (2 : ℂ) * (1 + 4) / 2 = ((5 : ℝ) : ℂ) by norm_num, Complex.mulCoth_ofReal]
    rw [hf2, hf23] at h
    have hdiff : ((Real.mulCoth 1 : ℝ) : ℂ) - ((Real.mulCoth 5 : ℝ) : ℂ) = 0 := by
      simpa [Complex.I_ne_zero] using h
    have hR : Real.mulCoth 1 = Real.mulCoth 5 := by exact_mod_cast sub_eq_zero.mp hdiff
    exact mulCoth_one_lt_mulCoth_five.ne hR

/-! ### 9. Joint Non-Vacuity of Standing Hypotheses -/

/-- Joint non-vacuity of all standing hypotheses on a non-degenerate 3D diffusion model:
`d = 3`, `χ₀ = 1`, `σ₀ = 1`, `D = 1`, `β = 1`, `ħ = 1`, `Λ = 1`, `χ₁ = 2`, `σ₁ = 1`
(`λ = -1 ≠ 0`), KMS involution `θ = timeReverseKMS 3 1`, non-degenerate momenta
`p = (1, e₀)`, `k₁ = 2 e₀`, `p₁ = (2, k₁)`, `p₂ = p - p₁` (`‖ħβω‖ = 1 < 4π`), jointly
witnessing KMS involutivity, tree FDT, nonzero tree correlators, one-loop integrand equivalence,
integrability, contour evaluation, and small-`k` coth resummation. -/
theorem paper_hypotheses_joint_nonvacuous :
    ∃ (χ₀ σ₀ χ₁ σ₁ β ħ D Λ : ℝ) (θ : KMSDiscreteOp 3) (f₀ : SmoothField 3)
      (p : FourMomentum 3) (k₁ : EuclideanSpace ℝ (Fin 3)),
      0 < χ₀ ∧ 0 < σ₀ ∧ 0 < β ∧ 0 < ħ ∧ 0 < D ∧ 0 < Λ ∧ σ₀ = D * χ₀ ∧
      σ₁ - χ₁ * D ≠ 0 ∧ θ.toFun (dt f₀) ≠ 0 ∧
      (∀ q : RAFieldPair (FormalField 3), kmsFormal θ (β : ℂ) (kmsFormal θ (β : ℂ) q) = q) ∧
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ k₁ ≠ 0 ∧ p.2 - k₁ ≠ 0 ∧
      diffusiveDenom (D : ℂ) p ≠ 0 ∧ calM (D : ℂ) (p.1 : ℂ) p.2 ≠ 0 ∧
      ‖((ħ * β : ℝ) : ℂ) * (p.1 : ℂ)‖ < 4 * Real.pi ∧
      sourceVEar (χ₀ : ℂ) (-(p.1 : ℂ)) * propRA (χ₀ : ℂ) (D : ℂ) p *
          sourceVaEr (χ₀ : ℂ) (p.1 : ℂ) + sourceVEaEr (χ₀ : ℂ) ≠ 0 ∧
      Integrable (fun ω' : ℝ ↦
        freqIntegrandD ((D : ℂ) * (‖k₁‖ ^ 2 : ℂ)) ((D : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ))
          ((ħ * β : ℝ) : ℂ) (p.1 : ℂ) (ω' : ℂ)) ∧
      (1 - 2 * ∑' m : ℕ, riemannZeta (m + 2) *
          (((ħ * β : ℝ) : ℂ) * (D : ℂ) * (-2 * Complex.I * (p.1 : ℂ) / (D : ℂ)) /
            (8 * Real.pi)) ^ (m + 2) * (polyP (3 : ℂ) (m + 1)).eval 0 =
        Complex.mulCoth (((ħ * β : ℝ) : ℂ) * (p.1 : ℂ) / 4)) := by
  let p : FourMomentum 3 := ((1 : ℝ), e0Vec 3)
  let k₁ : EuclideanSpace ℝ (Fin 3) := (2 : ℝ) • e0Vec 3
  obtain ⟨θ, f₀, hθ⟩ := timeReverseKMS_nonvacuous 3
  have hk₁ : k₁ ≠ 0 := smul_ne_zero (by norm_num) (e0Vec_ne_zero 3)
  have hk₂ : p.2 - k₁ ≠ 0 := by
    intro h
    have hnorm := congrArg norm h
    have hsub : p.2 - k₁ = -e0Vec 3 := by
      dsimp [p, k₁]; rw [two_smul]; abel
    rw [hsub, norm_neg, norm_e0Vec, norm_zero] at hnorm
    exact one_ne_zero hnorm
  have hΔ : diffusiveDenom (1 : ℂ) p ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [diffusiveDenom_def, p, ← Complex.ofReal_pow] at him
  have hM : calM (1 : ℂ) (p.1 : ℂ) p.2 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [calM_def, p, ← Complex.ofReal_pow] at him
  have hlt : ‖((1 * 1 : ℝ) : ℂ) * (p.1 : ℂ)‖ < 4 * Real.pi := by
    simp only [p, mul_one, Complex.ofReal_one, norm_one]
    linarith [Real.two_le_pi]
  have hret : sourceVEar (1 : ℂ) (-(p.1 : ℂ)) * propRA (1 : ℂ) (1 : ℂ) p *
      sourceVaEr (1 : ℂ) (p.1 : ℂ) + sourceVEaEr (1 : ℂ) ≠ 0 := by
    rw [treeRetardedNN (σ₀ := (1 : ℂ)) (by norm_num) one_ne_zero (by simp [p]) hΔ]
    exact div_ne_zero (mul_ne_zero (by simp [p, norm_e0Vec]) one_ne_zero) hΔ
  have ha₁ : 0 < ((1 : ℂ) * (‖k₁‖ ^ 2 : ℂ)).re := by
    rw [one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk₁)
  have ha₂ : 0 < ((1 : ℂ) * (‖p.2 - k₁‖ ^ 2 : ℂ)).re := by
    rw [one_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hk₂)
  have hd3 : ∀ k : ℕ, (3 : ℂ) ≠ -(2 * k : ℂ) := fun k h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith
  exact ⟨1, 1, 2, 1, 1, 1, 1, 1, θ, f₀, p, k₁, one_pos, one_pos, one_pos, one_pos, one_pos,
    one_pos, (mul_one (1 : ℝ)).symm, by norm_num, hθ, kmsFormal_involutive θ 1, by simp [p],
    e0Vec_ne_zero 3, hk₁, hk₂, hΔ, hM, hlt, hret,
    by simpa using integrable_freqIntegrandD one_pos ha₁ ha₂ p.1,
    oneLoop_zeroK_coth_bridge hd3 one_ne_zero hlt⟩

end

end Papers.arxiv_2601_22140
