module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability in the sense
   of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace
   operators", arXiv:2606.31922, https://arxiv.org/abs/2606.31922v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_31922/README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2606_31922.RealLinePositiveMass
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous

/-!
# Whole Real Line Zero-Mass Solvability and Convergence in the Sense of Sequences

This module formalizes the non-Fredholm zero-mass ($a = 0$) theory on $\mathbb{R}$ for the
fourth-order drift-bi-Laplace operator $L_{0,b} u = -u'' + u^{(4)} - b u'$ ($b \ne 0$). Because
$0$ lies in the essential spectrum of $L_{0,b}$, unique solvability in $H^4(\mathbb{R})$ for
$f \in L^2(\mathbb{R})$ with $x f \in L^1(\mathbb{R})$ holds if and only if the zero-mean
orthogonality condition $\int_{\mathbb{R}} f(x)\,dx = 0$ is satisfied, and simultaneous
$L^2(\mathbb{R})$ and weighted $L^1(\mathbb{R})$ convergence of zero-mean right-hand sides yields
convergence of the corresponding solutions in $H^4(\mathbb{R})$.

## Main declarations

- `Papers.arxiv_2606_31922.fourier_lp_ae_eq_fourierIntegral`,
  `Papers.arxiv_2606_31922.hasDerivAt_fourier_of_weighted_l1`,
  `Papers.arxiv_2606_31922.norm_fourier_sub_zero_le_weighted_l1`: agreement of $L^2$ and
  integral Fourier transforms and Fourier derivative bounds under $x f \in L^1(\mathbb{R})$.
- `Papers.arxiv_2606_31922.not_memLp_two_indicator_div_symbol_zero`,
  `Papers.arxiv_2606_31922.norm_l2_le_of_realLineOp_zero`: low-frequency
  non-square-integrability when $\widehat{f}(0) \ne 0$ and split-frequency $L^2(\mathbb{R})$
  stability.
- `Papers.arxiv_2606_31922.realLine_exists_zero_iff`,
  `Papers.arxiv_2606_31922.realLine_exists_unique_zero_iff`: necessary and sufficient zero-mean
  orthogonality criterion for solvability of $L_{0,b} u = f$ in $H^4(\mathbb{R})$.
- `Papers.arxiv_2606_31922.realLine_tendsto_of_zero`,
  `Papers.arxiv_2606_31922.realLine_tendsto_of_zero_lp1`: solvability in the sense of sequences
  on $\mathbb{R}$ when $a = 0$.
- `Papers.arxiv_2606_31922.exists_nonzero_realLine_zero_mass_seq_witness`,
  `Papers.arxiv_2606_31922.exists_unsolvable_realLine_zero_mass_witness`: concrete
  non-degenerate witnesses for sequence solvability and non-surjectivity of $L_{0,b}$.

## Source correspondence

- Source paper: Vitali Vougalter, `arXiv:2606.31922v1` (`seqdrnbif.tex`).
- Zero-mass unique solvability criterion: `seqdrnbif.tex`, Theorem 1.1(b) and
  Section 2, lines 479–516.
- Zero-mass solvability in the sense of sequences: `seqdrnbif.tex`, Theorem 1.2(b)
  and Section 2, lines 579–643.

## Formalization Notes

None. Formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_31922

open scoped BesselPotentialSpace ENNReal SchwartzMap Topology
open Filter FourierTransform MeasureTheory Set TemperedDistribution

/-! ### $L^2$ vs. Integral Fourier Transform and Differentiability -/

/-- For $f \in L^2(\mathbb{R})$ that is also integrable on $\mathbb{R}$, the $L^2$ Plancherel
Fourier transform agrees almost everywhere with the pointwise integral Fourier transform, and its
pointwise value at $0$ equals $\int_{\mathbb{R}} f(x)\,dx$. -/
theorem fourier_lp_ae_eq_fourierIntegral {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Integrable (f : ℝ → ℂ) volume) :
    (((𝓕 f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) =ᵐ[volume] 𝓕 (f : ℝ → ℂ)) ∧
      𝓕 (f : ℝ → ℂ) 0 = ∫ x : ℝ, (f : ℝ → ℂ) x := by
  refine ⟨?_, by rw [Real.fourier_real_eq]; simp⟩
  set Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  refine MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq Ff
    hf.continuous_fourier.locallyIntegrable fun φ ↦ ?_
  rw [show (Ff : 𝓢'(ℝ, ℂ)) = 𝓕 (f : 𝓢'(ℝ, ℂ)) from
    (MeasureTheory.Lp.fourier_toTemperedDistribution_eq f).symm]
  exact MeasureTheory.Lp.fourier_toTemperedDistribution_apply f hf (ae_eq_refl _) φ

/-- If $f \in L^2(\mathbb{R})$ satisfies $x f(x) \in L^1(\mathbb{R})$, then $\mathcal{F} f$ has a
continuous derivative everywhere on $\mathbb{R}$ bounded in norm by
$2\pi \int_{\mathbb{R}} \|x f(x)\|\,dx$ and satisfies the fundamental theorem of calculus from $0$
to $\xi$. -/
theorem hasDerivAt_fourier_of_weighted_l1 {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume) :
    (∀ ξ : ℝ, HasDerivAt (𝓕 (f : ℝ → ℂ)) (deriv (𝓕 (f : ℝ → ℂ)) ξ) ξ) ∧
      Continuous (deriv (𝓕 (f : ℝ → ℂ))) ∧
      (∀ ξ : ℝ, ‖deriv (𝓕 (f : ℝ → ℂ)) ξ‖ ≤
        2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖) ∧
      (∀ ξ : ℝ, 𝓕 (f : ℝ → ℂ) ξ =
        𝓕 (f : ℝ → ℂ) 0 + ∫ s in (0 : ℝ)..ξ, deriv (𝓕 (f : ℝ → ℂ)) s) := by
  have hf := (integrable_of_memLp_two_of_integrable_mul_id (Lp.memLp f) hxf).1
  have hxf_smul : Integrable (fun x : ℝ ↦ x • (f : ℝ → ℂ) x) volume := by
    simpa [Complex.real_smul] using hxf
  let g : ℝ → ℂ := fun x : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) • (f : ℝ → ℂ) x
  have hg_eq : g = fun x : ℝ ↦ (-2 * (Real.pi : ℂ) * Complex.I) * ((x : ℂ) * (f : ℝ → ℂ) x) := by
    ext x; simp [g, smul_eq_mul, mul_assoc]
  have hg_int : Integrable g volume := hg_eq ▸ hxf.const_mul (-2 * (Real.pi : ℂ) * Complex.I)
  have hderiv_eq : deriv (𝓕 (f : ℝ → ℂ)) = 𝓕 g := Real.deriv_fourier hf hxf_smul
  have hhas : ∀ ξ : ℝ, HasDerivAt (𝓕 (f : ℝ → ℂ)) (deriv (𝓕 (f : ℝ → ℂ)) ξ) ξ := fun ξ ↦
    hderiv_eq ▸ Real.hasDerivAt_fourier hf hxf_smul ξ
  have hcont : Continuous (deriv (𝓕 (f : ℝ → ℂ))) := hderiv_eq ▸ hg_int.continuous_fourier
  have hbound : ∀ ξ : ℝ, ‖deriv (𝓕 (f : ℝ → ℂ)) ξ‖ ≤
      2 * Real.pi * ∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖ := fun ξ ↦ by
    rw [hderiv_eq]
    refine (Real.norm_fourier_le_integral_norm g ξ).trans_eq ?_
    rw [← integral_const_mul]; congr 1; ext x
    rw [hg_eq, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  refine ⟨hhas, hcont, hbound, fun ξ ↦ ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hhas s)
    (hcont.intervalIntegrable (0 : ℝ) ξ), add_sub_cancel]

/-- Mean-value Fourier bound $\|\mathcal{F}f(\xi) - \mathcal{F}f(0)\| \le
2\pi \left(\int_{\mathbb{R}} \|x f(x)\|\,dx\right) |\xi|$ for $f \in L^2(\mathbb{R})$ with
$x f \in L^1(\mathbb{R})$. -/
theorem norm_fourier_sub_zero_le_weighted_l1 {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume) (ξ : ℝ) :
    ‖𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0‖ ≤
      2 * Real.pi * (∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖) * |ξ| := by
  obtain ⟨_, _, hbound, hftc⟩ := hasDerivAt_fourier_of_weighted_l1 hxf
  rw [show 𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0 = ∫ s in (0 : ℝ)..ξ, deriv (𝓕 (f : ℝ → ℂ)) s by
    rw [hftc ξ, add_sub_cancel_left]]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := ξ)
    fun s _ ↦ hbound s

/-! ### Low-Frequency Non-Square-Integrability and Split-Frequency $L^2$ Stability -/

private theorem norm_lp_le_of_ae_le {f g : Lp ℂ 2 (volume : Measure ℝ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᵐ x : ℝ, ‖f x‖ ≤ c * ‖g x‖) : ‖f‖ ≤ c * ‖g‖ := by
  let G : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp g).norm.toLp (fun x ↦ ‖g x‖)
  have hG : (G : ℝ → ℝ) =ᵐ[volume] fun x ↦ ‖g x‖ := MemLp.coeFn_toLp _
  have hle : eLpNorm f 2 volume ≤ eLpNorm (c • G : Lp ℝ 2 (volume : Measure ℝ)) 2 volume :=
    eLpNorm_mono_ae_real (Lp.aestronglyMeasurable f) (by
      filter_upwards [h, Lp.coeFn_smul c G, hG] with x hx hs hg
      rw [hs, Pi.smul_apply, smul_eq_mul, hg]; exact hx)
  have hnorm : ‖G‖ = ‖g‖ := by
    simp only [Lp.norm_def, eLpNorm_congr_ae hG, eLpNorm_norm _ (Lp.aestronglyMeasurable g)]
  calc ‖f‖ ≤ ‖c • G‖ := ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hle
    _ = c * ‖g‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hnorm]

private noncomputable def lowFreqSet : Set ℝ := Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹
private theorem measurableSet_lowFreqSet : MeasurableSet lowFreqSet := measurableSet_Icc

private theorem mem_lowFreqSet_iff (ξ : ℝ) : ξ ∈ lowFreqSet ↔ |2 * Real.pi * ξ| ≤ 1 := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [lowFreqSet, mem_Icc, abs_mul, abs_of_pos h2pi, ← le_div_iff₀' h2pi, one_div, abs_le]

private theorem volume_lowFreqSet : volume lowFreqSet = ENNReal.ofReal Real.pi⁻¹ := by
  rw [lowFreqSet, Real.volume_Icc]; congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp [hpi]; ring

private theorem norm_symbol_zero_sq_le_on_Ioo (b : ℝ) {ξ : ℝ}
    (hξ : ξ ∈ Ioo (0 : ℝ) (2 * Real.pi)⁻¹) :
    ‖symbol 0 b (2 * Real.pi * ξ)‖ ^ 2 ≤ (4 + b ^ 2) * (2 * Real.pi) ^ 2 * ξ ^ 2 := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  set p : ℝ := 2 * Real.pi * ξ
  have hp_pos : 0 < p := mul_pos h2pi hξ.1
  have hp_lt : p < 1 := (mul_lt_mul_of_pos_left hξ.2 h2pi).trans_eq (mul_inv_cancel₀ h2pi.ne')
  have hp_fac : p ^ 2 * (1 + p ^ 2) ^ 2 ≤ 4 := by
    have hp2 : p ^ 2 ≤ 1 := by nlinarith
    have h1p : (1 + p ^ 2) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg p]
  rw [Complex.sq_norm, normSq_symbol_zero]
  calc p ^ 2 * (p ^ 2 * (1 + p ^ 2) ^ 2 + b ^ 2)
      ≤ p ^ 2 * (4 + b ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg p)
    _ = (4 + b ^ 2) * (2 * Real.pi) ^ 2 * ξ ^ 2 := by simp only [p]; ring

/-- Low-frequency non-square-integrability: for $b \ne 0$ and any non-zero constant
$c \in \mathbb{C}$, the truncated multiplier
$\xi \mapsto \mathbf{1}_{\{|\xi| \le (2\pi)^{-1}\}}(\xi)\, c / \lambda_{0,b}(2\pi \xi)$ does not
belong to $L^2(\mathbb{R})$. -/
theorem not_memLp_two_indicator_div_symbol_zero {b : ℝ} (hb : b ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    ¬ MemLp (Set.indicator (Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹)
      (fun ξ : ℝ ↦ c / symbol 0 b (2 * Real.pi * ξ))) 2 (volume : Measure ℝ) := by
  intro hmem
  let J : Set ℝ := Ioo (0 : ℝ) (2 * Real.pi)⁻¹
  have h2pi_inv : 0 < (2 * Real.pi)⁻¹ := inv_pos.mpr Real.two_pi_pos
  have hJ_sub : J ⊆ Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹ := fun ξ hξ ↦
    ⟨(neg_nonpos.mpr h2pi_inv.le).trans hξ.1.le, hξ.2.le⟩
  have hsq_J : IntegrableOn
      (fun ξ : ℝ ↦ ‖Set.indicator (Icc (-(2 * Real.pi)⁻¹) (2 * Real.pi)⁻¹)
        (fun ξ : ℝ ↦ c / symbol 0 b (2 * Real.pi * ξ)) ξ‖ ^ 2) J volume := by
    simpa [IntegrableOn] using (hmem.restrict J).integrable_norm_pow (by norm_num)
  let κ : ℝ := ‖c‖ ^ 2 / ((4 + b ^ 2) * (2 * Real.pi) ^ 2)
  have hκ_pos : 0 < κ := div_pos (pow_pos (norm_pos_iff.mpr hc) 2) (by positivity)
  have hrpow_cont : ContinuousOn (fun ξ : ℝ ↦ ξ ^ (-2 : ℝ)) J :=
    ContinuousOn.rpow_const continuousOn_id fun ξ hξ ↦ Or.inl hξ.1.ne'
  have hrpow_int : IntegrableOn (fun ξ : ℝ ↦ ξ ^ (-2 : ℝ)) J volume := by
    refine (hsq_J.const_mul κ⁻¹).mono' (hrpow_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ξ hξ
    have hsym_pos : 0 < ‖symbol 0 b (2 * Real.pi * ξ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr
      (symbol_ne_zero hb (Or.inr (mul_ne_zero Real.two_pi_pos.ne' hξ.1.ne')))) 2
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hξ.1.le _), Real.rpow_neg hξ.1.le, Real.rpow_two,
      indicator_of_mem (hJ_sub hξ), norm_div, div_pow]
    have h1 : κ * (ξ ^ 2)⁻¹ ≤ ‖c‖ ^ 2 / ‖symbol 0 b (2 * Real.pi * ξ)‖ ^ 2 := by
      rw [show κ * (ξ ^ 2)⁻¹ = ‖c‖ ^ 2 / ((4 + b ^ 2) * (2 * Real.pi) ^ 2 * ξ ^ 2) by
        simp only [κ, div_eq_mul_inv, mul_inv, mul_assoc]]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hsym_pos (norm_symbol_zero_sq_le_on_Ioo b hξ)
    calc (ξ ^ 2)⁻¹ = κ⁻¹ * (κ * (ξ ^ 2)⁻¹) := by field_simp [hκ_pos.ne']
      _ ≤ κ⁻¹ * (‖c‖ ^ 2 / ‖symbol 0 b (2 * Real.pi * ξ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hκ_pos.le)
  linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff h2pi_inv).mp hrpow_int]

private theorem memLp_two_lowFreq_rem {b : ℝ} (hb : b ≠ 0) {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume) :
    let rem : ℝ → ℂ := lowFreqSet.indicator fun ξ ↦
      (𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0) / symbol 0 b (2 * Real.pi * ξ)
    MemLp rem 2 (volume : Measure ℝ) ∧
      ∀ᵐ ξ : ℝ, ‖rem ξ‖ ≤
        (|b|⁻¹ * ∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖) *
          ‖lowFreqSet.indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ‖ := by
  intro rem
  have hf : Integrable (f : ℝ → ℂ) volume :=
    (integrable_of_memLp_two_of_integrable_mul_id (Lp.memLp f) hxf).1
  have hcont_num : Continuous (fun ξ : ℝ ↦ 𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0) :=
    hf.continuous_fourier.sub continuous_const
  have hcont_den : Continuous (fun ξ : ℝ ↦ symbol 0 b (2 * Real.pi * ξ)) :=
    (hasTemperateGrowth_realLineSymbol 0 b).1.continuous
  have hmeas_rem : AEStronglyMeasurable rem volume := by
    have heq : rem = lowFreqSet.indicator fun ξ ↦
        (𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0) * (symbol 0 b (2 * Real.pi * ξ))⁻¹ := by
      ext ξ; simp [rem, div_eq_mul_inv]
    rw [heq]
    exact ((hcont_num.aestronglyMeasurable : AEStronglyMeasurable _ volume).mul
      (hcont_den.aestronglyMeasurable : AEStronglyMeasurable _ volume).inv₀).indicator
      measurableSet_lowFreqSet
  have hvol_ne_top : volume lowFreqSet ≠ ⊤ := volume_lowFreqSet ▸ ENNReal.ofReal_ne_top
  have hind_mem : MemLp (lowFreqSet.indicator fun _ : ℝ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_lowFreqSet.nullMeasurableSet (1 : ℂ)
      (Or.inr hvol_ne_top)
  set C : ℝ := |b|⁻¹ * ∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖
  have hae_ne : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by rw [ae_iff]; simp
  have hae_bound : ∀ᵐ ξ : ℝ, ‖rem ξ‖ ≤ C * ‖lowFreqSet.indicator (fun _ : ℝ ↦ (1 : ℂ)) ξ‖ := by
    filter_upwards [hae_ne] with ξ hξ
    by_cases hmem : ξ ∈ lowFreqSet
    · simp only [rem, indicator_of_mem hmem, norm_one, mul_one, norm_div]
      have hp_pos : 0 < |2 * Real.pi * ξ| := abs_pos.mpr (mul_ne_zero Real.two_pi_pos.ne' hξ)
      have hb_pos : 0 < |b| := abs_pos.mpr hb
      have hnum : ‖𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0‖ ≤
          (∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖) * |2 * Real.pi * ξ| := by
        calc ‖𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0‖
            ≤ 2 * Real.pi * (∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖) * |ξ| :=
              norm_fourier_sub_zero_le_weighted_l1 hxf ξ
          _ = (∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖) * |2 * Real.pi * ξ| := by
              rw [abs_mul, abs_of_pos Real.two_pi_pos]; ring
      calc ‖𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0‖ / ‖symbol 0 b (2 * Real.pi * ξ)‖
          ≤ ((∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖) * |2 * Real.pi * ξ|) /
              (|b| * |2 * Real.pi * ξ|) :=
            div_le_div₀ (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hp_pos.le)
              hnum (mul_pos hb_pos hp_pos) (norm_symbol_zero_ge_mul_abs b (2 * Real.pi * ξ))
        _ = C := by simp only [C]; field_simp [hb_pos.ne', hp_pos.ne']
    · simp [rem, indicator_of_notMem hmem]
  exact ⟨(hind_mem.norm.const_mul C).mono' hmeas_rem hae_bound, hae_bound⟩

private theorem memLp_two_highFreq_inv_mul {b : ℝ} (hb : b ≠ 0)
    (Ff : Lp ℂ 2 (volume : Measure ℝ)) :
    let w_high : ℝ → ℂ := lowFreqSetᶜ.indicator fun ξ ↦
      (symbol 0 b (2 * Real.pi * ξ))⁻¹ * Ff ξ
    MemLp w_high 2 (volume : Measure ℝ) ∧ ∀ ξ : ℝ, ‖w_high ξ‖ ≤ |b|⁻¹ * ‖Ff ξ‖ := by
  intro w_high
  have hinv_cont_on : ContinuousOn (fun ξ : ℝ ↦ (symbol 0 b (2 * Real.pi * ξ))⁻¹) lowFreqSetᶜ :=
    ContinuousOn.inv₀ (hasTemperateGrowth_realLineSymbol 0 b).1.continuous.continuousOn fun ξ hξ ↦
      symbol_ne_zero hb (Or.inr fun hp0 ↦ hξ ((mem_lowFreqSet_iff ξ).mpr (by simp [hp0])))
  have hw_meas : AEStronglyMeasurable w_high volume := by
    have heq : w_high = fun ξ ↦
        (lowFreqSetᶜ.indicator fun ξ : ℝ ↦ (symbol 0 b (2 * Real.pi * ξ))⁻¹) ξ * Ff ξ := by
      ext ξ; by_cases hm : ξ ∈ lowFreqSetᶜ <;>
        simp [w_high, indicator_of_mem, indicator_of_notMem, hm]
    rw [heq]
    exact ((aestronglyMeasurable_indicator_iff measurableSet_lowFreqSet.compl).mpr
      (hinv_cont_on.aestronglyMeasurable measurableSet_lowFreqSet.compl)).mul
      (Lp.aestronglyMeasurable Ff)
  have hbound : ∀ ξ : ℝ, ‖w_high ξ‖ ≤ |b|⁻¹ * ‖Ff ξ‖ := fun ξ ↦ by
    by_cases hm : ξ ∈ lowFreqSetᶜ
    · have hp1 : 1 ≤ |2 * Real.pi * ξ| := le_of_lt (not_le.mp ((mem_lowFreqSet_iff ξ).not.mp hm))
      rw [show w_high ξ = (symbol 0 b (2 * Real.pi * ξ))⁻¹ * Ff ξ from indicator_of_mem hm _,
        norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_inv_symbol_zero_le_of_one_le hb hp1) (norm_nonneg _)
    · simp only [w_high, indicator_of_notMem hm, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr (abs_nonneg b)) (norm_nonneg _)
  exact ⟨((Lp.memLp Ff).norm.const_mul |b|⁻¹).mono' hw_meas (Filter.Eventually.of_forall hbound),
    hbound⟩

/-- Zero-mass split-frequency $L^2(\mathbb{R})$ stability bound: if $b \ne 0$,
$u \in H^4(\mathbb{R})$ solves $L_{0,b} u = f$ with $x f \in L^1(\mathbb{R})$ and
$\int_{\mathbb{R}} f(x)\,dx = 0$, then
$\|u\|_{L^2(\mathbb{R})} \le |b|^{-1}\|f\|_{L^2(\mathbb{R})} +
(\sqrt{\pi}|b|)^{-1}\int_{\mathbb{R}} \|x f(x)\|\,dx$. -/
theorem norm_l2_le_of_realLineOp_zero {b : ℝ} (hb : b ≠ 0) {u : H^{4}(ℝ)}
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hu : realLineOp 0 b u = f)
    (hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume)
    (horth : ∫ x : ℝ, (f : ℝ → ℂ) x = 0) :
    ‖realH4ToL2 u‖ ≤ |b|⁻¹ * ‖f‖ +
      (Real.sqrt Real.pi * |b|)⁻¹ * ∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖ := by
  obtain ⟨hFf_ae, hFf0⟩ := fourier_lp_ae_eq_fourierIntegral
    (integrable_of_memLp_two_of_integrable_mul_id (Lp.memLp f) hxf).1
  have hFf0_zero : 𝓕 (f : ℝ → ℂ) 0 = 0 := hFf0.trans horth
  set Fu : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (realH4ToL2 u)
  set Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
  have hop_ae : ∀ᵐ ξ : ℝ, symbol 0 b (2 * Real.pi * ξ) * Fu ξ = Ff ξ := by
    filter_upwards [fourier_realLineOp_ae 0 b u] with ξ hξ; simpa [Fu, Ff, hu] using hξ.symm
  have hind_mem : MemLp (lowFreqSet.indicator fun _ : ℝ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_lowFreqSet.nullMeasurableSet (1 : ℂ)
      (Or.inr (volume_lowFreqSet ▸ ENNReal.ofReal_ne_top))
  let indLp : Lp ℂ 2 (volume : Measure ℝ) := hind_mem.toLp _
  have hind_norm : ‖indLp‖ = (Real.sqrt Real.pi)⁻¹ := by
    rw [Lp.norm_toLp, eLpNorm_indicator_const measurableSet_lowFreqSet.nullMeasurableSet
      (by norm_num) (by norm_num), volume_lowFreqSet]
    have hpi_inv : 0 < Real.pi⁻¹ := inv_pos.mpr Real.pi_pos
    simp only [eNorm_one, one_mul, ENNReal.toReal_ofNat]
    rw [ENNReal.ofReal_rpow_of_pos hpi_inv, ENNReal.toReal_ofReal (Real.rpow_nonneg hpi_inv.le _),
      ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  obtain ⟨hrem_mem, hrem_bound⟩ := memLp_two_lowFreq_rem hb hxf
  obtain ⟨hw_high_mem, hw_high_le⟩ := memLp_two_highFreq_inv_mul hb Ff
  let lowLp : Lp ℂ 2 (volume : Measure ℝ) := hrem_mem.toLp _
  let highLp : Lp ℂ 2 (volume : Measure ℝ) := hw_high_mem.toLp _
  have hae_ne : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by rw [ae_iff]; simp
  have hsplit : Fu = lowLp + highLp := by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_add lowLp highLp, MemLp.coeFn_toLp hrem_mem,
      MemLp.coeFn_toLp hw_high_mem, hop_ae, hFf_ae, hae_ne] with ξ hadd hlow hhigh hop hFf hξ
    have hsym_ne := symbol_ne_zero (a := 0) hb (Or.inr (mul_ne_zero Real.two_pi_pos.ne' hξ))
    rw [hadd, Pi.add_apply, hlow, hhigh]
    by_cases hm : ξ ∈ lowFreqSet
    · have hm_compl : ξ ∉ lowFreqSetᶜ := not_not_intro hm
      simp only [indicator_of_mem hm, indicator_of_notMem hm_compl, add_zero, hFf0_zero, sub_zero]
      rw [eq_div_iff hsym_ne, mul_comm, hop, hFf]
    · simp only [indicator_of_notMem hm, indicator_of_mem (mem_compl hm), zero_add]
      rw [← hop, ← mul_assoc, inv_mul_cancel₀ hsym_ne, one_mul]
  set C : ℝ := |b|⁻¹ * ∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖
  have hlow_norm : ‖lowLp‖ ≤
      (Real.sqrt Real.pi * |b|)⁻¹ * ∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖ := by
    have hle : ‖lowLp‖ ≤ C * ‖indLp‖ := norm_lp_le_of_ae_le
      (mul_nonneg (inv_nonneg.mpr (abs_nonneg b)) (integral_nonneg fun _ ↦ norm_nonneg _)) (by
        filter_upwards [MemLp.coeFn_toLp hrem_mem, MemLp.coeFn_toLp hind_mem, hrem_bound] with
          ξ hlow hind hrb
        rw [hlow, hind]; exact hrb)
    calc ‖lowLp‖ ≤ C * ‖indLp‖ := hle
      _ = (Real.sqrt Real.pi * |b|)⁻¹ * ∫ x : ℝ, ‖(x : ℂ) * (f : ℝ → ℂ) x‖ := by
          rw [hind_norm]; simp only [C, mul_inv_rev]; ring
  have hhigh_norm : ‖highLp‖ ≤ |b|⁻¹ * ‖f‖ := by
    rw [← MeasureTheory.Lp.norm_fourier_eq f]
    exact norm_lp_le_of_ae_le (inv_nonneg.mpr (abs_nonneg b)) (by
      filter_upwards [MemLp.coeFn_toLp hw_high_mem] with ξ hhigh; rw [hhigh]; exact hw_high_le ξ)
  rw [← MeasureTheory.Lp.norm_fourier_eq (realH4ToL2 u), show 𝓕 (realH4ToL2 u) = Fu from rfl,
    hsplit]
  linarith [norm_add_le lowLp highLp]

/-! ### Main Zero-Mass Solvability and Sequence Convergence Theorems -/

/-- Zero-mass solvability criterion on $\mathbb{R}$: for $b \ne 0$ and $f \in L^2(\mathbb{R})$
with $x f(x) \in L^1(\mathbb{R})$, the equation $L_{0,b} u = f$ admits a solution
$u \in H^4(\mathbb{R})$ if and only if $\int_{\mathbb{R}} f(x)\,dx = 0$. -/
theorem realLine_exists_zero_iff {b : ℝ} (hb : b ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume) :
    (∃ u : H^{4}(ℝ), realLineOp 0 b u = f) ↔ ∫ x : ℝ, (f : ℝ → ℂ) x = 0 := by
  obtain ⟨hFf_ae, hFf0⟩ := fourier_lp_ae_eq_fourierIntegral
    (integrable_of_memLp_two_of_integrable_mul_id (Lp.memLp f) hxf).1
  obtain ⟨hrem_mem, _⟩ := memLp_two_lowFreq_rem hb hxf
  have hae_ne : ∀ᵐ ξ : ℝ, ξ ≠ 0 := by rw [ae_iff]; simp
  constructor
  · rintro ⟨u, hu⟩
    set Fu : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (realH4ToL2 u)
    let w_low : ℝ → ℂ := lowFreqSet.indicator fun ξ ↦
      𝓕 (f : ℝ → ℂ) ξ / symbol 0 b (2 * Real.pi * ξ)
    have hw_low_ae : lowFreqSet.indicator (Fu : ℝ → ℂ) =ᵐ[volume] w_low := by
      filter_upwards [fourier_realLineOp_ae 0 b u, hFf_ae, hae_ne] with ξ hop hFf hξ
      by_cases hm : ξ ∈ lowFreqSet
      · have hsym_ne := symbol_ne_zero (a := 0) hb (Or.inr (mul_ne_zero Real.two_pi_pos.ne' hξ))
        simp only [w_low, indicator_of_mem hm]; rw [eq_div_iff hsym_ne, mul_comm, ← hop, hu, hFf]
      · simp [w_low, indicator_of_notMem hm]
    have hw_low_mem : MemLp w_low 2 volume :=
      ((Lp.memLp Fu).indicator measurableSet_lowFreqSet.nullMeasurableSet).ae_eq hw_low_ae
    let w_zero : ℝ → ℂ := lowFreqSet.indicator fun ξ ↦
      𝓕 (f : ℝ → ℂ) 0 / symbol 0 b (2 * Real.pi * ξ)
    have hw_zero_eq : w_zero = w_low - lowFreqSet.indicator fun ξ ↦
        (𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0) / symbol 0 b (2 * Real.pi * ξ) := by
      ext ξ; by_cases hm : ξ ∈ lowFreqSet
      · simp only [w_zero, w_low, Pi.sub_apply, indicator_of_mem hm]; ring
      · simp [w_zero, w_low, indicator_of_notMem hm]
    by_contra hne
    refine not_memLp_two_indicator_div_symbol_zero hb (fun h0 ↦ hne (hFf0.symm.trans h0)) ?_
    rw [← lowFreqSet]; change MemLp w_zero 2 volume
    rw [hw_zero_eq]; exact hw_low_mem.sub hrem_mem
  · intro horth
    have hFf0_zero : 𝓕 (f : ℝ → ℂ) 0 = 0 := hFf0.trans horth
    set Ff : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 f
    obtain ⟨hw_high_mem, _⟩ := memLp_two_highFreq_inv_mul hb Ff
    let w_low : ℝ → ℂ := lowFreqSet.indicator fun ξ ↦
      (𝓕 (f : ℝ → ℂ) ξ - 𝓕 (f : ℝ → ℂ) 0) / symbol 0 b (2 * Real.pi * ξ)
    let w_high : ℝ → ℂ := lowFreqSetᶜ.indicator fun ξ ↦ (symbol 0 b (2 * Real.pi * ξ))⁻¹ * Ff ξ
    let w : Lp ℂ 2 (volume : Measure ℝ) := (hrem_mem.add hw_high_mem).toLp (w_low + w_high)
    obtain ⟨u, _, hu⟩ := exists_h4_of_fourier_mul_eq (a := 0) (b := b) (f := f) (w := w) (by
      filter_upwards [MemLp.coeFn_toLp (hrem_mem.add hw_high_mem), hFf_ae, hae_ne] with
        ξ hw hFf hξ
      have hsym_ne := symbol_ne_zero (a := 0) hb (Or.inr (mul_ne_zero Real.two_pi_pos.ne' hξ))
      change symbol 0 b (2 * Real.pi * ξ) * (w : ℝ → ℂ) ξ = Ff ξ
      rw [hw, Pi.add_apply]
      change symbol 0 b (2 * Real.pi * ξ) * (w_low ξ + w_high ξ) = Ff ξ
      by_cases hm : ξ ∈ lowFreqSet
      · rw [show w_low ξ = 𝓕 (f : ℝ → ℂ) ξ / symbol 0 b (2 * Real.pi * ξ) by
            simp [w_low, indicator_of_mem hm, hFf0_zero],
          show w_high ξ = 0 from indicator_of_notMem (not_not_intro hm) _, add_zero,
          mul_div_cancel₀ _ hsym_ne, hFf]
      · rw [show w_low ξ = 0 from indicator_of_notMem hm _,
          show w_high ξ = (symbol 0 b (2 * Real.pi * ξ))⁻¹ * Ff ξ from
            indicator_of_mem (mem_compl hm) _,
          zero_add, ← mul_assoc, mul_inv_cancel₀ hsym_ne, one_mul])
    exact ⟨u, hu⟩

/-- Necessary and sufficient zero-mean orthogonality criterion for unique solvability of
$L_{0,b} u = f$ in $H^4(\mathbb{R})$ when $b \ne 0$ and $x f(x) \in L^1(\mathbb{R})$. -/
theorem realLine_exists_unique_zero_iff {b : ℝ} (hb : b ≠ 0) (f : Lp ℂ 2 (volume : Measure ℝ))
    (hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume) :
    (∃! u : H^{4}(ℝ), realLineOp 0 b u = f) ↔ ∫ x : ℝ, (f : ℝ → ℂ) x = 0 := by
  rw [← realLine_exists_zero_iff hb f hxf]
  exact ⟨fun ⟨u, hu, _⟩ ↦ ⟨u, hu⟩,
    fun ⟨u, hu⟩ ↦ ⟨u, hu, fun v hv ↦ realLineOp_injective hb (hv.trans hu.symm)⟩⟩

/-- Solvability in the sense of sequences on $\mathbb{R}$ when $a = 0$ and $b \ne 0$: if
$f_m \to f$ in $L^2(\mathbb{R})$, $x f_m \in L^1(\mathbb{R})$ converges to $x f$ in extended
$L^1(\mathbb{R})$ seminorm, and $\int_{\mathbb{R}} f_m(x)\,dx = 0$ for every $m$, then
$x f \in L^1(\mathbb{R})$, $\int_{\mathbb{R}} f(x)\,dx = 0$, and the unique solutions
$u_m, u \in H^4(\mathbb{R})$ satisfy $u_m \to u$ in $H^4(\mathbb{R})$. -/
theorem realLine_tendsto_of_zero {b : ℝ} (hb : b ≠ 0)
    {f : Lp ℂ 2 (volume : Measure ℝ)} {f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Tendsto f_m atTop (𝓝 f))
    (hxf_m : ∀ m : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x) volume)
    (hxf_tendsto : Tendsto (fun m : ℕ ↦
      eLpNorm (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x) 1 volume)
      atTop (𝓝 0))
    (horth : ∀ m : ℕ, ∫ x : ℝ, (f_m m : ℝ → ℂ) x = 0) :
    Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume ∧
      ∃ (u : H^{4}(ℝ)) (u_m : ℕ → H^{4}(ℝ)),
        (∫ x : ℝ, (f : ℝ → ℂ) x = 0) ∧
        (realLineOp 0 b u = f ∧ ∀ v : H^{4}(ℝ), realLineOp 0 b v = f → v = u) ∧
        (∀ m : ℕ, realLineOp 0 b (u_m m) = f_m m ∧
          ∀ v : H^{4}(ℝ), realLineOp 0 b v = f_m m → v = u_m m) ∧
        Tendsto u_m atTop (𝓝 u) ∧ Tendsto (fun m ↦ realH4PaperNorm (u_m m - u)) atTop (𝓝 0) := by
  obtain ⟨hxf, hxf_int_tendsto⟩ := integrable_mul_id_of_eLpNorm_tendsto hxf_m hxf_tendsto
  have hxf_sub_tendsto : Tendsto
      (fun m : ℕ ↦ ∫ x : ℝ, ‖(x : ℂ) * ((f_m m : ℝ → ℂ) x - (f : ℝ → ℂ) x)‖) atTop (𝓝 0) :=
    hxf_int_tendsto.congr fun m ↦ by congr 1; ext x; rw [mul_sub]
  have hf_orth : ∫ x : ℝ, (f : ℝ → ℂ) x = 0 :=
    integral_eq_zero_of_tendsto_L2_weighted_L1 hf hxf hxf_m hxf_sub_tendsto horth
  obtain ⟨u, hu, hu_uniq⟩ := (realLine_exists_unique_zero_iff hb f hxf).mpr hf_orth
  choose u_m hum hum_uniq using fun m ↦
    (realLine_exists_unique_zero_iff hb (f_m m) (hxf_m m)).mpr (horth m)
  have hf_int := (integrable_of_memLp_two_of_integrable_mul_id (Lp.memLp f) hxf).1
  have hl2 : Tendsto (fun m ↦ realH4ToL2 (u_m m)) atTop (𝓝 (realH4ToL2 u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun m : ℕ ↦ |b|⁻¹ * ‖f_m m - f‖ + (Real.sqrt Real.pi * |b|)⁻¹ *
        ∫ x : ℝ, ‖(x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x‖)
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
    · have hfm_int :=
        (integrable_of_memLp_two_of_integrable_mul_id (Lp.memLp (f_m m)) (hxf_m m)).1
      have hsub_ae := Lp.coeFn_sub (f_m m) f
      have hxd_m : Integrable (fun x : ℝ ↦ (x : ℂ) * ((f_m m - f : Lp ℂ 2 _) : ℝ → ℂ) x)
          volume := ((hxf_m m).sub hxf).congr (by
        filter_upwards [hsub_ae] with x hx; simp only [Pi.sub_apply, hx, mul_sub])
      have hd_orth : ∫ x : ℝ, ((f_m m - f : Lp ℂ 2 _) : ℝ → ℂ) x = 0 := by
        rw [integral_congr_ae hsub_ae]; simp only [Pi.sub_apply]
        rw [integral_sub hfm_int hf_int, horth m, hf_orth, sub_self]
      have hint_eq : ∫ x : ℝ, ‖(x : ℂ) * ((f_m m - f : Lp ℂ 2 _) : ℝ → ℂ) x‖ =
          ∫ x : ℝ, ‖(x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x‖ :=
        integral_congr_ae (by
          filter_upwards [hsub_ae] with x hx; simp only [Pi.sub_apply, hx, mul_sub])
      rw [← map_sub, ← hint_eq]
      exact norm_l2_le_of_realLineOp_zero hb (by rw [map_sub, hum m, hu]) hxd_m hd_orth
    · have h1 : Tendsto (fun m : ℕ ↦ |b|⁻¹ * ‖f_m m - f‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul |b|⁻¹
      have h2 : Tendsto (fun m : ℕ ↦ (Real.sqrt Real.pi * |b|)⁻¹ *
          ∫ x : ℝ, ‖(x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x‖) atTop (𝓝 0) := by
        simpa using hxf_int_tendsto.const_mul (Real.sqrt Real.pi * |b|)⁻¹
      simpa using h1.add h2
  obtain ⟨htend, hp⟩ := tendsto_h4_of_tendsto_l2_of_realLineOp hu hum hf hl2
  exact ⟨hxf, u, u_m, hf_orth, ⟨hu, hu_uniq⟩, fun m ↦ ⟨hum m, hum_uniq m⟩, htend, hp⟩

/-- Solvability in the sense of sequences on $\mathbb{R}$ when $a = 0$ and $b \ne 0$, formulated
with weighted $L^1(\mathbb{R})$ convergence in the Banach space `Lp ℂ 1 volume`. -/
theorem realLine_tendsto_of_zero_lp1 {b : ℝ} (hb : b ≠ 0)
    {f : Lp ℂ 2 (volume : Measure ℝ)} {f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ)}
    (hf : Tendsto f_m atTop (𝓝 f))
    (hxf : MemLp (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) 1 (volume : Measure ℝ))
    (hxf_m : ∀ m : ℕ, MemLp (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x) 1 (volume : Measure ℝ))
    (hxf_lp1 : Tendsto
      (fun m : ℕ ↦ (hxf_m m).toLp (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x))
      atTop (𝓝 (hxf.toLp (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x))))
    (horth : ∀ m : ℕ, ∫ x : ℝ, (f_m m : ℝ → ℂ) x = 0) :
    ∃ (u : H^{4}(ℝ)) (u_m : ℕ → H^{4}(ℝ)), (∫ x : ℝ, (f : ℝ → ℂ) x = 0) ∧
      (realLineOp 0 b u = f ∧ ∀ v : H^{4}(ℝ), realLineOp 0 b v = f → v = u) ∧
      (∀ m : ℕ, realLineOp 0 b (u_m m) = f_m m ∧
        ∀ v : H^{4}(ℝ), realLineOp 0 b v = f_m m → v = u_m m) ∧
      Tendsto u_m atTop (𝓝 u) ∧ Tendsto (fun m ↦ realH4PaperNorm (u_m m - u)) atTop (𝓝 0) := by
  have heLp_tendsto : Tendsto (fun m : ℕ ↦
      eLpNorm (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x) 1 volume)
      atTop (𝓝 0) := by
    have hcomp : Tendsto (fun m : ℕ ↦
        ‖(hxf_m m).toLp (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x) -
          hxf.toLp (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x)‖ₑ) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hxf_lp1)
    refine hcomp.congr fun m ↦ ?_
    rw [← ofReal_norm, ← MemLp.toLp_sub (hxf_m m) hxf, Lp.norm_toLp]
    exact ENNReal.ofReal_toReal (((hxf_m m).sub hxf).eLpNorm_ne_top)
  obtain ⟨_, u, u_m, hrest⟩ := realLine_tendsto_of_zero hb hf
    (fun m ↦ memLp_one_iff_integrable.mp (hxf_m m)) heLp_tendsto horth
  exact ⟨u, u_m, hrest⟩

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

private theorem memLp_and_weighted_l1_indicator_Icc {a b : ℝ} (hab : a ≤ b) :
    MemLp ((Icc a b).indicator fun _ : ℝ ↦ (1 : ℂ)) 2 (volume : Measure ℝ) ∧
      Integrable ((Icc a b).indicator fun _ : ℝ ↦ (1 : ℂ)) (volume : Measure ℝ) ∧
      Integrable (fun x : ℝ ↦ (x : ℂ) * (Icc a b).indicator (fun _ : ℝ ↦ (1 : ℂ)) x) volume ∧
      ∫ x : ℝ, (Icc a b).indicator (fun _ : ℝ ↦ (1 : ℂ)) x = ((b - a : ℝ) : ℂ) := by
  have hvol : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hm2 := memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℂ) (Or.inr hvol)
  have hint1 := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_Icc.nullMeasurableSet (1 : ℂ) (Or.inr hvol))
  have hdom := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_Icc.nullMeasurableSet (max |a| |b|) (Or.inr hvol))
  refine ⟨hm2, hint1, ?_, ?_⟩
  · refine hdom.mono' (Complex.continuous_ofReal.aestronglyMeasurable.mul
      hm2.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc a b
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
    · simp [indicator_of_notMem hx]
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), Complex.real_smul, mul_one]

/-- Concrete non-degenerate zero-mass sequence witness: for every $b \ne 0$, there exist a
non-zero $f \in L^2(\mathbb{R})$ and a non-stationary sequence $f_m \to f$ in $L^2(\mathbb{R})$
satisfying all weighted $L^1(\mathbb{R})$ and zero-mean hypotheses simultaneously, with non-zero
limit solution $u \in H^4(\mathbb{R})$. -/
theorem exists_nonzero_realLine_zero_mass_seq_witness {b : ℝ} (hb : b ≠ 0) :
    ∃ (f : Lp ℂ 2 (volume : Measure ℝ)) (f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ))
      (u : H^{4}(ℝ)) (u_m : ℕ → H^{4}(ℝ)),
      f ≠ 0 ∧ u ≠ 0 ∧ (∀ m : ℕ, f_m m ≠ f) ∧ Tendsto f_m atTop (𝓝 f) ∧
      (∀ m : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x) volume) ∧
      Tendsto (fun m : ℕ ↦
        eLpNorm (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x) 1 volume)
        atTop (𝓝 0) ∧
      (∀ m : ℕ, ∫ x : ℝ, (f_m m : ℝ → ℂ) x = 0) ∧ (∫ x : ℝ, (f : ℝ → ℂ) x = 0) ∧
      realLineOp 0 b u = f ∧ (∀ m : ℕ, realLineOp 0 b (u_m m) = f_m m) ∧
      Tendsto u_m atTop (𝓝 u) ∧ Tendsto (fun m ↦ realH4PaperNorm (u_m m - u)) atTop (𝓝 0) := by
  obtain ⟨hm₁, hint₁, hxf₁, hval₁⟩ :=
    memLp_and_weighted_l1_indicator_Icc (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨hm₂, hint₂, hxf₂, hval₂⟩ :=
    memLp_and_weighted_l1_indicator_Icc (by norm_num : (-2 : ℝ) ≤ -1)
  let f_fn : ℝ → ℂ := (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ)) -
    (Icc (-2 : ℝ) (-1)).indicator (fun _ ↦ (1 : ℂ))
  let f : Lp ℂ 2 (volume : Measure ℝ) := (hm₁.sub hm₂).toLp f_fn
  have hf_ae : (f : ℝ → ℂ) =ᵐ[volume] f_fn := MemLp.coeFn_toLp (hm₁.sub hm₂)
  have hf_orth : ∫ x : ℝ, (f : ℝ → ℂ) x = 0 := by
    rw [integral_congr_ae hf_ae]
    change ∫ x : ℝ, ((Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ)) x -
      (Icc (-2 : ℝ) (-1)).indicator (fun _ ↦ (1 : ℂ)) x) = 0
    rw [integral_sub hint₁ hint₂, hval₁, hval₂]; norm_num
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hae_S₁ : ∀ᵐ x ∂volume.restrict (Icc (1 : ℝ) 2), (f : ℝ → ℂ) x = 1 := by
      filter_upwards [ae_restrict_of_ae hf_ae, ae_restrict_mem measurableSet_Icc] with x hx hm
      have hnot₂ : x ∉ Icc (-2 : ℝ) (-1) := fun h2 ↦ by linarith [hm.1, h2.2]
      simp [hx, f_fn, indicator_of_mem hm, indicator_of_notMem hnot₂]
    have hint_S₁ : ∫ x in Icc (1 : ℝ) 2, (f : ℝ → ℂ) x = 1 := by
      rw [integral_congr_ae hae_S₁, setIntegral_const, Measure.real, Real.volume_Icc]; norm_num
    have hint_zero : ∫ x in Icc (1 : ℝ) 2, (f : ℝ → ℂ) x = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae (h0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)))
    exact one_ne_zero (hint_S₁.symm.trans hint_zero)
  have hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume :=
    (hxf₁.sub hxf₂).congr (by
      filter_upwards [hf_ae] with x hx
      change (x : ℂ) * _ - (x : ℂ) * _ = (x : ℂ) * (f : ℝ → ℂ) x; rw [hx]; simp [f_fn, mul_sub])
  let c_m : ℕ → ℂ := fun m ↦ ((1 + ((m : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  let f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun m ↦ c_m m • f
  have hc_tendsto : Tendsto c_m atTop (𝓝 (1 : ℂ)) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hreal : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    simpa [c_m, Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hreal
  have hf_tendsto : Tendsto f_m atTop (𝓝 f) := by simpa [f_m] using hc_tendsto.smul_const f
  have hfm_ne : ∀ m : ℕ, f_m m ≠ f := fun m h ↦ by
    rcases smul_eq_zero.mp (show (c_m m - 1) • f = 0 by
      rw [sub_smul, one_smul, sub_eq_zero]; exact h) with hc | hf0
    · have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      have hre := congrArg Complex.re (sub_eq_zero.mp hc)
      simp only [c_m, Complex.ofReal_re, Complex.one_re] at hre; linarith
    · exact hf_ne hf0
  have hsmul_ae : ∀ m : ℕ, (f_m m : ℝ → ℂ) =ᵐ[volume] fun x ↦ c_m m * (f : ℝ → ℂ) x :=
    fun m ↦ Lp.coeFn_smul (c_m m) f
  have hxf_m : ∀ m : ℕ, Integrable (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x) volume := fun m ↦
    (hxf.const_mul (c_m m)).congr (by
      filter_upwards [hsmul_ae m] with x hx
      change c_m m * ((x : ℂ) * (f : ℝ → ℂ) x) = (x : ℂ) * (f_m m : ℝ → ℂ) x; rw [hx]; ring)
  have horth_m : ∀ m : ℕ, ∫ x : ℝ, (f_m m : ℝ → ℂ) x = 0 := fun m ↦ by
    rw [integral_congr_ae (hsmul_ae m), integral_const_mul, hf_orth, mul_zero]
  have hxf_tendsto : Tendsto (fun m : ℕ ↦
      eLpNorm (fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x) 1 volume)
      atTop (𝓝 0) := by
    let g_xf : ℝ → ℂ := fun x ↦ (x : ℂ) * (f : ℝ → ℂ) x
    have hL_ne_top : eLpNorm g_xf 1 volume ≠ ⊤ :=
      (memLp_one_iff_integrable.mpr hxf).eLpNorm_ne_top
    have he : Tendsto (fun m : ℕ ↦ ‖c_m m - 1‖ₑ) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_iff_norm_sub_tendsto_zero.mp hc_tendsto)
    have hc_enorm : Tendsto (fun m : ℕ ↦ ‖c_m m - 1‖ₑ * eLpNorm g_xf 1 volume) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const he (Or.inr hL_ne_top)
    refine hc_enorm.congr fun m ↦ ?_
    have hae_m : ((c_m m - 1) • g_xf) =ᵐ[volume]
        fun x : ℝ ↦ (x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x := by
      filter_upwards [hsmul_ae m] with x hx
      change (c_m m - 1) * ((x : ℂ) * (f : ℝ → ℂ) x) =
        (x : ℂ) * (f_m m : ℝ → ℂ) x - (x : ℂ) * (f : ℝ → ℂ) x
      rw [hx]; ring
    rw [← eLpNorm_congr_ae hae_m, eLpNorm_const_smul]
  obtain ⟨_, u, u_m, _, ⟨hu, _⟩, hum_all, htend, hp⟩ :=
    realLine_tendsto_of_zero hb hf_tendsto hxf_m hxf_tendsto horth_m
  exact ⟨f, f_m, u, u_m, hf_ne, fun h0 ↦ hf_ne (by rw [← hu, h0, map_zero]), hfm_ne, hf_tendsto,
    hxf_m, hxf_tendsto, horth_m, hf_orth, hu, fun m ↦ (hum_all m).1, htend, hp⟩

/-- Concrete unsolvable witness demonstrating non-surjectivity of $L_{0,b}$: there exists
$f \in L^2(\mathbb{R})$ with $x f(x) \in L^1(\mathbb{R})$ for which $L_{0,b} u = f$ admits no
solution $u \in H^4(\mathbb{R})$ for any $b \ne 0$. -/
theorem exists_unsolvable_realLine_zero_mass_witness :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume ∧
      ∫ x : ℝ, (f : ℝ → ℂ) x ≠ 0 ∧
      ∀ {b : ℝ}, b ≠ 0 → ¬ ∃ u : H^{4}(ℝ), realLineOp 0 b u = f := by
  obtain ⟨hm₀, _, hxf₀, hval₀⟩ := memLp_and_weighted_l1_indicator_Icc (by norm_num : (0 : ℝ) ≤ 1)
  let f : Lp ℂ 2 (volume : Measure ℝ) := hm₀.toLp ((Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ))
  have hf_ae := MemLp.coeFn_toLp hm₀
  have hxf : Integrable (fun x : ℝ ↦ (x : ℂ) * (f : ℝ → ℂ) x) volume :=
    hxf₀.congr (by filter_upwards [hf_ae] with x hx; rw [hx])
  have hint_ne : ∫ x : ℝ, (f : ℝ → ℂ) x ≠ 0 := by rw [integral_congr_ae hf_ae, hval₀]; norm_num
  exact ⟨f, hxf, hint_ne, fun {b} hb hex ↦ hint_ne ((realLine_exists_zero_iff hb f hxf).mp hex)⟩

end Papers.arxiv_2606_31922
