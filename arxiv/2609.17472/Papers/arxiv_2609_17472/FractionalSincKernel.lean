module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noé Corneille, Kristin Kirchner, and Pietro
   Pezzoli Frigerio, "Convergence in Hölder norms for Markovian approximations of stochastic
   Volterra equations", arXiv:2609.17472 (v1), https://arxiv.org/abs/2609.17472. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2609_17472.SveDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Fractional Sinc Kernel Majorization, Regularity, and Hölder Error Bounds
Verifies the convolution-kernel, uniform-approximation, Markovian exponential-sum, and
Sobolev/Hölder kernel-error assumptions for `k^{H₁}, k^{H₂}` and their calibrated sinc
approximations `k̂_1^{(h, β)}, k̂_2^{(h, β)}` under standard Lean axioms (`arXiv:2609.17472v1`,
Subsections 5.1–5.3: `\label{ass:fractional_sinc}`, `\label{eq:markovian_approximation_kernel}`,
`\label{prop:5_verif_assumps_2_3}`, `\label{prop:verification_conv_holder}`,
`\label{rmk:calibrate_all_exponents_beta0}`, `\label{rmk:calibrate_all_exponents}`).
Source discrepancies: None. -/

public section
noncomputable section
namespace Papers.arxiv_2609_17472

open MeasureTheory Filter Set intervalIntegral
open scoped ENNReal NNReal Topology Real

/-! ### Gamma lower bound on `(0, 1]` and Hurst regularity parameters -/

/-- Strict lower bound `1 < Γ(x)` for `x ∈ (0, 1)` via Bohr–Mollerup log-convexity of `Γ`. -/
theorem one_lt_Gamma_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 1) : 1 < Real.Gamma x := by
  have hx0 : x ∈ Ioi (0 : ℝ) := hx.1
  have hx1 : x + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (by linarith [hx.1])
  have hGx : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx.1
  have hconv := Real.convexOn_log_Gamma.2 hx0 hx1 hx.1.le (sub_pos.mpr hx.2).le (add_sub_cancel x 1)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show x * x + (1 - x) * (x + 1) = 1 by ring, Real.Gamma_one, Real.log_one,
    Real.Gamma_add_one hx.1.ne', Real.log_mul hx.1.ne' hGx.ne'] at hconv
  have hlog_neg := mul_neg_of_pos_of_neg (sub_pos.mpr hx.2) (Real.log_neg hx.1 hx.2)
  exact Real.exp_zero ▸ (Real.exp_lt_exp.mpr (by linarith)).trans_eq (Real.exp_log hGx)
/-- Lower bound `1 ≤ Γ(x)` for every `x ∈ (0, 1]`. -/
theorem one_le_Gamma_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc 0 1) : 1 ≤ Real.Gamma x := by
  rcases hx.2.eq_or_lt with rfl | hlt; · simp [Real.Gamma_one]
  exact (one_lt_Gamma_of_mem_Ioo ⟨hx.1, hlt⟩).le
/-- Upper bound `Γ(x)⁻¹ ≤ 1` for every `x ∈ (0, 1]`. -/
theorem inv_Gamma_le_one_of_mem_Ioc {x : ℝ} (hx : x ∈ Ioc 0 1) : (Real.Gamma x)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_Gamma_of_mem_Ioc hx)
/-- Strict positivity of `fracAlpha H₁ H₂ = min (H₁ + 1/2) H₂` for `H₁ > -1/2` and `H₂ > 0`. -/
theorem fracAlpha_pos {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) :
    0 < fracAlpha H₁ H₂ := by rw [fracAlpha_def]; exact lt_min (by linarith [hH₁.1]) hH₂.1
/-- Range `fracAlpha H₁ H₂ ∈ (0, 1/2)` for `H₁ ∈ (-1/2, 1/2)` and `H₂ ∈ (0, 1/2)`. -/
theorem fracAlpha_mem_Ioo {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) : fracAlpha H₁ H₂ ∈ Ioo 0 (1 / 2) :=
  ⟨fracAlpha_pos hH₁ hH₂, by rw [fracAlpha_def]; exact (min_le_right _ _).trans_lt hH₂.2⟩
/-- Membership `fracAlpha H₁ H₂ ∈ (0, 1]` for `H₁ ∈ (-1/2, 1/2)` and `H₂ ∈ (0, 1/2)`. -/
theorem fracAlpha_mem_Ioc {H₁ H₂ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) : fracAlpha H₁ H₂ ∈ Ioc 0 1 :=
  ⟨(fracAlpha_mem_Ioo hH₁ hH₂).1, (fracAlpha_mem_Ioo hH₁ hH₂).2.le.trans (by norm_num)⟩
/-- Strict positivity of `fracEtaTilde H₁ H₂ T` for `H₁ > -1/2`, `H₂ > 0`, and `T > 0`. -/
theorem fracEtaTilde_pos {H₁ H₂ T : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (_hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hT : 0 < T) : 0 < fracEtaTilde H₁ H₂ T := by
  rw [fracEtaTilde_def]; exact (div_pos (Real.rpow_pos_of_pos hT _)
    (Real.Gamma_pos_of_pos (by linarith [hH₁.1]))).trans_le (le_max_left _ _)
/-- Strict inequality `fracEtaTilde H₁ H₂ T < fracEta H₁ H₂ h₀ T` for `h₀ > 0` and `T > 0`. -/
theorem fracEtaTilde_lt_fracEta {H₁ H₂ h₀ T : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀) (hT : 0 < T) :
    fracEtaTilde H₁ H₂ T < fracEta H₁ H₂ h₀ T := by
  have hη := fracEtaTilde_pos hH₁ hH₂ hT; rw [fracEta_def]; nlinarith
/-- Strict positivity of `fracEta H₁ H₂ h₀ T` for `H₁ > -1/2`, `H₂ > 0`, `h₀ > 0`, and `T > 0`. -/
theorem fracEta_pos {H₁ H₂ h₀ T : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hh₀ : 0 < h₀) (hT : 0 < T) : 0 < fracEta H₁ H₂ h₀ T :=
  (fracEtaTilde_pos hH₁ hH₂ hT).trans (fracEtaTilde_lt_fracEta hH₁ hH₂ hh₀ hT)

/-! ### Exponential-sum Markovian representation of calibrated fractional sinc kernels -/

/-- Calibrated fractional sinc quadrature weights `w_n` on `Fin N` shifted by `fracSincMNeg`. -/
def fracSincWeights {N : ℕ} (H δ h : ℝ) (n : Fin N) : ℝ :=
  h * Real.exp ((1 / 2 - H) * (((n : ℕ) : ℝ) - (fracSincMNeg H δ h : ℝ)) * h) /
    (Real.Gamma (H + 1 / 2) * Real.Gamma (1 / 2 - H))
/-- Unapplied definitional equation for `fracSincWeights`. -/
theorem fracSincWeights_def {N : ℕ} (H δ h : ℝ) :
    fracSincWeights (N := N) H δ h = fun (n : Fin N) ↦
      h * Real.exp ((1 / 2 - H) * (((n : ℕ) : ℝ) - (fracSincMNeg H δ h : ℝ)) * h) /
        (Real.Gamma (H + 1 / 2) * Real.Gamma (1 / 2 - H)) := by rfl
/-- Pointwise evaluation of `fracSincWeights`. -/
@[simp, grind =] theorem fracSincWeights_apply {N : ℕ} (H δ h : ℝ) (n : Fin N) :
    fracSincWeights H δ h n =
      h * Real.exp ((1 / 2 - H) * (((n : ℕ) : ℝ) - (fracSincMNeg H δ h : ℝ)) * h) /
        (Real.Gamma (H + 1 / 2) * Real.Gamma (1 / 2 - H)) := by rfl
/-- Calibrated fractional sinc exponential rates `ρ_n` on `Fin N` shifted by `fracSincMNeg`. -/
def fracSincRates {N : ℕ} (H δ h : ℝ) (n : Fin N) : ℝ :=
  Real.exp ((((n : ℕ) : ℝ) - (fracSincMNeg H δ h : ℝ)) * h)
/-- Unapplied definitional equation for `fracSincRates`. -/
theorem fracSincRates_def {N : ℕ} (H δ h : ℝ) : fracSincRates (N := N) H δ h = fun (n : Fin N) ↦
    Real.exp ((((n : ℕ) : ℝ) - (fracSincMNeg H δ h : ℝ)) * h) := by rfl
/-- Pointwise evaluation of `fracSincRates`. -/
@[simp, grind =] theorem fracSincRates_apply {N : ℕ} (H δ h : ℝ) (n : Fin N) :
    fracSincRates H δ h n = Real.exp ((((n : ℕ) : ℝ) - (fracSincMNeg H δ h : ℝ)) * h) := by rfl
/-- Drift-kernel quadrature weights `w_{1, n}` on `Fin (fracSincNodes1 H₁ β δ h)`. -/
abbrev fracSincWeights1 (H₁ β δ h : ℝ) : Fin (fracSincNodes1 H₁ β δ h) → ℝ := fracSincWeights H₁ δ h
/-- Drift-kernel exponential rates `ρ_{1, n}` on `Fin (fracSincNodes1 H₁ β δ h)`. -/
abbrev fracSincRates1 (H₁ β δ h : ℝ) : Fin (fracSincNodes1 H₁ β δ h) → ℝ := fracSincRates H₁ δ h
/-- Diffusion-kernel quadrature weights `w_{2, n}` on `Fin (fracSincNodes2 H₂ β δ h)`. -/
abbrev fracSincWeights2 (H₂ β δ h : ℝ) : Fin (fracSincNodes2 H₂ β δ h) → ℝ := fracSincWeights H₂ δ h
/-- Diffusion-kernel exponential rates `ρ_{2, n}` on `Fin (fracSincNodes2 H₂ β δ h)`. -/
abbrev fracSincRates2 (H₂ β δ h : ℝ) : Fin (fracSincNodes2 H₂ β δ h) → ℝ := fracSincRates H₂ δ h
/-- Strict positivity of `fracSincWeights H δ h n` for `H ∈ (-1/2, 1/2)` and `h > 0`. -/
theorem fracSincWeights_pos {N : ℕ} {H δ h : ℝ} (hH : H ∈ Ioo (-1 / 2) (1 / 2)) (hh : 0 < h)
    (n : Fin N) : 0 < fracSincWeights H δ h n :=
  div_pos (mul_pos hh (Real.exp_pos _)) (mul_pos (Real.Gamma_pos_of_pos (by linarith [hH.1]))
    (Real.Gamma_pos_of_pos (by linarith [hH.2])))
/-- Strict positivity of `fracSincRates H δ h n`. -/
theorem fracSincRates_pos {N : ℕ} (H δ h : ℝ) (n : Fin N) : 0 < fracSincRates H δ h n :=
  Real.exp_pos _
private lemma scaled_sincFracQuad_eq_markovApproxKernel {N : ℕ} (H δ h t : ℝ) (M_pos : ℕ)
    (hN : N = fracSincMNeg H δ h + M_pos + 1) :
    (Real.Gamma (H + 1 / 2))⁻¹ * sincFracQuad (1 / 2 - H) h (fracSincMNeg H δ h) M_pos t =
      markovApproxKernel (fracSincWeights (N := N) H δ h) (fracSincRates (N := N) H δ h) t := by
  set M_neg := fracSincMNeg H δ h
  have hbij : (∑ n : Fin N, Real.exp (-t * Real.exp ((((n : ℤ) - (M_neg : ℤ) : ℤ) : ℝ) * h)) *
        Real.exp ((1 / 2 - H) * ((((n : ℤ) - (M_neg : ℤ) : ℤ) : ℝ) * h))) =
      ∑ ℓ ∈ Finset.Icc (-(M_neg : ℤ)) (M_pos : ℤ),
        Real.exp (-t * Real.exp ((ℓ : ℝ) * h)) * Real.exp ((1 / 2 - H) * ((ℓ : ℝ) * h)) := by
    refine Finset.sum_bij (fun (n : Fin N) _ ↦ (n : ℤ) - (M_neg : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro n _; rw [Finset.mem_Icc]; have hn := n.isLt; omega
    · intro n₁ _ n₂ _ heq; exact Fin.ext (by omega)
    · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
      exact ⟨⟨(ℓ + (M_neg : ℤ)).toNat, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  rw [sincFracQuad_eq_sum_exp, markovApproxKernel_apply, ← hbij, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [fracSincWeights_apply, fracSincRates_apply]
  push_cast
  have h1 : -t * Real.exp ((((n : ℕ) : ℝ) - (M_neg : ℝ)) * h) =
      -Real.exp ((((n : ℕ) : ℝ) - (M_neg : ℝ)) * h) * t := by ring
  have h2 : (1 / 2 - H) * ((((n : ℕ) : ℝ) - (M_neg : ℝ)) * h) =
      (1 / 2 - H) * (((n : ℕ) : ℝ) - (M_neg : ℝ)) * h := by ring
  rw [h1, h2, div_eq_mul_inv h (Real.Gamma _),
    div_eq_mul_inv (_ * _) (Real.Gamma _ * Real.Gamma _), mul_inv]; ring
/-- General calibrated fractional sinc quadrature equals `markovApproxKernel`. -/
theorem fracSincQuad_eq_markovApproxKernel (H r β δ h t : ℝ) :
    (Real.Gamma (H + 1 / 2))⁻¹ * sincFracQuad (1 / 2 - H) h (sincCalibMNeg (1 / 2 - H) δ h)
      (sincCalibMPos (1 / 2 - H) r β δ h) t =
      markovApproxKernel (fracSincWeights (N := sincCalibNodes (1 / 2 - H) r β δ h) H δ h)
        (fracSincRates (N := sincCalibNodes (1 / 2 - H) r β δ h) H δ h) t := by
  rw [← fracSincMNeg_def]; exact scaled_sincFracQuad_eq_markovApproxKernel H δ h t _
    (by rw [sincCalibNodes_def, fracSincMNeg_def])
/-- Exact identity expressing `fracSincKernel1 H₁ δ h β` as `markovApproxKernel`. -/
theorem fracSincKernel1_eq_markovApproxKernel (H₁ β δ h t : ℝ) : fracSincKernel1 H₁ δ h β t =
    markovApproxKernel (fracSincWeights1 H₁ β δ h) (fracSincRates1 H₁ β δ h) t := by
  rw [fracSincKernel1_apply]; exact scaled_sincFracQuad_eq_markovApproxKernel H₁ δ h t _
    (by rw [fracSincNodes1_def, sincCalibNodes_def, fracSincMNeg_def, fracSincMPos1_def])
/-- Exact identity expressing `fracSincKernel2 H₂ δ h β` as `markovApproxKernel`. -/
theorem fracSincKernel2_eq_markovApproxKernel (H₂ β δ h t : ℝ) : fracSincKernel2 H₂ δ h β t =
    markovApproxKernel (fracSincWeights2 H₂ β δ h) (fracSincRates2 H₂ β δ h) t := by
  rw [fracSincKernel2_apply]; exact scaled_sincFracQuad_eq_markovApproxKernel H₂ δ h t _
    (by rw [fracSincNodes2_def, sincCalibNodes_def, fracSincMNeg_def, fracSincMPos2_def])

/-! ### Unimodal integral-comparison majorization for fractional sinc quadratures -/

private lemma integrable_sincFracIntegrand {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    Integrable (sincFracIntegrand γ t) volume := by
  by_contra hnot; exact (fracPowerKernel_pos γ ht).ne'
    ((integral_sincFracIntegrand hγ ht).symm.trans (MeasureTheory.integral_undef hnot))
private lemma hasDerivAt_sincLogExponent (γ t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -t * Real.exp y + γ * y) (-t * Real.exp x + γ) x :=
  (((Real.hasDerivAt_exp x).const_mul (-t)).add ((hasDerivAt_id x).const_mul γ)).congr_deriv
    (by ring)
/-- Monotonicity of `x ↦ sincFracIntegrand γ t x` on `(-∞, log(γ / t)]` for `γ, t > 0`. -/
theorem monotoneOn_sincFracIntegrand_Iic {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    MonotoneOn (sincFracIntegrand γ t) (Iic (Real.log (γ / t))) := by
  have hφ_d : Differentiable ℝ (fun y ↦ -t * Real.exp y + γ * y) :=
    fun y ↦ (hasDerivAt_sincLogExponent γ t y).differentiableAt
  have hφ_m := monotoneOn_of_deriv_nonneg (convex_Iic _) hφ_d.continuous.continuousOn
    hφ_d.differentiableOn fun y hy ↦ by
      rw [(hasDerivAt_sincLogExponent γ t y).deriv]
      have he := (Real.exp_le_exp.mpr (interior_subset hy)).trans_eq (Real.exp_log (div_pos hγ ht))
      linarith [(mul_le_mul_of_nonneg_left he ht.le).trans_eq (mul_div_cancel₀ γ ht.ne')]
  intro x hx y hy hxy; rw [sincFracIntegrand_apply, sincFracIntegrand_apply]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hφ_m hx hy hxy))
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)
/-- Antitonicity of `x ↦ sincFracIntegrand γ t x` on `[log(γ / t), ∞)` for `γ, t > 0`. -/
theorem antitoneOn_sincFracIntegrand_Ici {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    AntitoneOn (sincFracIntegrand γ t) (Ici (Real.log (γ / t))) := by
  have hφ_d : Differentiable ℝ (fun y ↦ -t * Real.exp y + γ * y) :=
    fun y ↦ (hasDerivAt_sincLogExponent γ t y).differentiableAt
  have hφ_a := antitoneOn_of_deriv_nonpos (convex_Ici _) hφ_d.continuous.continuousOn
    hφ_d.differentiableOn fun y hy ↦ by
      rw [(hasDerivAt_sincLogExponent γ t y).deriv]
      have he := (Real.exp_log (div_pos hγ ht)).symm.le.trans (Real.exp_le_exp.mpr
        (interior_subset hy))
      linarith [(mul_div_cancel₀ γ ht.ne').symm.le.trans (mul_le_mul_of_nonneg_left he ht.le)]
  intro x hx y hy hxy; rw [sincFracIntegrand_apply, sincFracIntegrand_apply]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hφ_a hx hy hxy))
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)
/-- Strict global bound `sincFracIntegrand γ t x < fracPowerKernel γ t` for `γ ∈ (0, 1]`. -/
theorem sincFracIntegrand_lt_fracPowerKernel {γ t : ℝ} (hγ : γ ∈ Ioc 0 1) (ht : 0 < t) (x : ℝ) :
    sincFracIntegrand γ t x < fracPowerKernel γ t := by
  rw [sincFracIntegrand_apply, fracPowerKernel_apply]
  have hpow_pos : 0 < γ ^ γ := Real.rpow_pos_of_pos hγ.1 γ
  have hpow_le : γ ^ γ ≤ 1 := Real.rpow_le_one hγ.1.le hγ.2 hγ.1.le
  have hexp_lt : Real.exp (-γ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ.1)
  have hc_lt : γ ^ γ * Real.exp (-γ) < 1 := by nlinarith
  have ht_pos : 0 < t ^ (-γ) := Real.rpow_pos_of_pos ht (-γ)
  have h1 := mul_le_mul_of_nonneg_left (exp_neg_mul_exp_add_mul_le ht hγ.1 x)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ.1).le)
  have h2 := mul_le_mul_of_nonneg_right (inv_Gamma_le_one_of_mem_Ioc hγ)
    (mul_nonneg (mul_nonneg hpow_pos.le (Real.exp_pos (-γ)).le) ht_pos.le)
  exact (h1.trans h2).trans_lt (by linarith [mul_lt_mul_of_pos_right hc_lt ht_pos])
private lemma mesh_cell_const_le_setIntegral {g : ℝ → ℝ} {h c : ℝ} (hh : 0 < h) (m : ℤ)
    (hg : Integrable g volume) (hle : ∀ x ∈ Ioo ((m : ℝ) * h) (((m : ℝ) + 1) * h), c ≤ g x) :
    h * c ≤ ∫ x in Ioo ((m : ℝ) * h) (((m : ℝ) + 1) * h), g x := by
  have hmono := MeasureTheory.setIntegral_mono_on
    (integrableOn_const (hs := by simp [Real.volume_Ioo])) hg.integrableOn measurableSet_Ioo hle
  rwa [MeasureTheory.setIntegral_const, Real.volume_real_Ioo,
    show ((m : ℝ) + 1) * h - (m : ℝ) * h = h by ring, max_eq_left hh.le, smul_eq_mul] at hmono
/-- Uniform-in-`h ∈ (0, h₀]` unimodal integral-comparison bound: for `γ ∈ (0, 1)`, `h ∈ (0, h₀]`,
any `M_neg M_pos : ℕ`, and `t > 0`, `sincFracQuad γ h M_neg M_pos t ≤ (1 + 2 * h₀) * t ^ (-γ)`. -/
theorem sincFracQuad_le_one_add_two_mul_fracPowerKernel {γ h h₀ t : ℝ} (hγ : γ ∈ Ioo 0 1)
    (hh : h ∈ Ioc 0 h₀) (M_neg M_pos : ℕ) (ht : 0 < t) :
    sincFracQuad γ h M_neg M_pos t ≤ (1 + 2 * h₀) * fracPowerKernel γ t := by
  have hγ_Ioc : γ ∈ Ioc 0 1 := ⟨hγ.1, hγ.2.le⟩; set g : ℝ → ℝ := sincFracIntegrand γ t
  set x_star : ℝ := Real.log (γ / t); set ℓ_star : ℤ := ⌊x_star / h⌋
  have hg_int := integrable_sincFracIntegrand hγ.1 ht
  have hfloor_le : (ℓ_star : ℝ) * h ≤ x_star := (le_div_iff₀ hh.1).mp (Int.floor_le (x_star / h))
  have hlt_floor : x_star < ((ℓ_star : ℝ) + 1) * h :=
    (div_lt_iff₀ hh.1).mp (Int.lt_floor_add_one (x_star / h))
  set S : Finset ℤ := Finset.Icc (-(M_neg : ℤ)) (M_pos : ℤ)
  set P : ℤ → Prop := fun ℓ ↦ ℓ ≠ ℓ_star ∧ ℓ ≠ ℓ_star + 1; classical
  set S_rem := S.filter P; set S_peak := S.filter (fun ℓ ↦ ¬ P ℓ)
  set idxMap : ℤ → ℤ := fun ℓ ↦ if ℓ ≤ ℓ_star - 1 then ℓ else ℓ - 1
  set cell : ℤ → Set ℝ := fun m ↦ Ioo ((m : ℝ) * h) (((m : ℝ) + 1) * h)
  have hidx_inj : Set.InjOn idxMap (S_rem : Set ℤ) := fun ℓ₁ h₁ ℓ₂ h₂ heq ↦ by
    have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2
    dsimp only [idxMap] at heq; split_ifs at heq <;> omega
  have hdisj : Set.Pairwise (S_rem.image idxMap : Set ℤ) (Function.onFun Disjoint cell) := by
    intro m₁ _ m₂ _ hne; dsimp only [Function.onFun, cell]; rw [Set.disjoint_iff]; intro x hx
    rcases hne.lt_or_gt with hlt | hgt
    · have hm : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [hx.1.2, hx.2.1, mul_le_mul_of_nonneg_right hm hh.1.le]
    · have hm : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      linarith [hx.1.1, hx.2.2, mul_le_mul_of_nonneg_right hm hh.1.le]
  have hrem_term : ∀ ℓ ∈ S_rem, h * g ((ℓ : ℝ) * h) ≤ ∫ x in cell (idxMap ℓ), g x := fun ℓ hℓ ↦ by
    have hp := (Finset.mem_filter.mp hℓ).2; dsimp only [idxMap]; split_ifs with hle
    · refine mesh_cell_const_le_setIntegral hh.1 ℓ hg_int fun x hx ↦ ?_
      have hℓ1 : (ℓ : ℝ) + 1 ≤ (ℓ_star : ℝ) := by exact_mod_cast (by omega : ℓ + 1 ≤ ℓ_star)
      have hx_le := hx.2.le.trans ((mul_le_mul_of_nonneg_right hℓ1 hh.1.le).trans hfloor_le)
      exact monotoneOn_sincFracIntegrand_Iic hγ.1 ht (hx.1.le.trans hx_le) hx_le hx.1.le
    · refine mesh_cell_const_le_setIntegral hh.1 (ℓ - 1) hg_int fun x hx ↦ ?_
      have hℓ_ge : (ℓ_star : ℝ) + 1 ≤ ((ℓ - 1 : ℤ) : ℝ) := by
        exact_mod_cast (by omega : ℓ_star + 1 ≤ ℓ - 1)
      have hx_ge := (hlt_floor.le.trans (mul_le_mul_of_nonneg_right hℓ_ge hh.1.le)).trans hx.1.le
      have hx_up : x ≤ (ℓ : ℝ) * h := hx.2.le.trans_eq (by push_cast; ring)
      exact antitoneOn_sincFracIntegrand_Ici hγ.1 ht hx_ge (hx_ge.trans hx_up) hx_up
  have hrem_sum : ∑ ℓ ∈ S_rem, h * g ((ℓ : ℝ) * h) ≤ fracPowerKernel γ t :=
    (Finset.sum_le_sum hrem_term).trans <| ((Finset.sum_image (f := fun m ↦ ∫ x in cell m, g x)
      fun _ h₁ _ h₂ h ↦ hidx_inj h₁ h₂ h).symm.trans (MeasureTheory.integral_biUnion_finset _
        (fun _ _ ↦ measurableSet_Ioo) hdisj (fun _ _ ↦ hg_int.integrableOn)).symm).le.trans <|
      (MeasureTheory.setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun x ↦
        (sincFracIntegrand_pos hγ.1 t x).le)).trans_eq (integral_sincFracIntegrand hγ.1 ht)
  have hpeak_sub : S_peak ⊆ ({ℓ_star, ℓ_star + 1} : Finset ℤ) := fun ℓ hℓ ↦ by
    have := (Finset.mem_filter.mp hℓ).2; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpeak_sub fun ℓ _ _ ↦
    mul_nonneg hh.1.le (sincFracIntegrand_pos hγ.1 t ((ℓ : ℝ) * h)).le
  have hpair : ∑ ℓ ∈ ({ℓ_star, ℓ_star + 1} : Finset ℤ), h * g ((ℓ : ℝ) * h) =
      h * g ((ℓ_star : ℝ) * h) + h * g (((ℓ_star + 1 : ℤ) : ℝ) * h) := Finset.sum_pair (by omega)
  have hstep_le := mul_le_mul_of_nonneg_right (by linarith [hh.2] : 2 * h ≤ 2 * h₀)
    (fracPowerKernel_pos γ ht).le
  rw [sincFracQuad_def, Finset.mul_sum,
    ← Finset.sum_filter_add_sum_filter_not S P (fun ℓ ↦ h * g ((ℓ : ℝ) * h))]
  linarith [mul_le_mul_of_nonneg_left
    (sincFracIntegrand_lt_fracPowerKernel hγ_Ioc ht ((ℓ_star : ℝ) * h)).le hh.1.le,
    mul_le_mul_of_nonneg_left
      (sincFracIntegrand_lt_fracPowerKernel hγ_Ioc ht (((ℓ_star + 1 : ℤ) : ℝ) * h)).le hh.1.le]
/-- Pointwise majorization `fracSincKernel1 H₁ δ h β t ≤ (1 + 2 * h₀) * hurstFracKernel H₁ t`. -/
theorem fracSincKernel1_le_hurstFracKernel {H₁ δ h h₀ β t : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hh : h ∈ Ioc 0 h₀) (ht : 0 < t) :
    fracSincKernel1 H₁ δ h β t ≤ (1 + 2 * h₀) * hurstFracKernel H₁ t := by
  rw [fracSincKernel1_apply, hurstFracKernel_apply]
  exact (mul_le_mul_of_nonneg_left (sincFracQuad_le_one_add_two_mul_fracPowerKernel
    ⟨by linarith [hH₁.2], by linarith [hH₁.1]⟩ hh _ _ ht)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith [hH₁.1])).le)).trans_eq (by ring)
/-- Pointwise majorization `fracSincKernel2 H₂ δ h β t ≤ (1 + 2 * h₀) * hurstFracKernel H₂ t`. -/
theorem fracSincKernel2_le_hurstFracKernel {H₂ δ h h₀ β t : ℝ} (hH₂ : H₂ ∈ Ioo (-1 / 2) (1 / 2))
    (hh : h ∈ Ioc 0 h₀) (ht : 0 < t) :
    fracSincKernel2 H₂ δ h β t ≤ (1 + 2 * h₀) * hurstFracKernel H₂ t := by
  rw [fracSincKernel2_apply, hurstFracKernel_apply]
  exact (mul_le_mul_of_nonneg_left (sincFracQuad_le_one_add_two_mul_fracPowerKernel
    ⟨by linarith [hH₂.2], by linarith [hH₂.1]⟩ hh _ _ ht)
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith [hH₂.1])).le)).trans_eq (by ring)

/-! ### Verification of convolution kernel and uniform approximation assumptions -/

/-- Parameter index subtype `Ξ = (0, h₀] × [0, fracAlpha H₁ H₂)` for fractional sinc kernels. -/
abbrev FracSincIndex (H₁ H₂ h₀ : ℝ) : Type :=
  {p : ℝ × ℝ // p.1 ∈ Ioc 0 h₀ ∧ p.2 ∈ Ico 0 (fracAlpha H₁ H₂)}
/-- Nonemptiness of `FracSincIndex H₁ H₂ h₀` when `H₁ ∈ (-1/2, 1/2)`, `H₂ ∈ (0, 1/2)`, `h₀ > 0`. -/
theorem nonempty_fracSincIndex {H₁ H₂ h₀ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀) : Nonempty (FracSincIndex H₁ H₂ h₀) :=
  ⟨⟨(h₀, 0), ⟨hh₀, le_rfl⟩, ⟨le_rfl, fracAlpha_pos hH₁ hH₂⟩⟩⟩
/-- Borel measurability of `hurstFracKernel H` on `ℝ`. -/
theorem measurable_hurstFracKernel (H : ℝ) : Measurable (hurstFracKernel H) := by
  rw [hurstFracKernel_def, fracPowerKernel_def]
  exact measurable_const.mul (measurable_id.pow_const _)
/-- Strict positivity of `hurstFracKernel H t` on `(0, ∞)` for `H > -1/2`. -/
theorem hurstFracKernel_pos {H t : ℝ} (hH : -1 / 2 < H) (ht : 0 < t) : 0 < hurstFracKernel H t := by
  rw [hurstFracKernel_apply]; exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by linarith)))
    (fracPowerKernel_pos (1 / 2 - H) ht)
/-- Antitonicity of `hurstFracKernel H` on `(0, ∞)` for `H ∈ (-1/2, 1/2)`. -/
theorem antitoneOn_hurstFracKernel {H : ℝ} (hH : H ∈ Ioo (-1 / 2) (1 / 2)) :
    AntitoneOn (hurstFracKernel H) (Ioi 0) := fun s hs _ _ hst ↦ by
  rw [hurstFracKernel_apply, hurstFracKernel_apply, fracPowerKernel_apply, fracPowerKernel_apply]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hst (by linarith [hH.2]))
    (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith [hH.1])).le)
private lemma toReal_eLpNorm_const_mul {f : ℝ → ℝ} {p : ℝ≥0∞} {μ : Measure ℝ} {c : ℝ}
    (hc : 0 ≤ c) : (eLpNorm (fun u ↦ c * f u) p μ).toReal = c * (eLpNorm f p μ).toReal := by
  simpa only [toReal_eLpNorm, Pi.smul_def, smul_eq_mul, coe_nnNorm, Real.norm_of_nonneg hc] using
    lpNorm_const_smul c f μ (p := p)
/-- `MemLp` membership and exact `L^r(0, t)` norm formula for `fracPowerKernel γ`. -/
theorem memLp_and_eLpNorm_fracPowerKernel_Ioo {r γ t : ℝ} (hr : 1 ≤ r) (hrγ : r * γ < 1)
    (ht : 0 ≤ t) : MemLp (fracPowerKernel γ) (ENNReal.ofReal r) (volume.restrict (Ioo 0 t)) ∧
      (eLpNorm (fracPowerKernel γ) (ENNReal.ofReal r) (volume.restrict (Ioo 0 t))).toReal =
        (1 - r * γ) ^ (-1 / r) * t ^ (1 / r - γ) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr; have h1mrγ : 0 < 1 - r * γ := sub_pos.mpr hrγ
  have hexp_pos : 0 < 1 / r - γ := by rw [div_sub' hr_pos.ne']; exact div_pos h1mrγ hr_pos
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact ⟨by simp, by simp only [Ioo_self, Measure.restrict_empty, eLpNorm_measure_zero,
      ENNReal.toReal_zero, Real.zero_rpow hexp_pos.ne', mul_zero]⟩
  have hnorm_ae : (fun u : ℝ ↦ ‖fracPowerKernel γ u‖ ^ r) =ᵐ[volume.restrict (Ioo 0 t)]
      fun u : ℝ ↦ u ^ (-r * γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [fracPowerKernel_apply, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _),
      ← Real.rpow_mul hu.1.le]; congr 1; ring
  have hcont_aesm : AEStronglyMeasurable (fracPowerKernel γ) (volume.restrict (Ioo 0 t)) := by
    rw [fracPowerKernel_def]; exact ((continuousOn_id' (Ioo 0 t)).rpow_const fun _ hx ↦
      Or.inl hx.1.ne').aestronglyMeasurable measurableSet_Ioo
  have hmem : MemLp (fracPowerKernel γ) (ENNReal.ofReal r) (volume.restrict (Ioo 0 t)) := by
    rw [← integrable_norm_rpow_iff hcont_aesm (by positivity) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hr_pos.le]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff ht_pos).2
      (by linarith : -1 < -r * γ)).congr_fun_ae hnorm_ae.symm
  refine ⟨hmem, ?_⟩
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by positivity) ENNReal.ofReal_ne_top
    hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hr_pos.le, integral_congr_ae hnorm_ae,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht_pos.le,
    integral_rpow (Or.inl (by linarith : -1 < -r * γ)),
    show -r * γ + 1 = 1 - r * γ by ring, Real.zero_rpow h1mrγ.ne', sub_zero, div_eq_mul_inv,
    Real.mul_rpow (Real.rpow_nonneg ht_pos.le _) (inv_nonneg.mpr h1mrγ.le),
    ← Real.rpow_mul ht_pos.le, Real.inv_rpow h1mrγ.le, ← Real.rpow_neg h1mrγ.le,
    show (1 - r * γ) * r⁻¹ = 1 / r - γ by field_simp [hr_pos.ne'],
    show -r⁻¹ = -1 / r by ring, mul_comm]
/-- Exact `L¹(0, t)` norm `t^{H₁ + 1/2} / Γ(H₁ + 3/2)` of `hurstFracKernel H₁`. -/
theorem memLp_and_eLpNorm_one_hurstFracKernel {H₁ t : ℝ} (hH₁ : -1 / 2 < H₁) (ht : 0 ≤ t) :
    MemLp (hurstFracKernel H₁) 1 (volume.restrict (Ioo 0 t)) ∧
      (eLpNorm (hurstFracKernel H₁) 1 (volume.restrict (Ioo 0 t))).toReal =
        t ^ (H₁ + 1 / 2) / Real.Gamma (H₁ + 3 / 2) := by
  have hH_pos : 0 < H₁ + 1 / 2 := by linarith
  have hG_pos : 0 < Real.Gamma (H₁ + 1 / 2) := Real.Gamma_pos_of_pos hH_pos
  have hfp := memLp_and_eLpNorm_fracPowerKernel_Ioo (r := 1) (γ := 1 / 2 - H₁) le_rfl
    (by linarith) ht
  rw [ENNReal.ofReal_one] at hfp; rw [hurstFracKernel_def]; refine ⟨hfp.1.const_mul _, ?_⟩
  rw [toReal_eLpNorm_const_mul (inv_nonneg.mpr hG_pos.le), hfp.2,
    show 1 - 1 * (1 / 2 - H₁) = H₁ + 1 / 2 by ring,
    show (1 : ℝ) / 1 - (1 / 2 - H₁) = H₁ + 1 / 2 by ring,
    show (-1 : ℝ) / 1 = -1 by ring, Real.rpow_neg_one,
    show H₁ + 3 / 2 = (H₁ + 1 / 2) + 1 by ring, Real.Gamma_add_one hH_pos.ne']
  field_simp [hH_pos.ne', hG_pos.ne']
/-- Exact `L²(0, t)` norm `t^{H₂} / (√(2 H₂) Γ(H₂ + 1/2))` of `hurstFracKernel H₂`. -/
theorem memLp_and_eLpNorm_two_hurstFracKernel {H₂ t : ℝ} (hH₂ : 0 < H₂) (ht : 0 ≤ t) :
    MemLp (hurstFracKernel H₂) 2 (volume.restrict (Ioo 0 t)) ∧
      (eLpNorm (hurstFracKernel H₂) 2 (volume.restrict (Ioo 0 t))).toReal =
        t ^ H₂ / (Real.sqrt (2 * H₂) * Real.Gamma (H₂ + 1 / 2)) := by
  have hG_pos : 0 < Real.Gamma (H₂ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2H_pos : 0 < 2 * H₂ := by positivity
  have hfp := memLp_and_eLpNorm_fracPowerKernel_Ioo (r := 2) (γ := 1 / 2 - H₂) (by norm_num)
    (by linarith) ht
  rw [ENNReal.ofReal_ofNat] at hfp; rw [hurstFracKernel_def]; refine ⟨hfp.1.const_mul _, ?_⟩
  rw [toReal_eLpNorm_const_mul (inv_nonneg.mpr hG_pos.le), hfp.2,
    show 1 - 2 * (1 / 2 - H₂) = 2 * H₂ by ring,
    show (1 : ℝ) / 2 - (1 / 2 - H₂) = H₂ by ring,
    show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg h2H_pos.le, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr h2H_pos).ne', hG_pos.ne']
private lemma rpow_div_le_T_sub_div_mul_rpow {T β α t D : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (hD : 0 < D) (ht : t ∈ Icc 0 T) : t ^ β / D ≤ (T ^ (β - α) / D) * t ^ α := by
  have hpow : t ^ β ≤ T ^ (β - α) * t ^ α := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · simp [Real.zero_rpow (hα.trans_le hαβ).ne', Real.zero_rpow hα.ne']
    · conv_lhs => rw [show β = (β - α) + α by ring, Real.rpow_add ht_pos]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht_pos.le ht.2 (sub_nonneg.mpr hαβ))
        (Real.rpow_nonneg ht_pos.le α)
  rw [div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr hD.le)).trans_eq (by ring)
/-- Sharp `MemLpSlicePair` bound for `(hurstFracKernel H₁, hurstFracKernel H₂)` on `[0, T]`
with factor `fracEtaTilde H₁ H₂ T` and exponent `fracAlpha H₁ H₂`. -/
theorem memLpSlicePair_hurstFracKernel_fracEtaTilde {H₁ H₂ T t : ℝ}
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (ht : t ∈ Icc 0 T) :
    MemLpSlicePair (hurstFracKernel H₁) (hurstFracKernel H₂) 0 t
      (fracEtaTilde H₁ H₂ T * t ^ fracAlpha H₁ H₂) := by
  have hα_pos := fracAlpha_pos hH₁ hH₂
  have hα1 : fracAlpha H₁ H₂ ≤ H₁ + 1 / 2 := by rw [fracAlpha_def]; exact min_le_left _ _
  have hα2 : fracAlpha H₁ H₂ ≤ H₂ := by rw [fracAlpha_def]; exact min_le_right _ _
  obtain ⟨hm1, he1⟩ := memLp_and_eLpNorm_one_hurstFracKernel hH₁.1 ht.1
  obtain ⟨hm2, he2⟩ := memLp_and_eLpNorm_two_hurstFracKernel hH₂.1 ht.1
  refine ⟨⟨hm1, ?_⟩, ⟨hm2, ?_⟩⟩
  · rw [he1, fracEtaTilde_def]
    exact (rpow_div_le_T_sub_div_mul_rpow hα_pos hα1 (Real.Gamma_pos_of_pos (by linarith [hH₁.1]))
      ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht.1 _))
  · rw [he2, fracEtaTilde_def]
    exact (rpow_div_le_T_sub_div_mul_rpow hα_pos hα2
      (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos hH₂.1))
        (Real.Gamma_pos_of_pos (by linarith [hH₂.1]))) ht).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.1 _))
/-- Verification that `(hurstFracKernel H₁, hurstFracKernel H₂)` satisfies `HasConvKernelBounds`
with `fracEta H₁ H₂ h₀` and constant exponent `fracAlpha H₁ H₂`. -/
theorem hasConvKernelBounds_hurstFracKernel {H₁ H₂ h₀ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀) :
    HasConvKernelBounds (hurstFracKernel H₁) (hurstFracKernel H₂) (fracEta H₁ H₂ h₀)
      (fun _ ↦ fracAlpha H₁ H₂) := by
  refine ⟨measurable_hurstFracKernel H₁, measurable_hurstFracKernel H₂,
    isAENonnegAntitoneOn_of_antitoneOn (fun _ hx ↦ (hurstFracKernel_pos hH₁.1 hx).le)
      (antitoneOn_hurstFracKernel hH₁),
    isAENonnegAntitoneOn_of_antitoneOn (fun _ hx ↦ (hurstFracKernel_pos (by linarith [hH₂.1])
      hx).le) (antitoneOn_hurstFracKernel ⟨by linarith [hH₂.1], hH₂.2⟩),
    fun T hT ↦ ⟨fracEta_pos hH₁ hH₂ hh₀ hT, fracAlpha_mem_Ioc hH₁ hH₂, fun t ht ↦ ?_⟩⟩
  obtain ⟨⟨hm1, hb1⟩, ⟨hm2, hb2⟩⟩ := memLpSlicePair_hurstFracKernel_fracEtaTilde hH₁ hH₂ ht
  have hle := mul_le_mul_of_nonneg_right (fracEtaTilde_lt_fracEta hH₁ hH₂ hh₀ hT).le
    (Real.rpow_nonneg ht.1 (fracAlpha H₁ H₂))
  exact ⟨⟨hm1, hb1.trans hle⟩, ⟨hm2, hb2.trans hle⟩⟩
private lemma memLpSlice_const_mul_nonneg {f : ℝ → ℝ} {p : ℝ≥0∞} {a b B c : ℝ} (hc : 0 ≤ c)
    (hf : MemLpSlice f p a b B) : MemLpSlice (fun u ↦ c * f u) p a b (c * B) :=
  ⟨hf.1.const_mul c, (toReal_eLpNorm_const_mul hc).le.trans (mul_le_mul_of_nonneg_left hf.2 hc)⟩
private lemma memLpSlice_inv_Gamma_mul {f : ℝ → ℝ} {p : ℝ≥0∞} {a b B cH : ℝ} (hGH : cH ∈ Ioo 0 1)
    (hB : 0 ≤ B) (hf : MemLpSlice f p a b B) :
    MemLpSlice (fun u ↦ (Real.Gamma cH)⁻¹ * f u) p a b B :=
  have h := memLpSlice_const_mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hGH.1).le) hf
  ⟨h.1, h.2.trans ((mul_le_mul_of_nonneg_right (inv_Gamma_le_one_of_mem_Ioc ⟨hGH.1, hGH.2.le⟩)
    hB).trans_eq (one_mul B))⟩
private lemma scaled_sinc_measurable_and_antitone {H h : ℝ} (hH : H ∈ Ioo (-1 / 2) (1 / 2))
    (hh : 0 < h) (M_neg M_pos : ℕ) :
    Measurable (fun t ↦ (Real.Gamma (H + 1 / 2))⁻¹ * sincFracQuad (1 / 2 - H) h M_neg M_pos t) ∧
      IsAENonnegAntitoneOn (fun t ↦ (Real.Gamma (H + 1 / 2))⁻¹ *
        sincFracQuad (1 / 2 - H) h M_neg M_pos t) (Ioi 0) := by
  have hG := inv_nonneg.mpr (Real.Gamma_pos_of_pos (by linarith [hH.1] : 0 < H + 1 / 2)).le
  exact ⟨(continuous_const.mul (continuous_sincFracQuad _ _ _ _)).measurable,
    isAENonnegAntitoneOn_of_antitoneOn
      (fun t _ ↦ mul_nonneg hG (sincFracQuad_pos (by linarith [hH.2]) hh _ _ t).le)
      (fun s hs t ht hst ↦ mul_le_mul_of_nonneg_left
        (sincFracQuad_antitoneOn (by linarith [hH.2]) hh.le _ _ hs ht hst) hG)⟩
private lemma hasUnifConvKernelApproxWith_fracSincKernel_of_param {Ξ : Type*} [Nonempty Ξ]
    {H₁ H₂ h₀ δ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀)
    {hParam βParam : Ξ → ℝ} (hh : ∀ ξ, hParam ξ ∈ Ioc 0 h₀) :
    HasUnifConvKernelApproxWith (fun ξ ↦ fracSincKernel1 H₁ δ (hParam ξ) (βParam ξ))
      (fun ξ ↦ fracSincKernel2 H₂ δ (hParam ξ) (βParam ξ))
      (fun t ↦ (1 + 2 * h₀) * hurstFracKernel H₁ t) (fun t ↦ (1 + 2 * h₀) * hurstFracKernel H₂ t)
      (fracEta H₁ H₂ h₀) (fun _ ↦ fracAlpha H₁ H₂) := by
  have hH₂_full : H₂ ∈ Ioo (-1 / 2) (1 / 2) := ⟨by linarith [hH₂.1], hH₂.2⟩
  have hc_pos : 0 < 1 + 2 * h₀ := by positivity
  refine ⟨inferInstance, fun ξ ↦ ?_, measurable_const.mul (measurable_hurstFracKernel H₁),
    measurable_const.mul (measurable_hurstFracKernel H₂),
    fun x hx ↦ ⟨mul_nonneg hc_pos.le (hurstFracKernel_pos hH₁.1 hx).le,
      mul_nonneg hc_pos.le (hurstFracKernel_pos hH₂_full.1 hx).le⟩,
    fun s hs t ht hst ↦ mul_le_mul_of_nonneg_left (antitoneOn_hurstFracKernel hH₁ hs ht hst)
      hc_pos.le,
    fun s hs t ht hst ↦ mul_le_mul_of_nonneg_left (antitoneOn_hurstFracKernel hH₂_full hs ht hst)
      hc_pos.le,
    fun ξ ↦ ⟨(ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
        fracSincKernel1_le_hurstFracKernel hH₁ (hh ξ) hx,
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦
        fracSincKernel2_le_hurstFracKernel hH₂_full (hh ξ) hx⟩,
    fun T hT ↦ ⟨fracEta_pos hH₁ hH₂ hh₀ hT, fracAlpha_mem_Ioc hH₁ hH₂, fun t ht ↦ ?_⟩⟩
  · dsimp only; rw [fracSincKernel1_def, fracSincKernel2_def]
    obtain ⟨hm1, ha1⟩ := scaled_sinc_measurable_and_antitone hH₁ (hh ξ).1 _ _
    obtain ⟨hm2, ha2⟩ := scaled_sinc_measurable_and_antitone hH₂_full (hh ξ).1 _ _
    exact ⟨hm1, hm2, ha1, ha2⟩
  · obtain ⟨hs1, hs2⟩ := memLpSlicePair_hurstFracKernel_fracEtaTilde hH₁ hH₂ ht
    have hmul1 := memLpSlice_const_mul_nonneg hc_pos.le hs1
    have hmul2 := memLpSlice_const_mul_nonneg hc_pos.le hs2
    have heq : (1 + 2 * h₀) * (fracEtaTilde H₁ H₂ T * t ^ fracAlpha H₁ H₂) =
        fracEta H₁ H₂ h₀ T * t ^ fracAlpha H₁ H₂ := by rw [fracEta_def]; ring
    exact ⟨⟨hmul1.1, hmul1.2.trans_eq heq⟩, ⟨hmul2.1, hmul2.2.trans_eq heq⟩⟩
/-- Explicit majorant `HasUnifConvKernelApproxWith` over `FracSincIndex H₁ H₂ h₀`. -/
theorem hasUnifConvKernelApproxWith_fracSincKernel {H₁ H₂ h₀ δ : ℝ}
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀) :
    HasUnifConvKernelApproxWith
      (fun ξ : FracSincIndex H₁ H₂ h₀ ↦ fracSincKernel1 H₁ δ ξ.1.1 ξ.1.2)
      (fun ξ : FracSincIndex H₁ H₂ h₀ ↦ fracSincKernel2 H₂ δ ξ.1.1 ξ.1.2)
      (fun t ↦ (1 + 2 * h₀) * hurstFracKernel H₁ t) (fun t ↦ (1 + 2 * h₀) * hurstFracKernel H₂ t)
      (fracEta H₁ H₂ h₀) (fun _ ↦ fracAlpha H₁ H₂) := by
  have := nonempty_fracSincIndex hH₁ hH₂ hh₀
  exact hasUnifConvKernelApproxWith_fracSincKernel_of_param hH₁ hH₂ hh₀ (fun ξ ↦ ξ.2.1)
/-- Verification of `HasUnifConvKernelApprox` for `(fracSincKernel1, fracSincKernel2)` over
`FracSincIndex H₁ H₂ h₀` with `(fracEta H₁ H₂ h₀, fun _ ↦ fracAlpha H₁ H₂)`. -/
theorem hasUnifConvKernelApprox_fracSincKernel {H₁ H₂ h₀ δ : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀) :
    HasUnifConvKernelApprox (fun ξ : FracSincIndex H₁ H₂ h₀ ↦ fracSincKernel1 H₁ δ ξ.1.1 ξ.1.2)
      (fun ξ : FracSincIndex H₁ H₂ h₀ ↦ fracSincKernel2 H₂ δ ξ.1.1 ξ.1.2)
      (fracEta H₁ H₂ h₀) (fun _ ↦ fracAlpha H₁ H₂) :=
  ⟨_, _, hasUnifConvKernelApproxWith_fracSincKernel hH₁ hH₂ hh₀⟩
/-- Fixed-`β` step-indexed verification of `HasUnifConvKernelApprox` over `Ioc 0 h₀`. -/
theorem hasUnifConvKernelApprox_fracSincKernel_step {H₁ H₂ h₀ δ : ℝ} (β : ℝ)
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀) :
    HasUnifConvKernelApprox (fun h : Ioc 0 h₀ ↦ fracSincKernel1 H₁ δ h.1 β)
      (fun h : Ioc 0 h₀ ↦ fracSincKernel2 H₂ δ h.1 β) (fracEta H₁ H₂ h₀)
      (fun _ ↦ fracAlpha H₁ H₂) := by
  have : Nonempty (Ioc 0 h₀) := ⟨⟨h₀, hh₀, le_rfl⟩⟩
  exact ⟨_, _, hasUnifConvKernelApproxWith_fracSincKernel_of_param hH₁ hH₂ hh₀ (fun h ↦ h.2)⟩

/-! ### Calibrated step and node error bounds and Hölder convolution kernel verification -/

private lemma calib_param_drift {H₁ H₂ β : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (_hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) :
    (1 / 2 - H₁) ∈ Ioo 0 1 ∧ (1 : ℝ) ∈ Ico 1 (1 / 2 - H₁)⁻¹ ∧
      β ∈ Ico 0 (1 / 1 - (1 / 2 - H₁)) ∧ (H₁ + 1 / 2) ∈ Ioo 0 1 := by
  have hγ : 1 / 2 - H₁ ∈ Ioo 0 1 := ⟨by linarith [hH₁.2], by linarith [hH₁.1]⟩
  have hα : fracAlpha H₁ H₂ ≤ H₁ + 1 / 2 := by rw [fracAlpha_def]; exact min_le_left _ _
  exact ⟨hγ, ⟨le_rfl, one_lt_inv_iff₀.mpr ⟨hγ.1, hγ.2⟩⟩, ⟨hβ.1, by linarith [hβ.2, hα]⟩,
    ⟨by linarith [hH₁.1], by linarith [hH₁.2]⟩⟩
private lemma calib_param_diffusion {H₁ H₂ β : ℝ} (_hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) :
    (1 / 2 - H₂) ∈ Ioo 0 1 ∧ (2 : ℝ) ∈ Ico 1 (1 / 2 - H₂)⁻¹ ∧
      β ∈ Ico 0 (1 / 2 - (1 / 2 - H₂)) ∧ (H₂ + 1 / 2) ∈ Ioo 0 1 := by
  have hγ : 1 / 2 - H₂ ∈ Ioo 0 1 := ⟨by linarith [hH₂.2], by linarith [hH₂.1]⟩
  have hα : fracAlpha H₁ H₂ ≤ H₂ := by rw [fracAlpha_def]; exact min_le_right _ _
  exact ⟨hγ, ⟨by norm_num, (lt_inv_comm₀ two_pos hγ.1).mpr (by linarith [hH₂.1])⟩,
    ⟨hβ.1, by linarith [hβ.2, hα]⟩, ⟨by linarith [hH₂.1], by linarith [hH₂.2]⟩⟩
private lemma mul_const_exp_rpow_mono {c C x u p : ℝ} (hcC : c ≤ C) (hu : 0 ≤ u) :
    3 * c * Real.exp x * u ^ p ≤ 3 * C * Real.exp x * u ^ p :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
    (Real.rpow_nonneg hu p)
/-- Calibrated `h`-rate derivative `L^r(s, t)` error bound under `sincCalibMNeg` and
`sincCalibMPos`. -/
theorem sinc_calib_deriv_error_Lr_step_le {T γ h₀ r β δ h t s : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1)
    (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (ht : t ∈ Ioc 0 T) (hs : s ∈ Ioc 0 t) :
    MemLp (deriv (fun u ↦ fracPowerKernel γ u -
        sincFracQuad γ h (sincCalibMNeg γ δ h) (sincCalibMPos γ r β δ h) u))
      (ENNReal.ofReal r) (volume.restrict (Ioo s t)) ∧
      (eLpNorm (deriv (fun u ↦ fracPowerKernel γ u -
          sincFracQuad γ h (sincCalibMNeg γ δ h) (sincCalibMPos γ r β δ h) u))
        (ENNReal.ofReal r) (volume.restrict (Ioo s t))).toReal ≤
        3 * sincErrorConstIII T γ h₀ r β δ * Real.exp (-(π ^ 2 - δ) / h) * s ^ (β - 1) := by
  have hbase := sinc_trunc_deriv_error_Lr_explicit hT hγ hr hβ hδ hh (sincCalibMNeg γ δ h)
    (sincCalibMPos γ r β δ h) ht hs
  have htail : ∀ {α : ℝ} (K : ℕ), 0 < α → (π ^ 2 - δ) / (α * h ^ 2) ≤ (K : ℝ) →
      Real.exp (-α * (K : ℝ) * h) ≤ Real.exp (-(π ^ 2 - δ) / h) := fun {α} K hα hK ↦ by
    have hmul := mul_le_mul_of_nonneg_left hK (mul_nonneg hα.le hh.1.le)
    rw [show α * h * ((π ^ 2 - δ) / (α * h ^ 2)) = (π ^ 2 - δ) / h by
      field_simp [hα.ne', hh.1.ne']] at hmul
    exact Real.exp_le_exp.mpr (by linarith [show -α * (K : ℝ) * h = -(α * h * (K : ℝ)) by ring,
      show -(π ^ 2 - δ) / h = -((π ^ 2 - δ) / h) by ring, hmul])
  have hneg1 : Real.exp (-(γ + 1) * (sincCalibMNeg γ δ h : ℝ) * h) ≤
      Real.exp (-γ * (sincCalibMNeg γ δ h : ℝ) * h) :=
    Real.exp_le_exp.mpr (by nlinarith [hh.1, (Nat.cast_nonneg (sincCalibMNeg γ δ h) : (0 : ℝ) ≤ _)])
  have hc_pos := sincErrorConstIII_pos hT hγ (hh.1.trans_le hh.2) hr hβ hδ
  refine ⟨hbase.1, hbase.2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [htail (sincCalibMNeg γ δ h) hγ.1 (Nat.le_ceil _),
      htail (sincCalibMPos γ r β δ h) (sub_pos.mpr hβ.2) (Nat.le_ceil _)] :
      _ ≤ 3 * Real.exp (-(π ^ 2 - δ) / h)) hc_pos.le)
    (Real.rpow_nonneg hs.1.le _)).trans_eq (by ring))⟩
private lemma scaled_sinc_calib_error_step_le {T γ h₀ r β δ cH h t : ℝ} (hT : 0 < T)
    (hγ : γ ∈ Ioo 0 1) (hr : r ∈ Ico 1 γ⁻¹) (hβ : β ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2))
    (hh : h ∈ Ioc 0 h₀) (ht : t ∈ Icc 0 T) (hGH : cH ∈ Ioo 0 1) :
    MemLpSlice (fun u ↦ (Real.Gamma cH)⁻¹ *
        (fracPowerKernel γ u - sincFracQuad γ h (sincCalibMNeg γ δ h) (sincCalibMPos γ r β δ h) u))
      (ENNReal.ofReal r) 0 t
      (3 * sincErrorConstII T γ h₀ r β δ * Real.exp (-(π ^ 2 - δ) / h) * t ^ β) := by
  have hc_pos := sincErrorConstII_pos hT hγ (hh.1.trans_le hh.2) hr hβ hδ
  have hB_nn : 0 ≤ 3 * sincErrorConstII T γ h₀ r β δ * Real.exp (-(π ^ 2 - δ) / h) * t ^ β :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc_pos.le) (Real.exp_pos _).le)
      (Real.rpow_nonneg ht.1 β)
  rcases ht.1.eq_or_lt with rfl | ht_pos; · exact ⟨by simp, by simpa using hB_nn⟩
  have hmem0 := (sinc_trunc_error_Lr_Icc_explicit hT hγ hr hβ hδ hh (sincCalibMNeg γ δ h)
    (sincCalibMPos γ r β δ h) ⟨ht_pos, ht.2⟩ ⟨le_rfl, ht_pos.le⟩).1
  have hstep := sinc_calib_error_Lr_step_le hT hγ hr hβ hδ hh ⟨ht_pos, ht.2⟩ ⟨le_rfl, ht_pos.le⟩
  rw [sub_zero] at hstep; exact memLpSlice_inv_Gamma_mul hGH hB_nn ⟨hmem0, hstep⟩
/-- Calibrated `h`-rate `L¹(0, t)` error bound for `hurstFracKernel H₁ - fracSincKernel1`. -/
theorem fracSincKernel1_error_L1_step_le {T H₁ H₂ h₀ β δ h t : ℝ} (hT : 0 < T)
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (ht : t ∈ Icc 0 T) : MemLpSlice (fun u ↦ hurstFracKernel H₁ u - fracSincKernel1 H₁ δ h β u) 1
      0 t (3 * sincErrorConstII T (1 / 2 - H₁) h₀ 1 β δ * Real.exp (-(π ^ 2 - δ) / h) * t ^ β) := by
  obtain ⟨hγ, hr, hβ', hGH⟩ := calib_param_drift hH₁ hH₂ hβ
  simpa only [ENNReal.ofReal_one, hurstFracKernel_apply, fracSincKernel1_apply, fracSincMNeg_def,
    fracSincMPos1_def, mul_sub] using scaled_sinc_calib_error_step_le hT hγ hr hβ' hδ hh ht hGH
/-- Calibrated `h`-rate `L²(0, t)` error bound for `hurstFracKernel H₂ - fracSincKernel2`. -/
theorem fracSincKernel2_error_L2_step_le {T H₁ H₂ h₀ β δ h t : ℝ} (hT : 0 < T)
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (ht : t ∈ Icc 0 T) : MemLpSlice (fun u ↦ hurstFracKernel H₂ u - fracSincKernel2 H₂ δ h β u) 2
      0 t (3 * sincErrorConstII T (1 / 2 - H₂) h₀ 2 β δ * Real.exp (-(π ^ 2 - δ) / h) * t ^ β) := by
  obtain ⟨hγ, hr, hβ', hGH⟩ := calib_param_diffusion hH₁ hH₂ hβ
  simpa only [ENNReal.ofReal_ofNat, hurstFracKernel_apply, fracSincKernel2_apply, fracSincMNeg_def,
    fracSincMPos2_def, mul_sub] using scaled_sinc_calib_error_step_le hT hγ hr hβ' hδ hh ht hGH
private lemma exp_neg_div_step_le_sincCalibNodes {H r β δ h : ℝ} (hH : H < 1 / 2)
    (hβ : β < 1 / r - 1 / 2 + H) (hrb : 0 < 1 / r - β) (hδ : δ < π ^ 2) (hh : 0 < h) :
    Real.exp (-(π ^ 2 - δ) / h) ≤ Real.exp (-sincRateFactor H β r δ *
      Real.sqrt ((sincCalibNodes (1 / 2 - H) r β δ h : ℝ) - 3)) := by
  set γ : ℝ := 1 / 2 - H; have hγ : 0 < γ := sub_pos.mpr hH
  have hα : 0 < 1 / r - γ - β := by dsimp [γ]; linarith
  have hlt := sincCalibNodes_lt hγ hα hδ hh
  rw [show γ⁻¹ + (1 / r - γ - β)⁻¹ = (1 / r - β) / (γ * (1 / r - γ - β)) by
    field_simp [hγ.ne', hα.ne']; ring] at hlt
  set C_rate : ℝ := ((π ^ 2 - δ) * γ * (1 / r - γ - β)) / (1 / r - β)
  have hC_pos : 0 < C_rate := div_pos (by have := sub_pos.mpr hδ; positivity) hrb
  have hsqrt_le : Real.sqrt C_rate * Real.sqrt ((sincCalibNodes γ r β δ h : ℝ) - 3) ≤
      (π ^ 2 - δ) / h := by
    rw [← Real.sqrt_mul hC_pos.le]
    exact (Real.sqrt_le_sqrt ((mul_lt_mul_of_pos_left (by linarith : (sincCalibNodes γ r β δ h : ℝ)
      - 3 < ((π ^ 2 - δ) / h ^ 2) * ((1 / r - β) / (γ * (1 / r - γ - β)))) hC_pos).le.trans_eq
      (by dsimp [C_rate]; field_simp [hγ.ne', hα.ne', hrb.ne', hh.ne']))).trans_eq
      (Real.sqrt_sq (div_pos (sub_pos.mpr hδ) hh).le)
  have hrf : sincRateFactor H β r δ = Real.sqrt C_rate := by
    rw [sincRateFactor_def]; congr 1; dsimp [C_rate, γ]; ring
  rw [hrf, neg_div]; exact Real.exp_le_exp.mpr (by linarith)
/-- Step-to-node exponential comparison for the drift sinc kernel (`j = 1`). -/
theorem exp_neg_div_step_le_fracSincNodes1 {H₁ H₂ β δ h : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) (hδ : δ < π ^ 2) (hh : 0 < h) :
    Real.exp (-(π ^ 2 - δ) / h) ≤
      Real.exp (-sincRateFactor H₁ β 1 δ * Real.sqrt ((fracSincNodes1 H₁ β δ h : ℝ) - 3)) := by
  have hα := (fracAlpha_mem_Ioo hH₁ hH₂).2
  have hα1 : fracAlpha H₁ H₂ ≤ H₁ + 1 / 2 := by rw [fracAlpha_def]; exact min_le_left _ _
  rw [fracSincNodes1_def]; exact exp_neg_div_step_le_sincCalibNodes hH₁.2
    (by linarith [hβ.2, hα1]) (by linarith [hβ.2, hα]) hδ hh
/-- Step-to-node exponential comparison for the diffusion sinc kernel (`j = 2`). -/
theorem exp_neg_div_step_le_fracSincNodes2 {H₁ H₂ β δ h : ℝ} (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2))
    (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) (hδ : δ < π ^ 2) (hh : 0 < h) :
    Real.exp (-(π ^ 2 - δ) / h) ≤
      Real.exp (-sincRateFactor H₂ β 2 δ * Real.sqrt ((fracSincNodes2 H₂ β δ h : ℝ) - 3)) := by
  have hα := (fracAlpha_mem_Ioo hH₁ hH₂).2
  have hα2 : fracAlpha H₁ H₂ ≤ H₂ := by rw [fracAlpha_def]; exact min_le_right _ _
  rw [fracSincNodes2_def]; exact exp_neg_div_step_le_sincCalibNodes hH₂.2
    (by linarith [hβ.2, hα2]) (by linarith [hβ.2, hα]) hδ hh
/-- Calibrated `N₁`-node-rate `L¹(0, t)` error bound for `hurstFracKernel H₁ - fracSincKernel1`. -/
theorem fracSincKernel1_error_L1_nodes_le {T H₁ H₂ h₀ β δ h t : ℝ} (hT : 0 < T)
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (ht : t ∈ Icc 0 T) : MemLpSlice (fun u ↦ hurstFracKernel H₁ u - fracSincKernel1 H₁ δ h β u) 1
      0 t (3 * sincErrorConstII T (1 / 2 - H₁) h₀ 1 β δ *
        Real.exp (-sincRateFactor H₁ β 1 δ * Real.sqrt ((fracSincNodes1 H₁ β δ h : ℝ) - 3)) *
        t ^ β) := by
  obtain ⟨hγ, hr, hβ', _⟩ := calib_param_drift hH₁ hH₂ hβ
  have hc_pos := sincErrorConstII_pos hT hγ (hh.1.trans_le hh.2) hr hβ' hδ
  have hstep := fracSincKernel1_error_L1_step_le hT hH₁ hH₂ hβ hδ hh ht
  exact ⟨hstep.1, hstep.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_neg_div_step_le_fracSincNodes1 hH₁ hH₂ hβ hδ.2 hh.1)
      (mul_nonneg (by norm_num) hc_pos.le)) (Real.rpow_nonneg ht.1 β))⟩
/-- Calibrated `N₂`-node-rate `L²(0, t)` error bound for `hurstFracKernel H₂ - fracSincKernel2`. -/
theorem fracSincKernel2_error_L2_nodes_le {T H₁ H₂ h₀ β δ h t : ℝ} (hT : 0 < T)
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2))
    (hβ : β ∈ Ico 0 (fracAlpha H₁ H₂)) (hδ : δ ∈ Ioo 0 (π ^ 2)) (hh : h ∈ Ioc 0 h₀)
    (ht : t ∈ Icc 0 T) : MemLpSlice (fun u ↦ hurstFracKernel H₂ u - fracSincKernel2 H₂ δ h β u) 2
      0 t (3 * sincErrorConstII T (1 / 2 - H₂) h₀ 2 β δ *
        Real.exp (-sincRateFactor H₂ β 2 δ * Real.sqrt ((fracSincNodes2 H₂ β δ h : ℝ) - 3)) *
        t ^ β) := by
  obtain ⟨hγ, hr, hβ', _⟩ := calib_param_diffusion hH₁ hH₂ hβ
  have hc_pos := sincErrorConstII_pos hT hγ (hh.1.trans_le hh.2) hr hβ' hδ
  have hstep := fracSincKernel2_error_L2_step_le hT hH₁ hH₂ hβ hδ hh ht
  exact ⟨hstep.1, hstep.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_neg_div_step_le_fracSincNodes2 hH₁ hH₂ hβ hδ.2 hh.1)
      (mul_nonneg (by norm_num) hc_pos.le)) (Real.rpow_nonneg ht.1 β))⟩
/-- Combined `h`-independent constant `c_T = c₁'' ∨ c₂'' ∨ c₁''' ∨ c₂'''` for Hölder bounds. -/
def fracSincHolderConst (H₁ H₂ h₀ β_star δ T : ℝ) : ℝ :=
  max (max (sincErrorConstII T (1 / 2 - H₁) h₀ 1 β_star δ)
      (sincErrorConstII T (1 / 2 - H₂) h₀ 2 β_star δ))
    (max (sincErrorConstIII T (1 / 2 - H₁) h₀ 1 β_star δ)
      (sincErrorConstIII T (1 / 2 - H₂) h₀ 2 β_star δ))
/-- Definitional equation for `fracSincHolderConst`. -/
@[simp, grind =] theorem fracSincHolderConst_def (H₁ H₂ h₀ β_star δ T : ℝ) :
    fracSincHolderConst H₁ H₂ h₀ β_star δ T =
      max (max (sincErrorConstII T (1 / 2 - H₁) h₀ 1 β_star δ)
          (sincErrorConstII T (1 / 2 - H₂) h₀ 2 β_star δ))
        (max (sincErrorConstIII T (1 / 2 - H₁) h₀ 1 β_star δ)
          (sincErrorConstIII T (1 / 2 - H₂) h₀ 2 β_star δ)) := by rfl
/-- Strict positivity of `fracSincHolderConst H₁ H₂ h₀ β_star δ T` on its parameter domain. -/
theorem fracSincHolderConst_pos {H₁ H₂ h₀ β_star δ T : ℝ} (hT : 0 < T)
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀)
    (hδ : δ ∈ Ioo 0 (π ^ 2)) (hβ : β_star ∈ Ioo 0 (fracAlpha H₁ H₂)) :
    0 < fracSincHolderConst H₁ H₂ h₀ β_star δ T := by
  obtain ⟨hγ, hr, hβ', _⟩ := calib_param_drift hH₁ hH₂ ⟨hβ.1.le, hβ.2⟩; rw [fracSincHolderConst_def]
  exact (sincErrorConstII_pos hT hγ hh₀ hr hβ' hδ).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
private def scaledSincDeriv (γ r β_star δ cH h u : ℝ) : ℝ :=
  (Real.Gamma cH)⁻¹ * (-γ * (fracPowerKernel (γ + 1) u -
    sincFracQuad (γ + 1) h (sincCalibMNeg γ δ h) (sincCalibMPos γ r β_star δ h) u))
private lemma scaled_sinc_deriv_props {T γ h₀ r β_star δ cH h : ℝ} (hT : 0 < T) (hγ : γ ∈ Ioo 0 1)
    (hr : r ∈ Ico 1 γ⁻¹) (hβ : β_star ∈ Ico 0 (1 / r - γ)) (hδ : δ ∈ Ioo 0 (π ^ 2))
    (hh : h ∈ Ioc 0 h₀) (hGH : cH ∈ Ioo 0 1) :
    ContinuousOn (scaledSincDeriv γ r β_star δ cH h) (Ioo 0 T) ∧
      (∀ u ∈ Ioo 0 T, HasDerivAt (fun x ↦ (Real.Gamma cH)⁻¹ * fracPowerKernel γ x -
        (Real.Gamma cH)⁻¹ * sincFracQuad γ h (sincCalibMNeg γ δ h)
          (sincCalibMPos γ r β_star δ h) x) (scaledSincDeriv γ r β_star δ cH h u) u) ∧
      ∀ u ∈ Ioo 0 T, MemLpSlice (scaledSincDeriv γ r β_star δ cH h) (ENNReal.ofReal r) u T
        (3 * sincErrorConstIII T γ h₀ r β_star δ * Real.exp (-(π ^ 2 - δ) / h) * u ^ (β_star - 1))
        := by
  have hd_cont : ContinuousOn (scaledSincDeriv γ r β_star δ cH h) (Ioo 0 T) := by
    unfold scaledSincDeriv; rw [fracPowerKernel_def]
    exact continuousOn_const.mul (continuousOn_const.mul
      (((continuousOn_id' (Ioo 0 T)).rpow_const fun x hx ↦ Or.inl hx.1.ne').sub
        (continuous_sincFracQuad _ _ _ _).continuousOn))
  refine ⟨hd_cont, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hd0 := hasDerivAt_fracPowerKernel_sub_sincFracQuad hγ.1 h
      (sincCalibMNeg γ δ h) (sincCalibMPos γ r β_star δ h) hu.1
    simp only [← mul_sub]; refine (hd0.const_mul (Real.Gamma cH)⁻¹).congr_deriv ?_
    unfold scaledSincDeriv; rw [fracPowerKernel_apply]; ring
  · have hcal := sinc_calib_deriv_error_Lr_step_le hT hγ hr hβ hδ hh ⟨hT, le_rfl⟩ ⟨hu.1, hu.2.le⟩
    have hae : scaledSincDeriv γ r β_star δ cH h =ᵐ[volume.restrict (Ioo u T)] fun x ↦
        (Real.Gamma cH)⁻¹ * deriv (fun y ↦ fracPowerKernel γ y -
          sincFracQuad γ h (sincCalibMNeg γ δ h) (sincCalibMPos γ r β_star δ h) y) x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; unfold scaledSincDeriv
      rw [deriv_fracPowerKernel_sub_sincFracQuad hγ.1 h _ _ (hu.1.trans hx.1)]
    have hc3_pos := sincErrorConstIII_pos hT hγ (hh.1.trans_le hh.2) hr hβ hδ
    have hsc := memLpSlice_inv_Gamma_mul hGH
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc3_pos.le) (Real.exp_pos _).le)
        (Real.rpow_nonneg hu.1.le _)) ⟨hcal.1, hcal.2⟩
    exact ⟨hsc.1.ae_eq hae.symm, by rw [eLpNorm_congr_ae hae]; exact hsc.2⟩
/-- Verification of `HasConvWeakDerivTailBound` on `(0, T)` for fractional sinc kernels. -/
theorem hasConvWeakDerivTailBound_fracSincKernel {H₁ H₂ h₀ β_star δ T : ℝ} (hT : 0 < T)
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀)
    (hδ : δ ∈ Ioo 0 (π ^ 2)) (hβ : β_star ∈ Ioo 0 (fracAlpha H₁ H₂)) :
    HasConvWeakDerivTailBound (hurstFracKernel H₁) (hurstFracKernel H₂)
      (fun h : Ioc 0 h₀ ↦ fracSincKernel1 H₁ δ h.1 β_star)
      (fun h : Ioc 0 h₀ ↦ fracSincKernel2 H₂ δ h.1 β_star) T
      (fun h : Ioc 0 h₀ ↦ 3 * fracSincHolderConst H₁ H₂ h₀ β_star δ T *
        Real.exp (-(π ^ 2 - δ) / h.1))
      (fun u ↦ u ^ (β_star - 1)) β_star β_star⁻¹ := by
  have hβ_Ico : β_star ∈ Ico 0 (fracAlpha H₁ H₂) := ⟨hβ.1.le, hβ.2⟩
  have hβ_Ioc : β_star ∈ Ioc 0 1 := ⟨hβ.1, hβ.2.le.trans (fracAlpha_mem_Ioc hH₁ hH₂).2⟩
  obtain ⟨hγ1, hr1, hβ1, hGH1⟩ := calib_param_drift hH₁ hH₂ hβ_Ico
  obtain ⟨hγ2, hr2, hβ2, hGH2⟩ := calib_param_diffusion hH₁ hH₂ hβ_Ico
  have hcT_pos := fracSincHolderConst_pos hT hH₁ hH₂ hh₀ hδ hβ
  have P1 := fun h : Ioc 0 h₀ ↦ scaled_sinc_deriv_props hT hγ1 hr1 hβ1 hδ h.2 hGH1
  have P2 := fun h : Ioc 0 h₀ ↦ scaled_sinc_deriv_props hT hγ2 hr2 hβ2 hδ h.2 hGH2
  refine hasConvWeakDerivTailBound_of_hasDerivAt_rpow_tail
    (d₁ := fun h ↦ scaledSincDeriv (1 / 2 - H₁) 1 β_star δ (H₁ + 1 / 2) h.1)
    (d₂ := fun h ↦ scaledSincDeriv (1 / 2 - H₂) 2 β_star δ (H₂ + 1 / 2) h.1)
    hT hβ_Ioc (fun _ ↦ by positivity) (fun h ↦ (P1 h).1) (fun h u hu ↦ ?_) (fun h u hu ↦ ?_)
    (fun h ↦ (P2 h).1) (fun h u hu ↦ ?_) (fun h u hu ↦ ?_)
  · simpa only [hurstFracKernel_apply, fracSincKernel1_apply, fracSincMNeg_def, fracSincMPos1_def]
      using (P1 h).2.1 u hu
  · obtain ⟨hm, hbd⟩ := (P1 h).2.2 u hu; rw [ENNReal.ofReal_one] at hm hbd
    refine ⟨hm, hbd.trans (mul_const_exp_rpow_mono ?_ hu.1.le)⟩
    rw [fracSincHolderConst_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  · simpa only [hurstFracKernel_apply, fracSincKernel2_apply, fracSincMNeg_def, fracSincMPos2_def]
      using (P2 h).2.1 u hu
  · obtain ⟨hm, hbd⟩ := (P2 h).2.2 u hu; rw [ENNReal.ofReal_ofNat] at hm hbd
    refine ⟨hm, hbd.trans (mul_const_exp_rpow_mono ?_ hu.1.le)⟩
    rw [fracSincHolderConst_def]; exact (le_max_right _ _).trans (le_max_right _ _)
/-- Verification of `HasConvKernelHolderApprox` for `(hurstFracKernel H₁, hurstFracKernel H₂)`
and `(fracSincKernel1 · · · β_star, fracSincKernel2 · · · β_star)` over `Ioc 0 h₀`. -/
theorem hasConvKernelHolderApprox_fracSincKernel {H₁ H₂ h₀ β_star δ : ℝ}
    (hH₁ : H₁ ∈ Ioo (-1 / 2) (1 / 2)) (hH₂ : H₂ ∈ Ioo 0 (1 / 2)) (hh₀ : 0 < h₀)
    (hδ : δ ∈ Ioo 0 (π ^ 2)) (hβ : β_star ∈ Ioo 0 (fracAlpha H₁ H₂)) :
    HasConvKernelHolderApprox (hurstFracKernel H₁) (hurstFracKernel H₂)
      (fun h : Ioc 0 h₀ ↦ fracSincKernel1 H₁ δ h.1 β_star)
      (fun h : Ioc 0 h₀ ↦ fracSincKernel2 H₂ δ h.1 β_star)
      (fracEta H₁ H₂ h₀) (fun _ ↦ fracAlpha H₁ H₂) (fun _ ↦ β_star⁻¹) (fun _ ↦ β_star)
      (fun T h ↦ 3 * fracSincHolderConst H₁ H₂ h₀ β_star δ T * Real.exp (-(π ^ 2 - δ) / h.1))
      (fun _ u ↦ u ^ (β_star - 1)) := by
  rw [hasConvKernelHolderApprox_iff]
  have hβ_Ico : β_star ∈ Ico 0 (fracAlpha H₁ H₂) := ⟨hβ.1.le, hβ.2⟩
  refine ⟨hasConvKernelBounds_hurstFracKernel hH₁ hH₂ hh₀,
    hasUnifConvKernelApprox_fracSincKernel_step β_star hH₁ hH₂ hh₀,
    fun T hT ↦ ⟨fun h t ht ↦ ?_, hasConvWeakDerivTailBound_fracSincKernel hT hH₁ hH₂ hh₀ hδ hβ⟩⟩
  have hs1 := fracSincKernel1_error_L1_step_le hT hH₁ hH₂ hβ_Ico hδ h.2 ht
  have hs2 := fracSincKernel2_error_L2_step_le hT hH₁ hH₂ hβ_Ico hδ h.2 ht
  refine ⟨⟨hs1.1, hs1.2.trans (mul_const_exp_rpow_mono ?_ ht.1)⟩,
    ⟨hs2.1, hs2.2.trans (mul_const_exp_rpow_mono ?_ ht.1)⟩⟩
  · rw [fracSincHolderConst_def]; exact (le_max_left _ _).trans (le_max_left _ _)
  · rw [fracSincHolderConst_def]; exact (le_max_right _ _).trans (le_max_left _ _)

end Papers.arxiv_2609_17472
end
