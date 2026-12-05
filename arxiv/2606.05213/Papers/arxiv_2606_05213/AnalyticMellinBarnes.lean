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

public import Papers.arxiv_2606_05213.Defs
public import PaperLib.Analysis.FoxWright.Subordination
public import PaperLib.Analysis.MellinTransform.Inversion
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic Mellin--Barnes Framework (`arXiv:2606.05213v1`)

This module proves the analytic Mellin--Barnes results of Dattoli, Ricci, and Severati
(`arXiv:2606.05213v1`) under standard Lean axioms:

1. Mellin transforms of the exponential and rational Borel jump kernels and the spectral
   transmutation identity between their Mellin--Barnes pairings.
2. The Mellin transform and Mellin--Barnes contour representations of the cyclic exponential
   `I_n(η) = E_{1/n, 1}(η)` on the negative real axis and in the maximal open sector
   `|arg(-η)| < π (1 - 1 / (2 n))`, together with the dilation `t = n s`.
3. Kernel splitting identities for `π / sin(n π s)`: the valid cubic splitting (`n = 3`), a
   concrete disproof of the paper's quadratic `csc` splitting (`n = 2`), and two corrected
   quadratic identities (`cot` and exponential-weighted `csc`).
4. Evaluation of the spectral umbral Fourier transform of a centered Gaussian.
-/

namespace Papers.arxiv_2606_05213

public section

open Complex MeasureTheory Set Filter
open scoped Real Topology

/-! ### Mellin Jump Kernels and Spectral Transmutation -/

private lemma hasMellin_exp_neg_one {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun z : ℝ ↦ Complex.exp (-(z : ℂ))) s (Complex.Gamma s) := by
  have hconv : MellinConvergent (fun z : ℝ ↦ Complex.exp (-(z : ℂ))) s := by
    refine (Complex.GammaIntegral_convergent hs).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun z _ ↦ ?_
    simp only [smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  refine ⟨hconv, ?_⟩
  rw [mellin, Complex.Gamma_eq_integral hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
  simp only [smul_eq_mul, Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]

/-- Mellin representation of the exponential Borel jump kernel: for `r > 0` and `Re t < 0`,
`ℳ[z ↦ exp(-r z)](-t) = r^t Γ(-t) = J_exp(t; -r)`. -/
theorem hasMellin_exp_jumpKernel {r : ℝ} (hr : 0 < r) {t : ℂ} (ht : t.re < 0) :
    HasMellin (fun z : ℝ ↦ Complex.exp (-(r : ℂ) * (z : ℂ))) (-t)
      (jumpKernelExp t (-(r : ℂ))) := by
  have hre : 0 < (-t).re := by simp [ht]
  have h1 := hasMellin_exp_neg_one hre
  have hfun : (fun z : ℝ ↦ Complex.exp (-(r : ℂ) * (z : ℂ))) =
      fun z : ℝ ↦ Complex.exp (-((r * z : ℝ) : ℂ)) := by
    ext z; push_cast; ring_nf
  rw [hfun, jumpKernelExp_def, neg_neg]
  refine ⟨(MellinConvergent.comp_mul_left hr).mpr h1.1, ?_⟩
  rw [mellin_comp_mul_left (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) (-t) hr, h1.2, smul_eq_mul,
    neg_neg]

private lemma hasMellin_one_add_cpow_neg {α : ℝ} {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < α) :
    HasMellin (fun w : ℝ ↦ ((1 + w : ℝ) : ℂ) ^ (-(α : ℂ))) s
      (Complex.Gamma s * Complex.Gamma ((α : ℂ) - s) / Complex.Gamma (α : ℂ)) := by
  have hconv : MellinConvergent (fun w : ℝ ↦ ((1 + w : ℝ) : ℂ) ^ (-(α : ℂ))) s := by
    have hcont : ContinuousOn (fun w : ℝ ↦ ((1 + w : ℝ) : ℂ) ^ (-(α : ℂ))) (Ioi 0) := by
      refine ContinuousOn.cpow_const (by fun_prop) fun w hw ↦ ?_
      exact Or.inl (by simp; linarith [show (0 : ℝ) < w from hw])
    have htop : (fun w : ℝ ↦ ((1 + w : ℝ) : ℂ) ^ (-(α : ℂ))) =O[atTop] (· ^ (-α)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
      have h1w : 0 < 1 + w := by linarith
      rw [one_mul, Complex.norm_cpow_eq_rpow_re_of_pos h1w, Complex.neg_re, Complex.ofReal_re,
        Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hw _)]
      exact Real.rpow_le_rpow_of_nonpos hw (by linarith) (by linarith)
    have hbot : (fun w : ℝ ↦ ((1 + w : ℝ) : ℂ) ^ (-(α : ℂ))) =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : (0 : ℝ) < w := hw
      have h1w : 0 < 1 + w := by linarith
      rw [one_mul, Complex.norm_cpow_eq_rpow_re_of_pos h1w, Complex.neg_re, Complex.ofReal_re,
        neg_zero, Real.rpow_zero, norm_one]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact mellinConvergent_of_isBigO_rpow (hcont.locallyIntegrableOn measurableSet_Ioi)
      htop hs1 hbot (by simpa)
  refine ⟨hconv, ?_⟩
  have hαs : 0 < ((α : ℂ) - s).re := by simp [hs1]
  have hbeta := Complex.betaIntegral_eq_Gamma_mul_div s ((α : ℂ) - s) hs0 hαs
  rw [show s + ((α : ℂ) - s) = (α : ℂ) by ring] at hbeta
  rw [← hbeta]
  rw [mellin, Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  let φ : ℝ → ℝ := fun u ↦ u / (1 - u)
  have himg : φ '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext w
    simp only [mem_image, mem_Ioo, mem_Ioi, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact div_pos hu0 (sub_pos.mpr hu1)
    · intro hw
      refine ⟨w / (1 + w), ⟨div_pos hw (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩,
        ?_⟩
      have h1w : (1 + w : ℝ) ≠ 0 := by linarith
      field_simp [h1w]
      ring
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ ((1 - u) ^ 2)⁻¹ (Ioo 0 1) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.ne'
    have hden : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ ↦ x / (1 - x))
        ((1 * (1 - u) - u * (-1)) / (1 - u) ^ 2) u :=
      (hasDerivAt_id u).div hden h1u
    have hval : (1 * (1 - u) - u * (-1)) / (1 - u) ^ 2 = ((1 - u) ^ 2)⁻¹ := by
      field_simp [h1u]; ring
    rw [hval] at h1
    exact h1.hasDerivWithinAt
  have hinj : InjOn φ (Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 : 1 - u₁ ≠ 0 := sub_ne_zero.mpr hu₁.2.ne'
    have h2 : 1 - u₂ ≠ 0 := sub_ne_zero.mpr hu₂.2.ne'
    dsimp only [φ] at heq
    rw [div_eq_div_iff h1 h2] at heq
    linarith
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hu0 : 0 < u := hu.1
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have h1u_ne : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1u.ne'
  have hφ_eq : (φ u : ℂ) = (u : ℂ) / ((1 - u : ℝ) : ℂ) := by
    simp only [φ, Complex.ofReal_div]
  have h1φ : ((1 + φ u : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ)⁻¹ := by
    have hreal : 1 + φ u = (1 - u)⁻¹ := by
      dsimp only [φ]; field_simp [h1u.ne']; ring
    rw [hreal, Complex.ofReal_inv]
  have habs : |((1 - u) ^ 2)⁻¹| = (1 - u) ^ (-2 : ℝ) := by
    rw [abs_of_pos (inv_pos.mpr (sq_pos_of_pos h1u)), Real.rpow_neg h1u.le, Real.rpow_two]
  have harg_ne : ((1 - u : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg h1u.le]; exact Real.pi_pos.ne
  rw [habs, Complex.real_smul, smul_eq_mul, hφ_eq, h1φ]
  rw [div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_cpow_ofReal_nonneg hu0.le (inv_nonneg.mpr h1u.le), Complex.ofReal_inv]
  rw [Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_ne),
    Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_ne),
    ← Complex.cpow_neg, ← Complex.cpow_neg]
  rw [show -(-(α : ℂ)) = (α : ℂ) by ring]
  rw [Complex.ofReal_cpow h1u.le]
  rw [show (((-2 : ℝ) : ℂ)) = (-2 : ℂ) by norm_num]
  have hcomb : ((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) * (((u : ℂ) ^ (s - 1) *
      ((1 - u : ℝ) : ℂ) ^ (-(s - 1))) * ((1 - u : ℝ) : ℂ) ^ (α : ℂ)) =
      (u : ℂ) ^ (s - 1) * (((1 - u : ℝ) : ℂ) ^ (-2 : ℂ) *
        ((1 - u : ℝ) : ℂ) ^ (-(s - 1)) * ((1 - u : ℝ) : ℂ) ^ (α : ℂ)) := by ring
  rw [hcomb, ← Complex.cpow_add _ _ h1u_ne, ← Complex.cpow_add _ _ h1u_ne]
  congr 1
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  ring

/-- Mellin representation of the rational Borel jump kernel: for `r > 0` and `-1 < Re t < 0`,
`ℳ[z ↦ (1 + r z)⁻¹](-t) = -r^t π / sin(π t) = J_rat(t; -r)`. -/
theorem hasMellin_rat_jumpKernel {r : ℝ} (hr : 0 < r) {t : ℂ}
    (ht0 : -1 < t.re) (ht1 : t.re < 0) :
    HasMellin (fun z : ℝ ↦ (1 + (r : ℂ) * (z : ℂ))⁻¹) (-t)
      (jumpKernelRat t (-(r : ℂ))) := by
  have hs0 : 0 < (-t).re := by simp [ht1]
  have hs1 : (-t).re < (1 : ℝ) := by simp; linarith
  have h1 := hasMellin_one_add_cpow_neg (α := (1 : ℝ)) hs0 hs1
  have hbase : (fun w : ℝ ↦ ((1 + w : ℝ) : ℂ) ^ (-(1 : ℂ))) =
      fun w : ℝ ↦ (1 + (w : ℂ))⁻¹ := by
    ext w
    rw [Complex.cpow_neg_one, Complex.ofReal_add, Complex.ofReal_one]
  simp only [Complex.ofReal_one, Complex.Gamma_one, div_one] at h1
  rw [hbase] at h1
  have hfun : (fun z : ℝ ↦ (1 + (r : ℂ) * (z : ℂ))⁻¹) =
      fun z : ℝ ↦ (1 + ((r * z : ℝ) : ℂ))⁻¹ := by
    ext z; push_cast; rfl
  rw [hfun]
  refine ⟨(MellinConvergent.comp_mul_left hr).mpr h1.1, ?_⟩
  rw [mellin_comp_mul_left (fun w : ℝ ↦ (1 + (w : ℂ))⁻¹) (-t) hr, h1.2, smul_eq_mul, neg_neg,
    Complex.Gamma_mul_Gamma_one_sub (-t), jumpKernelRat_def, neg_neg]
  rw [mul_neg, Complex.sin_neg]
  ring

/-- Pointwise spectral duality between the exponential and rational Borel jump kernels:
`J_exp(t; η) = J_rat(t; η) / Γ(1 + t)` whenever `Γ(1 + t) ≠ 0`. -/
theorem jumpKernelExp_eq_jumpKernelRat_div_Gamma (t η : ℂ) (ht : Complex.Gamma (1 + t) ≠ 0) :
    jumpKernelExp t η = jumpKernelRat t η / Complex.Gamma (1 + t) := by
  rw [jumpKernelExp_def, jumpKernelRat_def]
  have href := Complex.Gamma_mul_Gamma_one_sub (-t)
  rw [sub_neg_eq_add, mul_neg, Complex.sin_neg] at href
  have hG : Complex.Gamma (-t) = -(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * t) /
      Complex.Gamma (1 + t) := by
    have h1 : Complex.Gamma (-t) = (Real.pi : ℂ) / -Complex.sin ((Real.pi : ℂ) * t) /
        Complex.Gamma (1 + t) := eq_div_of_mul_eq ht href
    rw [h1]
    ring
  rw [hG]
  ring

/-- Spectral transmutation of Mellin--Barnes pairings: pairing the exponential jump kernel with
`φ` equals pairing the rational jump kernel with `φ / Γ(1 + ·)` along any vertical abscissa
avoiding the negative integers `{-1, -2, ...}`. -/
theorem spectral_transmutation_pairing (c : ℝ) (hc : ∀ n : ℕ, c ≠ -(n : ℝ) - 1)
    (η : ℂ) (φ : ℂ → ℂ) :
    mellinBarnesPairing c (fun t ↦ jumpKernelExp t η) φ =
      mellinBarnesPairing c (fun t ↦ jumpKernelRat t η)
        (fun t ↦ φ t / Complex.Gamma (1 + t)) := by
  rw [mellinBarnesPairing_def, mellinBarnesPairing_def]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hG : Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_re, natCast_re] at hre
    exact hc m (by linarith)
  rw [jumpKernelExp_eq_jumpKernelRat_div_Gamma _ η hG]
  ring

/-! ### Mellin--Barnes Representation of `I_n(η) = E_{1/n, 1}(η)` and Dilation -/

private lemma integral_rpow_mul_exp_neg_mul {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * Real.exp (-r * x) = x ^ (-s) * Real.Gamma s := by
  have h1 := Real.Gamma_eq_integral hs
  have hcomp := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) (0 : ℝ) hx
  rw [mul_zero, ← h1] at hcomp
  have hfun : ∫ r in Ioi (0 : ℝ), r ^ (s - 1) * Real.exp (-r * x) =
      x ^ (1 - s) * ∫ r in Ioi (0 : ℝ), Real.exp (-(x * r)) * (x * r) ^ (s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [Real.mul_rpow hx.le (le_of_lt hr), show -r * x = -(x * r) by ring]
    have hpow : x ^ (1 - s) * x ^ (s - 1) = 1 := by
      rw [← Real.rpow_add hx]; simp
    calc r ^ (s - 1) * Real.exp (-(x * r))
        = (x ^ (1 - s) * x ^ (s - 1)) * (r ^ (s - 1) * Real.exp (-(x * r))) := by rw [hpow, one_mul]
      _ = x ^ (1 - s) * (Real.exp (-(x * r)) * (x ^ (s - 1) * r ^ (s - 1))) := by ring
  rw [hfun, hcomp, smul_eq_mul]
  have hpow : x ^ (1 - s) * x⁻¹ = x ^ (-s) := by
    rw [← Real.rpow_neg_one x, ← Real.rpow_add hx]
    congr 1; ring
  calc x ^ (1 - s) * (x⁻¹ * Real.Gamma s)
      = (x ^ (1 - s) * x⁻¹) * Real.Gamma s := by ring
    _ = x ^ (-s) * Real.Gamma s := by rw [hpow]

/-- Mellin transform of the negative-axis Mittag--Leffler function `r ↦ E_{1/n, 1}(-r)` for
`n ≥ 2` on the vertical strip `0 < Re z < 1`. -/
theorem hasMellin_mittagLeffler_inv_nat {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    HasMellin (fun r : ℝ ↦ (Real.mittagLeffler (1 / (n : ℝ)) 1 (-r) : ℂ)) z
      (Complex.Gamma z * Complex.Gamma (1 - z) / Complex.Gamma (1 - z / (n : ℂ))) := by
  let α : ℝ := 1 / (n : ℝ)
  let μ : ℝ := 1 - α
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hα0 : 0 < α := one_div_pos.mpr hn_pos
  have hα1 : α < 1 := (div_lt_one hn_pos).mpr hn_gt1
  have hμ : 0 < μ := sub_pos.mpr hα1
  have hαμ : α + μ = 1 := add_sub_cancel α 1
  let K : ℝ → ℝ := Real.wrightSubordKernel α μ
  let F : ℝ × ℝ → ℂ := fun p ↦
    (p.1 : ℂ) ^ (z - 1) * ((Real.exp (-p.1 * p.2) * K p.2 : ℝ) : ℂ)
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmeas_F : AEStronglyMeasurable F (ν.prod ν) := by
    have h1 : Measurable fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (z - 1) :=
      (Complex.continuous_ofReal.measurable.comp measurable_fst).pow_const (z - 1)
    have h2 : Measurable fun p : ℝ × ℝ ↦ ((Real.exp (-p.1 * p.2) * K p.2 : ℝ) : ℂ) := by
      refine Complex.continuous_ofReal.measurable.comp ?_
      refine Measurable.mul ?_ ((Real.measurable_wrightSubordKernel α μ).comp measurable_snd)
      exact Real.continuous_exp.measurable.comp (measurable_fst.neg.mul measurable_snd)
    exact (h1.mul h2).aestronglyMeasurable
  have hF_int : Integrable F (ν.prod ν) := by
    rw [integrable_prod_iff' hmeas_F]
    refine ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      have hxm : MellinConvergent (fun r : ℝ ↦ Complex.exp (-(x : ℂ) * (r : ℂ))) z := by
        have hm := (hasMellin_exp_jumpKernel (r := x) hx (t := -z) (by simp [hz0])).1
        simpa using hm
      have hsm := hxm.const_smul ((K x : ℝ) : ℂ)
      refine hsm.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ ?_)
      simp only [F, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
      ring_nf
    · have hK_int : IntegrableOn (fun x : ℝ ↦ x ^ (-z.re) * K x) (Ioi 0) volume :=
        Real.integrableOn_rpow_mul_wrightSubordKernel hα0 hα1 hμ (by linarith)
      refine (hK_int.const_mul (Real.Gamma z.re)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
      have hx_pos : (0 : ℝ) < x := hx
      have hnorm : ∫ r : ℝ, ‖F (r, x)‖ ∂ν =
          (∫ r in Ioi (0 : ℝ), r ^ (z.re - 1) * Real.exp (-r * x)) * K x := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
        have hr_pos : (0 : ℝ) < r := hr
        dsimp only [F]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos, Complex.sub_re,
          Complex.one_re, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.wrightSubordKernel_nonneg α μ x)),
          mul_assoc]
      dsimp only
      rw [hnorm, integral_rpow_mul_exp_neg_mul hx_pos hz0]
      ring
  have hML_eq : ∀ r ∈ Ioi (0 : ℝ),
      (Real.mittagLeffler α 1 (-r) : ℂ) =
        ∫ x in Ioi (0 : ℝ), ((Real.exp (-r * x) * K x : ℝ) : ℂ) := by
    intro r hr
    have hreal := Real.integral_exp_neg_mul_wrightSubordKernel hα0 hα1 hμ (le_of_lt hr)
    rw [hαμ] at hreal
    rw [← hreal]
    exact (integral_ofReal (f := fun x : ℝ ↦ Real.exp (-r * x) * K x)).symm
  have hconv : MellinConvergent (fun r : ℝ ↦ (Real.mittagLeffler α 1 (-r) : ℂ)) z := by
    have hleft : Integrable (fun r : ℝ ↦ ∫ x : ℝ, F (r, x) ∂ν) ν := hF_int.integral_prod_left
    refine hleft.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
    dsimp only [F]
    rw [integral_const_mul, ← hML_eq r hr, smul_eq_mul]
  refine ⟨hconv, ?_⟩
  rw [mellin]
  have hstep1 : ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) • (Real.mittagLeffler α 1 (-r) : ℂ) =
      ∫ r : ℝ, ∫ x : ℝ, F (r, x) ∂ν ∂ν := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    dsimp only [F]
    rw [integral_const_mul, ← hML_eq r hr, smul_eq_mul]
  rw [hstep1, integral_integral_swap hF_int]
  have hinner : ∀ x ∈ Ioi (0 : ℝ),
      ∫ r : ℝ, F (r, x) ∂ν = (K x : ℂ) * ((x : ℂ) ^ (-z) * Complex.Gamma z) := by
    intro x hx
    have hmel := (hasMellin_exp_jumpKernel (r := x) hx (t := -z) (by simp [hz0])).2
    rw [neg_neg, jumpKernelExp_def, neg_neg, neg_neg] at hmel
    have hpull : ∫ r : ℝ, F (r, x) ∂ν =
        (K x : ℂ) * ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (z - 1) • Complex.exp (-(x : ℂ) * (r : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      simp only [F, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
      ring_nf
    rw [hpull, ← mellin, hmel]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have houter : ∫ x in Ioi (0 : ℝ), (K x : ℂ) * ((x : ℂ) ^ (-z) * Complex.Gamma z) =
      Complex.Gamma z * mellin (fun x : ℝ ↦ (K x : ℂ)) (1 - z) := by
    rw [mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smul_eq_mul, show (1 - z) - 1 = -z by ring]
    ring
  rw [houter]
  have hKmel := (Real.hasMellin_wrightSubordKernel hα0 hα1 hμ (z := 1 - z)
    (by simp [hz1])).2
  rw [hKmel]
  have harg : (α : ℂ) * (1 - z) + (μ : ℂ) = 1 - z / (n : ℂ) := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [α, μ]
    push_cast
    field_simp [hn_ne]
    ring
  rw [harg]
  ring

private lemma continuous_cyclicKernel_vertical (n : ℕ) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Continuous fun y : ℝ ↦
      Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I)) /
        Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I) / (n : ℂ)) := by
  have h1 : Continuous fun y : ℝ ↦ Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) := by
    refine continuous_iff_continuousAt.mpr fun y ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : Continuous fun y : ℝ ↦ Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I)) := by
    refine continuous_iff_continuousAt.mpr fun y ↦
      (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h3 : Continuous fun y : ℝ ↦
      (Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I) / (n : ℂ)))⁻¹ :=
    Complex.differentiable_one_div_Gamma.continuous.comp (by fun_prop)
  have hprod : Continuous fun y : ℝ ↦
      Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) *
        Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I)) *
        (Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I) / (n : ℂ)))⁻¹ :=
    (h1.mul h2).mul h3
  convert hprod using 1
  ext y
  rw [div_eq_mul_inv]

private lemma integrable_exp_neg_mul_abs {η : ℝ} (hη : 0 < η) :
    Integrable (fun y : ℝ ↦ Real.exp (-η * |y|)) volume := by
  have hpos : IntegrableOn (fun y : ℝ ↦ Real.exp (-η * y)) (Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, hpos.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ by
    dsimp only; rw [abs_of_pos hy])⟩
  have himg : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
  have hIio : IntegrableOn (fun y : ℝ ↦ Real.exp (-η * |y|)) (Iio 0) volume := by
    have hI : IntegrableOn (fun y : ℝ ↦ Real.exp (-η * (-y))) (Iio 0) volume := by
      rw [IntegrableOn, ← himg]
      exact (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        measurableEmbedding_neg |>.mpr hpos
    exact hI.congr (ae_restrict_of_forall_mem measurableSet_Iio fun y hy ↦ by
      dsimp only; rw [abs_of_neg hy])
  exact (integrableOn_Iic_iff_integrableOn_Iio (by simp)).mpr hIio

private lemma norm_sin_ge_sinh_abs_im (z : ℂ) :
    Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  have hsin : Complex.sin z = (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) /
      (2 * Complex.I) := by
    rw [Complex.sin]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    have hsq : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Complex.exp (-(z * Complex.I)) - Complex.exp (z * Complex.I)) * hsq
  rw [hsin, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (Complex.I * z)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-(Complex.I * z))‖ = Real.exp z.im := by
    rw [Complex.norm_exp]; simp
  have htri : |Real.exp z.im - Real.exp (-z.im)| ≤
      ‖Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))‖ := by
    rw [← h1, ← h2, abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  have hsinh : Real.sinh |z.im| = |Real.exp z.im - Real.exp (-z.im)| / 2 := by
    rcases le_or_gt 0 z.im with h | h
    · rw [abs_of_nonneg h, Real.sinh_eq, abs_of_nonneg (sub_nonneg.mpr
        (Real.exp_le_exp.mpr (by linarith)))]
    · rw [abs_of_neg h, Real.sinh_eq, neg_neg, abs_of_neg (sub_neg.mpr
        (Real.exp_lt_exp.mpr (by linarith))), neg_sub]
  rw [hsinh]
  linarith

private lemma norm_pi_div_sin_le_exp {σ y : ℝ} (hy : 1 ≤ |y|) :
    ‖(Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      4 * Real.pi * Real.exp (-Real.pi * |y|) := by
  have harg_im : ((Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I)).im = Real.pi * y := by
    simp
  have hsin_ge : Real.sinh (Real.pi * |y|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I))‖ := by
    have h := norm_sin_ge_sinh_abs_im ((Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I))
    rwa [harg_im, abs_mul, abs_of_pos Real.pi_pos] at h
  have hpy : 1 ≤ Real.pi * |y| := by
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    nlinarith
  have hsinh_ge : (1 / 4 : ℝ) * Real.exp (Real.pi * |y|) ≤ Real.sinh (Real.pi * |y|) := by
    rw [Real.sinh_eq]
    have hexp2 : (2 : ℝ) ≤ Real.exp (2 * (Real.pi * |y|)) := by
      have := Real.add_one_le_exp (2 * (Real.pi * |y|))
      linarith
    have hinv : Real.exp (-(Real.pi * |y|)) ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * |y|) := by
      have hpos : 0 < Real.exp (Real.pi * |y|) := Real.exp_pos _
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ hpos]
      have hsq : Real.exp (Real.pi * |y|) * Real.exp (Real.pi * |y|) =
          Real.exp (2 * (Real.pi * |y|)) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
    linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc Real.pi / ‖Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I))‖
      ≤ Real.pi / ((1 / 4 : ℝ) * Real.exp (Real.pi * |y|)) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (hsinh_ge.trans hsin_ge)
    _ = 4 * Real.pi * Real.exp (-Real.pi * |y|) := by
        rw [show -Real.pi * |y| = -(Real.pi * |y|) by ring, Real.exp_neg]
        field_simp

private lemma exists_norm_cyclicKernel_le_exp {n : ℕ} (hn : 1 ≤ n) {σ θ₀ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hθ : θ₀ < Real.pi * (1 - 1 / (2 * (n : ℝ)))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ,
      ‖Complex.Gamma ((σ : ℂ) + (y : ℂ) * Complex.I) *
          Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I)) /
          Complex.Gamma (1 - ((σ : ℂ) + (y : ℂ) * Complex.I) / (n : ℂ))‖ ≤
        M * Real.exp (-θ₀ * |y|) := by
  let φ : ℂ → ℂ := fun w ↦
    Complex.Gamma w * Complex.Gamma (1 - w) / Complex.Gamma (1 - w / (n : ℂ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hre_u : 0 < 1 - σ / (n : ℝ) := by
    have : σ / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (lt_of_lt_of_le hσ1 (by exact_mod_cast hn))
    linarith
  have hcont : Continuous fun y : ℝ ↦ φ ((σ : ℂ) + (y : ℂ) * Complex.I) :=
    continuous_cyclicKernel_vertical n hσ0 hσ1
  have hcomp_bd : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (θ₀ * |y|) ≤ M₀ := by
    have hc : Continuous fun y : ℝ ↦
        ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ * Real.exp (θ₀ * |y|) :=
      (continuous_norm.comp hcont).mul (by fun_prop)
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max M₀ 0, le_max_right _ _, fun y hy ↦ ?_⟩
    have hle := hM₀ y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    exact hle.trans (le_max_left _ _)
  let ε : ℝ := Real.pi * (1 - 1 / (2 * (n : ℝ))) - θ₀
  have hε : 0 < ε := sub_pos.mpr hθ
  have htail : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ y : ℝ, 1 ≤ |y| →
      ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₁ * Real.exp (-θ₀ * |y|) := by
    let u0 : ℝ := 1 - σ / (n : ℝ)
    let C_log : ℝ := 2 / u0 + u0 + |Real.log (2 * Real.pi) / 2| + |Real.log u0| +
      |Real.log (ε * (n : ℝ))| + ε * (n : ℝ) * u0
    refine ⟨4 * Real.pi * Real.exp C_log, by positivity, fun y hy ↦ ?_⟩
    let w : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    let u : ℂ := 1 - w / (n : ℂ)
    have hu_re : u.re = u0 := by simp [u, w, u0]
    have hu_im : u.im = -y / (n : ℝ) := by simp [u, w, neg_div]
    have hu_ne : u ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [hu_re, zero_re] at this
      linarith
    have hu_arg : |u.arg| ≤ Real.pi - Real.pi / 2 := by
      have harg_lt : |u.arg| < Real.pi / 2 :=
        Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rwa [hu_re]))
      linarith
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le
      (s := u) (δ := Real.pi / 2) (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) hu_arg hu_ne
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
    have hu_norm_ge : u0 ≤ ‖u‖ := by
      rw [← hu_re]; exact Complex.re_le_norm u
    have hu_norm_pos : 0 < ‖u‖ := lt_of_lt_of_le hre_u hu_norm_ge
    have hu_norm_le : ‖u‖ ≤ u0 + |y| / (n : ℝ) := by
      have h1 : ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im u
      rw [hu_re, abs_of_pos hre_u, hu_im, abs_div, abs_neg, abs_of_pos hn_pos] at h1
      exact h1
    have hlog_u_le : Real.log ‖u‖ ≤ ε * |y| + ε * (n : ℝ) * u0 - Real.log (ε * (n : ℝ)) := by
      have hpos : 0 < ε * (n : ℝ) := mul_pos hε hn_pos
      have h1 : Real.log (ε * (n : ℝ) * ‖u‖) ≤ ε * (n : ℝ) * ‖u‖ - 1 :=
        Real.log_le_sub_one_of_pos (mul_pos hpos hu_norm_pos)
      rw [Real.log_mul hpos.ne' hu_norm_pos.ne'] at h1
      have h2 : ε * (n : ℝ) * ‖u‖ ≤ ε * (n : ℝ) * (u0 + |y| / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hu_norm_le hpos.le
      have h3 : ε * (n : ℝ) * (u0 + |y| / (n : ℝ)) = ε * |y| + ε * (n : ℝ) * u0 := by
        field_simp [hn_pos.ne']; ring
      linarith
    have hlog_u_ge : Real.log u0 ≤ Real.log ‖u‖ :=
      Real.log_le_log hre_u hu_norm_ge
    have hhalf_log : -((u.re - 1 / 2) * Real.log ‖u‖) ≤
        ε * |y| + ε * (n : ℝ) * u0 + |Real.log (ε * (n : ℝ))| + |Real.log u0| := by
      have habs_coeff : |u.re - 1 / 2| ≤ 1 := by
        rw [hu_re, abs_le]
        have : u0 < 1 := by
          dsimp only [u0]; linarith [div_pos hσ0 hn_pos]
        constructor <;> linarith
      have hprod : -((u.re - 1 / 2) * Real.log ‖u‖) ≤ |u.re - 1 / 2| * |Real.log ‖u‖| := by
        calc -((u.re - 1 / 2) * Real.log ‖u‖)
            ≤ |(u.re - 1 / 2) * Real.log ‖u‖| := neg_le_abs _
          _ = |u.re - 1 / 2| * |Real.log ‖u‖| := abs_mul _ _
      have habs_log : |Real.log ‖u‖| ≤
          ε * |y| + ε * (n : ℝ) * u0 + |Real.log (ε * (n : ℝ))| + |Real.log u0| := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have : -|Real.log u0| ≤ Real.log u0 := neg_abs_le _
          have : 0 ≤ ε * |y| + ε * (n : ℝ) * u0 + |Real.log (ε * (n : ℝ))| := by positivity
          linarith
        · have : -Real.log (ε * (n : ℝ)) ≤ |Real.log (ε * (n : ℝ))| := neg_le_abs _
          have : 0 ≤ |Real.log u0| := abs_nonneg _
          linarith
      calc -((u.re - 1 / 2) * Real.log ‖u‖)
          ≤ |u.re - 1 / 2| * |Real.log ‖u‖| := hprod
        _ ≤ 1 * |Real.log ‖u‖| := mul_le_mul_of_nonneg_right habs_coeff (abs_nonneg _)
        _ = |Real.log ‖u‖| := one_mul _
        _ ≤ _ := habs_log
    have him_arg : u.im * u.arg ≤ Real.pi / (2 * (n : ℝ)) * |y| := by
      calc u.im * u.arg
          ≤ |u.im * u.arg| := le_abs_self _
        _ = |u.im| * |u.arg| := abs_mul _ _
        _ ≤ (|y| / (n : ℝ)) * (Real.pi / 2) := by
            rw [hu_im, abs_div, abs_neg, abs_of_pos hn_pos]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Real.pi / (2 * (n : ℝ)) * |y| := by ring
    have herr : 2 / ‖u‖ ≤ 2 / u0 :=
      div_le_div_of_nonneg_left (by norm_num) hre_u hu_norm_ge
    have hlogG_ge : -Real.log ‖Complex.Gamma u‖ ≤
        (Real.pi / (2 * (n : ℝ)) + ε) * |y| + C_log := by
      have hst_low := (abs_le.mp hst).1
      have hlog2pi : -Real.log (2 * Real.pi) / 2 ≤ |Real.log (2 * Real.pi) / 2| := by
        simpa [neg_div] using neg_le_abs (Real.log (2 * Real.pi) / 2)
      dsimp only [C_log]
      linarith
    have hGu_pos : 0 < ‖Complex.Gamma u‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by rwa [hu_re]))
    have hinvG : ‖Complex.Gamma u‖⁻¹ ≤
        Real.exp C_log * Real.exp ((Real.pi / (2 * (n : ℝ)) + ε) * |y|) := by
      rw [← Real.exp_add, ← Real.log_le_iff_le_exp (inv_pos.mpr hGu_pos), Real.log_inv]
      linarith
    have hnum : ‖Complex.Gamma w * Complex.Gamma (1 - w)‖ ≤
        4 * Real.pi * Real.exp (-Real.pi * |y|) := by
      rw [Complex.Gamma_mul_Gamma_one_sub]
      exact norm_pi_div_sin_le_exp hy
    dsimp only [φ]
    rw [norm_div, div_eq_mul_inv]
    calc ‖Complex.Gamma w * Complex.Gamma (1 - w)‖ * ‖Complex.Gamma u‖⁻¹
        ≤ (4 * Real.pi * Real.exp (-Real.pi * |y|)) *
            (Real.exp C_log * Real.exp ((Real.pi / (2 * (n : ℝ)) + ε) * |y|)) :=
          mul_le_mul hnum hinvG (by positivity) (by positivity)
      _ = 4 * Real.pi * Real.exp C_log *
            (Real.exp (-Real.pi * |y|) * Real.exp ((Real.pi / (2 * (n : ℝ)) + ε) * |y|)) := by
          ring
      _ = 4 * Real.pi * Real.exp C_log * Real.exp (-θ₀ * |y|) := by
          rw [← Real.exp_add]
          congr 2
          dsimp only [ε]
          ring
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hcomp_bd
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := htail
  refine ⟨max M₀ M₁, le_max_of_le_left hM₀_nn, fun y ↦ ?_⟩
  by_cases hy : 1 ≤ |y|
  · exact (hM₁ y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · have hy_mem : y ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le]; linarith
    have hle := hM₀ y hy_mem
    have hexp_pos : 0 < Real.exp (θ₀ * |y|) := Real.exp_pos _
    have h1 : ‖φ ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M₀ * Real.exp (-θ₀ * |y|) := by
      rw [show -θ₀ * |y| = -(θ₀ * |y|) by ring, Real.exp_neg, ← div_eq_mul_inv]
      exact (le_div_iff₀ hexp_pos).mpr hle
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

private lemma mellinBarnes_sin_eq_holomorphicMellinInv (n : ℕ) (c : ℝ) {η : ℂ} (hη : η ≠ 0) :
    mellinBarnesPairing c (fun t ↦ jumpKernelRat t η)
        (fun t ↦ (Complex.Gamma (1 + t / (n : ℂ)))⁻¹) =
      MeasureTheory.holomorphicMellinInv (-c)
        (fun w ↦ Complex.Gamma w * Complex.Gamma (1 - w) /
          Complex.Gamma (1 - w / (n : ℂ))) (-η) := by
  rw [mellinBarnesPairing_eq_inv_two_pi, MeasureTheory.holomorphicMellinInv_apply, smul_eq_mul]
  congr 1
  let g : ℝ → ℂ := fun y ↦
    jumpKernelRat ((c : ℂ) + (y : ℂ) * Complex.I) η *
      (Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I) / (n : ℂ)))⁻¹
  have hneg : ∫ y : ℝ, g y = ∫ y : ℝ, g ((-1 : ℝ) * y) := by
    have h := MeasureTheory.Measure.integral_comp_mul_left g (-1 : ℝ)
    simpa using h.symm
  change ∫ y : ℝ, g y = _
  rw [hneg]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only [g]
  have hnegη : -η ≠ 0 := neg_ne_zero.mpr hη
  have hvar : (c : ℂ) + (((-1 : ℝ) * y : ℝ) : ℂ) * Complex.I =
      -(((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hvar, jumpKernelRat_def, Complex.cpow_def_of_ne_zero hnegη, smul_eq_mul]
  rw [mul_neg (Real.pi : ℂ), Complex.sin_neg, neg_mul, neg_div_neg_eq, mul_div_assoc,
    ← Complex.Gamma_mul_Gamma_one_sub]
  rw [mul_comm (Complex.log (-η))]
  rw [neg_div, ← sub_eq_add_neg]
  ring

/-- Mellin--Barnes sine-kernel representation of `I_n(-r) = E_{1/n, 1}(-r)` along any vertical
line `-1 < c < 0` for `n ≥ 1` and `r > 0`. -/
theorem mellinBarnes_cyclicExp_eq_sin_form {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc0 : -1 < c) (hc1 : c < 0) {r : ℝ} (hr : 0 < r) :
    mellinBarnesPairing c (fun t ↦ jumpKernelRat t (-(r : ℂ)))
        (fun t ↦ (Complex.Gamma (1 + t / (n : ℂ)))⁻¹) =
      cyclicExp n (-(r : ℂ)) := by
  have hη : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')
  rw [mellinBarnes_sin_eq_holomorphicMellinInv n c hη, neg_neg,
    MeasureTheory.holomorphicMellinInv_ofReal_eq_mellinInv _ _ hr]
  have hσ0 : 0 < -c := by linarith
  have hσ1 : -c < 1 := by linarith
  by_cases hn1 : n = 1
  · subst hn1
    have hML : cyclicExp 1 (-(r : ℂ)) = (Real.exp (-r) : ℂ) := by
      rw [cyclicExp_def, Nat.cast_one, div_one, Complex.mittagLeffler_one_one,
        Complex.ofReal_exp, Complex.ofReal_neg]
    rw [hML, ← Complex.mellinInv_Gamma hσ0 hr, mellinInv, mellinInv]
    congr 1
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [Nat.cast_one, div_one]
    have hGne : Complex.Gamma (1 - (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    rw [mul_div_cancel_right₀ _ hGne]
  · have hn2 : 2 ≤ n := by omega
    let f : ℝ → ℂ := fun u ↦ (Real.mittagLeffler (1 / (n : ℝ)) 1 (-u) : ℂ)
    have hconv : MellinConvergent f ((-c : ℝ) : ℂ) :=
      (hasMellin_mittagLeffler_inv_nat hn2 (z := ((-c : ℝ) : ℂ)) (by simpa) (by simpa)).1
    have hmel_eq : ∀ y : ℝ,
        mellin f (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
          Complex.Gamma (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I) *
            Complex.Gamma (1 - (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) /
            Complex.Gamma (1 - (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I) / (n : ℂ)) := fun y ↦
      (hasMellin_mittagLeffler_inv_nat hn2 (z := ((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)
        (by simp [hσ0]) (by simp [hσ1])).2
    have hvint : Complex.VerticalIntegrable (mellin f) (-c) := by
      have hθ : Real.pi / 4 < Real.pi * (1 - 1 / (2 * (n : ℝ))) := by
        have hn_ge : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hinv : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        nlinarith [Real.pi_pos]
      obtain ⟨M, _, hM⟩ := exists_norm_cyclicKernel_le_exp hn hσ0 hσ1 hθ
      have hexp_int : Integrable (fun y : ℝ ↦ M * Real.exp (-(Real.pi / 4) * |y|)) volume :=
        (integrable_exp_neg_mul_abs (by positivity : (0 : ℝ) < Real.pi / 4)).const_mul M
      have hmeas : AEStronglyMeasurable
          (fun y : ℝ ↦ mellin f (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume :=
        (continuous_cyclicKernel_vertical n hσ0 hσ1).aestronglyMeasurable.congr
          (.of_forall fun y ↦ (hmel_eq y).symm)
      exact hexp_int.mono' hmeas (.of_forall fun y ↦ by rw [hmel_eq y]; exact hM y)
    have hcont_f : ContinuousAt f r := by
      have hα0 : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      have hc : Continuous fun u : ℝ ↦ Real.mittagLeffler (1 / (n : ℝ)) 1 (-u) :=
        (Real.contDiff_mittagLeffler hα0 1).continuous.comp continuous_neg
      exact (Complex.continuous_ofReal.comp hc).continuousAt
    have hinv := mellinInv_mellin_eq (-c) f hr hconv hvint hcont_f
    have hEq_mellinInv : mellinInv (-c)
        (fun w ↦ Complex.Gamma w * Complex.Gamma (1 - w) /
          Complex.Gamma (1 - w / (n : ℂ))) r = mellinInv (-c) (mellin f) r := by
      rw [mellinInv, mellinInv]
      congr 1
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [hmel_eq y]
    rw [hEq_mellinInv, hinv]
    dsimp only [f]
    rw [cyclicExp_def, Complex.ofReal_mittagLeffler]
    push_cast
    rfl

/-- Mellin--Barnes exponential-kernel representation of `I_n(-r) = E_{1/n, 1}(-r)` along any
vertical line `-1 < c < 0` for `n ≥ 1` and `r > 0`. -/
theorem mellinBarnes_cyclicExp_eq_mittagLeffler {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc0 : -1 < c) (hc1 : c < 0) {r : ℝ} (hr : 0 < r) :
    mellinBarnesPairing c (fun t ↦ jumpKernelExp t (-(r : ℂ)))
        (fun t ↦ Complex.Gamma (1 + t) / Complex.Gamma (1 + t / (n : ℂ))) =
      cyclicExp n (-(r : ℂ)) := by
  have hc : ∀ m : ℕ, c ≠ -(m : ℝ) - 1 := fun m h ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [spectral_transmutation_pairing c hc]
  rw [← mellinBarnes_cyclicExp_eq_sin_form hn hc0 hc1 hr]
  rw [mellinBarnesPairing_def, mellinBarnesPairing_def]
  congr 1
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hG : Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I)) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm; simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  field_simp [hG]

/-- Sectorial Mellin--Barnes representation of `I_n(η) = E_{1/n, 1}(η)` throughout the maximal
open sector `|arg(-η)| < π (1 - 1 / (2 n))` for all `n ≥ 1` and `-1 < c < 0`. -/
theorem mellinBarnes_cyclicExp_sector {n : ℕ} (hn : 1 ≤ n) {c : ℝ}
    (hc0 : -1 < c) (hc1 : c < 0) {η : ℂ} (hη0 : η ≠ 0)
    (harg : |(-η).arg| < Real.pi * (1 - 1 / (2 * (n : ℝ)))) :
    mellinBarnesPairing c (fun t ↦ jumpKernelRat t η)
        (fun t ↦ (Complex.Gamma (1 + t / (n : ℂ)))⁻¹) =
      cyclicExp n η := by
  rw [mellinBarnes_sin_eq_holomorphicMellinInv n c hη0]
  let φ : ℂ → ℂ := fun w ↦
    Complex.Gamma w * Complex.Gamma (1 - w) / Complex.Gamma (1 - w / (n : ℂ))
  let θ_max : ℝ := Real.pi * (1 - 1 / (2 * (n : ℝ)))
  let θ₀ : ℝ := (|(-η).arg| + θ_max) / 2
  have hθ_lt : θ₀ < θ_max := by dsimp only [θ₀]; linarith
  have harg_lt : |(-η).arg| < θ₀ := by dsimp only [θ₀]; linarith
  have hθ_pos : 0 < θ₀ := lt_of_le_of_lt (abs_nonneg _) harg_lt
  have hθ_le_pi : θ₀ ≤ Real.pi := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have : θ_max < Real.pi := by
      dsimp only [θ_max]
      have : 0 < 1 / (2 * (n : ℝ)) := by positivity
      nlinarith [Real.pi_pos]
    linarith
  have hσ0 : 0 < -c := by linarith
  have hσ1 : -c < 1 := by linarith
  obtain ⟨M, _, hM⟩ := exists_norm_cyclicKernel_le_exp hn hσ0 hσ1 hθ_lt
  have hφ_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ φ (((-c : ℝ) : ℂ) + (y : ℂ) * Complex.I)) volume :=
    (continuous_cyclicKernel_vertical n hσ0 hσ1).aestronglyMeasurable
  let S : Set ℂ := {z : ℂ | z ≠ 0 ∧ |z.arg| < θ₀}
  have hF_an : AnalyticOnNhd ℂ (MeasureTheory.holomorphicMellinInv (-c) φ) S :=
    MeasureTheory.analyticOnNhd_holomorphicMellinInv_of_exp_decay_of_le_pi hθ_le_pi hφ_meas hM
  have hG_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ cyclicExp n (-z)) S := by
    have hα_re : 0 < (1 / (n : ℂ)).re := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      simp [hn_pos]
    intro z _
    have hml := Complex.analyticOnNhd_mittagLeffler hα_re 1 (-z) (mem_univ _)
    have hcomp : AnalyticAt ℂ (fun w : ℂ ↦ Complex.mittagLeffler (1 / (n : ℂ)) 1 (-w)) z :=
      hml.comp analyticAt_id.neg
    exact hcomp.congr (.of_forall fun w ↦ (cyclicExp_def n (-w)).symm)
  have hS_pre : IsPreconnected S := by
    let strip : Set ℂ := {w : ℂ | |w.im| < θ₀}
    have hstrip_conv : Convex ℝ strip := by
      intro w₁ hw₁ w₂ hw₂ a b ha hb hab
      simp only [strip, mem_ofPred_eq, add_im, Complex.real_smul, mul_im, ofReal_re, ofReal_im,
        zero_mul, add_zero] at hw₁ hw₂ ⊢
      calc |a * w₁.im + b * w₂.im|
          ≤ |a * w₁.im| + |b * w₂.im| := abs_add_le _ _
        _ = a * |w₁.im| + b * |w₂.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * θ₀ + b * θ₀ := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · simp only [zero_add] at hab; subst hab; simp [hw₂]
            · rcases eq_or_lt_of_le hb with rfl | hb'
              · simp only [add_zero] at hab; subst hab; simp [hw₁]
              · nlinarith
        _ = θ₀ := by rw [← add_mul, hab, one_mul]
    have himg : Complex.exp '' strip = S := by
      ext z
      simp only [mem_image, strip, S, mem_ofPred_eq]
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨Complex.exp_ne_zero w, ?_⟩
        have harg_eq : (Complex.exp w).arg = w.im := by
          rw [Complex.arg_exp, ← Complex.arg_cos_add_sin_mul_I_eq_toIocMod,
            Complex.arg_cos_add_sin_mul_I
              ⟨by linarith [(abs_lt.mp hw).1], by linarith [(abs_lt.mp hw).2]⟩]
        rwa [harg_eq]
      · rintro ⟨hz0, hza⟩
        refine ⟨Complex.log z, ?_, Complex.exp_log hz0⟩
        simpa [Complex.log_im] using hza
    rw [← himg]
    exact hstrip_conv.isPreconnected.image Complex.exp Complex.continuous_exp.continuousOn
  have h1_mem : (1 : ℂ) ∈ S := by
    refine ⟨one_ne_zero, ?_⟩
    simp [Complex.arg_one, hθ_pos]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      MeasureTheory.holomorphicMellinInv (-c) φ z = cyclicExp n (-z) := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let r : ℝ := 1 + ε / 2
    have hr_pos : 0 < r := by positivity
    have hr_mem : (r : ℂ) ∈ U := by
      refine hball ⟨?_, ?_⟩
      · rw [Metric.mem_ball, Complex.dist_eq,
          show (r : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast [r]; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith
      · intro h
        have hre := congrArg Complex.re h
        simp [r] at hre
        linarith
    refine ⟨(r : ℂ), hr_mem, ?_⟩
    have heq := mellinBarnes_cyclicExp_eq_sin_form hn hc0 hc1 hr_pos
    rw [mellinBarnes_sin_eq_holomorphicMellinInv n c
      (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr_pos.ne')), neg_neg] at heq
    exact heq
  have hEqOn := hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hS_pre h1_mem hfreq
  have hmem : -η ∈ S := ⟨neg_ne_zero.mpr hη0, harg_lt⟩
  simpa only [neg_neg] using hEqOn hmem

/-- Mellin dilation `t = n s` in the rational-kernel Mellin--Barnes representation of `I_n(η)`. -/
theorem mellinBarnes_dilation {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (η : ℂ) :
    mellinBarnesPairing c (fun t ↦ jumpKernelRat t η)
        (fun t ↦ (Complex.Gamma (1 + t / (n : ℂ)))⁻¹) =
      -(n : ℂ) / (2 * (Real.pi : ℂ) * Complex.I) *
        ∫ y : ℝ, (-η) ^ ((n : ℂ) * (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
          ((Real.pi : ℂ) /
            Complex.sin ((n : ℂ) * (Real.pi : ℂ) *
              (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I))) *
          (Complex.Gamma (1 + (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))⁻¹ *
          Complex.I := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mellinBarnesPairing_def]
  let g : ℝ → ℂ := fun y ↦
    jumpKernelRat ((c : ℂ) + (y : ℂ) * Complex.I) η *
      (Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I) / (n : ℂ)))⁻¹ * Complex.I
  have hsub := MeasureTheory.Measure.integral_comp_mul_left g (n : ℝ)
  rw [abs_of_pos (inv_pos.mpr hn_pos), Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast] at hsub
  have hg_eq : ∫ y : ℝ, g y = (n : ℂ) * ∫ y : ℝ, g ((n : ℝ) * y) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∫ y : ℝ, g y = _
  rw [hg_eq]
  have hinner : ∫ y : ℝ, g ((n : ℝ) * y) =
      -∫ y : ℝ, (-η) ^ ((n : ℂ) * (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) *
        ((Real.pi : ℂ) /
          Complex.sin ((n : ℂ) * (Real.pi : ℂ) *
            (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I))) *
        (Complex.Gamma (1 + (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)))⁻¹ *
        Complex.I := by
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [g]
    rw [jumpKernelRat_def]
    have ht : (c : ℂ) + (((n : ℝ) * y : ℝ) : ℂ) * Complex.I =
        (n : ℂ) * (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
      push_cast
      field_simp [hn_ne]
    rw [ht, mul_div_cancel_left₀ _ hn_ne]
    have hsin : (Real.pi : ℂ) * ((n : ℂ) * (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
        (n : ℂ) * (Real.pi : ℂ) * (((c / (n : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by ring
    rw [hsin]
    ring
  rw [hinner]
  ring

/-! ### Mellin--Barnes Kernel Splitting Identities -/

private lemma complex_cos_pi_div_three : Complex.cos ((Real.pi : ℂ) / 3) = 1 / 2 := by
  rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos, Real.cos_pi_div_three]
  push_cast; rfl

private lemma complex_sin_pi_div_three :
    Complex.sin ((Real.pi : ℂ) / 3) = ((Real.sqrt 3 : ℝ) : ℂ) / 2 := by
  rw [show (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sin, Real.sin_pi_div_three]
  push_cast; rfl

private lemma complex_sin_pi_div_four :
    Complex.sin ((Real.pi : ℂ) / 4) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sin, Real.sin_pi_div_four]
  push_cast; rfl

/-- Cubic Mellin--Barnes kernel splitting identity:
`π / sin(3 π s) = (1 / 3) (π / sin(π s) - π / sin(π (s - 1/3)) + π / sin(π (s - 2/3)))`. -/
theorem pi_div_sin_three_pi_mul {s : ℂ} (hs : Complex.sin (3 * (Real.pi : ℂ) * s) ≠ 0) :
    (Real.pi : ℂ) / Complex.sin (3 * (Real.pi : ℂ) * s) =
      (1 / 3 : ℂ) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) -
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (s - 1 / 3)) +
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (s - 2 / 3))) := by
  let z : ℂ := (Real.pi : ℂ) * s
  have h3z : 3 * (Real.pi : ℂ) * s = 3 * z := by dsimp only [z]; ring
  have h1 : (Real.pi : ℂ) * (s - 1 / 3) = z - (Real.pi : ℂ) / 3 := by dsimp only [z]; ring
  have h2 : (Real.pi : ℂ) * (s - 2 / 3) = z - 2 * (Real.pi : ℂ) / 3 := by dsimp only [z]; ring
  have hs1 : Complex.sin (z - (Real.pi : ℂ) / 3) =
      (1 / 2 : ℂ) * Complex.sin z - (((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.cos z := by
    rw [Complex.sin_sub, complex_cos_pi_div_three, complex_sin_pi_div_three]
    ring
  have hs2 : Complex.sin (z - 2 * (Real.pi : ℂ) / 3) =
      -(1 / 2 : ℂ) * Complex.sin z - (((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.cos z := by
    have hsplit : z - 2 * (Real.pi : ℂ) / 3 = (z + (Real.pi : ℂ) / 3) - (Real.pi : ℂ) := by ring
    rw [hsplit, Complex.sin_sub_pi, Complex.sin_add, complex_cos_pi_div_three,
      complex_sin_pi_div_three]
    ring
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hprod : 4 * Complex.sin z * Complex.sin (z - (Real.pi : ℂ) / 3) *
      Complex.sin (z - 2 * (Real.pi : ℂ) / 3) = Complex.sin (3 * z) := by
    rw [hs1, hs2, Complex.sin_three_mul]
    have hpyth := Complex.sin_sq_add_cos_sq z
    have hcos2 : Complex.cos z ^ 2 = 1 - Complex.sin z ^ 2 := by linear_combination hpyth
    calc 4 * Complex.sin z *
          ((1 / 2 : ℂ) * Complex.sin z - (((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.cos z) *
          (-(1 / 2 : ℂ) * Complex.sin z - (((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.cos z)
        = Complex.sin z * (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.cos z ^ 2 -
            Complex.sin z ^ 2) := by ring
      _ = Complex.sin z * (3 * (1 - Complex.sin z ^ 2) - Complex.sin z ^ 2) := by
          rw [hsq3, hcos2]
      _ = 3 * Complex.sin z - 4 * Complex.sin z ^ 3 := by ring
  rw [h3z] at hs ⊢
  rw [h1, h2]
  have hsz_ne : Complex.sin z ≠ 0 := fun h0 ↦ hs (by rw [← hprod, h0]; ring)
  have hs1_ne : Complex.sin (z - (Real.pi : ℂ) / 3) ≠ 0 := fun h0 ↦ hs (by rw [← hprod, h0]; ring)
  have hs2_ne : Complex.sin (z - 2 * (Real.pi : ℂ) / 3) ≠ 0 :=
    fun h0 ↦ hs (by rw [← hprod, h0]; ring)
  have hnum : Complex.sin (z - (Real.pi : ℂ) / 3) * Complex.sin (z - 2 * (Real.pi : ℂ) / 3) -
      Complex.sin z * Complex.sin (z - 2 * (Real.pi : ℂ) / 3) +
      Complex.sin z * Complex.sin (z - (Real.pi : ℂ) / 3) = 3 / 4 := by
    rw [hs1, hs2]
    have hpyth := Complex.sin_sq_add_cos_sq z
    calc ((1 / 2 : ℂ) * Complex.sin z - (((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.cos z) *
          (-(1 / 2 : ℂ) * Complex.sin z - (((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.cos z) -
          Complex.sin z *
            (-(1 / 2 : ℂ) * Complex.sin z - (((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.cos z) +
          Complex.sin z *
            ((1 / 2 : ℂ) * Complex.sin z - (((Real.sqrt 3 : ℝ) : ℂ) / 2) * Complex.cos z)
        = (1 / 4 : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.cos z ^ 2 +
            3 * Complex.sin z ^ 2) := by ring
      _ = (3 / 4 : ℂ) * (Complex.sin z ^ 2 + Complex.cos z ^ 2) := by rw [hsq3]; ring
      _ = 3 / 4 := by rw [hpyth, mul_one]
  have hbase : 1 / Complex.sin (3 * z) =
      (1 / 3 : ℂ) * (1 / Complex.sin z - 1 / Complex.sin (z - (Real.pi : ℂ) / 3) +
        1 / Complex.sin (z - 2 * (Real.pi : ℂ) / 3)) := by
    set a := Complex.sin z
    set b := Complex.sin (z - (Real.pi : ℂ) / 3)
    set c := Complex.sin (z - 2 * (Real.pi : ℂ) / 3)
    set d := Complex.sin (3 * z)
    field_simp [hs, hsz_ne, hs1_ne, hs2_ne]
    linear_combination (3 / 4 : ℂ) * hprod - d * hnum
  change (Real.pi : ℂ) / Complex.sin (3 * z) =
    (1 / 3 : ℂ) * ((Real.pi : ℂ) / Complex.sin z -
      (Real.pi : ℂ) / Complex.sin (z - (Real.pi : ℂ) / 3) +
      (Real.pi : ℂ) / Complex.sin (z - 2 * (Real.pi : ℂ) / 3))
  calc (Real.pi : ℂ) / Complex.sin (3 * z)
      = (Real.pi : ℂ) * (1 / Complex.sin (3 * z)) := by ring
    _ = (Real.pi : ℂ) * ((1 / 3 : ℂ) * (1 / Complex.sin z -
          1 / Complex.sin (z - (Real.pi : ℂ) / 3) +
          1 / Complex.sin (z - 2 * (Real.pi : ℂ) / 3))) := by rw [hbase]
    _ = _ := by ring

/-- Disproof of the paper's quadratic `csc` splitting identity at the witness `s = 1 / 4`, where
all three sine denominators are nonzero, the left-hand side equals `π`, and the right-hand side
equals `√2 π`. -/
theorem erratum_quadratic_sin_splitting_false :
    ∃ s : ℂ, Complex.sin (2 * (Real.pi : ℂ) * s) ≠ 0 ∧
      Complex.sin ((Real.pi : ℂ) * s) ≠ 0 ∧
      Complex.sin ((Real.pi : ℂ) * (s - 1 / 2)) ≠ 0 ∧
      (Real.pi : ℂ) / Complex.sin (2 * (Real.pi : ℂ) * s) ≠
        (1 / 2 : ℂ) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) -
          (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (s - 1 / 2))) := by
  refine ⟨(1 / 4 : ℂ), ?_, ?_, ?_, ?_⟩
  · have h : 2 * (Real.pi : ℂ) * (1 / 4 : ℂ) = (Real.pi : ℂ) / 2 := by ring
    rw [h, Complex.sin_pi_div_two]
    exact one_ne_zero
  · have h : (Real.pi : ℂ) * (1 / 4 : ℂ) = (Real.pi : ℂ) / 4 := by ring
    rw [h, complex_sin_pi_div_four]
    exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
      two_ne_zero
  · have h : (Real.pi : ℂ) * ((1 / 4 : ℂ) - 1 / 2) = -((Real.pi : ℂ) / 4) := by ring
    rw [h, Complex.sin_neg, complex_sin_pi_div_four]
    exact neg_ne_zero.mpr
      (div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) two_ne_zero)
  · have h1 : 2 * (Real.pi : ℂ) * (1 / 4 : ℂ) = (Real.pi : ℂ) / 2 := by ring
    have h2 : (Real.pi : ℂ) * (1 / 4 : ℂ) = (Real.pi : ℂ) / 4 := by ring
    have h3 : (Real.pi : ℂ) * ((1 / 4 : ℂ) - 1 / 2) = -((Real.pi : ℂ) / 4) := by ring
    rw [h1, h2, h3, Complex.sin_pi_div_two, Complex.sin_neg, complex_sin_pi_div_four]
    intro heq
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hsq2] at heq
    have htwo : ((Real.sqrt 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by
      push_cast; linear_combination heq
    have hreal : Real.sqrt 2 = 2 := Complex.ofReal_injective htwo
    have hsq : (2 : ℝ) = 4 := by
      have := congrArg (· ^ 2) hreal
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
      linarith
    norm_num at hsq

/-- Corrected quadratic Mellin--Barnes splitting via cotangents:
`π / sin(2 π s) = (1 / 2) (π cot(π s) - π cot(π (s - 1/2)))`. -/
theorem pi_div_sin_two_pi_mul_eq_cot {s : ℂ} (hs : Complex.sin (2 * (Real.pi : ℂ) * s) ≠ 0) :
    (Real.pi : ℂ) / Complex.sin (2 * (Real.pi : ℂ) * s) =
      (1 / 2 : ℂ) *
        ((Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s) -
          (Real.pi : ℂ) * Complex.cos ((Real.pi : ℂ) * (s - 1 / 2)) /
            Complex.sin ((Real.pi : ℂ) * (s - 1 / 2))) := by
  set z : ℂ := (Real.pi : ℂ) * s
  have h2z : 2 * (Real.pi : ℂ) * s = 2 * z := by dsimp only [z]; ring
  have hshift : (Real.pi : ℂ) * (s - 1 / 2) = z - (Real.pi : ℂ) / 2 := by dsimp only [z]; ring
  rw [h2z, Complex.sin_two_mul] at hs ⊢
  rw [hshift, Complex.sin_sub_pi_div_two, Complex.cos_sub_pi_div_two]
  have hsz : Complex.sin z ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have hcz : Complex.cos z ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have hpyth := Complex.sin_sq_add_cos_sq z
  field_simp [hsz, hcz]
  linear_combination -hpyth

/-- Corrected quadratic Mellin--Barnes splitting with an exponential phase factor:
`π exp(i π s) / sin(2 π s) = (1 / 2) (π / sin(π s) - i π / sin(π (s - 1/2)))`. -/
theorem exp_I_pi_mul_div_sin_two_pi_mul {s : ℂ} (hs : Complex.sin (2 * (Real.pi : ℂ) * s) ≠ 0) :
    (Real.pi : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ) * s) /
        Complex.sin (2 * (Real.pi : ℂ) * s) =
      (1 / 2 : ℂ) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) -
        Complex.I * (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (s - 1 / 2))) := by
  set z : ℂ := (Real.pi : ℂ) * s
  have h2z : 2 * (Real.pi : ℂ) * s = 2 * z := by dsimp only [z]; ring
  have hIz : Complex.I * (Real.pi : ℂ) * s = z * Complex.I := by dsimp only [z]; ring
  have hshift : (Real.pi : ℂ) * (s - 1 / 2) = z - (Real.pi : ℂ) / 2 := by dsimp only [z]; ring
  rw [h2z, Complex.sin_two_mul] at hs ⊢
  rw [hIz, hshift, Complex.sin_sub_pi_div_two, Complex.exp_mul_I]
  have hsz : Complex.sin z ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have hcz : Complex.cos z ≠ 0 := fun h0 ↦ hs (by simp [h0])
  field_simp [hsz, hcz]
  ring

/-! ### Spectral Umbral Fourier Transform Synthesis for the Gaussian -/

private lemma ordinaryFourier_gaussian {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ordinaryFourier (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) ξ =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        Complex.exp (-((ξ ^ 2 / (4 * a) : ℝ) : ℂ)) := by
  rw [ordinaryFourier_def]
  have hstep := fourierIntegral_gaussian (b := (a : ℂ)) (by simp [ha]) (-(ξ : ℂ))
  have hfun : (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (-(ξ : ℂ)) * (x : ℂ)) *
        Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2) := by
    ext x
    rw [mul_comm]
    congr 2
    ring
  rw [hfun, hstep]
  have hsqrt : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le)]
    push_cast
    rfl
  rw [hsqrt]
  congr 2
  push_cast
  ring

/-- Spectral umbral Fourier transform of a centered Gaussian for `n = 2`: for `a > 0`, `k ≠ 0`,
and `-1 < c < 0`, `𝔉_2[x ↦ exp(-a x^2)](k) = √(π / (a + k^2))`. -/
theorem spectralFourierTransform_gaussian {a k c : ℝ} (ha : 0 < a) (hk : k ≠ 0)
    (hc0 : -1 < c) (hc1 : c < 0) :
    spectralFourierTransform c 2 (fun x : ℝ ↦ Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2)) k =
      ((Real.sqrt (Real.pi / (a + k ^ 2)) : ℝ) : ℂ) := by
  rw [spectralFourierTransform_def, mellinBarnesPairing_eq_inv_two_pi]
  let b : ℝ := k ^ 2 / (4 * a)
  have hb : 0 < b := div_pos (sq_pos_of_ne_zero hk) (by positivity)
  let x : ℝ := k ^ 2 / a
  have hx : 0 < x := div_pos (sq_pos_of_ne_zero hk) ha
  have hmel_gauss : ∀ t : ℂ, t.re < 0 →
      mellin (fun z : ℝ ↦ ordinaryFourier (fun u : ℝ ↦ Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2))
        (k * z)) (-t) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * (1 / 2 : ℂ) *
          (b : ℂ) ^ (t / 2) * Complex.Gamma (-t / 2) := by
    intro t ht
    have hfn : (fun z : ℝ ↦ ordinaryFourier (fun u : ℝ ↦ Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2))
        (k * z)) =
        fun z : ℝ ↦ ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) •
          Complex.exp (-(b : ℂ) * ((z ^ (2 : ℝ) : ℝ) : ℂ)) := by
      ext z
      rw [ordinaryFourier_gaussian ha (k * z), smul_eq_mul]
      congr 2
      rw [Real.rpow_two]
      dsimp only [b]
      push_cast
      ring
    rw [hfn, mellin_const_smul, mellin_comp_rpow (fun u : ℝ ↦ Complex.exp (-(b : ℂ) * (u : ℂ)))
      (-t) (2 : ℝ)]
    have hbm := (hasMellin_exp_jumpKernel hb (t := t / 2) (by
      have : (t / 2).re = t.re / 2 := by simp
      linarith)).2
    rw [jumpKernelExp_def, neg_neg, show -(t / 2) = -t / 2 by ring] at hbm
    rw [show ((-t) / ((2 : ℝ) : ℂ)) = -t / 2 by norm_num, hbm]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring
  have hdup : ∀ t : ℂ, -1 < t.re →
      Complex.Gamma (1 + t) / Complex.Gamma (1 + t / (2 : ℂ)) =
        (2 : ℂ) ^ t * Complex.Gamma ((1 + t) / 2) / ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    intro t ht
    have hL := Complex.Gamma_mul_Gamma_add_half ((1 + t) / 2)
    have h1 : (1 + t) / 2 + 1 / 2 = 1 + t / 2 := by ring
    have h2 : 2 * ((1 + t) / 2) = 1 + t := by ring
    have h3 : 1 - (1 + t) = -t := by ring
    rw [h1, h2, h3] at hL
    have hGne : Complex.Gamma (1 + t / 2) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by
        have : (1 + t / 2).re = 1 + t.re / 2 := by simp
        linarith)
    have hsqpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2t : (2 : ℂ) ^ (-t) * (2 : ℂ) ^ t = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero]; simp
    have hL' : Complex.Gamma ((1 + t) / 2) * Complex.Gamma (1 + t / 2) * (2 : ℂ) ^ t =
        Complex.Gamma (1 + t) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
      calc Complex.Gamma ((1 + t) / 2) * Complex.Gamma (1 + t / 2) * (2 : ℂ) ^ t
          = Complex.Gamma (1 + t) * ((2 : ℂ) ^ (-t) * (2 : ℂ) ^ t) *
              ((Real.sqrt Real.pi : ℝ) : ℂ) := by rw [hL]; ring
        _ = Complex.Gamma (1 + t) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by rw [h2t, mul_one]
    rw [div_eq_div_iff hGne hsqpi]
    linear_combination -hL'
  have hpow_comb : ∀ t : ℂ, (b : ℂ) ^ (t / 2) * (2 : ℂ) ^ t = (x : ℂ) ^ (t / 2) := by
    intro t
    have h2t : (2 : ℂ) ^ t = ((4 : ℝ) : ℂ) ^ (t / 2) := by
      rw [Complex.cpow_def_of_ne_zero two_ne_zero,
        Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℝ) : ℂ) ≠ 0)]
      congr 1
      have hlog4 : Complex.log ((4 : ℝ) : ℂ) = 2 * Complex.log (2 : ℂ) := by
        rw [← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Complex.ofReal_mul,
          Complex.ofReal_natCast, Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hlog4]
      ring
    rw [h2t, ← Complex.mul_cpow_ofReal_nonneg hb.le (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    dsimp only [b, x]
    push_cast
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    field_simp [ha_ne]
  have hGhalf : Complex.Gamma (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hstep1 : (2 * (Real.pi : ℂ))⁻¹ *
      ∫ y : ℝ,
        mellin (fun z : ℝ ↦ ordinaryFourier (fun u : ℝ ↦ Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2))
          (k * z)) (-((c : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I)) /
            Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I) / (2 : ℕ))) =
      ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
        mellinInv (-c / 2)
          (fun w ↦ Complex.Gamma w * Complex.Gamma (1 / 2 - w) / Complex.Gamma (1 / 2)) x := by
    let σ : ℝ := -c / 2
    have hrew : ∀ y : ℝ,
        mellin (fun z : ℝ ↦ ordinaryFourier (fun u : ℝ ↦ Complex.exp (-(a : ℂ) * (u : ℂ) ^ 2))
          (k * z)) (-((c : ℂ) + (y : ℂ) * Complex.I)) *
          (Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I)) /
            Complex.Gamma (1 + ((c : ℂ) + (y : ℂ) * Complex.I) / (2 : ℕ))) =
        ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * (1 / 2 : ℂ) *
          ((x : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / 2) *
            Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / 2) *
            Complex.Gamma ((1 + ((c : ℂ) + (y : ℂ) * Complex.I)) / 2) /
            Complex.Gamma (1 / 2)) := by
      intro y
      have hre : ((c : ℂ) + (y : ℂ) * Complex.I).re = c := by simp
      rw [hmel_gauss _ (by linarith), show ((2 : ℕ) : ℂ) = (2 : ℂ) by norm_num,
        hdup _ (by linarith), hGhalf]
      calc ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * (1 / 2 : ℂ) *
            (b : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / 2) *
            Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / 2) *
            ((2 : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I) *
              Complex.Gamma ((1 + ((c : ℂ) + (y : ℂ) * Complex.I)) / 2) /
              ((Real.sqrt Real.pi : ℝ) : ℂ))
          = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * (1 / 2 : ℂ) *
              (((b : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / 2) *
                (2 : ℂ) ^ ((c : ℂ) + (y : ℂ) * Complex.I)) *
              Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / 2) *
              Complex.Gamma ((1 + ((c : ℂ) + (y : ℂ) * Complex.I)) / 2) /
              ((Real.sqrt Real.pi : ℝ) : ℂ)) := by ring
        _ = _ := by rw [hpow_comb]
    rw [integral_congr_ae (.of_forall hrew), integral_const_mul]
    let h : ℝ → ℂ := fun y ↦
      (x : ℂ) ^ (((c : ℂ) + (y : ℂ) * Complex.I) / 2) *
        Complex.Gamma (-((c : ℂ) + (y : ℂ) * Complex.I) / 2) *
        Complex.Gamma ((1 + ((c : ℂ) + (y : ℂ) * Complex.I)) / 2) /
        Complex.Gamma (1 / 2)
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left h (-2 : ℝ)
    rw [abs_inv, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), Complex.real_smul] at hcomp
    have hmul : (1 / 2 : ℂ) * ∫ y : ℝ, h y = ∫ u : ℝ, h ((-2 : ℝ) * u) := by
      rw [hcomp, Complex.ofReal_inv, Complex.ofReal_ofNat]
      ring
    have heq_int : ∫ u : ℝ, h ((-2 : ℝ) * u) =
        ∫ u : ℝ, (x : ℂ) ^ (-(((σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)) •
          (Complex.Gamma (((σ : ℝ) : ℂ) + (u : ℂ) * Complex.I) *
            Complex.Gamma (1 / 2 - (((σ : ℝ) : ℂ) + (u : ℂ) * Complex.I)) /
            Complex.Gamma (1 / 2)) := by
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only [h, σ]
      rw [smul_eq_mul]
      have h1 : ((c : ℂ) + (((-2 : ℝ) * u : ℝ) : ℂ) * Complex.I) / 2 =
          -(((-c / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by push_cast; ring
      have h2 : -((c : ℂ) + (((-2 : ℝ) * u : ℝ) : ℂ) * Complex.I) / 2 =
          (((-c / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by push_cast; ring
      have h3 : (1 + ((c : ℂ) + (((-2 : ℝ) * u : ℝ) : ℂ) * Complex.I)) / 2 =
          1 / 2 - (((-c / 2 : ℝ) : ℂ) + (u : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, h2, h3]
      ring
    rw [mellinInv, Complex.real_smul]
    have hpi_cast : (((1 / (2 * Real.pi) : ℝ) : ℂ)) = (2 * (Real.pi : ℂ))⁻¹ := by
      push_cast; rw [one_div]
    rw [hpi_cast]
    change (2 * (Real.pi : ℂ))⁻¹ *
        (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * (1 / 2 : ℂ) * ∫ y : ℝ, h y) = _
    calc (2 * (Real.pi : ℂ))⁻¹ *
          (((Real.sqrt (Real.pi / a) : ℝ) : ℂ) * (1 / 2 : ℂ) * ∫ y : ℝ, h y)
        = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
            ((2 * (Real.pi : ℂ))⁻¹ * ((1 / 2 : ℂ) * ∫ y : ℝ, h y)) := by ring
      _ = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) *
            ((2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ, h ((-2 : ℝ) * u)) := by rw [hmul]
      _ = _ := by rw [heq_int]
  rw [hstep1]
  let σ : ℝ := -c / 2
  have hσ0 : 0 < σ := by dsimp only [σ]; linarith
  have hσ1 : σ < 1 / 2 := by dsimp only [σ]; linarith
  let g : ℝ → ℂ := fun u ↦ ((1 + u : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ)
  have hg_mel : ∀ w : ℂ, 0 < w.re → w.re < 1 / 2 →
      HasMellin g w (Complex.Gamma w * Complex.Gamma (1 / 2 - w) / Complex.Gamma (1 / 2)) := by
    intro w hw0 hw1
    have h := hasMellin_one_add_cpow_neg (α := (1 / 2 : ℝ)) hw0 hw1
    simpa only [g, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h
  have hg_conv : MellinConvergent g (σ : ℂ) :=
    (hg_mel (σ : ℂ) (by simpa) (by simp; linarith)).1
  have hg_vint : Complex.VerticalIntegrable (mellin g) σ := by
    have hGv := Complex.verticalIntegrable_Gamma (σ := σ) (fun m hm ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) m])
    have hbd : ∀ u : ℝ,
        ‖mellin g ((σ : ℂ) + (u : ℂ) * Complex.I)‖ ≤
          (Real.Gamma (1 / 2 - σ) / Real.sqrt Real.pi) *
            ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := by
      intro u
      have hm := (hg_mel ((σ : ℂ) + (u : ℂ) * Complex.I) (by simp [hσ0]) (by simp; linarith)).2
      rw [hm, norm_div, norm_mul, hGhalf, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
      have hG2 := Complex.norm_Gamma_le_Gamma_re (s := 1 / 2 - ((σ : ℂ) + (u : ℂ) * Complex.I))
        (by simp; linarith)
      have hre2 : (1 / 2 - ((σ : ℂ) + (u : ℂ) * Complex.I)).re = 1 / 2 - σ := by simp
      rw [hre2] at hG2
      have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      calc ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
            ‖Complex.Gamma (1 / 2 - ((σ : ℂ) + (u : ℂ) * Complex.I))‖ / Real.sqrt Real.pi
          ≤ ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ *
              Real.Gamma (1 / 2 - σ) / Real.sqrt Real.pi := by gcongr
        _ = (Real.Gamma (1 / 2 - σ) / Real.sqrt Real.pi) *
              ‖Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I)‖ := by ring
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ mellin g ((σ : ℂ) + (u : ℂ) * Complex.I))
        volume := by
      have hcont : Continuous fun u : ℝ ↦
          Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I) *
            Complex.Gamma (1 / 2 - ((σ : ℂ) + (u : ℂ) * Complex.I)) / Complex.Gamma (1 / 2) := by
        have h1 : Continuous fun u : ℝ ↦ Complex.Gamma ((σ : ℂ) + (u : ℂ) * Complex.I) := by
          refine continuous_iff_continuousAt.mpr fun u ↦
            (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
          have hre := congrArg Complex.re hm; simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        have h2 : Continuous fun u : ℝ ↦
            Complex.Gamma (1 / 2 - ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
          refine continuous_iff_continuousAt.mpr fun u ↦
            (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp (by fun_prop)
          have hre := congrArg Complex.re hm; simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact (h1.mul h2).div_const _
      refine hcont.aestronglyMeasurable.congr (.of_forall fun u ↦ ?_)
      exact ((hg_mel ((σ : ℂ) + (u : ℂ) * Complex.I) (by simp [hσ0]) (by simp; linarith)).2).symm
    exact (hGv.norm.const_mul (Real.Gamma (1 / 2 - σ) / Real.sqrt Real.pi)).mono' hmeas
      (.of_forall hbd)
  have hg_cont : ContinuousAt g x := by
    have h1x : 0 < 1 + x := by linarith
    have hinner : ContinuousAt (fun u : ℝ ↦ ((1 + u : ℝ) : ℂ)) x := by fun_prop
    exact (continuousAt_cpow_const (Or.inl (by simp [h1x]))).comp hinner
  have hinv := mellinInv_mellin_eq σ g hx hg_conv hg_vint hg_cont
  have hEq_inv : mellinInv σ
      (fun w ↦ Complex.Gamma w * Complex.Gamma (1 / 2 - w) / Complex.Gamma (1 / 2)) x =
      mellinInv σ (mellin g) x := by
    rw [mellinInv, mellinInv]
    congr 1
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [(hg_mel ((σ : ℂ) + (u : ℂ) * Complex.I) (by simp [hσ0]) (by simp; linarith)).2]
  rw [hEq_inv, hinv]
  dsimp only [g]
  have h1x_pos : 0 < 1 + x := by linarith
  have hg_val : ((1 + x : ℝ) : ℂ) ^ (-(1 / 2 : ℝ) : ℂ) = (((Real.sqrt (1 + x))⁻¹ : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h1x_pos.le, Complex.ofReal_cpow h1x_pos.le]
    push_cast
    rfl
  rw [hg_val, ← Complex.ofReal_mul]
  congr 1
  have h_ak : 0 < a + k ^ 2 := by positivity
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (div_nonneg Real.pi_pos.le ha.le)]
  congr 1
  dsimp only [x]
  field_simp [ha.ne', h_ak.ne']

end

end Papers.arxiv_2606_05213
