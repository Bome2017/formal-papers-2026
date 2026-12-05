module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ByoungSeon Choi, M. Y. Choi, "Derivation of
   the General Solution of the Black-Scholes Boundary-Value Problem", arXiv:2609.36447 (v1),
   https://arxiv.org/abs/2609.36447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36447.Basic
public import Papers.arxiv_2609_36447.Hermite
public import Papers.arxiv_2609_36447.HeatKernelSolution

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Explicit Evaluation of Integral Modes and General Solution `w^{\pmb{\eta}}`

This module formalizes Appendices B and C and Eqs. (16)–(24) of ByoungSeon Choi and M. Y. Choi,
*Derivation of the General Solution of the Black-Scholes Boundary-Value Problem*
(`arXiv:2609.36447v1`). All results are proved under standard Lean axioms.

## Main declarations

- `integralI1`, `integralI2`, `integralI_eq_sub`, `integralI1_eq`, `integralI2_eq`: decomposition
  and explicit evaluation of `I_l = I_{l,1} - I_{l,2}` (Appendix B, Eqs. (B.1)–(B.10)).
- `lemma_canonical_a`, `lemma_canonical_b`, `lemma_canonical_c`: exponential-factor and
  Black–Scholes density identities (Appendix C, Lemma 2(a)–(c)).
- `homogTermB`: coefficient function `B_l(x_t, t)` (Eq. (18)).
- `modeJ`: Black–Scholes mode `J_l` (Eq. (16)), its general formula (Eq. (17), Eq. (C.4)), and
  explicit expressions for `J_0, J_1, J_2, J_3, J_4` (Eqs. (19)–(23)).
- `homogTermB_mul_isBlackScholesSolution`, `wEta`, `wEta_isBlackScholesSolution`: general
  Black–Scholes PDE solution `w^{\pmb{\eta}}` (Eq. (24)).
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2609_36447

/-! ### Appendix B: Explicit evaluation of `I_{l,1}` and `I_{l,2}` -/

/-- Upper-payoff component `I_{l,1}` of the `l`-th Hermite heat integral (Eq. (B.2)). -/
noncomputable def integralI1 (l : ℕ) (r v h τ : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp ((kParam r v + 1) / 2 * u) * kernelMode l v u h τ

/-- Unfolding lemma for `integralI1`. -/
theorem integralI1_def (l : ℕ) (r v h τ : ℝ) :
    integralI1 l r v h τ =
      ∫ u in Ioi (0 : ℝ), Real.exp ((kParam r v + 1) / 2 * u) * kernelMode l v u h τ :=
  rfl

/-- Lower-payoff component `I_{l,2}` of the `l`-th Hermite heat integral (Eq. (B.3)). -/
noncomputable def integralI2 (l : ℕ) (r v h τ : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp ((kParam r v - 1) / 2 * u) * kernelMode l v u h τ

/-- Unfolding lemma for `integralI2`. -/
theorem integralI2_def (l : ℕ) (r v h τ : ℝ) :
    integralI2 l r v h τ =
      ∫ u in Ioi (0 : ℝ), Real.exp ((kParam r v - 1) / 2 * u) * kernelMode l v u h τ :=
  rfl

private lemma integrable_exp_mul_kernelMode (α : ℝ) {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (h : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (α * u) * kernelMode l v u h τ) := by
  obtain ⟨C, _, c, hc, hbound⟩ := exists_bound_kernelMode_local hv hτ h l
  have hdom : Integrable (fun u : ℝ ↦ C * ((1 + |u|) ^ l * Real.exp (|α| * |u| - c * u ^ 2))) :=
    (integrable_one_add_abs_pow_mul_exp_sub_mul_sq hc l |α|).const_mul C
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun u ↦ ?_)
  · simp_rw [kernelMode_def, He_def]
    fun_prop
  · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb := hbound h ⟨by linarith, by linarith⟩ τ ⟨by linarith, by linarith⟩ u
    have hexp : Real.exp (α * u) ≤ Real.exp (|α| * |u|) := by
      rw [Real.exp_le_exp, ← abs_mul]
      exact le_abs_self _
    calc
      Real.exp (α * u) * |kernelMode l v u h τ|
          ≤ Real.exp (|α| * |u|) * (C * (1 + |u|) ^ l * Real.exp (-c * u ^ 2)) := by gcongr
      _ = C * ((1 + |u|) ^ l * Real.exp (|α| * |u| - c * u ^ 2)) := by
            rw [sub_eq_add_neg, Real.exp_add, neg_mul]
            ring

/-- Splitting `I_l = I_{l,1} - I_{l,2}` (Appendix B, Eq. (B.1)). -/
theorem integralI_eq_sub {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ) (l : ℕ) (r h : ℝ) :
    integralI l r v h τ = integralI1 l r v h τ - integralI2 l r v h τ := by
  have hint := integrable_yInit_mul_kernelMode hv hτ l r h
  have hsplit := integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic hint
  have hcompl : (Iic (0 : ℝ))ᶜ = Ioi 0 := Set.compl_Iic
  have hzero : (∫ u in Iic (0 : ℝ), yInit r v u * kernelMode l v u h τ) = 0 := by
    have hcongr0 :
        Set.EqOn (fun u ↦ yInit r v u * kernelMode l v u h τ) (fun _ ↦ 0) (Iic 0) := by
      intro u hu
      dsimp only
      rw [yInit_of_nonpos r v hu, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Iic hcongr0, setIntegral_const, smul_zero]
  have hpos :
      (∫ u in Ioi (0 : ℝ), yInit r v u * kernelMode l v u h τ) =
        integralI1 l r v h τ - integralI2 l r v h τ := by
    have hcongr :
        Set.EqOn (fun u ↦ yInit r v u * kernelMode l v u h τ)
          (fun u ↦ Real.exp ((kParam r v + 1) / 2 * u) * kernelMode l v u h τ -
            Real.exp ((kParam r v - 1) / 2 * u) * kernelMode l v u h τ) (Ioi 0) := by
      intro u hu
      dsimp only
      rw [yInit_of_pos r v hu]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_sub (integrable_exp_mul_kernelMode _ hv hτ l h).integrableOn
        (integrable_exp_mul_kernelMode _ hv hτ l h).integrableOn,
      integralI1_def, integralI2_def]
  rw [integralI_def, ← hsplit, hzero, zero_add, hcompl, hpos]

/-- Upper-tail integral of the standard normal density:
`\int_{-d}^{\infty} n(x)\,dx = N(d)`. -/
theorem integral_Ioi_stdNormalPDF_neg (d : ℝ) :
    ∫ x in Ioi (-d), stdNormalPDF x = stdNormalCDF d := by
  have h1 : (gaussianReal 0 1).real (Ioi (-d)) = stdNormalCDF d := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero (-d),
      stdNormalCDF_def]
    simp
  rw [← h1, measureReal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ measurableSet_Ioi]
  simp_rw [gaussianPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
      (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  rfl

private lemma setIntegral_Ioi_comp_mul_add (g : ℝ → ℝ) {s : ℝ} (hs : 0 < s) (h : ℝ) :
    (∫ u in Ioi (0 : ℝ), g u) = s * ∫ z in Ioi (-h / s), g (h + s * z) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_const_mul]
  have hshift := integral_add_right_eq_self (μ := volume) ((Ioi (0 : ℝ)).indicator g) h
  have hscale :=
    Measure.integral_comp_mul_left (fun y : ℝ ↦ (Ioi (0 : ℝ)).indicator g (y + h)) s
  have hinv : s * ∫ x : ℝ, (Ioi (0 : ℝ)).indicator g (s * x + h) =
      ∫ y : ℝ, (Ioi (0 : ℝ)).indicator g (y + h) := by
    rw [hscale, abs_of_pos (inv_pos.2 hs), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul]
  rw [← hshift, ← hinv, ← integral_const_mul]
  refine congrArg (fun f : ℝ → ℝ ↦ ∫ z : ℝ, f z) (funext fun z ↦ ?_)
  by_cases hz : -h / s < z
  · have hu : s * z + h ∈ Ioi (0 : ℝ) := by
      rw [Set.mem_Ioi]
      have h1 : -h < z * s := (div_lt_iff₀ hs).1 hz
      linarith [mul_comm z s]
    have hz' : z ∈ Ioi (-h / s) := hz
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hz', add_comm]
  · have hu : ¬ 0 < s * z + h := by
      intro hpos
      have h1 : -h < z * s := by linarith [mul_comm z s]
      exact hz ((div_lt_iff₀ hs).2 h1)
    simp [Set.mem_Ioi, hz, hu]

private lemma setIntegral_Ioi_sub_right (g : ℝ → ℝ) (c a : ℝ) :
    (∫ z in Ioi c, g (z - a)) = ∫ x in Ioi (c - a), g x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hshift := integral_sub_right_eq_self (μ := volume)
    (fun x : ℝ ↦ (Ioi (c - a)).indicator g x) a
  rw [← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : c < z
  · have hz' : c - a < z - a := by linarith
    simp [Set.mem_Ioi, hz, hz']
  · have hz' : ¬ c - a < z - a := by linarith
    simp [Set.mem_Ioi, hz, hz']

/-- General upper-tail Laplace–Hermite Gaussian integral (Appendix B, Eqs. (B.4)–(B.10)). -/
theorem integral_Ioi_exp_mul_kernelMode (α : ℝ) {v τ : ℝ} (hv : 0 < v) (hτ : 0 < τ)
    (l : ℕ) (h : ℝ) :
    (∫ u in Ioi (0 : ℝ), Real.exp (α * u) * kernelMode l v u h τ) =
      (1 / (v * Real.sqrt τ) ^ l) * Real.exp (α * h + α ^ 2 / 2 * v ^ 2 * τ) *
        ((α * (v * Real.sqrt τ)) ^ l *
          stdNormalCDF ((h + α * v ^ 2 * τ) / (v * Real.sqrt τ)) +
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * (α * (v * Real.sqrt τ)) ^ (l - j) *
              He (j - 1) (-((h + α * v ^ 2 * τ) / (v * Real.sqrt τ))) *
              stdNormalPDF ((h + α * v ^ 2 * τ) / (v * Real.sqrt τ))) := by
  let s : ℝ := v * Real.sqrt τ
  have hs : 0 < s := by positivity
  have hs2 : s ^ 2 = v ^ 2 * τ := by
    dsimp [s]
    rw [mul_pow, Real.sq_sqrt hτ.le]
  let d : ℝ := (h + α * v ^ 2 * τ) / s
  have h1 := setIntegral_Ioi_comp_mul_add
    (fun u ↦ Real.exp (α * u) * kernelMode l v u h τ) hs h
  have hkern :
      ∀ z : ℝ, Real.exp (α * (h + s * z)) * kernelMode l v (h + s * z) h τ =
        (1 / s ^ (l + 1)) * Real.exp (α * h + α ^ 2 / 2 * v ^ 2 * τ) *
          (He l z * stdNormalPDF (z - α * s)) := by
    intro z
    rw [kernelMode_eq_stdNormal hv hτ l (h + s * z) h]
    have harg : (h + s * z - h) / (v * Real.sqrt τ) = z := by
      dsimp [s]
      field_simp [hs.ne']
      ring
    rw [harg]
    simp only [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp :
        Real.exp (α * (h + s * z)) * Real.exp (-(z ^ 2 / 2)) =
          Real.exp (α * h + α ^ 2 / 2 * v ^ 2 * τ) * Real.exp (-((z - α * s) ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      calc
        α * (h + s * z) + -(z ^ 2 / 2)
            = α * h + α ^ 2 / 2 * s ^ 2 + -((z - α * s) ^ 2 / 2) := by ring
        _ = α * h + α ^ 2 / 2 * v ^ 2 * τ + -((z - α * s) ^ 2 / 2) := by rw [hs2]; ring
    calc
      Real.exp (α * (h + s * z)) *
          ((1 / s ^ (l + 1)) * He l z * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2))))
          = (1 / s ^ (l + 1)) * He l z * (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (α * (h + s * z)) * Real.exp (-(z ^ 2 / 2))) := by ring
      _ = (1 / s ^ (l + 1)) * He l z * (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (α * h + α ^ 2 / 2 * v ^ 2 * τ) * Real.exp (-((z - α * s) ^ 2 / 2))) := by
          rw [hexp]
      _ = (1 / s ^ (l + 1)) * Real.exp (α * h + α ^ 2 / 2 * v ^ 2 * τ) *
            (He l z * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((z - α * s) ^ 2 / 2)))) := by ring
  simp_rw [hkern] at h1
  rw [integral_const_mul] at h1
  have hshift := setIntegral_Ioi_sub_right (fun x : ℝ ↦ He l (x + α * s) * stdNormalPDF x)
    (-h / s) (α * s)
  have hd_eq : -h / s - α * s = -d := by
    dsimp [d, s]
    field_simp [hs.ne']
    rw [Real.sq_sqrt hτ.le]
    ring
  have hshift' :
      (∫ z in Ioi (-h / s), He l z * stdNormalPDF (z - α * s)) =
        ∫ x in Ioi (-d), He l (x + α * s) * stdNormalPDF x := by
    rw [← hd_eq, ← hshift]
    congr 1
    ext z
    simp only [sub_add_cancel]
  have hbin :
      (∫ x in Ioi (-d), He l (x + α * s) * stdNormalPDF x) =
        ∑ j ∈ Finset.range (l + 1),
          (l.choose j : ℝ) * (α * s) ^ (l - j) *
            ∫ x in Ioi (-d), He j x * stdNormalPDF x := by
    have hfun :
        (fun x : ℝ ↦ He l (x + α * s) * stdNormalPDF x) =
          fun x : ℝ ↦ ∑ j ∈ Finset.range (l + 1),
            (l.choose j : ℝ) * (α * s) ^ (l - j) * (He j x * stdNormalPDF x) := by
      ext x
      rw [He_add l x (α * s), Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hintj : ∀ j : ℕ,
        IntegrableOn (fun x : ℝ ↦ (l.choose j : ℝ) * (α * s) ^ (l - j) *
          (He j x * stdNormalPDF x)) (Ioi (-d)) := fun j ↦
      ((integrable_He_mul_stdNormal j).const_mul _).integrableOn
    have hsum_int :
        ∀ S : Finset ℕ,
          IntegrableOn (fun x : ℝ ↦ ∑ j ∈ S,
            (l.choose j : ℝ) * (α * s) ^ (l - j) * (He j x * stdNormalPDF x)) (Ioi (-d)) ∧
          (∫ x in Ioi (-d), ∑ j ∈ S,
            (l.choose j : ℝ) * (α * s) ^ (l - j) * (He j x * stdNormalPDF x)) =
            ∑ j ∈ S, ∫ x in Ioi (-d),
              (l.choose j : ℝ) * (α * s) ^ (l - j) * (He j x * stdNormalPDF x) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨?_, by simp⟩
        simp
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ⟨(hintj a).add ih.1, by rw [integral_add (hintj a) ih.1, ih.2]⟩
    rw [hfun, (hsum_int (Finset.range (l + 1))).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
  rw [Finset.sum_range_succ'] at hbin
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, He_zero,
    integral_Ioi_stdNormalPDF_neg] at hbin
  have hpdf_neg : stdNormalPDF (-d) = stdNormalPDF d := by
    simp only [stdNormalPDF_def, TauCeti.Probability.gaussianPDFReal_zero_one, neg_sq]
  have htail :
      (∑ k ∈ Finset.range l,
        (l.choose (k + 1) : ℝ) * (α * s) ^ (l - (k + 1)) *
          ∫ x in Ioi (-d), He (k + 1) x * stdNormalPDF x) =
        ∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * (α * s) ^ (l - j) * He (j - 1) (-d) * stdNormalPDF d := by
    have hrange : Finset.Icc 1 l = (Finset.range l).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨hm1, hml⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hrange, Finset.sum_image (fun a _ b _ h ↦ Nat.succ_injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [stdNormalPDF_def]
    rw [← Nat.succ_eq_add_one,
      integral_Ioi_He_mul_stdNormal (Nat.succ_le_succ (Nat.zero_le k)) (-d),
      Nat.succ_sub_one]
    simp_rw [← stdNormalPDF_def]
    rw [hpdf_neg]
    ring
  have hs_pow : s * (1 / s ^ (l + 1)) = 1 / s ^ l := by
    rw [pow_succ']
    field_simp [hs.ne']
  rw [h1, hshift', hbin, htail]
  calc
    s * ((1 / s ^ (l + 1)) * Real.exp (α * h + α ^ 2 / 2 * v ^ 2 * τ) *
        ((∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * (α * s) ^ (l - j) * He (j - 1) (-d) * stdNormalPDF d) +
          (α * s) ^ l * stdNormalCDF d))
        = (s * (1 / s ^ (l + 1))) * Real.exp (α * h + α ^ 2 / 2 * v ^ 2 * τ) *
            ((α * s) ^ l * stdNormalCDF d +
              ∑ j ∈ Finset.Icc 1 l,
                (l.choose j : ℝ) * (α * s) ^ (l - j) * He (j - 1) (-d) * stdNormalPDF d) := by ring
    _ = (1 / s ^ l) * Real.exp (α * h + α ^ 2 / 2 * v ^ 2 * τ) *
          ((α * s) ^ l * stdNormalCDF d +
            ∑ j ∈ Finset.Icc 1 l,
              (l.choose j : ℝ) * (α * s) ^ (l - j) * He (j - 1) (-d) * stdNormalPDF d) := by
        rw [hs_pow]
/-- Explicit evaluation of `I_{l,1}` at `h = \ln(x / K)` and `\tau = T - t` (Eq. (B.7)). -/
theorem integralI1_eq {r v K T x t : ℝ} (hv : 0 < v) (ht : t < T)
    (l : ℕ) :
    integralI1 l r v (Real.log (x / K)) (T - t) =
      (1 / (v * Real.sqrt (T - t)) ^ l) *
        Real.exp ((kParam r v + 1) / 2 * Real.log (x / K) +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        (((kParam r v + 1) / 2 * (v * Real.sqrt (T - t))) ^ l *
          stdNormalCDF (d1 r v K T x t) +
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * ((kParam r v + 1) / 2 * (v * Real.sqrt (T - t))) ^ (l - j) *
              He (j - 1) (-d1 r v K T x t) * stdNormalPDF (d1 r v K T x t)) := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hd :
      (Real.log (x / K) + (kParam r v + 1) / 2 * v ^ 2 * (T - t)) /
        (v * Real.sqrt (T - t)) = d1 r v K T x t := by
    rw [d1_eq, kParam_def]
    congr 1
    field_simp [hv.ne']
  have hexp :
      (kParam r v + 1) / 2 * Real.log (x / K) + ((kParam r v + 1) / 2) ^ 2 / 2 * v ^ 2 * (T - t) =
        (kParam r v + 1) / 2 * Real.log (x / K) +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t) := by ring
  simpa only [integralI1_def, hd, hexp] using
    integral_Ioi_exp_mul_kernelMode ((kParam r v + 1) / 2) hv hτ l (Real.log (x / K))

/-- Explicit evaluation of `I_{l,2}` at `h = \ln(x / K)` and `\tau = T - t` (Eq. (B.10)). -/
theorem integralI2_eq {r v K T x t : ℝ} (hv : 0 < v) (ht : t < T)
    (l : ℕ) :
    integralI2 l r v (Real.log (x / K)) (T - t) =
      (1 / (v * Real.sqrt (T - t)) ^ l) *
        Real.exp ((kParam r v - 1) / 2 * Real.log (x / K) +
          (kParam r v - 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        (((kParam r v - 1) / 2 * (v * Real.sqrt (T - t))) ^ l *
          stdNormalCDF (d2 r v K T x t) +
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * ((kParam r v - 1) / 2 * (v * Real.sqrt (T - t))) ^ (l - j) *
              He (j - 1) (-d2 r v K T x t) * stdNormalPDF (d2 r v K T x t)) := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hd :
      (Real.log (x / K) + (kParam r v - 1) / 2 * v ^ 2 * (T - t)) /
        (v * Real.sqrt (T - t)) = d2 r v K T x t := by
    rw [d2_eq, kParam_def]
    congr 1
    field_simp [hv.ne']
  have hexp :
      (kParam r v - 1) / 2 * Real.log (x / K) + ((kParam r v - 1) / 2) ^ 2 / 2 * v ^ 2 * (T - t) =
        (kParam r v - 1) / 2 * Real.log (x / K) +
          (kParam r v - 1) ^ 2 / 8 * v ^ 2 * (T - t) := by ring
  simpa only [integralI2_def, hd, hexp] using
    integral_Ioi_exp_mul_kernelMode ((kParam r v - 1) / 2) hv hτ l (Real.log (x / K))

/-! ### Appendix C: Lemma 2 and explicit formulas for `J_l` and `B_l` -/

/-- Lemma 2(a): cancellation of the upper exponential factor to `x_t`. -/
theorem lemma_canonical_a {r v K T x t : ℝ} (hK : 0 < K) (hx : 0 < x) :
    K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
        (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
      Real.exp ((kParam r v + 1) / 2 * Real.log (x / K) +
        (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) = x := by
  rw [mul_assoc, ← Real.exp_add]
  have harg :
      (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) +
        ((kParam r v + 1) / 2 * Real.log (x / K) +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) = Real.log (x / K) := by ring
  rw [harg, Real.exp_log (div_pos hx hK), mul_div_cancel₀ _ hK.ne']

/-- Lemma 2(b): reduction of the lower exponential factor to `K e^{-r \tau}`. -/
theorem lemma_canonical_b {r v K T x t : ℝ} (hv : v ≠ 0) :
    K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
        (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
      Real.exp ((kParam r v - 1) / 2 * Real.log (x / K) +
        (kParam r v - 1) ^ 2 / 8 * v ^ 2 * (T - t)) = K * Real.exp (-r * (T - t)) := by
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  rw [kParam_def]
  field_simp [hv]
  ring

/-- Lemma 2(c): Black–Scholes density identity `x_t n(d_1) = K e^{-r \tau} n(d_2)`. -/
theorem lemma_canonical_c {r v K T x t : ℝ} (hK : 0 < K) (hv : v ≠ 0) (hx : 0 < x) (ht : t < T) :
    x * stdNormalPDF (d1 r v K T x t) =
      K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
  simpa only [stdNormalPDF_def, d1_def, d2_def] using
    TauCeti.BlackScholes.mul_gaussianPDFReal_dPlus hx hK hv (sub_pos.2 ht)

/-- Homogeneous correction coefficient `B_l(x_t, t)` (Eq. (18)). -/
noncomputable def homogTermB (l : ℕ) (r v K T x t : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 l,
    (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
      ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t) -
        (r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t))

/-- Unfolding lemma for `homogTermB`. -/
theorem homogTermB_def (l : ℕ) (r v K T x t : ℝ) :
    homogTermB l r v K T x t =
      ∑ j ∈ Finset.Icc 1 l,
        (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
          ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t) -
            (r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t)) :=
  rfl

/-- Transformed Black–Scholes integral mode `J_l(x_t, t)` (Eq. (16)). -/
noncomputable def modeJ (l : ℕ) (r v K T x t : ℝ) : ℝ :=
  wOfY r v K T (integralI l r v) x t

/-- Unfolding lemma for `modeJ`. -/
theorem modeJ_def (l : ℕ) (r v K T x t : ℝ) :
    modeJ l r v K T x t = wOfY r v K T (integralI l r v) x t :=
  rfl

/-- Upper component `J_{l,1}` (Appendix C, Eq. (C.1)). -/
noncomputable def modeJ1 (l : ℕ) (r v K T x t : ℝ) : ℝ :=
  wOfY r v K T (integralI1 l r v) x t

/-- Lower component `J_{l,2}` (Appendix C, Eq. (C.1)). -/
noncomputable def modeJ2 (l : ℕ) (r v K T x t : ℝ) : ℝ :=
  wOfY r v K T (integralI2 l r v) x t

/-- Splitting `J_l = J_{l,1} - J_{l,2}` (Appendix C, Eq. (C.4)). -/
theorem modeJ_eq_sub {r v K T x t : ℝ} (hv : 0 < v) (ht : t < T) (l : ℕ) :
    modeJ l r v K T x t = modeJ1 l r v K T x t - modeJ2 l r v K T x t := by
  rw [modeJ_def, modeJ1, modeJ2, wOfY_def, wOfY_def, wOfY_def,
    integralI_eq_sub hv (sub_pos.2 ht) l r (Real.log (x / K))]
  ring

/-- Explicit formula for `J_{l,1}` (Appendix C, Eq. (C.2)). -/
theorem modeJ1_eq {r v K T x t : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x) (ht : t < T) (l : ℕ) :
    modeJ1 l r v K T x t =
      x * (1 / (v * Real.sqrt (T - t)) ^ l) *
        (((kParam r v + 1) / 2 * (v * Real.sqrt (T - t))) ^ l *
          stdNormalCDF (d1 r v K T x t) +
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * ((kParam r v + 1) / 2 * (v * Real.sqrt (T - t))) ^ (l - j) *
              He (j - 1) (-d1 r v K T x t) * stdNormalPDF (d1 r v K T x t)) := by
  let T₁ : ℝ :=
    ((kParam r v + 1) / 2 * (v * Real.sqrt (T - t))) ^ l * stdNormalCDF (d1 r v K T x t) +
      ∑ j ∈ Finset.Icc 1 l,
        (l.choose j : ℝ) * ((kParam r v + 1) / 2 * (v * Real.sqrt (T - t))) ^ (l - j) *
          He (j - 1) (-d1 r v K T x t) * stdNormalPDF (d1 r v K T x t)
  rw [modeJ1, wOfY_def, integralI1_eq hv ht l]
  change K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
        (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
      ((1 / (v * Real.sqrt (T - t)) ^ l) *
        Real.exp ((kParam r v + 1) / 2 * Real.log (x / K) +
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) * T₁) =
    x * (1 / (v * Real.sqrt (T - t)) ^ l) * T₁
  have ha := lemma_canonical_a (r := r) (v := v) (T := T) (t := t) hK hx
  calc
    K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        ((1 / (v * Real.sqrt (T - t)) ^ l) *
          Real.exp ((kParam r v + 1) / 2 * Real.log (x / K) +
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) * T₁)
      = (K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
          Real.exp ((kParam r v + 1) / 2 * Real.log (x / K) +
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t))) *
          (1 / (v * Real.sqrt (T - t)) ^ l) * T₁ := by ring
    _ = x * (1 / (v * Real.sqrt (T - t)) ^ l) * T₁ := by rw [ha]

/-- Explicit formula for `J_{l,2}` (Appendix C, Eq. (C.3)). -/
theorem modeJ2_eq {r v K T x t : ℝ} (hv : 0 < v) (ht : t < T) (l : ℕ) :
    modeJ2 l r v K T x t =
      K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) *
        (((kParam r v - 1) / 2 * (v * Real.sqrt (T - t))) ^ l *
          stdNormalCDF (d2 r v K T x t) +
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * ((kParam r v - 1) / 2 * (v * Real.sqrt (T - t))) ^ (l - j) *
              He (j - 1) (-d2 r v K T x t) * stdNormalPDF (d2 r v K T x t)) := by
  let T₂ : ℝ :=
    ((kParam r v - 1) / 2 * (v * Real.sqrt (T - t))) ^ l * stdNormalCDF (d2 r v K T x t) +
      ∑ j ∈ Finset.Icc 1 l,
        (l.choose j : ℝ) * ((kParam r v - 1) / 2 * (v * Real.sqrt (T - t))) ^ (l - j) *
          He (j - 1) (-d2 r v K T x t) * stdNormalPDF (d2 r v K T x t)
  rw [modeJ2, wOfY_def, integralI2_eq hv ht l]
  change K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
        (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
      ((1 / (v * Real.sqrt (T - t)) ^ l) *
        Real.exp ((kParam r v - 1) / 2 * Real.log (x / K) +
          (kParam r v - 1) ^ 2 / 8 * v ^ 2 * (T - t)) * T₂) =
    K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) * T₂
  have hb := lemma_canonical_b (r := r) (K := K) (T := T) (x := x) (t := t) hv.ne'
  calc
    K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
          (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
        ((1 / (v * Real.sqrt (T - t)) ^ l) *
          Real.exp ((kParam r v - 1) / 2 * Real.log (x / K) +
            (kParam r v - 1) ^ 2 / 8 * v ^ 2 * (T - t)) * T₂)
      = (K * Real.exp (-((kParam r v - 1) / 2) * Real.log (x / K) -
            (kParam r v + 1) ^ 2 / 8 * v ^ 2 * (T - t)) *
          Real.exp ((kParam r v - 1) / 2 * Real.log (x / K) +
            (kParam r v - 1) ^ 2 / 8 * v ^ 2 * (T - t))) *
          (1 / (v * Real.sqrt (T - t)) ^ l) * T₂ := by ring
    _ = K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) * T₂ := by rw [hb]

/-- Zeroth mode `J_0` equals the Black–Scholes European call price `w^{BS}(x_t, t)` (Eq. (19)). -/
theorem modeJ_zero_eq_wBS {r v K T x t : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x) (ht : t < T) :
    modeJ 0 r v K T x t = wBS r v K T x t := by
  rw [modeJ_eq_sub hv ht 0, modeJ1_eq hK hv hx ht 0, modeJ2_eq hv ht 0, wBS_eq]
  simp only [pow_zero, one_div, inv_one, mul_one, Finset.Icc_eq_empty_of_lt zero_lt_one,
    Finset.sum_empty, add_zero]
  ring

/-- Fundamental heat solution transformed back via `wOfY` equals `w^{BS}` everywhere on
`(0, ∞) × (-∞, T)`. -/
theorem wOfY_yFund_eq_wBS {r v K T x t : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x) (ht : t < T) :
    wOfY r v K T (yFund r v) x t = wBS r v K T x t := by
  have heq : yFund r v = integralI 0 r v := by
    ext h τ
    exact (integralI_zero_eq_yFund r v h τ).symm
  rw [heq, ← modeJ_def, modeJ_zero_eq_wBS hK hv hx ht]

/-- Explicit decomposition of `J_l` for `l ≥ 1` in terms of `J_0`, `N(d_2)`, and `B_l`
(Eq. (17) and Appendix C, Eq. (C.4)). -/
theorem modeJ_eq {r v K T x t : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x) (ht : t < T) (l : ℕ) :
    modeJ l r v K T x t =
      (r / v ^ 2 + 1 / 2) ^ l * modeJ 0 r v K T x t +
        ((r / v ^ 2 + 1 / 2) ^ l - (r / v ^ 2 - 1 / 2) ^ l) *
          K * Real.exp (-r * (T - t)) * stdNormalCDF (d2 r v K T x t) +
        homogTermB l r v K T x t * K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hsne : v * Real.sqrt (T - t) ≠ 0 := by positivity
  have hkplus : (kParam r v + 1) / 2 = r / v ^ 2 + 1 / 2 := by
    rw [kParam_def]
    field_simp [hv.ne']
  have hkminus : (kParam r v - 1) / 2 = r / v ^ 2 - 1 / 2 := by
    rw [kParam_def]
    field_simp [hv.ne']
  rw [modeJ_eq_sub hv ht l, modeJ1_eq hK hv hx ht l, modeJ2_eq hv ht l,
    modeJ_zero_eq_wBS hK hv hx ht, wBS_eq, homogTermB_def, hkplus, hkminus]
  have hterm1 :
      x * (1 / (v * Real.sqrt (T - t)) ^ l) *
        (((r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t))) ^ l * stdNormalCDF (d1 r v K T x t)) =
        (r / v ^ 2 + 1 / 2) ^ l * (x * stdNormalCDF (d1 r v K T x t)) := by
    rw [mul_pow ((r / v ^ 2 + 1 / 2) : ℝ) (v * Real.sqrt (T - t)) l]
    field_simp [hsne, hv.ne']
  have hterm2 :
      K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) *
        (((r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t))) ^ l * stdNormalCDF (d2 r v K T x t)) =
        (r / v ^ 2 - 1 / 2) ^ l *
          (K * Real.exp (-r * (T - t)) * stdNormalCDF (d2 r v K T x t)) := by
    rw [mul_pow ((r / v ^ 2 - 1 / 2) : ℝ) (v * Real.sqrt (T - t)) l]
    field_simp [hsne, hv.ne']
  have hsum1 :
      x * (1 / (v * Real.sqrt (T - t)) ^ l) *
        (∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * ((r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t))) ^ (l - j) *
            He (j - 1) (-d1 r v K T x t) * stdNormalPDF (d1 r v K T x t)) =
        (∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
            ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t))) *
          K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ l := (Finset.mem_Icc.mp hj).2
    have hpow : (v * Real.sqrt (T - t)) ^ l =
        (v * Real.sqrt (T - t)) ^ (l - j) * (v * Real.sqrt (T - t)) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    have hc := lemma_canonical_c (r := r) (v := v) (T := T) (t := t) hK hv.ne' hx ht
    calc
      x * (1 / (v * Real.sqrt (T - t)) ^ l) *
          ((l.choose j : ℝ) * ((r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t))) ^ (l - j) *
            He (j - 1) (-d1 r v K T x t) * stdNormalPDF (d1 r v K T x t))
          = (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ l) *
              ((r / v ^ 2 + 1 / 2) ^ (l - j) * (v * Real.sqrt (T - t)) ^ (l - j)) *
              He (j - 1) (-d1 r v K T x t) * (x * stdNormalPDF (d1 r v K T x t)) := by
            rw [← mul_pow ((r / v ^ 2 + 1 / 2) : ℝ) (v * Real.sqrt (T - t)) (l - j)]
            ring
      _ = (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
            ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t)) *
            K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
            rw [hc, hpow]
            field_simp [hsne, hv.ne']
  have hsum2 :
      K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) *
        (∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * ((r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t))) ^ (l - j) *
            He (j - 1) (-d2 r v K T x t) * stdNormalPDF (d2 r v K T x t)) =
        (∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
            ((r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t))) *
          K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ l := (Finset.mem_Icc.mp hj).2
    have hpow : (v * Real.sqrt (T - t)) ^ l =
        (v * Real.sqrt (T - t)) ^ (l - j) * (v * Real.sqrt (T - t)) ^ j := by
      rw [← pow_add, Nat.sub_add_cancel hjle]
    calc
      K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) *
          ((l.choose j : ℝ) * ((r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t))) ^ (l - j) *
            He (j - 1) (-d2 r v K T x t) * stdNormalPDF (d2 r v K T x t))
          = (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ l) *
              ((r / v ^ 2 - 1 / 2) ^ (l - j) * (v * Real.sqrt (T - t)) ^ (l - j)) *
              He (j - 1) (-d2 r v K T x t) *
              (K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t)) := by
            rw [← mul_pow ((r / v ^ 2 - 1 / 2) : ℝ) (v * Real.sqrt (T - t)) (l - j)]
            ring
      _ = (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
            ((r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t)) *
            K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
            rw [hpow]
            field_simp [hsne, hv.ne']
  have hsum_diff :
      (∑ j ∈ Finset.Icc 1 l,
        (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
          ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t) -
            (r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t))) *
        K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) =
        ((∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
            ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t))) -
          (∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
              ((r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t)))) *
          K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
    rw [← Finset.sum_sub_distrib]
    congr 3
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    x * (1 / (v * Real.sqrt (T - t)) ^ l) *
        (((r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t))) ^ l * stdNormalCDF (d1 r v K T x t) +
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * ((r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t))) ^ (l - j) *
              He (j - 1) (-d1 r v K T x t) * stdNormalPDF (d1 r v K T x t)) -
      K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) *
        (((r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t))) ^ l * stdNormalCDF (d2 r v K T x t) +
          ∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * ((r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t))) ^ (l - j) *
              He (j - 1) (-d2 r v K T x t) * stdNormalPDF (d2 r v K T x t))
      = (x * (1 / (v * Real.sqrt (T - t)) ^ l) *
            (((r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t))) ^ l *
              stdNormalCDF (d1 r v K T x t)) -
          K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) *
            (((r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t))) ^ l *
              stdNormalCDF (d2 r v K T x t))) +
        (x * (1 / (v * Real.sqrt (T - t)) ^ l) *
            (∑ j ∈ Finset.Icc 1 l,
              (l.choose j : ℝ) * ((r / v ^ 2 + 1 / 2) * (v * Real.sqrt (T - t))) ^ (l - j) *
                He (j - 1) (-d1 r v K T x t) * stdNormalPDF (d1 r v K T x t)) -
          K * Real.exp (-r * (T - t)) * (1 / (v * Real.sqrt (T - t)) ^ l) *
            (∑ j ∈ Finset.Icc 1 l,
              (l.choose j : ℝ) * ((r / v ^ 2 - 1 / 2) * (v * Real.sqrt (T - t))) ^ (l - j) *
                He (j - 1) (-d2 r v K T x t) * stdNormalPDF (d2 r v K T x t))) := by ring
    _ = ((r / v ^ 2 + 1 / 2) ^ l * (x * stdNormalCDF (d1 r v K T x t)) -
          (r / v ^ 2 - 1 / 2) ^ l *
            (K * Real.exp (-r * (T - t)) * stdNormalCDF (d2 r v K T x t))) +
        ((∑ j ∈ Finset.Icc 1 l,
          (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
            ((r / v ^ 2 + 1 / 2) ^ (l - j) * He (j - 1) (-d1 r v K T x t))) -
          (∑ j ∈ Finset.Icc 1 l,
            (l.choose j : ℝ) * (1 / (v * Real.sqrt (T - t)) ^ j) *
              ((r / v ^ 2 - 1 / 2) ^ (l - j) * He (j - 1) (-d2 r v K T x t)))) *
          K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
          rw [hterm1, hterm2, hsum1, hsum2]
          ring
    _ = _ := by
          rw [← hsum_diff]
          ring

/-- Explicit formula for `J_1` (Eq. (20)). -/
theorem modeJ_one_eq {r v K T x t : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x) (ht : t < T) :
    modeJ 1 r v K T x t =
      (1 / v ^ 2) * (r + 1 / 2 * v ^ 2) * modeJ 0 r v K T x t +
        K * Real.exp (-r * (T - t)) * stdNormalCDF (d2 r v K T x t) := by
  rw [modeJ_eq hK hv hx ht 1, homogTermB_def]
  have hIcc1 : Finset.Icc 1 1 = {1} := by decide
  rw [hIcc1, Finset.sum_singleton]
  simp only [Nat.choose_self, Nat.cast_one, pow_one, Nat.sub_self, pow_zero, He_zero,
    mul_one, sub_self, mul_zero, zero_mul, add_zero]
  field_simp [hv.ne']
  ring

private lemma d1_d2_sqrt_props {r v K T x t : ℝ} (ht : t < T) :
    d1 r v K T x t =
      (Real.log (x / K) + (r + v ^ 2 / 2) * (T - t)) / (v * Real.sqrt (T - t)) ∧
    d2 r v K T x t =
      (Real.log (x / K) + (r - v ^ 2 / 2) * (T - t)) / (v * Real.sqrt (T - t)) ∧
    T - t ≠ 0 ∧
    Real.sqrt (T - t) ≠ 0 ∧
    Real.sqrt (T - t) ^ 2 = T - t := by
  have htau : 0 < T - t := sub_pos.2 ht
  exact ⟨d1_eq r v K T x t, d2_eq r v K T x t, htau.ne',
    (Real.sqrt_pos.2 htau).ne', Real.sq_sqrt htau.le⟩

/-- Explicit formula for `J_2` (Eq. (21)). -/
theorem modeJ_two_eq {r v K T x t : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x) (ht : t < T) :
    modeJ 2 r v K T x t =
      (1 / v ^ 4) * (r + 1 / 2 * v ^ 2) ^ 2 * modeJ 0 r v K T x t +
        (2 * r / v ^ 2) * K * Real.exp (-r * (T - t)) * stdNormalCDF (d2 r v K T x t) +
        (1 / (v * Real.sqrt (T - t))) * K * Real.exp (-r * (T - t)) *
          stdNormalPDF (d2 r v K T x t) := by
  rw [modeJ_eq hK hv hx ht 2, homogTermB_def]
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc2, Finset.sum_pair (by decide)]
  norm_num [He_zero, He_one]
  obtain ⟨hd1, hd2, htau, hsq, hsq2⟩ := d1_d2_sqrt_props ht
  rw [hd1, hd2]
  set τ : ℝ := T - t
  field_simp [hv.ne', htau, hsq]
  rw [show Real.sqrt τ ^ 3 = Real.sqrt τ ^ 2 * Real.sqrt τ by ring, hsq2]
  ring

/-- Explicit formula for `J_3` (Eq. (22)). -/
theorem modeJ_three_eq {r v K T x t : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x) (ht : t < T) :
    modeJ 3 r v K T x t =
      (1 / v ^ 6) * (r + 1 / 2 * v ^ 2) ^ 3 * modeJ 0 r v K T x t +
        (3 * r ^ 2 / v ^ 4 + 1 / 4) * K * Real.exp (-r * (T - t)) *
          stdNormalCDF (d2 r v K T x t) +
        (1 / (v ^ 3 * (T - t) * Real.sqrt (T - t))) *
          (2 * r * (T - t) - Real.log (x / K)) *
          K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
  rw [modeJ_eq hK hv hx ht 3, homogTermB_def]
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc3]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num [He_zero, He_one, He_two]
  obtain ⟨hd1, hd2, htau, hsq, hsq2⟩ := d1_d2_sqrt_props ht
  rw [hd1, hd2]
  set τ : ℝ := T - t
  field_simp [hv.ne', htau, hsq]
  rw [show Real.sqrt τ ^ 5 = (Real.sqrt τ ^ 2) ^ 2 * Real.sqrt τ by ring,
    show Real.sqrt τ ^ 4 = (Real.sqrt τ ^ 2) ^ 2 by ring, hsq2]
  ring

/-- Explicit formula for `J_4` (Eq. (23)). -/
theorem modeJ_four_eq {r v K T x t : ℝ} (hK : 0 < K) (hv : 0 < v) (hx : 0 < x) (ht : t < T) :
    modeJ 4 r v K T x t =
      (1 / v ^ 8) * (r + 1 / 2 * v ^ 2) ^ 4 * modeJ 0 r v K T x t +
        (r / v ^ 6) * (4 * r ^ 2 + v ^ 4) * K * Real.exp (-r * (T - t)) *
          stdNormalCDF (d2 r v K T x t) +
        (1 / (4 * v ^ 5 * (T - t) ^ 2 * Real.sqrt (T - t))) *
          ((12 * r ^ 2 + v ^ 4) * (T - t) ^ 2 -
            4 * (v ^ 2 + 2 * r * Real.log (x / K)) * (T - t) +
            4 * (Real.log (x / K)) ^ 2) *
          K * Real.exp (-r * (T - t)) * stdNormalPDF (d2 r v K T x t) := by
  rw [modeJ_eq hK hv hx ht 4, homogTermB_def]
  have hIcc4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc4]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  norm_num [He_zero, He_one, He_two, He_three]
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hch]
  norm_num
  obtain ⟨hd1, hd2, htau, hsq, hsq2⟩ := d1_d2_sqrt_props ht
  rw [hd1, hd2]
  set τ : ℝ := T - t
  field_simp [hv.ne', htau, hsq]
  rw [show Real.sqrt τ ^ 7 = (Real.sqrt τ ^ 2) ^ 3 * Real.sqrt τ by ring,
    show Real.sqrt τ ^ 6 = (Real.sqrt τ ^ 2) ^ 3 by ring,
    show Real.sqrt τ ^ 4 = (Real.sqrt τ ^ 2) ^ 2 by ring, hsq2]
  ring

/-! ### General Black–Scholes solution `w^{\pmb{\eta}}` (Eq. (24)) -/

/-- Each mode `J_l` solves the Black–Scholes PDE on `(0, ∞) × (-∞, T)` (Section 2, Eq. (16)). -/
theorem modeJ_isBlackScholesSolution {r v K T : ℝ} (hK : 0 < K) (hv : 0 < v) (l : ℕ) :
    IsBlackScholesSolution r v T (modeJ l r v K T) :=
  wOfY_isBlackScholesSolution_of_isHeatSolution hK hv.ne' (integralI_isHeatSolution hv l r)

private lemma bsSolutionAt_congr_of_eventuallyEq {r v x t : ℝ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsBlackScholesSolutionAt r v w₁ x t)
    (heq : (fun p : ℝ × ℝ ↦ w₁ p.1 p.2) =ᶠ[𝓝 (x, t)] fun p : ℝ × ℝ ↦ w₂ p.1 p.2) :
    IsBlackScholesSolutionAt r v w₂ x t := by
  rcases hw₁ with ⟨ht₁, hx₁, hxx₁, hpde₁⟩
  have hval : w₁ x t = w₂ x t := heq.self_of_nhds
  have het : (fun u ↦ w₁ x u) =ᶠ[𝓝 t] fun u ↦ w₂ x u :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds heq
  have hex : (fun y ↦ w₁ y t) =ᶠ[𝓝 x] fun y ↦ w₂ y t :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds heq
  have hexx : deriv (fun y ↦ w₁ y t) =ᶠ[𝓝 x] deriv (fun y ↦ w₂ y t) := hex.deriv
  refine ⟨het.differentiableAt_iff.1 ht₁, hex.differentiableAt_iff.1 hx₁,
    hexx.differentiableAt_iff.1 hxx₁, ?_⟩
  rw [bsPdeResidual_def, ← hval, ← het.deriv_eq, ← hex.deriv_eq, ← hexx.deriv_eq]
  exact hpde₁

/-- Each homogeneous correction `B_l(x_t, t) K e^{-r \tau} n(d_2)` solves the Black–Scholes PDE
on `(0, ∞) × (-∞, T)` (Section 2, lines 274–277). -/
theorem homogTermB_mul_isBlackScholesSolution {r v K T : ℝ} (hK : 0 < K) (hv : 0 < v) (l : ℕ) :
    IsBlackScholesSolution r v T
      (fun x t ↦ homogTermB l r v K T x t * K * Real.exp (-r * (T - t)) *
        stdNormalPDF (d2 r v K T x t)) := by
  have hlin :
      IsBlackScholesSolution r v T
        (fun x t ↦ modeJ l r v K T x t -
          ((r / v ^ 2 + 1 / 2) ^ l * modeJ 0 r v K T x t +
            ((r / v ^ 2 + 1 / 2) ^ l - (r / v ^ 2 - 1 / 2) ^ l) *
              digitalCallPrice r v K T x t)) :=
    (modeJ_isBlackScholesSolution hK hv l).sub
      (((modeJ_isBlackScholesSolution hK hv 0).const_mul _).add
        ((digitalCallPrice_isBlackScholesSolution hK hv.ne').const_mul _))
  intro x t ⟨hx, ht⟩
  have heq :
      (fun p : ℝ × ℝ ↦ modeJ l r v K T p.1 p.2 -
        ((r / v ^ 2 + 1 / 2) ^ l * modeJ 0 r v K T p.1 p.2 +
          ((r / v ^ 2 + 1 / 2) ^ l - (r / v ^ 2 - 1 / 2) ^ l) *
            digitalCallPrice r v K T p.1 p.2)) =ᶠ[𝓝 (x, t)]
        fun p : ℝ × ℝ ↦ homogTermB l r v K T p.1 p.2 * K * Real.exp (-r * (T - p.2)) *
          stdNormalPDF (d2 r v K T p.1 p.2) := by
    filter_upwards [(isOpen_Ioi.prod isOpen_Iio).mem_nhds ⟨hx, ht⟩] with p ⟨hx', ht'⟩
    rw [modeJ_eq hK hv hx' ht' l, digitalCallPrice_def]
    ring
  exact bsSolutionAt_congr_of_eventuallyEq (hlin x t ⟨hx, ht⟩) heq

/-- General Black–Scholes solution `w^{\pmb{\eta}}(x_t, t)` in `\pmb{\eta}`-parameterization
(Eq. (24)). -/
noncomputable def wEta (M : ℕ) (η : Fin (M + 1) → ℝ) (r v K T x t : ℝ) : ℝ :=
  wBS r v K T x t +
    ∑ m : Fin (M + 1),
      η m * homogTermB (m.1 + 1) r v K T x t * K * Real.exp (-r * (T - t)) *
        stdNormalPDF (d2 r v K T x t)

/-- Unfolding lemma for `wEta`. -/
theorem wEta_def (M : ℕ) (η : Fin (M + 1) → ℝ) (r v K T x t : ℝ) :
    wEta M η r v K T x t =
      wBS r v K T x t +
        ∑ m : Fin (M + 1),
          η m * homogTermB (m.1 + 1) r v K T x t * K * Real.exp (-r * (T - t)) *
            stdNormalPDF (d2 r v K T x t) :=
  rfl

/-- `wEta` solves the Black–Scholes PDE on `(0, ∞) × (-∞, T)` for any `M` and `\pmb{\eta}`
(Section 2, lines 284–285). -/
theorem wEta_isBlackScholesSolution (M : ℕ) (η : Fin (M + 1) → ℝ) {r v K T : ℝ}
    (hK : 0 < K) (hv : 0 < v) :
    IsBlackScholesSolution r v T (wEta M η r v K T) := by
  have hsum :
      IsBlackScholesSolution r v T
        (fun x t ↦ wBS r v K T x t +
          ∑ m : Fin (M + 1),
            η m * (homogTermB (m.1 + 1) r v K T x t * K * Real.exp (-r * (T - t)) *
              stdNormalPDF (d2 r v K T x t))) :=
    (wBS_isBlackScholesSolution hK hv.ne').add
      (IsBlackScholesSolution.sum fun m _ ↦
        (homogTermB_mul_isBlackScholesSolution hK hv (m.1 + 1)).const_mul (η m))
  have heq :
      wEta M η r v K T =
        fun x t ↦ wBS r v K T x t +
          ∑ m : Fin (M + 1),
            η m * (homogTermB (m.1 + 1) r v K T x t * K * Real.exp (-r * (T - t)) *
              stdNormalPDF (d2 r v K T x t)) := by
    ext x t
    rw [wEta_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [heq]
  exact hsum

end Papers.arxiv_2609_36447
