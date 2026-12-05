module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Gismondi, Kunyi, Ma, Mandon
   Pathak, Alexandru F. Radu, "Non-unique solutions to the periodic gKdV equation",
   arXiv:2606.06916, https://arxiv.org/abs/2606.06916. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2606_06916.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Decay

/-!
# $L^k$-Normalized Intermittent Slabs

Constructs the compactly supported zero-mean, nonnegative-Fourier-transform profile $\phi_k$ and
the resulting $L^k$-normalized intermittent slabs $\rho_{k,\lambda,\mu}$ on
$\mathbb{T} = \mathbb{R}/\mathbb{Z}$, together with $L^p$ bounds, exact Fourier series
representations, high-frequency tail decay, and the discrete $j$-fold convolution bound for
$\hat{\phi}_k$ (`arXiv:2606.06916`).

## Main declarations

* `slabProfile`, `slabProfileHat`: smooth profile $\phi_k$ supported in $(-1/4, 1/4)$ with
  $\int_{\mathbb{R}} \phi_k = 0$, $\int_{\mathbb{R}} \phi_k^k = 1$ ($k \ge 2$),
  $\hat{\phi}_k \ge 0$.
* `intermittentSlabLift`, `intermittentSlab`: $1/\mu$-periodic smooth slab with zero mean, unit
  $k$-th moment, and $L^p$ estimates.
* `realFourierCoeff_intermittentSlab`, `intermittentSlab_hasSum_fourier`,
  `realFourierCoeff_intermittentSlab_pow`: Fourier series of $\rho$ and $\rho^k$.
* `intermittentSlab_highFreq_tsum_le`, `slabProfileHat_discrete_conv_le`: high-frequency Wiener
  tail and discrete $j$-fold convolution.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex MeasureTheory AddCircle Set Filter Topology ContinuousLinearMap
open scoped ContDiff ENNReal Convolution FourierTransform

namespace Papers.arxiv_2606_06916

/-! ### 1. Compactly Supported Profile $\phi_k$ (`lem:boldW` proof) -/

private lemma abs_ge_of_notMem_Ioc {a x : ℝ} (hx : x ∉ Set.Ioc (-a) a) : a ≤ |x| := by
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  exact hx.elim (fun h ↦ (le_neg.2 h).trans (neg_le_abs x)) fun h ↦ h.le.trans (le_abs_self x)

private lemma hasCompactSupport_of_abs_ge {f : ℝ → ℝ} {r : ℝ}
    (hf : ∀ x, r ≤ |x| → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) fun x hx ↦ by
    by_contra h; exact hx (hf x (le_of_lt (not_le.1 fun hle ↦ h (abs_le.1 hle))))

private lemma integral_ofReal_eq (f : ℝ → ℝ) :
    ∫ x : ℝ, (f x : ℂ) = ((∫ x : ℝ, f x : ℝ) : ℂ) := _root_.integral_ofReal

private lemma fourier_zero_eq_integral (f : ℝ → ℂ) : 𝓕 f 0 = ∫ x : ℝ, f x := by
  simp [Real.fourier_real_eq_integral_exp_smul]

private lemma fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ c * f x) ξ = c * 𝓕 f ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, ← integral_const_mul]
  congr 1 with x; ring

private lemma continuous_fourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  (continuous_of_dominated (bound := fun x ↦ ‖f x‖)
    (fun w ↦ (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * x * w) * I)).aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by simp [Complex.norm_exp])
    hf.norm (Eventually.of_forall fun _ ↦ by fun_prop)).congr fun w ↦
      (Real.fourier_real_eq_integral_exp_smul f w).symm

private lemma le_div_one_add_sq {y f B : ℝ} (hf : 0 ≤ f) (hB : (1 + |y|) ^ 2 * f ≤ B) :
    f ≤ B / (1 + y ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  exact (mul_le_mul_of_nonneg_left h1 hf).trans (by linarith)

private def baseBump : ContDiffBump (0 : ℝ) := ⟨1 / 48, 1 / 24, by norm_num, by norm_num⟩
private lemma baseBump_contDiff : ContDiff ℝ ∞ (baseBump : ℝ → ℝ) := baseBump.contDiff
private lemma baseBump_integrable : Integrable (baseBump : ℝ → ℝ) :=
  baseBump_contDiff.continuous.integrable_of_hasCompactSupport baseBump.hasCompactSupport

private def baseDiff (x : ℝ) : ℝ := baseBump (x - 1 / 24) - baseBump (x + 1 / 24)

private lemma baseDiff_contDiff : ContDiff ℝ ∞ baseDiff :=
  (baseBump_contDiff.comp (contDiff_id.sub contDiff_const)).sub
    (baseBump_contDiff.comp (contDiff_id.add contDiff_const))

private lemma baseDiff_eq_zero {x : ℝ} (hx : 1 / 12 ≤ |x|) : baseDiff x = 0 := by
  have h1 : baseBump.rOut ≤ dist (x - 1 / 24) 0 := by
    rw [Real.dist_eq, sub_zero]
    have := abs_sub_abs_le_abs_sub x (1 / 24)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)] at this; dsimp [baseBump]; linarith
  have h2 : baseBump.rOut ≤ dist (x + 1 / 24) 0 := by
    rw [Real.dist_eq, sub_zero]
    have := abs_sub_abs_le_abs_sub x (-(1 / 24))
    rw [sub_neg_eq_add, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)] at this
    dsimp [baseBump]; linarith
  rw [baseDiff, baseBump.zero_of_le_dist h1, baseBump.zero_of_le_dist h2, sub_zero]

private lemma baseDiff_hasCompactSupport : HasCompactSupport baseDiff :=
  hasCompactSupport_of_abs_ge fun _ ↦ baseDiff_eq_zero

private lemma baseDiff_integrable : Integrable baseDiff :=
  baseDiff_contDiff.continuous.integrable_of_hasCompactSupport baseDiff_hasCompactSupport

private lemma baseDiff_integral_zero : ∫ x : ℝ, baseDiff x = 0 := by
  rw [show baseDiff = fun x ↦ baseBump (x - 1 / 24) - baseBump (x + 1 / 24) from rfl,
    integral_sub (baseBump_integrable.comp_sub_right _) (baseBump_integrable.comp_add_right _),
    MeasureTheory.integral_sub_right_eq_self, MeasureTheory.integral_add_right_eq_self, sub_self]

private def baseProfile (x : ℝ) : ℝ :=
  (baseDiff ⋆[ContinuousLinearMap.mul ℝ ℝ] (fun t ↦ baseDiff (-t))) x

private lemma baseProfile_contDiff : ContDiff ℝ ∞ baseProfile :=
  baseDiff_hasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    baseDiff_contDiff (baseDiff_contDiff.continuous.comp continuous_neg).locallyIntegrable

private lemma baseProfile_eq_zero_of_abs_ge {x : ℝ} (hx : 1 / 4 ≤ |x|) : baseProfile x = 0 := by
  simp only [baseProfile, convolution_def, ContinuousLinearMap.mul_apply']
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 1 / 12 ≤ |t|
  · simp [baseDiff_eq_zero ht]
  · have := abs_sub_abs_le_abs_sub x t; rw [abs_sub_comm] at this
    simp [baseDiff_eq_zero (by linarith [not_le.1 ht] : 1 / 12 ≤ |t - x|)]

private lemma baseProfile_hasCompactSupport : HasCompactSupport baseProfile :=
  hasCompactSupport_of_abs_ge fun _ ↦ baseProfile_eq_zero_of_abs_ge

private lemma baseProfile_integrable : Integrable baseProfile :=
  baseProfile_contDiff.continuous.integrable_of_hasCompactSupport baseProfile_hasCompactSupport

private def baseHat (ξ : ℝ) : ℝ := ‖𝓕 (fun x : ℝ ↦ (baseDiff x : ℂ)) ξ‖ ^ 2
private lemma baseHat_nonneg (ξ : ℝ) : 0 ≤ baseHat ξ := sq_nonneg _
private lemma baseHat_continuous : Continuous baseHat :=
  (continuous_fourier_of_integrable baseDiff_integrable.ofReal).norm.pow 2

private lemma baseProfile_fourier_eq (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (baseProfile x : ℂ)) ξ = (baseHat ξ : ℂ) := by
  have hconv : (fun x : ℝ ↦ (baseProfile x : ℂ)) =
      (fun x : ℝ ↦ (baseDiff x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x : ℝ ↦ (baseDiff (-x) : ℂ)) := funext fun x ↦ by
    simp only [baseProfile, convolution_def, ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul]
    exact (integral_ofReal_eq _).symm
  have hmul := Real.fourier_mul_convolution_eq (f₁ := fun x : ℝ ↦ (baseDiff x : ℂ))
    (f₂ := fun x : ℝ ↦ (baseDiff (-x) : ℂ)) baseDiff_integrable.ofReal
    baseDiff_integrable.comp_neg.ofReal ξ
  have hneg : 𝓕 (fun x : ℝ ↦ (baseDiff (-x) : ℂ)) ξ =
      starRingEnd ℂ (𝓕 (fun x : ℝ ↦ (baseDiff x : ℂ)) ξ) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_conj, ← MeasureTheory.integral_neg_eq_self]
    congr 1 with t
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal, neg_neg, ← Complex.exp_conj]
    congr 2; simp [Complex.conj_I]
  rw [hconv, hmul, hneg, Complex.mul_conj, Complex.normSq_eq_norm_sq, baseHat]

private lemma baseProfile_integral_zero : ∫ x : ℝ, baseProfile x = 0 := by
  have h0 := baseProfile_fourier_eq 0
  rw [fourier_zero_eq_integral, integral_ofReal_eq] at h0
  have hd0 : 𝓕 (fun x : ℝ ↦ (baseDiff x : ℂ)) 0 = 0 := by
    rw [fourier_zero_eq_integral, integral_ofReal_eq, baseDiff_integral_zero, Complex.ofReal_zero]
  rw [show baseHat 0 = 0 by simp [baseHat, hd0], Complex.ofReal_zero] at h0
  exact Complex.ofReal_injective h0

private lemma baseHat_decay (M : ℕ) : ∃ C > 0, ∀ ξ : ℝ, (1 + |ξ|) ^ M * baseHat ξ ≤ C := by
  have hcd : ContDiff ℝ ∞ (fun x : ℝ ↦ (baseProfile x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp baseProfile_contDiff
  obtain ⟨C, hC⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hcd
    (baseProfile_hasCompactSupport.comp_left Complex.ofReal_zero) M
  refine ⟨max C 1, by positivity, fun ξ ↦ ?_⟩
  have hn : ‖𝓕 (fun x : ℝ ↦ (baseProfile x : ℂ)) ξ‖ = baseHat ξ := by
    rw [baseProfile_fourier_eq, Complex.norm_real, Real.norm_of_nonneg (baseHat_nonneg ξ)]
  simpa [Real.norm_eq_abs, hn] using (hC ξ).trans (le_max_left C 1)

private lemma baseHat_integrable : Integrable baseHat := by
  obtain ⟨C, _, hC⟩ := baseHat_decay 2
  refine (integrable_inv_one_add_sq.const_mul C).mono' baseHat_continuous.aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (baseHat_nonneg ξ), mul_comm, ← div_eq_inv_mul]
  exact le_div_one_add_sq (baseHat_nonneg ξ) (hC ξ)

private def convPow : ℕ → ℝ → ℝ
  | 0 => baseHat
  | m + 1 => convPow m ⋆[ContinuousLinearMap.mul ℝ ℝ] baseHat

private lemma fourierInv_baseHat (x : ℝ) :
    𝓕⁻ (fun ξ : ℝ ↦ (baseHat ξ : ℂ)) x = (baseProfile x : ℂ) := by
  have heq : (fun ξ : ℝ ↦ (baseHat ξ : ℂ)) = 𝓕 (fun t : ℝ ↦ (baseProfile t : ℂ)) :=
    funext fun ξ ↦ (baseProfile_fourier_eq ξ).symm
  have hcont : Continuous (fun t : ℝ ↦ (baseProfile t : ℂ)) :=
    Complex.continuous_ofReal.comp baseProfile_contDiff.continuous
  rw [heq]; exact congrFun (hcont.fourierInv_fourier_eq baseProfile_integrable.ofReal
    (heq ▸ baseHat_integrable.ofReal)) x

private lemma convPow_props (m : ℕ) :
    (∀ ξ, 0 ≤ convPow m ξ) ∧ Continuous (convPow m) ∧ Integrable (convPow m) ∧
      ∀ x : ℝ, 𝓕⁻ (fun ξ : ℝ ↦ (convPow m ξ : ℂ)) x = (baseProfile x : ℂ) ^ (m + 1) := by
  induction m with
  | zero => exact ⟨baseHat_nonneg, baseHat_continuous, baseHat_integrable,
      fun x ↦ by simpa [convPow] using fourierInv_baseHat x⟩
  | succ m ih =>
    rcases ih with ⟨hnn, _, hint, hinv⟩
    have hbdd : BddAbove (Set.range fun ξ : ℝ ↦ ‖baseHat ξ‖) := by
      obtain ⟨C, _, hC⟩ := baseHat_decay 0
      exact ⟨C, by
        rintro _ ⟨ξ, rfl⟩; dsimp only
        rw [Real.norm_of_nonneg (baseHat_nonneg ξ)]; simpa using hC ξ⟩
    refine ⟨fun _ ↦ integral_nonneg fun t ↦ mul_nonneg (hnn t) (baseHat_nonneg _),
      hbdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
        hint baseHat_continuous,
      hint.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) baseHat_integrable, fun x ↦ ?_⟩
    have hconv : (fun ξ : ℝ ↦ (convPow (m + 1) ξ : ℂ)) =
        (fun ξ : ℝ ↦ (convPow m ξ : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
          (fun ξ : ℝ ↦ (baseHat ξ : ℂ)) := funext fun ξ ↦ by
      simp only [convPow, convolution_def, ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul]
      exact (integral_ofReal_eq _).symm
    have hmul := Real.fourierInv_mul_convolution_eq (f₁ := fun ξ : ℝ ↦ (convPow m ξ : ℂ))
      (f₂ := fun ξ : ℝ ↦ (baseHat ξ : ℂ)) hint.ofReal baseHat_integrable.ofReal x
    rw [hconv, hmul, hinv x, fourierInv_baseHat x]; ring

private lemma baseProfile_pow_integral_eq_convPow (m : ℕ) :
    ∫ x : ℝ, (baseProfile x) ^ (m + 1) = convPow m 0 := by
  rcases convPow_props m with ⟨_, hcont, hint, hinv⟩
  have hf_int : Integrable (𝓕 (fun ξ : ℝ ↦ (convPow m ξ : ℂ))) := by
    rw [show 𝓕 (fun ξ : ℝ ↦ (convPow m ξ : ℂ)) = fun x ↦ (baseProfile (-x) : ℂ) ^ (m + 1) from
      funext fun x ↦ by
        rw [show 𝓕 (fun ξ : ℝ ↦ (convPow m ξ : ℂ)) x = 𝓕⁻ (fun ξ : ℝ ↦ (convPow m ξ : ℂ)) (-x) by
          rw [Real.fourierInv_eq_fourier_neg, neg_neg], hinv (-x)]]
    have hcc : Continuous (fun x : ℝ ↦ (baseProfile (-x) : ℂ) ^ (m + 1)) := by
      have := baseProfile_contDiff.continuous; fun_prop
    exact hcc.integrable_of_hasCompactSupport (((baseProfile_hasCompactSupport.comp_homeomorph
      (Homeomorph.neg ℝ)).comp_left Complex.ofReal_zero).comp_left
      (g := fun z : ℂ ↦ z ^ (m + 1)) (zero_pow (Nat.succ_ne_zero m)))
  have hcontC : Continuous (fun ξ : ℝ ↦ (convPow m ξ : ℂ)) := Complex.continuous_ofReal.comp hcont
  have hff := congrFun (hcontC.fourier_fourierInv_eq hint.ofReal hf_int) 0
  have heq : 𝓕⁻ (fun ξ : ℝ ↦ (convPow m ξ : ℂ)) =
      fun x : ℝ ↦ (((baseProfile x) ^ (m + 1) : ℝ) : ℂ) :=
    funext fun x ↦ by rw [hinv x, Complex.ofReal_pow]
  rw [heq, fourier_zero_eq_integral, integral_ofReal_eq] at hff
  exact Complex.ofReal_injective hff

private lemma convPow_pos_add {m : ℕ} {a b : ℝ} (ha : 0 < convPow m a) (hb : 0 < baseHat b) :
    0 < convPow (m + 1) (a + b) := by
  rcases convPow_props m with ⟨hnn, hcont, hint, _⟩
  obtain ⟨B, _, hB⟩ := baseHat_decay 0
  let g : ℝ → ℝ := fun t ↦ convPow m t * baseHat (a + b - t)
  have hgc : Continuous g :=
    hcont.mul (baseHat_continuous.comp (continuous_const.sub continuous_id))
  have hgnn : 0 ≤ g := fun t ↦ mul_nonneg (hnn t) (baseHat_nonneg _)
  have hgint : Integrable g := (hint.const_mul B).mono' hgc.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (hgnn t), mul_comm]
      exact mul_le_mul_of_nonneg_left (by simpa using hB (a + b - t)) (hnn t))
  change 0 < ∫ t : ℝ, g t; rw [MeasureTheory.integral_pos_iff_support_of_nonneg hgnn hgint]
  refine (isOpen_ne_fun hgc continuous_const).measure_pos volume ⟨a, ?_⟩
  change convPow m a * baseHat (a + b - a) ≠ 0; rw [add_sub_cancel_left]; exact (mul_pos ha hb).ne'

private lemma baseProfile_pow_integral_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < ∫ x : ℝ, (baseProfile x) ^ k := by
  have hbp : 0 < ∫ x : ℝ, baseBump x := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ baseBump.nonneg)
      baseBump_integrable]
    exact (isOpen_ne_fun baseBump_contDiff.continuous continuous_const).measure_pos volume
      ⟨0, by simp [baseBump.one_of_mem_closedBall (Metric.mem_closedBall_self baseBump.rIn_pos.le)]⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.mem_nhds_iff.1 ((isOpen_ne_fun
    (continuous_fourier_of_integrable baseBump_integrable.ofReal) continuous_const).mem_nhds
      (show 𝓕 (fun x : ℝ ↦ (baseBump x : ℂ)) 0 ≠ 0 by
        rw [fourier_zero_eq_integral, integral_ofReal_eq]; exact Complex.ofReal_ne_zero.2 hbp.ne'))
  have hF : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (baseDiff x : ℂ)) ξ =
      (Complex.exp (↑(-2 * Real.pi * (1 / 24) * ξ) * I) -
        Complex.exp (↑(2 * Real.pi * (1 / 24) * ξ) * I)) *
      𝓕 (fun x : ℝ ↦ (baseBump x : ℂ)) ξ := fun ξ ↦ by
    have hshift : ∀ c : ℝ, 𝓕 (fun x : ℝ ↦ (baseBump (x - c) : ℂ)) ξ =
        Complex.exp (↑(-2 * Real.pi * c * ξ) * I) * 𝓕 (fun x : ℝ ↦ (baseBump x : ℂ)) ξ := fun c ↦ by
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
        ← integral_const_mul, ← MeasureTheory.integral_add_right_eq_self _ c]
      congr 1 with x
      simp only [smul_eq_mul, add_sub_cancel_right, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hint_sub : Integrable (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * I) *
        (baseBump (x - 1 / 24) : ℂ)) :=
      (baseBump_integrable.comp_sub_right (1 / 24)).norm.mono'
        ((Continuous.mul (Complex.continuous_exp.comp (by fun_prop))
          (Complex.continuous_ofReal.comp
            (baseBump_contDiff.continuous.comp (continuous_id.sub continuous_const)))
          ).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    have hint_add : Integrable (fun x : ℝ ↦ Complex.exp (↑(-2 * Real.pi * x * ξ) * I) *
        (baseBump (x - (-(1 / 24))) : ℂ)) :=
      (baseBump_integrable.comp_sub_right (-(1 / 24))).norm.mono'
        ((Continuous.mul (Complex.continuous_exp.comp (by fun_prop))
          (Complex.continuous_ofReal.comp
            (baseBump_contDiff.continuous.comp (continuous_id.sub continuous_const)))
          ).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real])
    have hsub : 𝓕 (fun x : ℝ ↦ (baseDiff x : ℂ)) ξ =
        𝓕 (fun x : ℝ ↦ (baseBump (x - 1 / 24) : ℂ)) ξ -
          𝓕 (fun x : ℝ ↦ (baseBump (x - (-(1 / 24))) : ℂ)) ξ := by
      simp only [Real.fourier_real_eq_integral_exp_smul, baseDiff, Complex.ofReal_sub,
        smul_eq_mul, mul_sub, sub_neg_eq_add]
      exact integral_sub hint_sub (by simpa [sub_neg_eq_add] using hint_add)
    rw [hsub, hshift (1 / 24), hshift (-(1 / 24)), ← sub_mul]; congr 3
    push_cast; ring_nf
  have hpos : ∀ ξ : ℝ, ξ ≠ 0 → |ξ| < min δ 12 → 0 < baseHat ξ := fun ξ hne hlt ↦
    sq_pos_of_pos (norm_pos_iff.2 (by
      rw [hF]; refine mul_ne_zero (sub_ne_zero.2 fun heq ↦ ?_)
        (hδ (by simpa [Real.dist_eq] using lt_of_lt_of_le hlt (min_le_left _ _)))
      rcases Complex.exp_eq_exp_iff_exists_int.1 heq with ⟨n, hn⟩
      have him : -(2 * Real.pi * 24⁻¹ * ξ) =
          2 * Real.pi * 24⁻¹ * ξ + (n : ℝ) * (2 * Real.pi) := by
        simpa [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
          Complex.intCast_im] using congrArg Complex.im hn
      have hn_eq : (n : ℝ) = -(ξ / 12) := mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
        (by linarith)
      have hn0 : n ≠ 0 := fun h0 ↦ hne (by subst h0; simp at hn_eq; linarith)
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [hn_eq, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)] at h1
      linarith [lt_of_lt_of_le hlt (min_le_right δ 12)]))
  set ε : ℝ := min δ 12; have hε : 0 < ε := lt_min hδpos (by norm_num)
  have h1 : 0 < baseHat (ε / 4) :=
    hpos _ (by positivity) (by rw [abs_of_pos (by positivity)]; linarith)
  have hm1 : 0 < baseHat (-(ε / 4)) :=
    hpos _ (by linarith) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have hm2 : 0 < baseHat (-2 * (ε / 4)) := hpos _ (by linarith)
    (by rw [show -2 * (ε / 4) = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith)
  have hconv_pos : ∀ n : ℕ, 1 ≤ n → 0 < convPow n 0 := fun n ↦ by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn; match n with
      | 0 => omega
      | 1 => simpa using convPow_pos_add (m := 0) h1 hm1
      | 2 => simpa [two_mul] using convPow_pos_add (m := 1) (convPow_pos_add (m := 0) h1 h1) hm2
      | m + 3 =>
        have ha := convPow_pos_add (m := m + 1) (ih (m + 1) (by omega) (by omega)) h1
        rw [zero_add] at ha; simpa using convPow_pos_add (m := m + 2) ha hm1
  rw [show k = (k - 1) + 1 by omega, baseProfile_pow_integral_eq_convPow]
  exact hconv_pos (k - 1) (by omega)

/-- Smooth compactly supported profile $\phi_k \in C_c^\infty(-1/4, 1/4)$ normalized so that
$\int_{\mathbb{R}} \phi_k = 0$, $\int_{\mathbb{R}} \phi_k^k = 1$ ($k \ge 2$), and
$\hat{\phi}_k \ge 0$. -/
def slabProfile (k : ℕ) (x : ℝ) : ℝ :=
  baseProfile x / (∫ t : ℝ, (baseProfile t) ^ k) ^ ((k : ℝ)⁻¹)

/-- Real nonnegative Fourier transform $\hat{\phi}_k(\xi)$ of `slabProfile k`. -/
def slabProfileHat (k : ℕ) (ξ : ℝ) : ℝ := (𝓕 (fun x : ℝ ↦ (slabProfile k x : ℂ)) ξ).re

/-- Smoothness `C^∞` of `slabProfile k`. -/
theorem slabProfile_contDiff (k : ℕ) : ContDiff ℝ ∞ (slabProfile k) :=
  baseProfile_contDiff.div_const _

/-- Support bound: `slabProfile k x = 0` whenever `1 / 4 ≤ |x|`. -/
theorem slabProfile_eq_zero_of_abs_ge (k : ℕ) {x : ℝ} (hx : 1 / 4 ≤ |x|) :
    slabProfile k x = 0 := by simp [slabProfile, baseProfile_eq_zero_of_abs_ge hx]

/-- Compact support of `slabProfile k`. -/
theorem slabProfile_hasCompactSupport (k : ℕ) : HasCompactSupport (slabProfile k) :=
  hasCompactSupport_of_abs_ge fun _ ↦ slabProfile_eq_zero_of_abs_ge k

/-- Zero mean $\int_{\mathbb{R}} \phi_k = 0$. -/
theorem slabProfile_integral_eq_zero (k : ℕ) : ∫ x : ℝ, slabProfile k x = 0 := by
  simp [slabProfile, integral_div, baseProfile_integral_zero]

/-- $L^k$-normalization $\int_{\mathbb{R}} \phi_k^k = 1$ for every $k \ge 2$. -/
theorem slabProfile_pow_integral_eq_one {k : ℕ} (hk : 2 ≤ k) :
    ∫ x : ℝ, (slabProfile k x) ^ k = 1 := by
  have hpos := baseProfile_pow_integral_pos hk
  have hpow : ((∫ t : ℝ, (baseProfile t) ^ k) ^ ((k : ℝ)⁻¹)) ^ k =
      ∫ t : ℝ, (baseProfile t) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega)), Real.rpow_one]
  simp_rw [slabProfile, div_pow, hpow]; rw [integral_div, div_self hpos.ne']

private lemma slabProfile_scale_nonneg (k : ℕ) :
    0 ≤ ((∫ t : ℝ, (baseProfile t) ^ k) ^ ((k : ℝ)⁻¹))⁻¹ := inv_nonneg.2 <| by
  by_cases hk : 2 ≤ k
  · exact Real.rpow_nonneg (baseProfile_pow_integral_pos hk).le _
  · interval_cases k <;> simp [baseProfile_integral_zero]

private lemma slabProfile_fourier_scaled (k : ℕ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (slabProfile k x : ℂ)) ξ =
      ((((∫ t : ℝ, (baseProfile t) ^ k) ^ ((k : ℝ)⁻¹))⁻¹ * baseHat ξ : ℝ) : ℂ) := by
  rw [show (fun x : ℝ ↦ (slabProfile k x : ℂ)) = fun x ↦
      ((((∫ t : ℝ, (baseProfile t) ^ k) ^ ((k : ℝ)⁻¹))⁻¹ : ℝ) : ℂ) * (baseProfile x : ℂ) from
      funext fun x ↦ by simp [slabProfile, div_eq_inv_mul],
    fourier_const_mul, baseProfile_fourier_eq, Complex.ofReal_mul]

/-- The Fourier transform of `slabProfile k` is real and equals `(slabProfileHat k ξ : ℂ)`. -/
theorem slabProfile_fourier_eq_ofReal (k : ℕ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (slabProfile k x : ℂ)) ξ = (slabProfileHat k ξ : ℂ) := by
  rw [slabProfileHat, slabProfile_fourier_scaled, Complex.ofReal_re]

/-- Nonnegativity $\hat{\phi}_k(\xi) \ge 0$ for all `k` and `ξ`. -/
theorem slabProfileHat_nonneg (k : ℕ) (ξ : ℝ) : 0 ≤ slabProfileHat k ξ := by
  rw [slabProfileHat, slabProfile_fourier_scaled, Complex.ofReal_re]
  exact mul_nonneg (slabProfile_scale_nonneg k) (baseHat_nonneg ξ)

/-- Continuity of `slabProfileHat k`. -/
theorem slabProfileHat_continuous (k : ℕ) : Continuous (slabProfileHat k) :=
  Complex.continuous_re.comp (continuous_fourier_of_integrable
    ((slabProfile_contDiff k).continuous.integrable_of_hasCompactSupport
      (slabProfile_hasCompactSupport k)).ofReal)

/-- Rapid Schwartz decay of `slabProfileHat k`: for every $M \in \mathbb{N}$ there is $C > 0$
with $(1 + |\xi|)^M \hat{\phi}_k(\xi) \le C$ for all $\xi \in \mathbb{R}$. -/
theorem slabProfileHat_decay (k M : ℕ) :
    ∃ C > 0, ∀ ξ : ℝ, (1 + |ξ|) ^ M * slabProfileHat k ξ ≤ C := by
  obtain ⟨C, _, hC⟩ := baseHat_decay M
  let s : ℝ := ((∫ t : ℝ, (baseProfile t) ^ k) ^ ((k : ℝ)⁻¹))⁻¹
  refine ⟨max (s * C) 1, by positivity, fun ξ ↦ ?_⟩
  rw [show slabProfileHat k ξ = s * baseHat ξ by
    rw [slabProfileHat, slabProfile_fourier_scaled, Complex.ofReal_re], mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (hC ξ) (slabProfile_scale_nonneg k)).trans (le_max_left _ 1)

/-! ### 2. Periodization Helper and Intermittent Slabs (`lem:boldW`) -/

private def periodizeSlab (h : ℝ → ℝ) (lam : ℝ) (mu : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, h (lam * x + (lam / (mu : ℝ)) * n)

private lemma periodizeSlab_periodic (h : ℝ → ℝ) (lam : ℝ) {mu : ℕ} (hmu : 1 ≤ mu) :
    Function.Periodic (periodizeSlab h lam mu) (1 / (mu : ℝ)) := fun x ↦ by
  have hmu0 : (mu : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [periodizeSlab]
  simp_rw [show ∀ n : ℤ, lam * (x + 1 / (mu : ℝ)) + (lam / (mu : ℝ)) * (n : ℝ) =
      lam * x + (lam / (mu : ℝ)) * ((n + 1 : ℤ) : ℝ) from fun n ↦ by push_cast; field_simp; ring]
  exact Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun n : ℤ ↦ h (lam * x + (lam / (mu : ℝ)) * n))

private lemma periodizeSlab_periodic_one (h : ℝ → ℝ) (lam : ℝ) {mu : ℕ} (hmu : 1 ≤ mu) :
    Function.Periodic (periodizeSlab h lam mu) 1 := by
  have hper := (periodizeSlab_periodic h lam hmu).nsmul mu
  rwa [show mu • (1 / (mu : ℝ)) = 1 by
    rw [nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 (by omega))]] at hper

private lemma periodizeSlab_eq_single {h : ℝ → ℝ} (hh : ∀ y, 1 / 4 ≤ |y| → h y = 0)
    {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) {x : ℝ}
    (hx : |x| < 3 / (4 * (mu : ℝ))) : periodizeSlab h lam mu x = h (lam * x) := by
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hL : 1 ≤ lam / (mu : ℝ) := (one_le_div hmu_pos).2 hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le hmu_pos hlam
  rw [periodizeSlab, tsum_eq_single (0 : ℤ)]
  · simp
  · intro n hn; apply hh
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h1 : |lam * x| < 3 / 4 * (lam / (mu : ℝ)) := by
      rw [abs_mul, abs_of_pos hlam_pos]
      exact (mul_lt_mul_of_pos_left hx hlam_pos).trans_eq (by ring)
    have h2 : lam / (mu : ℝ) ≤ |(lam / (mu : ℝ)) * (n : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity)]; exact le_mul_of_one_le_right (by positivity) hn1
    have htri := abs_sub_abs_le_abs_sub ((lam / (mu : ℝ)) * (n : ℝ)) (-(lam * x))
    rw [sub_neg_eq_add, add_comm, abs_neg] at htri; linarith

private lemma periodizeSlab_eventuallyEq_shift {h : ℝ → ℝ} (hh : ∀ y, 1 / 4 ≤ |y| → h y = 0)
    {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) (x : ℝ) :
    periodizeSlab h lam mu =ᶠ[𝓝 x]
      fun y ↦ h (lam * (y - (round (x * (mu : ℝ)) : ℝ) / (mu : ℝ))) := by
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  let m : ℤ := round (x * (mu : ℝ))
  have hm : |x - (m : ℝ) / (mu : ℝ)| ≤ 1 / (2 * (mu : ℝ)) := by
    rw [show x - (m : ℝ) / (mu : ℝ) = (x * (mu : ℝ) - (m : ℝ)) / (mu : ℝ) by field_simp,
      abs_div, abs_of_pos hmu_pos, div_le_iff₀ hmu_pos]
    exact (abs_sub_round _).trans_eq (by field_simp)
  have hgap : 3 / (4 * (mu : ℝ)) = 1 / (2 * (mu : ℝ)) + 1 / (4 * (mu : ℝ)) := by ring
  have hpos : 0 < 1 / (4 * (mu : ℝ)) := by positivity
  refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds (show x ∈ Set.Ioo
      ((m : ℝ) / (mu : ℝ) - 3 / (4 * (mu : ℝ))) ((m : ℝ) / (mu : ℝ) + 3 / (4 * (mu : ℝ))) from
      ⟨by linarith [(abs_le.1 hm).1], by linarith [(abs_le.1 hm).2]⟩)) fun y hy ↦ ?_
  change periodizeSlab h lam mu y = h (lam * (y - (m : ℝ) / (mu : ℝ)))
  rw [← (periodizeSlab_periodic h lam hmu).sub_int_mul_eq m (x := y),
    show y - (m : ℝ) * (1 / (mu : ℝ)) = y - (m : ℝ) / (mu : ℝ) by ring]
  exact periodizeSlab_eq_single hh hlam hmu (abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)

private lemma periodizeSlab_fourierCoeff {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : ∀ y, 1 / 4 ≤ |y| → h y = 0) {lam : ℝ} {mu : ℕ}
    (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) (ξ : ℤ) :
    realFourierCoeff (periodizeSlab_periodic_one h lam hmu).lift ξ =
      if (mu : ℤ) ∣ ξ then
        (((mu : ℝ) / lam : ℝ) : ℂ) *
          𝓕 (fun y : ℝ ↦ (h y : ℂ)) (((ξ / (mu : ℤ) : ℤ) : ℝ) * (mu : ℝ) / lam)
      else 0 := by
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hmu_c : (mu : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hlam_pos : 0 < lam := lt_of_lt_of_le hmu_pos hlam
  have hL : 1 ≤ lam / (mu : ℝ) := (one_le_div hmu_pos).2 hlam
  have hper := periodizeSlab_periodic h lam hmu
  have hF_cont : Continuous (periodizeSlab h lam mu) := continuous_iff_continuousAt.2 fun x ↦
    (hcont.comp (continuous_const.mul (continuous_id.sub continuous_const))).continuousAt.congr
      (periodizeSlab_eventuallyEq_shift hh hlam hmu x).symm
  let a : ℝ := -(1 / (2 * (mu : ℝ)))
  let g : ℝ → ℂ := fun x ↦
    Complex.exp (-2 * Real.pi * I * (ξ : ℂ) * x) * (periodizeSlab h lam mu x : ℂ)
  rw [show realFourierCoeff (periodizeSlab_periodic_one h lam hmu).lift ξ = ∫ x in a..a + 1, g x by
    rw [realFourierCoeff_apply, fourierCoeff_eq_intervalIntegral _ ξ a]
    simp only [div_one, one_smul, Function.Periodic.lift_coe, smul_eq_mul, fourier_coe_apply]
    refine intervalIntegral.integral_congr fun _ _ ↦ ?_; dsimp only [g]; congr 2; push_cast; ring]
  by_cases hdvd : (mu : ℤ) ∣ ξ
  · simp only [hdvd, ↓reduceIte]
    let m : ℤ := ξ / (mu : ℤ); let ξ₀ : ℝ := (m : ℝ) * (mu : ℝ) / lam
    have hξ : ξ = (mu : ℤ) * m := (Int.mul_ediv_cancel' hdvd).symm
    have hg_per : Function.Periodic g (1 / (mu : ℝ)) := fun x ↦ by
      dsimp only [g]; rw [hper x]; congr 1
      rw [show -2 * Real.pi * I * (ξ : ℂ) * (x + 1 / (mu : ℝ) : ℝ) =
          -2 * Real.pi * I * (ξ : ℂ) * x + ((-m : ℤ) : ℂ) * (2 * Real.pi * I) by
        rw [hξ]; push_cast; field_simp [hmu_c]; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hg_cont : Continuous g := by fun_prop
    have hsplit : ∫ x in a..a + 1, g x = (mu : ℂ) * ∫ x in a..1 / (2 * (mu : ℝ)), g x := by
      have hz := hg_per.intervalIntegral_add_zsmul_eq (mu : ℤ) a
        fun _ _ ↦ hg_cont.intervalIntegrable _ _
      rw [show a + (mu : ℤ) • (1 / (mu : ℝ)) = a + 1 by
            rw [zsmul_eq_mul, Int.cast_natCast, mul_one_div_cancel hmu_pos.ne'],
          show a + 1 / (mu : ℝ) = 1 / (2 * (mu : ℝ)) by dsimp [a]; field_simp; ring] at hz
      simpa [zsmul_eq_mul] using hz
    have hcongr : ∫ x in a..1 / (2 * (mu : ℝ)), g x = ∫ x in a..1 / (2 * (mu : ℝ)),
        Complex.exp (-2 * Real.pi * I * (ξ₀ : ℂ) * ((lam * x : ℝ) : ℂ)) * (h (lam * x) : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le (by dsimp [a]; linarith [show (0 : ℝ) < 1 / (2 * (mu : ℝ)) by positivity])]
        at hx
      have hgap : 3 / (4 * (mu : ℝ)) = 1 / (2 * (mu : ℝ)) + 1 / (4 * (mu : ℝ)) := by ring
      have hlt : |x| < 3 / (4 * (mu : ℝ)) := abs_lt.2
        ⟨by dsimp [a] at hx; linarith [hx.1, show (0 : ℝ) < 1 / (4 * (mu : ℝ)) by positivity],
         by linarith [hx.2, show (0 : ℝ) < 1 / (4 * (mu : ℝ)) by positivity]⟩
      dsimp only [g]; rw [periodizeSlab_eq_single hh hlam hmu hlt]; congr 2
      rw [hξ]; dsimp only [ξ₀]; push_cast; field_simp [Complex.ofReal_ne_zero.2 hlam_pos.ne']
    rw [hsplit, hcongr, intervalIntegral.integral_comp_mul_left hlam_pos.ne'
      (f := fun y : ℝ ↦ Complex.exp (-2 * Real.pi * I * (ξ₀ : ℂ) * y) * (h y : ℂ)),
      show lam * a = -(lam / (2 * (mu : ℝ))) by dsimp [a]; ring,
      show lam * (1 / (2 * (mu : ℝ))) = lam / (2 * (mu : ℝ)) by ring,
      intervalIntegral.integral_of_le
        (by linarith [show (0 : ℝ) < lam / (2 * (mu : ℝ)) by positivity]),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
        have : 1 / 4 < lam / (2 * (mu : ℝ)) := by
          rw [show lam / (2 * (mu : ℝ)) = (lam / (mu : ℝ)) / 2 by ring]; linarith
        simp [hh y (by linarith [abs_ge_of_notMem_Ioc hy])],
      Real.fourier_real_eq_integral_exp_smul, Complex.real_smul, ← mul_assoc, Complex.ofReal_inv,
      show (mu : ℂ) * (lam : ℂ)⁻¹ = (((mu : ℝ) / lam : ℝ) : ℂ) by
        rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    simp only [smul_eq_mul]; congr 2; dsimp only [ξ₀, m]; push_cast; ring
  · simp only [hdvd, ↓reduceIte]
    have hg1 : Function.Periodic g 1 := fun x ↦ by
      dsimp only [g]; rw [periodizeSlab_periodic_one h lam hmu x]; congr 1
      rw [show -2 * Real.pi * I * (ξ : ℂ) * (x + 1 : ℝ) =
          -2 * Real.pi * I * (ξ : ℂ) * x + ((-ξ : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    let ζ : ℂ := Complex.exp (-2 * Real.pi * I * (ξ : ℂ) / (mu : ℂ))
    have hζ : ζ ≠ 1 := fun h1 ↦ by
      rcases Complex.exp_eq_one_iff.1 h1 with ⟨n, hn⟩
      have hdiv : (-(ξ : ℂ)) / (mu : ℂ) = (n : ℂ) := mul_right_cancel₀
        (by simp [Real.pi_ne_zero, Complex.I_ne_zero] : (2 * Real.pi * I : ℂ) ≠ 0)
        (by linear_combination hn)
      exact hdvd ⟨-n, by exact_mod_cast (show (ξ : ℂ) = (mu : ℂ) * (-(n : ℂ)) by
        linear_combination -(div_eq_iff hmu_c).1 hdiv)⟩
    have hshift : ∫ x in a..a + 1, g x = ζ * ∫ x in a..a + 1, g x := by
      nth_rw 1 [hg1.intervalIntegral_add_eq a (a + 1 / (mu : ℝ))]
      rw [show a + 1 / (mu : ℝ) + 1 = (a + 1) + 1 / (mu : ℝ) by ring,
        ← intervalIntegral.integral_comp_add_right g (1 / (mu : ℝ)),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      dsimp only [g, ζ]; rw [hper x, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    exact (mul_eq_zero.1 (show (1 - ζ) * ∫ x in a..a + 1, g x = 0 by linear_combination hshift))
      |>.resolve_left (sub_ne_zero.2 hζ.symm)

private lemma periodizeSlab_integral_circle {h : ℝ → ℝ} (hcont : Continuous h)
    (hh : ∀ y, 1 / 4 ≤ |y| → h y = 0) {lam : ℝ} {mu : ℕ}
    (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) :
    ∫ x : UnitCircle, (periodizeSlab_periodic_one h lam hmu).lift x ∂circleMeasure =
      (mu : ℝ) / lam * ∫ y : ℝ, h y := by
  have h0 := periodizeSlab_fourierCoeff hcont hh hlam hmu 0
  simp only [realFourierCoeff_zero_freq, dvd_zero, ↓reduceIte, Int.zero_ediv, Int.cast_zero,
    zero_mul, zero_div, fourier_zero_eq_integral] at h0
  rw [integral_ofReal_eq, ← Complex.ofReal_mul] at h0; exact Complex.ofReal_injective h0

/-- The `1/μ`-periodic real lift of $\rho_{k,\lambda,\mu}$:
$\rho_{k,\lambda,\mu}(x) = \sum_{n \in \mathbb{Z}} (\lambda/\mu)^{1/k}
\phi_k(\lambda x + (\lambda/\mu) n)$. -/
def intermittentSlabLift (k : ℕ) (lam : ℝ) (mu : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℤ, (lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k (lam * x + (lam / (mu : ℝ)) * n)

private lemma intermittentSlabLift_eq (k : ℕ) (lam : ℝ) (mu : ℕ) :
    intermittentSlabLift k lam mu =
      periodizeSlab (fun y ↦ (lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y) lam mu := by rfl

/-- `1/μ`-periodicity of `intermittentSlabLift` (`\label{lem:boldW}`, Item 3). -/
theorem intermittentSlabLift_periodic_inv_mu (k : ℕ) {lam : ℝ} {mu : ℕ} (hmu : 1 ≤ mu) :
    Function.Periodic (intermittentSlabLift k lam mu) (1 / (mu : ℝ)) := by
  rw [intermittentSlabLift_eq]; exact periodizeSlab_periodic _ lam hmu

/-- The $L^k$-normalized intermittent slab $\rho_{k,\lambda,\mu} \in C^\infty(\mathbb{T})$
with frequency scale $\lambda$ and integer periodicity factor $\mu \le \lambda$. -/
def intermittentSlab (k : ℕ) (lam : ℝ) (mu : ℕ) (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) :
    SmoothPeriodicFun where
  liftFun := intermittentSlabLift k lam mu
  smooth := by
    rw [intermittentSlabLift_eq]
    exact contDiff_iff_contDiffAt.2 fun x ↦ ((contDiff_const.mul (slabProfile_contDiff k)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffAt.congr_of_eventuallyEq
      (periodizeSlab_eventuallyEq_shift
        (fun _ hy ↦ by simp [slabProfile_eq_zero_of_abs_ge k hy]) hlam hmu x)
  periodic := by rw [intermittentSlabLift_eq]; exact periodizeSlab_periodic_one _ lam hmu

@[simp]
theorem intermittentSlab_liftFun (k : ℕ) (lam : ℝ) (mu : ℕ) (hlam : (mu : ℝ) ≤ lam)
    (hmu : 1 ≤ mu) :
    (intermittentSlab k lam mu hlam hmu).liftFun = intermittentSlabLift k lam mu := by rfl

private lemma intermittentSlab_comp_eval (k : ℕ) {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam)
    (hmu : 1 ≤ mu) (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 0) :
    (fun x : UnitCircle ↦ Φ ((intermittentSlab k lam mu hlam hmu).eval x)) =
      (periodizeSlab_periodic_one
        (fun y ↦ Φ ((lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y)) lam hmu).lift := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | H r =>
    have hh : ∀ y, 1 / 4 ≤ |y| → (lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y = 0 :=
      fun _ hy ↦ by simp [slabProfile_eq_zero_of_abs_ge k hy]
    rw [SmoothPeriodicFun.eval_coe, Function.Periodic.lift_coe, intermittentSlab_liftFun,
      intermittentSlabLift_eq, (periodizeSlab_eventuallyEq_shift hh hlam hmu r).self_of_nhds,
      (periodizeSlab_eventuallyEq_shift (fun y hy ↦ by rw [hh y hy, hΦ0]) hlam hmu r).self_of_nhds]

/-- Zero spatial mean $\int_{\mathbb{T}} \rho_{k,\lambda,\mu} = 0$ (`\label{lem:boldW}`, Item 1). -/
theorem intermittentSlab_integral_zero (k : ℕ) {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam)
    (hmu : 1 ≤ mu) :
    ∫ x : UnitCircle, (intermittentSlab k lam mu hlam hmu).eval x ∂circleMeasure = 0 := by
  have heq := intermittentSlab_comp_eval k hlam hmu id rfl; simp only [id_eq] at heq
  rw [heq, periodizeSlab_integral_circle (continuous_const.mul (slabProfile_contDiff k).continuous)
    (fun _ hy ↦ by simp [slabProfile_eq_zero_of_abs_ge k hy]) hlam hmu]
  simp [integral_const_mul, slabProfile_integral_eq_zero]

/-- Exact $L^q$-integral scaling identity for `intermittentSlab` (`\label{lem:boldW}`, Item 2):
$\int_{\mathbb{T}} |\rho_{k,\lambda,\mu}|^q = (\lambda/\mu)^{q/k - 1}
\int_{\mathbb{R}} |\phi_k|^q$ for every $q > 0$. -/
theorem intermittentSlab_abs_rpow_integral (k : ℕ) {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam)
    (hmu : 1 ≤ mu) {q : ℝ} (hq : 0 < q) :
    ∫ x : UnitCircle, |(intermittentSlab k lam mu hlam hmu).eval x| ^ q ∂circleMeasure =
      (lam / (mu : ℝ)) ^ (q / (k : ℝ) - 1) * ∫ y : ℝ, |slabProfile k y| ^ q := by
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hL_pos : 0 < lam / (mu : ℝ) := div_pos (lt_of_lt_of_le hmu_pos hlam) hmu_pos
  rw [intermittentSlab_comp_eval k hlam hmu (fun t ↦ |t| ^ q) (by simp [Real.zero_rpow hq.ne']),
    periodizeSlab_integral_circle
      (h := fun y ↦ |(lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y| ^ q)
      (((continuous_const.mul (slabProfile_contDiff k).continuous).abs).rpow_const
        fun _ ↦ Or.inr hq.le)
      (fun _ hy ↦ by simp [slabProfile_eq_zero_of_abs_ge k hy, Real.zero_rpow hq.ne']) hlam hmu]
  simp_rw [show ∀ y : ℝ, |(lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y| ^ q =
      (lam / (mu : ℝ)) ^ (q / (k : ℝ)) * |slabProfile k y| ^ q from fun y ↦ by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hL_pos.le _),
      Real.mul_rpow (Real.rpow_nonneg hL_pos.le _) (abs_nonneg _),
      ← Real.rpow_mul hL_pos.le, inv_mul_eq_div], integral_const_mul, ← mul_assoc]
  congr 1; rw [show (mu : ℝ) / lam = (lam / (mu : ℝ)) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, inv_div],
    ← Real.rpow_add hL_pos, add_comm, sub_eq_add_neg]

private lemma exists_slabProfile_abs_bound (k : ℕ) : ∃ M > 0, ∀ y : ℝ, |slabProfile k y| ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(1 / 4 : ℝ)) (b := 1 / 4)).bddAbove_image
    (slabProfile_contDiff k).continuous.abs.continuousOn
  refine ⟨max B 1, by positivity, fun y ↦ ?_⟩
  by_cases hy : |y| < 1 / 4
  · exact (hB ⟨y, abs_le.1 hy.le, rfl⟩).trans (le_max_left B 1)
  · rw [slabProfile_eq_zero_of_abs_ge k (not_lt.1 hy), abs_zero]; positivity

private lemma intermittentSlab_abs_le_of {k : ℕ} {M : ℝ} (hM : ∀ y, |slabProfile k y| ≤ M)
    {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) (x : UnitCircle) :
    |(intermittentSlab k lam mu hlam hmu).eval x| ≤ M * (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hL_nn : 0 ≤ lam / (mu : ℝ) := div_nonneg (le_trans hmu_pos.le hlam) hmu_pos.le
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    rw [SmoothPeriodicFun.eval_coe, intermittentSlab_liftFun, intermittentSlabLift_eq,
      (periodizeSlab_eventuallyEq_shift
        (fun _ hy ↦ by simp [slabProfile_eq_zero_of_abs_ge k hy]) hlam hmu r).self_of_nhds,
      abs_mul, abs_of_nonneg (Real.rpow_nonneg hL_nn _), one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (Real.rpow_nonneg hL_nn _)

/-- Uniform $L^\infty$ bound on `intermittentSlab` (`\label{lem:boldW}`, Item 2). -/
theorem intermittentSlab_abs_le (k : ℕ) :
    ∃ C > 0, ∀ {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) (x : UnitCircle),
      |(intermittentSlab k lam mu hlam hmu).eval x| ≤
        C * (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
  obtain ⟨M, hMpos, hM⟩ := exists_slabProfile_abs_bound k
  exact ⟨M, hMpos, fun hlam hmu x ↦ intermittentSlab_abs_le_of hM hlam hmu x⟩

/-- Uniform $L^p$ bound on `intermittentSlab` for all $1 \le p \le \infty$
(`\label{lem:boldW}`, Item 2). -/
theorem intermittentSlab_eLpNorm_le (k : ℕ) :
    ∃ C > 0, ∀ {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) {p : ℝ≥0∞},
      1 ≤ p →
      eLpNorm (intermittentSlab k lam mu hlam hmu).eval p circleMeasure ≤
        ENNReal.ofReal (C * (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1 / p.toReal)) := by
  obtain ⟨M, hMpos, hM⟩ := exists_slabProfile_abs_bound k
  refine ⟨M, hMpos, fun {lam} {mu} hlam hmu {p} hp ↦ ?_⟩
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hL_pos : 0 < lam / (mu : ℝ) := div_pos (lt_of_lt_of_le hmu_pos hlam) hmu_pos
  have hmeas : AEStronglyMeasurable (intermittentSlab k lam mu hlam hmu).eval circleMeasure :=
    (intermittentSlab k lam mu hlam hmu).continuous_eval.aestronglyMeasurable
  by_cases hp_top : p = ⊤
  · subst hp_top
    simpa [one_div] using eLpNorm_le_of_ae_bound (p := ⊤) hmeas (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; simpa [one_div] using intermittentSlab_abs_le_of hM hlam hmu x)
  · set q : ℝ := p.toReal
    have hq_pos : 0 < q :=
      lt_of_lt_of_le zero_lt_one (by simpa [q] using ENNReal.toReal_mono hp_top hp)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (lt_of_lt_of_le zero_lt_one hp).ne' hp_top hmeas,
      show ∫⁻ x : UnitCircle, ‖(intermittentSlab k lam mu hlam hmu).eval x‖ₑ ^ q ∂circleMeasure =
          ENNReal.ofReal (∫ x : UnitCircle,
            |(intermittentSlab k lam mu hlam hmu).eval x| ^ q ∂circleMeasure) by
        rw [ofReal_integral_eq_lintegral_ofReal
          (((intermittentSlab k lam mu hlam hmu).continuous_eval.abs.rpow_const
            fun _ ↦ Or.inr hq_pos.le).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun _ ↦ by positivity)]
        exact lintegral_congr fun _ ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le],
      intermittentSlab_abs_rpow_integral k hlam hmu hq_pos]
    have hphi_le : ∫ y : ℝ, |slabProfile k y| ^ q ≤ M ^ q := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-(1 / 4 : ℝ)) (1 / 4))
        (fun _ hy ↦ by simp [slabProfile_eq_zero_of_abs_ge k (abs_ge_of_notMem_Ioc hy),
          Real.zero_rpow hq_pos.ne'])]
      refine (setIntegral_mono_on (((slabProfile_contDiff k).continuous.abs.rpow_const
        fun _ ↦ Or.inr hq_pos.le).integrableOn_Ioc) (integrableOn_const (by simp)) measurableSet_Ioc
        fun y _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hM y) hq_pos.le).trans ?_
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
      linarith [show (0 : ℝ) ≤ M ^ q by positivity]
    have hnn : 0 ≤ (lam / (mu : ℝ)) ^ (q / (k : ℝ) - 1) * ∫ y : ℝ, |slabProfile k y| ^ q :=
      mul_nonneg (Real.rpow_nonneg hL_pos.le _) (integral_nonneg fun _ ↦ by positivity)
    rw [ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul_le : (lam / (mu : ℝ)) ^ (q / (k : ℝ) - 1) * ∫ y : ℝ, |slabProfile k y| ^ q ≤
        (M * (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1 / q)) ^ q := by
      rw [Real.mul_rpow hMpos.le (Real.rpow_nonneg hL_pos.le _), ← Real.rpow_mul hL_pos.le,
        show ((1 : ℝ) / (k : ℝ) - 1 / q) * q = q / (k : ℝ) - 1 by field_simp [hq_pos.ne'],
        mul_comm (M ^ q)]
      exact mul_le_mul_of_nonneg_left hphi_le (Real.rpow_nonneg hL_pos.le _)
    exact (Real.rpow_le_rpow hnn hmul_le (by positivity)).trans_eq (by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one])

/-! ### 3. Fourier Series Representations (`lem:fourier`) and Series Bounds -/

private lemma tsum_int_of_tail_bound {g : ℤ → ℝ} (hnn : ∀ n, 0 ≤ g n) (heven : ∀ n, g (-n) = g n)
    {M : ℕ} (hM : 2 ≤ M) {A B : ℝ} (hA : 0 ≤ A) (hhead : ∑ j ∈ Finset.range M, g j ≤ B)
    (htail : ∀ r : ℕ, g ((r + M : ℕ) : ℤ) ≤ A * (1 / ((r + M : ℕ) : ℝ) ^ 2)) :
    Summable g ∧ ∑' n : ℤ, g n ≤ 2 * (B + A / ((M - 1 : ℕ) : ℝ)) := by
  let f : ℕ → ℝ := fun j ↦ 1 / ((j + (M - 1) : ℕ) : ℝ)
  have hsum_inv : ∀ K : ℕ, ∑ r ∈ Finset.range K, (1 : ℝ) / ((r + M : ℕ) : ℝ) ^ 2 ≤
      1 / ((M - 1 : ℕ) : ℝ) := fun K ↦
    (Finset.sum_le_sum fun r _ ↦ show (1 : ℝ) / ((r + M : ℕ) : ℝ) ^ 2 ≤ f r - f (r + 1) by
      dsimp only [f]
      have hm1 : (0 : ℝ) < (r + (M - 1) : ℕ) := Nat.cast_pos.2 (by omega)
      have hm2 : (0 : ℝ) < (r + M : ℕ) := Nat.cast_pos.2 (by omega)
      have hstep : ((r + M : ℕ) : ℝ) = ((r + (M - 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show r + M = (r + (M - 1)) + 1 by omega)
      rw [show r + 1 + (M - 1) = r + M by omega, div_sub_div _ _ hm1.ne' hm2.ne',
        div_le_div_iff₀ (sq_pos_of_pos hm2) (mul_pos hm1 hm2)]; nlinarith).trans <| by
      rw [Finset.sum_range_sub' f K]; dsimp only [f]; simp only [zero_add]
      linarith [show (0 : ℝ) ≤ 1 / ((K + (M - 1) : ℕ) : ℝ) by positivity]
  have hs_inv : Summable fun r : ℕ ↦ (1 : ℝ) / ((r + M : ℕ) : ℝ) ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hsum_inv
  have hshift : Summable fun r : ℕ ↦ g ((r + M : ℕ) : ℤ) :=
    Summable.of_nonneg_of_le (fun _ ↦ hnn _) htail (hs_inv.mul_left A)
  have hnat : Summable fun n : ℕ ↦ g n := (summable_nat_add_iff M).1 hshift
  have hneg1 : Summable fun n : ℕ ↦ g (-((n : ℤ) + 1)) :=
    ((summable_nat_add_iff 1).2 hnat).congr fun n ↦ by rw [heven ((n : ℤ) + 1)]; push_cast; rfl
  refine ⟨summable_int_iff_summable_nat_and_neg.2 ⟨hnat, hnat.congr fun n ↦ (heven _).symm⟩, ?_⟩
  rw [tsum_of_nat_of_neg_add_one hnat hneg1]
  have hneg_le : ∑' n : ℕ, g (-((n : ℤ) + 1)) ≤ ∑' n : ℕ, g n := by
    have hs : (∑' n : ℕ, g (-((n : ℤ) + 1))) = ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) :=
      tsum_congr fun n ↦ by rw [heven ((n : ℤ) + 1)]; push_cast; rfl
    rw [hs, ← hnat.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, Nat.cast_zero]; linarith [hnn 0]
  have hnat_le : ∑' n : ℕ, g n ≤ B + A / ((M - 1 : ℕ) : ℝ) := by
    rw [← hnat.sum_add_tsum_nat_add M]
    have ht : ∑' r : ℕ, g ((r + M : ℕ) : ℤ) ≤ A / ((M - 1 : ℕ) : ℝ) := by
      have h1 := hshift.tsum_le_tsum htail (hs_inv.mul_left A)
      rw [tsum_mul_left] at h1
      have h2 := mul_le_mul_of_nonneg_left (hs_inv.tsum_le_of_sum_range_le hsum_inv) hA
      exact h1.trans (h2.trans_eq (by ring))
    linarith
  linarith

private lemma tsum_int_lorentzian_le {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    Summable (fun n : ℤ ↦ 1 / (1 + (h * (n : ℝ)) ^ 2)) ∧
      ∑' n : ℤ, 1 / (1 + (h * (n : ℝ)) ^ 2) ≤ 8 / h := by
  let M : ℕ := Nat.ceil (1 / h) + 1
  have h1h : (1 : ℝ) ≤ 1 / h := (one_le_div hh0).2 hh1
  have hM2 : 2 ≤ M := by
    have : 1 ≤ Nat.ceil (1 / h) := by exact_mod_cast h1h.trans (Nat.le_ceil (1 / h))
    omega
  have hhead : ∑ n ∈ Finset.range M, 1 / (1 + (h * (n : ℝ)) ^ 2) ≤ 3 / h := by
    have h1 : ∑ n ∈ Finset.range M, (1 : ℝ) / (1 + (h * (n : ℝ)) ^ 2) ≤ (M : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦
        div_le_one_of_le₀ (by nlinarith) (by positivity)).trans_eq (by simp)
    have hceil := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 1 / h)
    have : (M : ℝ) = (Nat.ceil (1 / h) : ℝ) + 1 := by simp [M]
    linarith [show 3 / h = 1 / h + 2 * (1 / h) by ring]
  obtain ⟨hs, hle⟩ := tsum_int_of_tail_bound (g := fun n : ℤ ↦ 1 / (1 + (h * (n : ℝ)) ^ 2))
    (fun _ ↦ by positivity) (fun _ ↦ by simp) hM2 (A := 1 / h ^ 2) (B := 3 / h) (by positivity)
    (by simpa using hhead) fun r ↦ by
      rw [Int.cast_natCast, one_div_mul_one_div, ← mul_pow]
      exact one_div_le_one_div_of_le
        (sq_pos_of_pos (mul_pos hh0 (Nat.cast_pos.2 (by omega)))) (by linarith)
  have hM1 : 1 / h ≤ ((M - 1 : ℕ) : ℝ) := by
    rw [show M - 1 = Nat.ceil (1 / h) by omega]; exact Nat.le_ceil (1 / h)
  have hdiv : (1 / h ^ 2) / ((M - 1 : ℕ) : ℝ) ≤ 1 / h :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hM1).trans_eq
      (by field_simp [hh0.ne'])
  exact ⟨hs, hle.trans (by linarith [show 2 * (3 / h + 1 / h) = 8 / h by ring])⟩

/-- Exact Fourier coefficients of `intermittentSlab`. -/
theorem realFourierCoeff_intermittentSlab (k : ℕ) {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam)
    (hmu : 1 ≤ mu) (ξ : ℤ) :
    realFourierCoeff (intermittentSlab k lam mu hlam hmu).eval ξ =
      if (mu : ℤ) ∣ ξ then
        (((lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) *
          slabProfileHat k (((ξ / (mu : ℤ) : ℤ) : ℝ) * (mu : ℝ) / lam) : ℝ) : ℂ)
      else 0 := by
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hL_pos : 0 < lam / (mu : ℝ) := div_pos (lt_of_lt_of_le hmu_pos hlam) hmu_pos
  have heq : (intermittentSlab k lam mu hlam hmu).eval = (periodizeSlab_periodic_one
      (fun y ↦ (lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y) lam hmu).lift :=
    intermittentSlab_comp_eval k hlam hmu id rfl
  rw [heq, periodizeSlab_fourierCoeff
    (h := fun y ↦ (lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y)
    (continuous_const.mul (slabProfile_contDiff k).continuous)
    (fun _ hy ↦ by simp [slabProfile_eq_zero_of_abs_ge k hy]) hlam hmu ξ]
  split_ifs with hdvd
  · rw [show (fun y : ℝ ↦ (((lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y : ℝ) : ℂ)) =
        fun y ↦ (((lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) : ℝ) : ℂ) * (slabProfile k y : ℂ) from
        funext fun y ↦ by simp,
      fourier_const_mul, slabProfile_fourier_eq_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 2
    rw [show (mu : ℝ) / lam = (lam / (mu : ℝ)) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, inv_div],
      ← Real.rpow_add hL_pos, one_div, add_comm, sub_eq_add_neg]
  · rfl

/-- Fourier coefficient of `intermittentSlab` at multiples $\mu n$ of $\mu$. -/
theorem realFourierCoeff_intermittentSlab_mul (k : ℕ) {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam)
    (hmu : 1 ≤ mu) (n : ℤ) :
    realFourierCoeff (intermittentSlab k lam mu hlam hmu).eval ((mu : ℤ) * n) =
      (((lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) *
        slabProfileHat k ((n : ℝ) * (mu : ℝ) / lam) : ℝ) : ℂ) := by
  rw [realFourierCoeff_intermittentSlab]
  simp [dvd_mul_right, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.2 (by omega : mu ≠ 0))]

/-- Every Fourier coefficient of `intermittentSlab` is real and nonnegative. -/
theorem realFourierCoeff_intermittentSlab_nonneg (k : ℕ) {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam)
    (hmu : 1 ≤ mu) (ξ : ℤ) :
    (realFourierCoeff (intermittentSlab k lam mu hlam hmu).eval ξ).im = 0 ∧
      0 ≤ (realFourierCoeff (intermittentSlab k lam mu hlam hmu).eval ξ).re := by
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hL_nn : 0 ≤ lam / (mu : ℝ) := div_nonneg (le_trans hmu_pos.le hlam) hmu_pos.le
  rw [realFourierCoeff_intermittentSlab]; split_ifs
  · exact ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]
      exact mul_nonneg (Real.rpow_nonneg hL_nn _) (slabProfileHat_nonneg k _)⟩
  · simp

/-- Fourier coefficients of `intermittentSlab` vanish off multiples of `μ`. -/
theorem realFourierCoeff_intermittentSlab_eq_zero_of_not_dvd (k : ℕ) {lam : ℝ} {mu : ℕ}
    (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) {ξ : ℤ} (hndvd : ¬ ((mu : ℤ) ∣ ξ)) :
    realFourierCoeff (intermittentSlab k lam mu hlam hmu).eval ξ = 0 := by
  rw [realFourierCoeff_intermittentSlab]; simp [hndvd]

/-- Pointwise Fourier series identity for `intermittentSlab`. -/
theorem intermittentSlab_hasSum_fourier (k : ℕ) {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam)
    (hmu : 1 ≤ mu) (x : UnitCircle) :
    HasSum (fun n : ℤ ↦
      (((lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) *
        slabProfileHat k ((n : ℝ) * (mu : ℝ) / lam) : ℝ) : ℂ) *
        fourier ((mu : ℤ) * n) x)
      ((intermittentSlab k lam mu hlam hmu).eval x : ℂ) := by
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hlam_pos : 0 < lam := lt_of_lt_of_le hmu_pos hlam
  have hL_pos : 0 < lam / (mu : ℝ) := div_pos hlam_pos hmu_pos
  let f : C(UnitCircle, ℂ) := ⟨fun y ↦ ((intermittentSlab k lam mu hlam hmu).eval y : ℂ),
    Complex.continuous_ofReal.comp (intermittentSlab k lam mu hlam hmu).continuous_eval⟩
  have hinj : Function.Injective (fun n : ℤ ↦ (mu : ℤ) * n) :=
    mul_right_injective₀ (Nat.cast_ne_zero.2 (by omega))
  have hcoeff_mul : ∀ n : ℤ, fourierCoeff f ((mu : ℤ) * n) =
      (((lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) *
        slabProfileHat k ((n : ℝ) * (mu : ℝ) / lam) : ℝ) : ℂ) := fun n ↦ by
    simpa [f, ← realFourierCoeff_apply] using realFourierCoeff_intermittentSlab_mul k hlam hmu n
  have hzero : ∀ ξ, ξ ∉ Set.range (fun n : ℤ ↦ (mu : ℤ) * n) → fourierCoeff f ξ = 0 := fun ξ hξ ↦ by
    simpa [f, ← realFourierCoeff_apply] using
      realFourierCoeff_intermittentSlab_eq_zero_of_not_dvd k hlam hmu fun ⟨n, hn⟩ ↦ hξ ⟨n, hn.symm⟩
  have hsum : Summable (fourierCoeff f) := by
    obtain ⟨B, _, hB⟩ := slabProfileHat_decay k 2
    have hlor :=
      (tsum_int_lorentzian_le (div_pos hmu_pos hlam_pos) ((div_le_one hlam_pos).2 hlam)).1
    refine (hinj.summable_iff hzero).1 (Summable.of_norm (Summable.of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hlor.mul_left ((lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) * B))))
    dsimp only [Function.comp_apply]
    rw [hcoeff_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hL_pos.le _) (slabProfileHat_nonneg k _))]
    have hphi : slabProfileHat k ((n : ℝ) * (mu : ℝ) / lam) ≤
        B / (1 + ((mu : ℝ) / lam * (n : ℝ)) ^ 2) := by
      rw [show (mu : ℝ) / lam * (n : ℝ) = (n : ℝ) * (mu : ℝ) / lam by ring]
      exact le_div_one_add_sq (slabProfileHat_nonneg k _) (hB _)
    exact (mul_le_mul_of_nonneg_left hphi (Real.rpow_nonneg hL_pos.le _)).trans_eq (by ring)
  exact ((hinj.hasSum_iff fun ξ hξ ↦ by simp [hzero ξ hξ]).2
    (has_pointwise_sum_fourier_series_of_summable hsum x)).congr_fun fun n ↦ by
      simp [hcoeff_mul, smul_eq_mul]

/-- Fourier coefficients of `((intermittentSlab ...).eval x) ^ k`. -/
theorem realFourierCoeff_intermittentSlab_pow {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} {mu : ℕ}
    (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) (ξ : ℤ) :
    realFourierCoeff (fun x ↦ ((intermittentSlab k lam mu hlam hmu).eval x) ^ k) ξ =
      if (mu : ℤ) ∣ ξ then
        𝓕 (fun y : ℝ ↦ ((slabProfile k y) ^ k : ℂ))
          (((ξ / (mu : ℤ) : ℤ) : ℝ) * (mu : ℝ) / lam)
      else 0 := by
  have hk0 : k ≠ 0 := by omega
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hlam_pos : 0 < lam := lt_of_lt_of_le hmu_pos hlam
  have hpowL : ((lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹)) ^ k = lam / (mu : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hlam_pos hmu_pos).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hk0), Real.rpow_one]
  rw [intermittentSlab_comp_eval k hlam hmu (fun t ↦ t ^ k) (zero_pow hk0),
    periodizeSlab_fourierCoeff
      (h := fun y ↦ ((lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y) ^ k)
      ((continuous_const.mul (slabProfile_contDiff k).continuous).pow k)
      (fun _ hy ↦ by simp [slabProfile_eq_zero_of_abs_ge k hy, zero_pow hk0]) hlam hmu ξ]
  split_ifs with hdvd
  · rw [show (fun y : ℝ ↦ ((((lam / (mu : ℝ)) ^ ((k : ℝ)⁻¹) * slabProfile k y) ^ k : ℝ) : ℂ)) =
        fun y ↦ ((lam / (mu : ℝ) : ℝ) : ℂ) * ((slabProfile k y) ^ k : ℂ) from
        funext fun y ↦ by rw [mul_pow, hpowL]; simp,
      fourier_const_mul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_cancel₀ hlam_pos.ne',
      div_self hmu_pos.ne', Complex.ofReal_one, one_mul]
  · rfl

/-- Unit $k$-th moment $\int_{\mathbb{T}} \rho_{k,\lambda,\mu}^k = 1$ for $k \ge 2$
(`\label{lem:boldW}`, Item 1). -/
theorem intermittentSlab_pow_integral_one {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} {mu : ℕ}
    (hlam : (mu : ℝ) ≤ lam) (hmu : 1 ≤ mu) :
    ∫ x : UnitCircle, ((intermittentSlab k lam mu hlam hmu).eval x) ^ k ∂circleMeasure = 1 := by
  have h0 := realFourierCoeff_intermittentSlab_pow (by omega : 1 ≤ k) hlam hmu 0
  simp only [realFourierCoeff_zero_freq, dvd_zero, ↓reduceIte, Int.zero_ediv, Int.cast_zero,
    zero_mul, zero_div, fourier_zero_eq_integral] at h0
  rw [show (fun y : ℝ ↦ (slabProfile k y : ℂ) ^ k) = fun y ↦ (((slabProfile k y) ^ k : ℝ) : ℂ) from
    funext fun y ↦ (Complex.ofReal_pow _ _).symm, integral_ofReal_eq,
    slabProfile_pow_integral_eq_one hk] at h0
  exact Complex.ofReal_injective h0

/-- Uniform $L^\infty$ bound on the Fourier transform of $\phi_k^k$. -/
theorem norm_fourier_slabProfile_pow_le (k : ℕ) (y : ℝ) :
    ‖𝓕 (fun t : ℝ ↦ ((slabProfile k t) ^ k : ℂ)) y‖ ≤ ∫ t : ℝ, |(slabProfile k t) ^ k| := by
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    Real.norm_fourier_le_integral_norm (fun t : ℝ ↦ ((slabProfile k t) ^ k : ℂ)) y

/-! ### 4. High-Frequency Tail Bound (`lem:freq_proj_rho`) -/

/-- Rapid Wiener-norm high-frequency tail decay of `intermittentSlab` above cutoff
$\nu = \lambda \mu$. -/
theorem intermittentSlab_highFreq_tsum_le (k N : ℕ) :
    ∃ C > 0, ∀ {lam : ℝ} {mu : ℕ} (hlam : (mu : ℝ) ≤ lam), 2 ≤ lam → ∀ (hmu : 1 ≤ mu),
      ∑' ξ : ℤ, (if lam * (mu : ℝ) ≤ |(ξ : ℝ)| then
          ‖realFourierCoeff (intermittentSlab k lam mu hlam hmu).eval ξ‖
        else 0) ≤
        C * (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (mu : ℝ) ^ (-(N : ℝ)) := by
  obtain ⟨B, hBpos, hB⟩ := slabProfileHat_decay k (N + 2)
  refine ⟨4 * B, by positivity, fun {lam} {mu} hlam hlam2 hmu ↦ ?_⟩
  have hmu_pos : (0 : ℝ) < mu := Nat.cast_pos.2 (by omega)
  have hmu_ge1 : (1 : ℝ) ≤ mu := by exact_mod_cast hmu
  have hlam_pos : 0 < lam := by linarith
  have hL_pos : 0 < lam / (mu : ℝ) := div_pos hlam_pos hmu_pos
  have hinj : Function.Injective (fun n : ℤ ↦ (mu : ℤ) * n) :=
    mul_right_injective₀ (Nat.cast_ne_zero.2 (by omega))
  rw [show (∑' ξ : ℤ, if lam * (mu : ℝ) ≤ |(ξ : ℝ)| then
        ‖realFourierCoeff (intermittentSlab k lam mu hlam hmu).eval ξ‖ else 0) =
      ∑' n : ℤ, (if lam ≤ |(n : ℝ)| then (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) *
        slabProfileHat k ((n : ℝ) * (mu : ℝ) / lam) else 0) by
    rw [← hinj.tsum_eq fun ξ hξ ↦ by
      by_contra h; exact hξ (by simp [realFourierCoeff_intermittentSlab_eq_zero_of_not_dvd k hlam
        hmu fun ⟨n, hn⟩ ↦ h ⟨n, hn.symm⟩])]
    refine tsum_congr fun n ↦ ?_
    have hcond : lam * (mu : ℝ) ≤ |(((mu : ℤ) * n : ℤ) : ℝ)| ↔ lam ≤ |(n : ℝ)| := by
      rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hmu_pos, mul_comm (mu : ℝ),
        mul_le_mul_iff_left₀ hmu_pos]
    rw [if_congr hcond rfl rfl]; split_ifs
    · rw [realFourierCoeff_intermittentSlab_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hL_pos.le _) (slabProfileHat_nonneg k _))]
    · rfl]
  let m : ℕ := Nat.ceil lam
  have hm2 : 2 ≤ m := by exact_mod_cast hlam2.trans (Nat.le_ceil lam)
  obtain ⟨htail_sum, htail_le0⟩ := tsum_int_of_tail_bound
    (g := fun n : ℤ ↦ if lam ≤ |(n : ℝ)| then 1 / |(n : ℝ)| ^ (N + 2) else 0)
    (fun _ ↦ by split_ifs <;> positivity) (fun _ ↦ by simp) hm2 (A := 1 / lam ^ N) (B := 0)
    (by positivity)
    (le_of_eq (Finset.sum_eq_zero fun j hj ↦ by
      have hlt : (j : ℝ) < lam := by
        by_contra hge; exact (not_le_of_gt (Finset.mem_range.1 hj)) (Nat.ceil_le.2 (not_lt.1 hge))
      simp [not_le.2 hlt])) fun r ↦ by
        have hmr : lam ≤ ((r + m : ℕ) : ℝ) :=
          (Nat.le_ceil lam).trans (by exact_mod_cast Nat.le_add_left m r)
        have habs : |(((r + m : ℕ) : ℤ) : ℝ)| = ((r + m : ℕ) : ℝ) := by
          rw [Int.cast_natCast, abs_of_pos (Nat.cast_pos.2 (by omega))]
        simp only [habs, hmr, ↓reduceIte, pow_add, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlam_pos.le hmr N) (sq_nonneg _))
  have hm1_ge : lam / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; linarith [Nat.le_ceil lam]
  have htail_le : ∑' n : ℤ, (if lam ≤ |(n : ℝ)| then 1 / |(n : ℝ)| ^ (N + 2) else 0) ≤
      4 / lam ^ (N + 1) := htail_le0.trans <| by
    rw [zero_add]
    exact (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hm1_ge) (by norm_num)).trans_eq
      (by rw [pow_succ]; field_simp [hlam_pos.ne']; norm_num)
  let K : ℝ := B * (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) * (lam / (mu : ℝ)) ^ (N + 2)
  have hpt : ∀ n : ℤ, (if lam ≤ |(n : ℝ)| then (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) *
        slabProfileHat k ((n : ℝ) * (mu : ℝ) / lam) else 0) ≤
      K * (if lam ≤ |(n : ℝ)| then 1 / |(n : ℝ)| ^ (N + 2) else 0) := fun n ↦ by
    split_ifs with hn
    · have hnpos : 0 < |(n : ℝ)| := lt_of_lt_of_le hlam_pos hn
      set y : ℝ := (n : ℝ) * (mu : ℝ) / lam
      have hy_abs : |y| = |(n : ℝ)| * (mu : ℝ) / lam := by
        simp [y, abs_div, abs_mul, abs_of_pos hmu_pos, abs_of_pos hlam_pos]
      have hy_pos : 0 < |y| := by rw [hy_abs]; positivity
      have hdec : |y| ^ (N + 2) * slabProfileHat k y ≤ B :=
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy_pos.le (by linarith) _)
          (slabProfileHat_nonneg k y)).trans (hB y)
      rw [← le_div_iff₀' (pow_pos hy_pos _)] at hdec
      have hphi_le : slabProfileHat k y ≤
          B * (lam / (mu : ℝ)) ^ (N + 2) * (1 / |(n : ℝ)| ^ (N + 2)) := hdec.trans_eq (by
        rw [hy_abs, div_pow, mul_pow, div_pow]; field_simp [hnpos.ne', hmu_pos.ne', hlam_pos.ne'])
      exact (mul_le_mul_of_nonneg_left hphi_le (Real.rpow_nonneg hL_pos.le _)).trans_eq
        (by dsimp [K]; ring)
    · simp
  have hsum_lhs : Summable (fun n : ℤ ↦ if lam ≤ |(n : ℝ)| then
      (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) *
        slabProfileHat k ((n : ℝ) * (mu : ℝ) / lam) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by
      split_ifs
      · exact mul_nonneg (Real.rpow_nonneg hL_pos.le _) (slabProfileHat_nonneg k _)
      · exact le_rfl) hpt (htail_sum.mul_left K)
  calc ∑' n : ℤ, (if lam ≤ |(n : ℝ)| then (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) *
        slabProfileHat k ((n : ℝ) * (mu : ℝ) / lam) else 0)
      ≤ K * (4 / lam ^ (N + 1)) := by
        have h1 := hsum_lhs.tsum_le_tsum hpt (htail_sum.mul_left K)
        rw [tsum_mul_left] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left htail_le (by dsimp [K]; positivity))
    _ = 4 * B * (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (mu : ℝ) ^ (-((N + 1 : ℕ) : ℝ)) := by
        dsimp only [K]
        have hL_pow : (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ) - 1) * (lam / (mu : ℝ)) ^ (N + 2) =
            (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (lam / (mu : ℝ)) ^ (N + 1) := by
          rw [show (lam / (mu : ℝ)) ^ (N + 2) =
              (lam / (mu : ℝ)) ^ (1 : ℝ) * (lam / (mu : ℝ)) ^ (N + 1) by
            rw [Real.rpow_one, pow_succ'], ← mul_assoc, ← Real.rpow_add hL_pos, sub_add_cancel]
        rw [mul_assoc B, hL_pow, Real.rpow_neg hmu_pos.le, Real.rpow_natCast, div_pow]
        field_simp [hlam_pos.ne', hmu_pos.ne']
    _ ≤ 4 * B * (lam / (mu : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) * (mu : ℝ) ^ (-(N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hmu_ge1 (by push_cast; linarith)) (by positivity)

/-! ### 5. Discrete $j$-Fold Convolution Bound (`eq:page_32_conv_est`) -/

private lemma tsum_fin_prod_eq {g : ℤ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg : Summable g) :
    ∀ m : ℕ, Summable (fun v : Fin m → ℤ ↦ ∏ i : Fin m, g (v i)) ∧
      ∑' v : Fin m → ℤ, ∏ i : Fin m, g (v i) = (∑' n : ℤ, g n) ^ m := fun m ↦ by
  induction m with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ m ih =>
    rcases ih with ⟨hsumm_m, htsum_m⟩
    let e : (ℤ × (Fin m → ℤ)) ≃ (Fin (m + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hmul : Summable (fun p : ℤ × (Fin m → ℤ) ↦ g p.1 * ∏ i : Fin m, g (p.2 i)) :=
      hg.mul_of_nonneg hsumm_m hg_nn (fun v ↦ Finset.prod_nonneg fun i _ ↦ hg_nn (v i))
    have heq : ∀ p : ℤ × (Fin m → ℤ),
        ∏ i : Fin (m + 1), g (e p i) = g p.1 * ∏ i : Fin m, g (p.2 i) := fun p ↦ by
      rw [Fin.prod_univ_succ]; simp [e]
    refine ⟨e.summable_iff.1 (hmul.congr fun p ↦ (heq p).symm), ?_⟩
    rw [← e.tsum_eq, tsum_congr heq, hmul.tsum_prod' (fun a ↦ hsumm_m.mul_left (g a))]
    simp_rw [tsum_mul_left]; rw [tsum_mul_right, htsum_m, pow_succ']

private def fiberEquiv (m : ℕ) (Ξ : ℤ) :
    (Fin m → ℤ) ≃ {ξ : Fin (m + 1) → ℤ // ∑ i, ξ i = Ξ} where
  toFun v := ⟨Fin.snoc v (Ξ - ∑ i : Fin m, v i), by rw [Fin.sum_univ_castSucc]; simp⟩
  invFun ξ := fun i ↦ ξ.1 i.castSucc
  left_inv v := by ext i; simp
  right_inv ξ := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ by simp) i
    have hsum := ξ.2; rw [Fin.sum_univ_castSucc] at hsum; simp only [Fin.snoc_last]; linarith

private lemma slabProfileHat_fiber_bound {k m : ℕ} {B h : ℝ} (hBpos : 0 < B)
    (hB : ∀ y : ℝ, (1 + |y|) ^ 2 * slabProfileHat k y ≤ B) (Ξ : ℤ) (v : Fin m → ℤ) :
    (∏ i : Fin (m + 1), slabProfileHat k (h * ((fiberEquiv m Ξ v).1 i : ℝ))) ≤
      B * ∏ i : Fin m, (B / (1 + (h * (v i : ℝ)) ^ 2)) := by
  have hlast : slabProfileHat k (h * ((fiberEquiv m Ξ v).1 (Fin.last m) : ℝ)) ≤ B :=
    (le_mul_of_one_le_left (slabProfileHat_nonneg k _)
      (by nlinarith [abs_nonneg (h * ((fiberEquiv m Ξ v).1 (Fin.last m) : ℝ))])).trans (hB _)
  rw [Fin.prod_univ_castSucc]; simp only [fiberEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc]
  rw [mul_comm B]
  refine mul_le_mul ?_ hlast (slabProfileHat_nonneg k _)
    (Finset.prod_nonneg fun _ _ ↦ by positivity)
  gcongr with i _
  · intro i _; exact slabProfileHat_nonneg k _
  · exact le_div_one_add_sq (slabProfileHat_nonneg k _) (hB _)

/-- Summability of the discrete $j$-fold convolution fiber sum of `slabProfileHat`. -/
theorem slabProfileHat_discrete_conv_summable (k : ℕ) {j : ℕ} (hj : 1 ≤ j) {h : ℝ}
    (hh0 : 0 < h) (Ξ : ℤ) :
    Summable fun ξ : {ξ : Fin j → ℤ // ∑ i, ξ i = Ξ} ↦
      ∏ i, slabProfileHat k (h * (ξ.1 i : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨B, hBpos, hB⟩ := slabProfileHat_decay k 2
  have hg_sum : Summable (fun n : ℤ ↦ B / (1 + (h * (n : ℝ)) ^ 2)) := by
    by_cases hh1 : h ≤ 1
    · exact ((tsum_int_lorentzian_le hh0 hh1).1.mul_left B).congr fun _ ↦ by ring
    · have hh1' : 1 ≤ h := le_of_not_ge hh1
      refine ((tsum_int_lorentzian_le zero_lt_one le_rfl).1.mul_left B).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ ?_
      rw [mul_one_div]; refine div_le_div_of_nonneg_left hBpos.le (by positivity) ?_
      have : (1 * (n : ℝ)) ^ 2 ≤ (h * (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      linarith
  exact (fiberEquiv m Ξ).summable_iff.1 (Summable.of_nonneg_of_le
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ slabProfileHat_nonneg k _)
    (slabProfileHat_fiber_bound hBpos hB Ξ)
    ((tsum_fin_prod_eq (fun _ ↦ by positivity) hg_sum m).1.mul_left B))

/-- Uniform discrete $j$-fold convolution bound for `slabProfileHat` (`\label{eq:page_32_conv_est}`,
used in `\label{lem:horrible1}` and `\label{lem:horrible2}`):
$\sum_{\xi_1 + \cdots + \xi_j = \Xi} \prod_{i=1}^j \hat{\phi}_k(h \xi_i) \le C h^{-(j-1)}$. -/
theorem slabProfileHat_discrete_conv_le (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ Ξ : ℤ,
      ∑' ξ : {ξ : Fin j → ℤ // ∑ i, ξ i = Ξ},
        ∏ i, slabProfileHat k (h * (ξ.1 i : ℝ)) ≤
        C * h ^ (-((j - 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨B, hBpos, hB⟩ := slabProfileHat_decay k 2
  refine ⟨B * (8 * B) ^ m, by positivity, fun {h} hh0 hh1 Ξ ↦ ?_⟩
  obtain ⟨hlor_sum, hlor_le⟩ := tsum_int_lorentzian_le hh0 hh1
  let g : ℤ → ℝ := fun n ↦ B / (1 + (h * (n : ℝ)) ^ 2)
  have hg_sum : Summable g := (hlor_sum.mul_left B).congr fun _ ↦ by dsimp [g]; ring
  have hg_tsum : ∑' n : ℤ, g n ≤ 8 * B / h := by
    rw [show (∑' n : ℤ, g n) = B * ∑' n : ℤ, 1 / (1 + (h * (n : ℝ)) ^ 2) by
      rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by dsimp [g]; ring]
    exact (mul_le_mul_of_nonneg_left hlor_le hBpos.le).trans_eq (by ring)
  obtain ⟨hprod_sum, hprod_tsum⟩ := tsum_fin_prod_eq (fun _ ↦ by dsimp [g]; positivity) hg_sum m
  have hfib_sum :=
    (fiberEquiv m Ξ).summable_iff.2 (slabProfileHat_discrete_conv_summable k hj hh0 Ξ)
  rw [← (fiberEquiv m Ξ).tsum_eq]
  calc ∑' v : Fin m → ℤ, ∏ i : Fin (m + 1), slabProfileHat k (h * ((fiberEquiv m Ξ v).1 i : ℝ))
      ≤ B * (∑' n : ℤ, g n) ^ m := by
        rw [← hprod_tsum, ← tsum_mul_left]
        exact hfib_sum.tsum_le_tsum (slabProfileHat_fiber_bound hBpos hB Ξ) (hprod_sum.mul_left B)
    _ ≤ B * (8 * B / h) ^ m := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by dsimp [g]; positivity) hg_tsum m) hBpos.le
    _ = B * (8 * B) ^ m * h ^ (-(((m + 1 - 1 : ℕ) : ℝ))) := by
        simp only [Nat.add_sub_cancel]; rw [div_pow, Real.rpow_neg hh0.le, Real.rpow_natCast]; ring

end Papers.arxiv_2606_06916
