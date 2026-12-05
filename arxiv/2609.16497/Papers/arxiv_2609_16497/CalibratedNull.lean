module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henock Mwanza Lubukayi, Mechack Kabanga
   Ntolo, "Locally calibrated and mesh-free inference for spatial point distributions:
   closed-form null, contamination law, and detectability threshold", arXiv:2609.16497 (v1),
   https://arxiv.org/abs/2609.16497. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16497.Defs

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Closed-Form Calibrated Null and Gaussian Kernel Moments

Formalizes Section 3 (Theorem 3.1) of Lubukayi and Ntolo (`arXiv:2609.16497v1`):
1. Boundedness, antisymmetry, and intensity-scaling invariance of `interScaleContrast`.
2. Reusable isotropic Gaussian kernel moment and integrability lemmas on `EuclideanSpace ℝ (Fin d)`.
3. Theorem 3.1: exact closed-form CSR null `M_0 = tanh(log(σ_L / σ_S))` for untruncated and
   `τ`-truncated isotropic Gaussian kernels.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2609_16497

/-! ### 1. Bounded Inter-Scale Contrast and Scaling Invariance (Section 3) -/

section ContrastProperties

lemma tanh_mem_Ioo (t : ℝ) : Real.tanh t ∈ Set.Ioo (-1) 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have ha : |Real.sinh t| < Real.cosh t := by
    rw [← abs_of_pos hc]; refine sq_lt_sq.mp ?_
    have hsq : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    simpa [sq_abs] using hsq
  rw [Set.mem_Ioo, lt_div_iff₀ hc, div_lt_iff₀ hc, neg_one_mul, one_mul]; exact abs_lt.mp ha

/-- `interScaleContrast V_S V_L` takes values strictly in `(-1, 1)`. -/
theorem interScaleContrast_mem_Ioo (V_S V_L : ℝ) :
    interScaleContrast V_S V_L ∈ Set.Ioo (-1) 1 := by
  rw [interScaleContrast_def]; exact tanh_mem_Ioo _

/-- Swapping the two scales negates the inter-scale contrast. -/
theorem interScaleContrast_antisymm {V_S V_L : ℝ} (hS : 0 < V_S) (hL : 0 < V_L) :
    interScaleContrast V_L V_S = -interScaleContrast V_S V_L := by
  rw [interScaleContrast_def, interScaleContrast_def, Real.log_div hS.ne' hL.ne',
    Real.log_div hL.ne' hS.ne', ← Real.tanh_neg]; congr 1; ring

variable {d : ℕ}

/-- Rescaling `λ ↦ c • λ` (`0 < c`) scales `smoothedIntensity` by `c`. -/
theorem smoothedIntensity_smul_measure (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    smoothedIntensity K ((ENNReal.ofReal c) • lam) x = c * smoothedIntensity K lam x := by
  rw [smoothedIntensity_def, smoothedIntensity_def, integral_smul_measure,
    ENNReal.toReal_ofReal hc.le, smul_eq_mul]

/-- Rescaling `λ ↦ c • λ` (`0 < c`) leaves `localMean` invariant. -/
theorem localMean_smul_measure (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    localMean K ((ENNReal.ofReal c) • lam) x = localMean K lam x := by
  rw [localMean_def, localMean_def, smoothedIntensity_smul_measure K lam x hc,
    integral_smul_measure, ENNReal.toReal_ofReal hc.le, mul_inv, smul_smul]
  congr 1; have hcne : c ≠ 0 := hc.ne'; field_simp

/-- Rescaling `λ ↦ c • λ` (`0 < c`) leaves `localCov` invariant. -/
theorem localCov_smul_measure (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    localCov K ((ENNReal.ofReal c) • lam) x = localCov K lam x := by
  ext i j
  rw [localCov_apply, localCov_apply, smoothedIntensity_smul_measure K lam x hc,
    localMean_smul_measure K lam x hc, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
    smul_eq_mul, mul_inv]
  have hcne : c ≠ 0 := hc.ne'; field_simp

/-- Rescaling `λ ↦ c • λ` (`0 < c`) leaves `localTrace` invariant. -/
theorem localTrace_smul_measure (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    localTrace K ((ENNReal.ofReal c) • lam) x = localTrace K lam x := by
  rw [localTrace_def, localTrace_def, localCov_smul_measure K lam x hc]

/-- Rescaling `λ ↦ c • λ` (`0 < c`) leaves `interScaleContrast` invariant. -/
theorem interScaleContrast_smul_measure (K_S K_L : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d))
    {c : ℝ} (hc : 0 < c) :
    interScaleContrast (localTrace K_S ((ENNReal.ofReal c) • lam) x)
      (localTrace K_L ((ENNReal.ofReal c) • lam) x) =
    interScaleContrast (localTrace K_S lam x) (localTrace K_L lam x) := by
  rw [localTrace_smul_measure K_S lam x hc, localTrace_smul_measure K_L lam x hc]

end ContrastProperties

/-! ### 2. Gaussian Kernel Moment and Integrability Lemmas -/

section GaussianMoments

lemma integral_euclidean_eq_pi {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ z : EuclideanSpace ℝ (Fin d), f z = ∫ x : Fin d → ℝ, f (WithLp.toLp 2 x) := by
  simpa using (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding (fun x ↦ f (WithLp.toLp 2 x))

private lemma measurePreserving_pi_smul {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    MeasurePreserving
      ((Homeomorph.piCongrRight fun _ : Fin d ↦ Homeomorph.mulLeft₀ σ hσ.ne').toMeasurableEquiv)
      volume (ENNReal.ofReal (σ⁻¹ ^ d) • volume) := by
  let s_eq :=
    (Homeomorph.piCongrRight fun _ : Fin d ↦ Homeomorph.mulLeft₀ σ hσ.ne').toMeasurableEquiv
  let m1d : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ σ hσ.ne').toMeasurableEquiv
  have h1d : Measure.map m1d (volume : Measure ℝ) = ENNReal.ofReal σ⁻¹ • volume := by
    change Measure.map (σ * ·) (volume : Measure ℝ) = _
    rw [Real.map_volume_mul_left hσ.ne', abs_inv, abs_of_pos hσ]
  have : SigmaFinite (Measure.map m1d (volume : Measure ℝ)) := m1d.sigmaFinite_map
  refine ⟨s_eq.measurable, ?_⟩
  rw [MeasureTheory.volume_pi]
  change Measure.map (fun z i ↦ m1d (z i)) (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = _
  rw [Measure.pi_map_pi (fun _ : Fin d ↦ m1d.measurable.aemeasurable)]
  refine Measure.pi_eq (μ := fun _ : Fin d ↦ Measure.map m1d (volume : Measure ℝ)) fun B _ ↦ ?_
  simp_rw [h1d]
  rw [smul_apply, Measure.pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ)), smul_eq_mul,
    ENNReal.ofReal_pow (inv_nonneg.mpr hσ.le)]
  simp_rw [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

private lemma integral_pi_smul_left {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : (Fin d → ℝ) → E) :
    ∫ y : Fin d → ℝ, f y = (σ ^ d) • ∫ z : Fin d → ℝ, f (fun i ↦ σ * z i) := by
  let s_eq :=
    (Homeomorph.piCongrRight fun _ : Fin d ↦ Homeomorph.mulLeft₀ σ hσ.ne').toMeasurableEquiv
  have hcomp := (measurePreserving_pi_smul (d := d) hσ).integral_comp s_eq.measurableEmbedding f
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hσ.le) d)] at hcomp
  change ∫ z : Fin d → ℝ, f (fun i ↦ σ * z i) = σ⁻¹ ^ d • ∫ y : Fin d → ℝ, f y at hcomp
  rw [hcomp, smul_smul, ← mul_pow, mul_inv_cancel₀ hσ.ne', one_pow, one_smul]

private lemma integral_euclidean_smul_left {d : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin d) → E) :
    ∫ y : EuclideanSpace ℝ (Fin d), f y =
      (σ ^ d) • ∫ z : EuclideanSpace ℝ (Fin d), f (σ • z) := by
  rw [integral_euclidean_eq_pi f, integral_euclidean_eq_pi (fun z ↦ f (σ • z))]
  exact integral_pi_smul_left hσ (fun x ↦ f (WithLp.toLp 2 x))

private lemma integral_pi_flip_coord {d : ℕ} (i : Fin d) (f : (Fin d → ℝ) → ℝ) :
    ∫ x : Fin d → ℝ, f (Function.update x i (-x i)) = ∫ x : Fin d → ℝ, f x := by
  let flip : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    (Homeomorph.piCongrRight fun k ↦
      if k = i then Homeomorph.neg ℝ else Homeomorph.refl ℝ).toMeasurableEquiv
  have hmp : MeasurePreserving flip volume volume := by
    refine ⟨flip.measurable, ?_⟩
    rw [MeasureTheory.volume_pi]
    refine (Measure.pi_eq (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) fun B hB ↦ ?_).symm
    have hpre : flip ⁻¹' (Set.univ.pi B) =
        Set.univ.pi (fun k ↦ if k = i then Neg.neg ⁻¹' B k else B k) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, flip,
        Homeomorph.toMeasurableEquiv_coe, Homeomorph.piCongrRight_apply]
      refine forall_congr' fun k ↦ ?_; split_ifs <;> simp
    rw [Measure.map_apply flip.measurable (MeasurableSet.univ_pi hB), hpre,
      Measure.pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs
    · exact Measure.measure_preimage_neg volume (B k)
    · rfl
  have hcomp := hmp.integral_comp flip.measurableEmbedding f
  have hfn : (fun x : Fin d → ℝ ↦ f (flip x)) = fun x ↦ f (Function.update x i (-x i)) := by
    ext x; congr 1; ext k; simp [flip, Function.update_apply]; split_ifs with h <;> simp [h]
  rwa [hfn] at hcomp

private lemma integral_pi_swap_coord {d : ℕ} (k i : Fin d) (f : (Fin d → ℝ) → ℝ) :
    ∫ x : Fin d → ℝ, f (fun a ↦ x (Equiv.swap k i a)) = ∫ x : Fin d → ℝ, f x := by
  let sw : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin d ↦ ℝ) (Equiv.swap k i)
  have hsw : ∀ (x : Fin d → ℝ) (a : Fin d), sw x a = x (Equiv.swap k i a) := fun x a ↦ by
    simpa [sw] using MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap k i)
      (β := fun _ : Fin d ↦ ℝ) x (Equiv.swap k i a)
  have hmp : MeasurePreserving sw volume volume := by
    refine ⟨sw.measurable, ?_⟩
    rw [MeasureTheory.volume_pi]
    refine (Measure.pi_eq (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) fun B hB ↦ ?_).symm
    have hpre : sw ⁻¹' (Set.univ.pi B) = Set.univ.pi (fun a ↦ B (Equiv.swap k i a)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, hsw]
      refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩ <;>
        · have ha := h (Equiv.swap k i a); rwa [Equiv.swap_apply_self k i a] at ha
    rw [Measure.map_apply sw.measurable (MeasurableSet.univ_pi hB), hpre,
      Measure.pi_pi (fun _ : Fin d ↦ (volume : Measure ℝ))]
    exact Equiv.prod_comp (Equiv.swap k i) (fun a : Fin d ↦ volume (B a))
  have hcomp := hmp.integral_comp sw.measurableEmbedding f
  have hfn : (fun x : Fin d → ℝ ↦ f (sw x)) = fun x ↦ f (fun a ↦ x (Equiv.swap k i a)) := by
    ext x; congr 1; ext a; exact hsw x a
  rwa [hfn] at hcomp

private lemma pow_eq_sq_rpow_half {σ : ℝ} (hσ : 0 < σ) (d : ℕ) :
    σ ^ d = (σ ^ 2) ^ ((d : ℝ) / 2) := by
  rw [show (σ ^ 2 : ℝ) = σ ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hσ.le,
    ← Real.rpow_natCast σ d]; ring_nf

lemma integrable_pow_mul_gauss_1d {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n * Real.exp (-t ^ 2 / (2 * σ ^ 2))) volume :=
  (integrable_rpow_mul_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * σ ^ 2))
    (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < (n : ℝ))).congr
    (Filter.Eventually.of_forall fun t ↦ by simp only [Real.rpow_natCast]; congr 1; ring)

private lemma integral_1d_gauss_zero :
    ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussian (1 / 2 : ℝ)]; ring_nf

lemma hasDerivAt_neg_gauss_1d {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -σ ^ 2 * Real.exp (-s ^ 2 / (2 * σ ^ 2)))
      (t * Real.exp (-t ^ 2 / (2 * σ ^ 2))) t := by
  have hσne : σ ≠ 0 := hσ.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / (2 * σ ^ 2)) (-t / σ ^ 2) t := by
    convert (((hasDerivAt_pow 2 t).neg).div_const (2 * σ ^ 2)) using 1; norm_num; field_simp
  convert (h1.exp.const_mul (-σ ^ 2)) using 1; field_simp

private lemma integral_1d_gauss_pow_add_two (n : ℕ) :
    ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ (n + 2) =
      ((n : ℝ) + 1) * ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ n := by
  have hstd : ∀ k : ℕ, Integrable (fun t : ℝ ↦ t ^ k * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    fun k ↦ (integrable_pow_mul_gauss_1d zero_lt_one k).congr
      (Filter.Eventually.of_forall fun t ↦ by ring)
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ ↦ t ^ (n + 1)) (u' := fun t : ℝ ↦ ((n : ℝ) + 1) * t ^ n)
    (v := fun t : ℝ ↦ -1 ^ 2 * Real.exp (-t ^ 2 / (2 * 1 ^ 2)))
    (v' := fun t : ℝ ↦ t * Real.exp (-t ^ 2 / (2 * 1 ^ 2)))
    (fun t _ ↦ by convert hasDerivAt_pow (n + 1) t using 1; push_cast; ring)
    (fun t _ ↦ hasDerivAt_neg_gauss_1d zero_lt_one t)
    ((hstd (n + 2)).congr (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.mul_apply]; ring_nf))
    (((hstd n).const_mul (-((n : ℝ) + 1))).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.mul_apply]; ring_nf))
    ((hstd (n + 1)).neg.congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp [Pi.mul_apply]; ring_nf))
  have hlhs : (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ (n + 2)) =
      ∫ t : ℝ, (fun s : ℝ ↦ s ^ (n + 1)) t * (fun s ↦ s * Real.exp (-s ^ 2 / (2 * 1 ^ 2))) t :=
    integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring_nf)
  have hrhs : (∫ t : ℝ, (fun s : ℝ ↦ ((n : ℝ) + 1) * s ^ n) t *
        (fun s ↦ -1 ^ 2 * Real.exp (-s ^ 2 / (2 * 1 ^ 2))) t) =
      -((n : ℝ) + 1) * ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ n := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring_nf)
  rw [hlhs, hibp, hrhs]; ring

private lemma integral_1d_gauss_sq :
    ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ 2 = Real.sqrt (2 * Real.pi) := by
  have h := integral_1d_gauss_pow_add_two 0
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, one_mul] at h
  rw [h, integral_1d_gauss_zero]

private lemma integral_1d_gauss_pow4 :
    ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ 4 = 3 * Real.sqrt (2 * Real.pi) := by
  have h := integral_1d_gauss_pow_add_two 2; rw [integral_1d_gauss_sq] at h; linarith

private lemma sqrt_two_pi_pow_split {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) ^ (d - 1) =
      (2 * Real.pi) ^ ((d : ℝ) / 2) := by
  have hpow : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) ^ (d - 1) =
      Real.sqrt (2 * Real.pi) ^ d := by
    cases d with | zero => omega | succ n => simp [pow_succ']
  rw [hpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

private lemma integral_gaussianKernel_one_mul_prod {d : ℕ} (p : Fin d → ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel 1 z * ∏ k : Fin d, z k ^ p k =
      ∏ k : Fin d, ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ p k := by
  rw [integral_euclidean_eq_pi]
  have hprod : (fun x : Fin d → ℝ ↦
        gaussianKernel 1 (WithLp.toLp 2 x) * ∏ k : Fin d, x k ^ p k) =
      fun x ↦ ∏ k : Fin d, Real.exp (-(1 / 2 : ℝ) * x k ^ 2) * x k ^ p k := by
    ext x; rw [gaussianKernel_def, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, one_pow, mul_one, div_eq_inv_mul]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by ring_nf
  rw [hprod, MeasureTheory.volume_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (fun (_ : Fin d) (t : ℝ) ↦
      Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ p _)]

private lemma integral_gaussianKernel_one_mul_pow_coord {d : ℕ} (i : Fin d) (m : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel 1 z * z i ^ m =
      (∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ m) * Real.sqrt (2 * Real.pi) ^ (d - 1) := by
  have h := integral_gaussianKernel_one_mul_prod (Pi.single i m)
  have hlhs : (fun z : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel 1 z * ∏ k : Fin d, z k ^ (Pi.single i m : Fin d → ℕ) k) =
      fun z ↦ gaussianKernel 1 z * z i ^ m := by
    ext z; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Pi.single_eq_same,
      Finset.prod_congr rfl fun k hk ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), pow_zero],
      Finset.prod_const_one, mul_one]
  rw [hlhs] at h; rw [h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Pi.single_eq_same,
    Finset.prod_congr rfl fun k hk ↦ by
      simp only [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hk), pow_zero, mul_one]
      exact integral_1d_gauss_zero,
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

private lemma integral_gaussianKernel_one (d : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel 1 z = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
  have h := integral_gaussianKernel_one_mul_prod (fun _ : Fin d ↦ 0)
  simp only [pow_zero, mul_one, Finset.prod_const_one, integral_1d_gauss_zero, Finset.prod_const,
    Finset.card_fin] at h
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

lemma integral_gaussianKernel {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel σ z = (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) := by
  rw [integral_euclidean_smul_left hσ]
  have hscale : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ (σ • z)) =
      gaussianKernel 1 := by
    ext z; rw [gaussianKernel_def, gaussianKernel_def, norm_smul, Real.norm_of_nonneg hσ.le]
    congr 1; have hσne : σ ≠ 0 := hσ.ne'; field_simp
  rw [hscale, smul_eq_mul, integral_gaussianKernel_one d, pow_eq_sq_rpow_half hσ d,
    ← Real.mul_rpow (by positivity) (by positivity), mul_comm (σ ^ 2)]

private lemma integral_radial_mul_coord_ne_zero {d : ℕ} (g : ℝ → ℝ) {i j : Fin d} (hij : i ≠ j) :
    ∫ z : EuclideanSpace ℝ (Fin d), g ‖z‖ * z i * z j = 0 := by
  rw [integral_euclidean_eq_pi (fun z : EuclideanSpace ℝ (Fin d) ↦ g ‖z‖ * z i * z j)]
  have hflip := integral_pi_flip_coord i (fun x : Fin d → ℝ ↦ g ‖WithLp.toLp 2 x‖ * x i * x j)
  have hnorm : ∀ x : Fin d → ℝ,
      ‖WithLp.toLp 2 (Function.update x i (-x i))‖ = ‖WithLp.toLp 2 x‖ := fun x ↦ by
    have hsq : ‖WithLp.toLp 2 (Function.update x i (-x i))‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Real.norm_eq_abs, sq_abs, Function.update_apply]; split_ifs with h <;> simp [h]
    nlinarith [norm_nonneg (WithLp.toLp 2 (Function.update x i (-x i))),
      norm_nonneg (WithLp.toLp 2 x)]
  have heval : ∀ x : Fin d → ℝ,
      g ‖WithLp.toLp 2 (Function.update x i (-x i))‖ *
        (Function.update x i (-x i) i) * (Function.update x i (-x i) j) =
      -(g ‖WithLp.toLp 2 x‖ * x i * x j) := fun x ↦ by
    simp only [Function.update_self, Function.update_of_ne (Ne.symm hij), hnorm]; ring
  simp_rw [heval, integral_neg] at hflip; linarith

private lemma integral_gaussianKernel_mul_coord {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel σ z * z i * z j =
      (if i = j then σ ^ 2 else 0) * (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) := by
  rw [integral_euclidean_smul_left hσ]
  have hscale : (fun z : EuclideanSpace ℝ (Fin d) ↦
        gaussianKernel σ (σ • z) * (σ • z) i * (σ • z) j) =
      fun z ↦ σ ^ 2 * (gaussianKernel 1 z * z i * z j) := by
    ext z; rw [gaussianKernel_def, gaussianKernel_def, norm_smul, Real.norm_of_nonneg hσ.le]
    simp only [PiLp.smul_apply, smul_eq_mul]; have hσne : σ ≠ 0 := hσ.ne'
    have hexp : Real.exp (-(σ * ‖z‖) ^ 2 / (2 * σ ^ 2)) = Real.exp (-‖z‖ ^ 2 / 2) := by
      congr 1; field_simp
    rw [hexp]; ring
  rw [hscale, integral_const_mul, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    have hsq : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel 1 z * z i * z i) =
        fun z ↦ gaussianKernel 1 z * z i ^ 2 := by ext z; ring
    rw [hsq, integral_gaussianKernel_one_mul_pow_coord i 2, integral_1d_gauss_sq,
      sqrt_two_pi_pow_split (Nat.succ_le_of_lt i.pos), pow_eq_sq_rpow_half hσ d,
      ← mul_left_comm (σ ^ 2), ← Real.mul_rpow (by positivity) (by positivity)]
    simp only [↓reduceIte]; ring
  · have hoff : ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel 1 z * z i * z j = 0 := by
      convert integral_radial_mul_coord_ne_zero (fun r ↦ Real.exp (-r ^ 2 / 2)) hij using 2 with z
      simp [gaussianKernel_def]
    simp [hij, hoff]

lemma integrable_of_integral_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hpos : 0 < ∫ x, f x ∂μ) : Integrable f μ := by
  by_contra hnot; rw [integral_undef hnot] at hpos; exact lt_irrefl 0 hpos

lemma integrable_gaussianKernel (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (gaussianKernel (d := d) σ) volume :=
  integrable_of_integral_pos (by rw [integral_gaussianKernel hσ]; positivity)

lemma integrable_gaussianKernel_mul_sq {d : ℕ} {σ : ℝ} (hσ : 0 < σ) (i : Fin d) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ z * z i ^ 2) volume := by
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ z * z i ^ 2) =
      fun z ↦ gaussianKernel σ z * z i * z i := by ext z; ring
  rw [heq]; refine integrable_of_integral_pos ?_
  rw [integral_gaussianKernel_mul_coord hσ i i]; simp only [↓reduceIte]; positivity

lemma integrable_gaussianKernel_mul_norm_sq {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * ‖u‖ ^ 2) volume := by
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * ‖u‖ ^ 2) =
      fun u ↦ ∑ i : Fin d, gaussianKernel σ u * u i ^ 2 := by
    ext u; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq]; exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_gaussianKernel_mul_sq hσ i

lemma integral_gaussianKernel_mul_norm_sq {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * ‖u‖ ^ 2 =
      (d : ℝ) * σ ^ 2 * (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * ‖u‖ ^ 2) =
      fun u ↦ ∑ i : Fin d, gaussianKernel σ u * u i ^ 2 := by
    ext u; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [heq, integral_finsetSum Finset.univ fun i _ ↦ integrable_gaussianKernel_mul_sq hσ i]
  have hterm : ∀ i : Fin d,
      ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * u i ^ 2 =
        σ ^ 2 * (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) := fun i ↦ by
    have hsq : (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * u i ^ 2) =
        fun u ↦ gaussianKernel σ u * u i * u i := by ext u; ring
    rw [hsq, integral_gaussianKernel_mul_coord hσ i i]; simp only [↓reduceIte]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

lemma integrable_gaussianKernel_mul_norm {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ z * ‖z‖) volume := by
  refine ((integrable_gaussianKernel d hσ).add (integrable_gaussianKernel_mul_norm_sq hσ)).mono'
    (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (gaussianKernel_pos σ z).le (norm_nonneg z))]
  nlinarith [gaussianKernel_pos σ z, sq_nonneg (‖z‖ - 1)]

lemma integrable_gaussianKernel_smul (d : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ z • z) volume := by
  refine (integrable_gaussianKernel_mul_norm hσ).mono'
    (Continuous.aestronglyMeasurable (by simp only [gaussianKernel_def]; fun_prop))
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (gaussianKernel_pos σ z).le]

lemma integral_gaussianKernel_mul_norm_pow4 {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    ∫ u : EuclideanSpace ℝ (Fin d), gaussianKernel σ u * ‖u‖ ^ 4 =
      (d : ℝ) * ((d : ℝ) + 2) * σ ^ 4 * (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) := by
  rw [integral_euclidean_smul_left hσ]
  have hscale : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ (σ • z) * ‖σ • z‖ ^ 4) =
      fun z ↦ σ ^ 4 * (gaussianKernel 1 z * ‖z‖ ^ 4) := by
    ext z; rw [gaussianKernel_def, gaussianKernel_def, norm_smul, Real.norm_of_nonneg hσ.le]
    have hσne : σ ≠ 0 := hσ.ne'
    have hexp : Real.exp (-(σ * ‖z‖) ^ 2 / (2 * σ ^ 2)) = Real.exp (-‖z‖ ^ 2 / 2) := by
      congr 1; field_simp
    rw [hexp]; ring
  rw [hscale, integral_const_mul, smul_eq_mul]
  have h1 : ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel 1 z * ‖z‖ ^ 4 =
      (d : ℝ) * ((d : ℝ) + 2) * (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    have hprod_id : ∀ {i j : Fin d} (hij : i ≠ j),
        ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel 1 z * z i ^ 2 * z j ^ 2 =
          (2 * Real.pi) ^ ((d : ℝ) / 2) := by
      intro i j hij
      let p : Fin d → ℕ := fun k ↦ if k = i ∨ k = j then 2 else 0
      have h := integral_gaussianKernel_one_mul_prod p
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hlhs : (fun z : EuclideanSpace ℝ (Fin d) ↦
          gaussianKernel 1 z * ∏ k : Fin d, z k ^ p k) =
          fun z ↦ gaussianKernel 1 z * z i ^ 2 * z j ^ 2 := by
        ext z; rw [mul_assoc]; congr 1
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
          Finset.prod_eq_one fun k hk ↦ by
            have hkj := (Finset.mem_erase.mp hk).1
            have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            simp [p, hki, hkj]]
        simp [p]
      rw [hlhs] at h; rw [h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem,
        Finset.prod_congr rfl fun k hk ↦ by
          have hkj := (Finset.mem_erase.mp hk).1
          have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp only [p, hki, hkj, or_self, ↓reduceIte, pow_zero, mul_one]
          exact integral_1d_gauss_zero,
        Finset.prod_const, Finset.card_erase_of_mem hj_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp only [p, true_or, or_true, ↓reduceIte, integral_1d_gauss_sq]
      have hsplit : Real.sqrt (2 * Real.pi) *
          (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) ^ (d - 1 - 1)) =
          Real.sqrt (2 * Real.pi) ^ d := by
        rcases d with _ | _ | m
        · exact Fin.elim0 i
        · exact absurd (Subsingleton.elim (α := Fin 1) i j) hij
        · simp [pow_succ']
      rw [hsplit, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    have hpow4_id : ∀ i : Fin d,
        ∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel 1 z * z i ^ 4 =
          3 * (2 * Real.pi) ^ ((d : ℝ) / 2) := fun i ↦ by
      rw [integral_gaussianKernel_one_mul_pow_coord i 4, integral_1d_gauss_pow4, mul_assoc,
        sqrt_two_pi_pow_split hd]
    have hexp : (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel 1 z * ‖z‖ ^ 4) =
        fun z ↦ ∑ i : Fin d, (gaussianKernel 1 z * z i ^ 4 +
          ∑ j ∈ Finset.univ.erase i, gaussianKernel 1 z * z i ^ 2 * z j ^ 2) := by
      ext z; rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]; rw [sq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      rw [mul_comm (∑ x : Fin d, z.ofLp x ^ 2) (z.ofLp i ^ 2), Finset.mul_sum,
        ← Finset.add_sum_erase Finset.univ (fun j : Fin d ↦ z.ofLp i ^ 2 * z.ofLp j ^ 2)
          (Finset.mem_univ i),
        mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
    have hint4 : ∀ i : Fin d,
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel 1 z * z i ^ 4) volume :=
      fun i ↦ integrable_of_integral_pos (by rw [hpow4_id i]; positivity)
    have hint22 : ∀ {i j : Fin d} (hij : i ≠ j),
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel 1 z * z i ^ 2 * z j ^ 2)
          volume :=
      fun hij ↦ integrable_of_integral_pos (by rw [hprod_id hij]; positivity)
    rw [hexp, integral_finsetSum (f := fun (i : Fin d) (z : EuclideanSpace ℝ (Fin d)) ↦
        gaussianKernel 1 z * z i ^ 4 +
          ∑ j ∈ Finset.univ.erase i, gaussianKernel 1 z * z i ^ 2 * z j ^ 2) Finset.univ
      fun i _ ↦ (hint4 i).add (integrable_finsetSum (Finset.univ.erase i) fun j hj ↦
        hint22 (Finset.ne_of_mem_erase hj).symm)]
    have hrow : ∀ i : Fin d,
        (∫ z : EuclideanSpace ℝ (Fin d), gaussianKernel 1 z * z i ^ 4 +
          ∑ j ∈ Finset.univ.erase i, gaussianKernel 1 z * z i ^ 2 * z j ^ 2) =
        ((d : ℝ) + 2) * (2 * Real.pi) ^ ((d : ℝ) / 2) := fun i ↦ by
      rw [integral_add (hint4 i) (integrable_finsetSum (Finset.univ.erase i) fun j hj ↦
            hint22 (Finset.ne_of_mem_erase hj).symm),
        hpow4_id i, integral_finsetSum (Finset.univ.erase i) fun j hj ↦
          hint22 (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_congr rfl fun j hj ↦ hprod_id (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]; ring
    simp_rw [hrow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  rw [h1, pow_eq_sq_rpow_half hσ d, ← mul_left_comm (σ ^ 4),
    ← mul_left_comm ((d : ℝ) * ((d : ℝ) + 2)), ← Real.mul_rpow (by positivity) (by positivity)]
  ring

lemma integrable_gaussianKernel_mul_norm_pow4 {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * ‖u‖ ^ 4) volume :=
  integrable_of_integral_pos (by rw [integral_gaussianKernel_mul_norm_pow4 hd hσ]; positivity)

lemma integrable_gaussianKernel_mul_norm_pow (d : ℕ) {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel σ u * ‖u‖ ^ k) volume := by
  have h1d_even : ∀ m : ℕ, 0 < ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) * t ^ (2 * m) := by
    intro m; induction m with
    | zero =>
      simp only [mul_zero, pow_zero, mul_one]
      rw [integral_1d_gauss_zero]; exact Real.sqrt_pos.mpr (by positivity)
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, integral_1d_gauss_pow_add_two]
      exact mul_pos (by positivity) ih
  have h1_pow : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel 1 z * ‖z‖ ^ k)
      volume := by
    let m : ℕ := k / 2 + 1
    have hcoord_even : ∀ i : Fin d,
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel 1 z * z i ^ (2 * m)) volume :=
      fun i ↦ integrable_of_integral_pos (by
        rw [integral_gaussianKernel_one_mul_pow_coord i (2 * m)]
        exact mul_pos (h1d_even m) (pow_pos (Real.sqrt_pos.mpr (by positivity)) _))
    refine ((integrable_gaussianKernel d zero_lt_one).add
      ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord_even i).const_mul ((d : ℝ) ^ m))).mono'
      (((by simp only [gaussianKernel_def]; fun_prop :
          Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ gaussianKernel 1 z).mul
        (continuous_norm.pow k)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianKernel_pos 1 z).le (pow_nonneg (norm_nonneg z) k))]
    have hk_le : ‖z‖ ^ k ≤ 1 + ‖z‖ ^ (2 * m) := by
      rcases le_total ‖z‖ 1 with hz1 | hz1
      · linarith [pow_le_one₀ (norm_nonneg z) hz1 (n := k), pow_nonneg (norm_nonneg z) (2 * m)]
      · linarith [pow_le_pow_right₀ hz1 (by omega : k ≤ 2 * m)]
    have hpow_sum : ‖z‖ ^ (2 * m) ≤ (d : ℝ) ^ m * ∑ i : Fin d, z i ^ (2 * m) := by
      rw [pow_mul, EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp [zero_pow (by omega : m ≠ 0)]
      · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
        obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ z i ^ 2)
          Finset.univ_nonempty
        have hsum_le : ∑ i : Fin d, z i ^ 2 ≤ (d : ℝ) * z j ^ 2 := by
          simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hj i (Finset.mem_univ i)
        calc (∑ i : Fin d, z i ^ 2) ^ m ≤ ((d : ℝ) * z j ^ 2) ^ m :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) hsum_le m
          _ = (d : ℝ) ^ m * (z j ^ 2) ^ m := mul_pow _ _ _
          _ ≤ (d : ℝ) ^ m * ∑ i : Fin d, (z i ^ 2) ^ m :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun i : Fin d ↦ (z i ^ 2) ^ m)
                  (fun i _ ↦ pow_nonneg (sq_nonneg _) m) (Finset.mem_univ j))
                (by positivity)
          _ = (d : ℝ) ^ m * ∑ i : Fin d, z i ^ (2 * m) := by simp_rw [← pow_mul]
    rw [← Finset.mul_sum]; nlinarith [gaussianKernel_pos 1 z]
  let s_eq :=
    (Homeomorph.piCongrRight fun _ : Fin d ↦ Homeomorph.mulLeft₀ σ hσ.ne').toMeasurableEquiv
  let toLp2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have hpi1 : Integrable ((fun z : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel 1 z * ‖z‖ ^ k) ∘ toLp2) volume :=
    ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mpr h1_pow
  have hpi_smul : Integrable ((fun u : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ u * ‖u‖ ^ k) ∘ toLp2)
      (ENNReal.ofReal (σ⁻¹ ^ d) • volume) := by
    refine ((measurePreserving_pi_smul (d := d) hσ).integrable_comp_emb
      s_eq.measurableEmbedding).mp ?_
    refine (hpi1.const_mul (σ ^ k)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change σ ^ k * (gaussianKernel 1 (WithLp.toLp 2 x) * ‖WithLp.toLp 2 x‖ ^ k) =
      gaussianKernel σ (WithLp.toLp 2 (fun j : Fin d ↦ σ * x j)) *
        ‖WithLp.toLp 2 (fun j : Fin d ↦ σ * x j)‖ ^ k
    simp only [gaussianKernel_def]
    have hnorm : ‖WithLp.toLp 2 (fun j : Fin d ↦ σ * x j)‖ = σ * ‖WithLp.toLp 2 x‖ := by
      simpa [norm_smul, Real.norm_of_nonneg hσ.le] using
        congrArg norm (show WithLp.toLp 2 (fun j : Fin d ↦ σ * x j) = σ • WithLp.toLp 2 x by
          ext j; simp)
    rw [hnorm]; have hσne : σ ≠ 0 := hσ.ne'
    have hexp : Real.exp (-(σ * ‖WithLp.toLp 2 x‖) ^ 2 / (2 * σ ^ 2)) =
        Real.exp (-‖WithLp.toLp 2 x‖ ^ 2 / 2) := by congr 1; field_simp
    rw [hexp, mul_pow]; ring
  have hpi : Integrable ((fun u : EuclideanSpace ℝ (Fin d) ↦
      gaussianKernel σ u * ‖u‖ ^ k) ∘ toLp2) volume :=
    (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp hpi_smul
  exact ((PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding).mp hpi

end GaussianMoments

/-! ### 3. Closed-Form CSR Null Level (Theorem 3.1) -/

section ClosedFormCSR

private lemma truncatedGaussianKernel_le_gaussianKernel {d : ℕ} (σ τ : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    truncatedGaussianKernel σ τ z ≤ gaussianKernel σ z := by
  rw [truncatedGaussianKernel_def]
  split_ifs
  · exact le_rfl
  · exact (gaussianKernel_pos σ z).le

private lemma integrable_truncatedGaussianKernel (d : ℕ) {σ τ : ℝ} (hσ : 0 < σ) :
    Integrable (truncatedGaussianKernel (d := d) σ τ) volume := by
  refine (integrable_gaussianKernel d hσ).mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
  · have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ truncatedGaussianKernel σ τ z) := by
      simp_rw [truncatedGaussianKernel_def, gaussianKernel_def]
      exact Measurable.ite (measurableSet_Iic.preimage measurable_norm)
        (by fun_prop) measurable_const
    exact hmeas.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (truncatedGaussianKernel_nonneg σ τ z)]
    exact truncatedGaussianKernel_le_gaussianKernel σ τ z

private lemma integrable_truncatedGaussianKernel_smul (d : ℕ) {σ τ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ truncatedGaussianKernel σ τ z • z) volume := by
  refine (integrable_gaussianKernel_smul d hσ).norm.mono'
    ((integrable_truncatedGaussianKernel d (τ := τ) hσ).aestronglyMeasurable.smul
      aestronglyMeasurable_id)
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (truncatedGaussianKernel_nonneg σ τ z),
    Real.norm_of_nonneg (gaussianKernel_pos σ z).le]
  exact mul_le_mul_of_nonneg_right (truncatedGaussianKernel_le_gaussianKernel σ τ z) (norm_nonneg z)

private lemma integral_truncatedGaussianKernel_one_aux {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (g : ℝ → ℝ) (hg : Measurable g) :
    (2 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * g (‖z‖ ^ 2) =
      ∫ r : ℝ, Set.indicator (Set.Iic (τ ^ 2)) g r
        ∂(TauCeti.Probability.chiSquaredMeasure (d : ℝ)) := by
  rw [integral_euclidean_eq_pi]
  have hlaw := TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin d) 1
  simp only [Fintype.card_fin, NNReal.coe_one, one_mul, Measure.map_id'] at hlaw
  rw [← hlaw,
    integral_map (by fun_prop : Measurable fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i ^ 2).aemeasurable
      (hg.indicator measurableSet_Iic).aestronglyMeasurable,
    TauCeti.Probability.pi_gaussianReal_eq_withDensity (ι := Fin d), MeasureTheory.volume_pi,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_prod_gaussianPDFReal (ι := Fin d)).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (TauCeti.Probability.prod_gaussianPDFReal_pos (Fin d) x).le,
    TauCeti.Probability.prod_gaussianPDFReal_zero_one (Fin d) x]
  simp only [Fintype.card_fin, smul_eq_mul, truncatedGaussianKernel_def, mul_one,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  have hnorm_iff : ‖WithLp.toLp 2 x‖ ≤ τ ↔ ∑ i : Fin d, x i ^ 2 ≤ τ ^ 2 := by
    have hsq : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin d, x i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [← hsq]; exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ le_of_pow_le_pow_left₀ (by decide) hτ.le h⟩
  by_cases hnorm : ‖WithLp.toLp 2 x‖ ≤ τ
  · have hsum := hnorm_iff.mp hnorm
    simp only [hnorm, hsum, ↓reduceIte, Set.indicator_of_mem, Set.mem_Iic, gaussianKernel_def,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, one_pow, mul_one]; ring
  · simp [hnorm, mt hnorm_iff.mpr hnorm]

private lemma chiSquared_Iic_pos {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    0 < (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real (Set.Iic (τ ^ 2)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hd_pos,
    TauCeti.Probability.measureReal_Iic_gammaMeasure (by positivity) (by positivity)]
  exact TauCeti.regularizedGamma_pos (by positivity) (by positivity)

private lemma truncFactor_pos_of_one_le {d : ℕ} (hd : 1 ≤ d) {τ : ℝ} (hτ : 0 < τ) :
    0 < truncFactor d τ := by
  rw [truncFactor_def,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity : (0 : ℝ) < (d : ℝ) + 2),
    TauCeti.Probability.measureReal_Iic_gammaMeasure (by positivity) (by positivity)]
  exact div_pos (TauCeti.regularizedGamma_pos (by positivity) (by positivity))
    (chiSquared_Iic_pos hd hτ)

private lemma cancel_two_pi_neg_half {d : ℕ} {a b : ℝ}
    (h : (2 * Real.pi) ^ (-(d : ℝ) / 2) * a = b) :
    a = (2 * Real.pi) ^ ((d : ℝ) / 2) * b := by
  have hpos : (2 * Real.pi) ^ (-(d : ℝ) / 2) ≠ 0 := by positivity
  have hinv : ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  calc a = ((2 * Real.pi) ^ (-(d : ℝ) / 2))⁻¹ * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * a) := by
        rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    _ = (2 * Real.pi) ^ ((d : ℝ) / 2) * b := by rw [h, hinv]

private lemma integral_truncatedGaussianKernel_one {d : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z =
      (2 * Real.pi) ^ ((d : ℝ) / 2) *
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real (Set.Iic (τ ^ 2)) := by
  have h := integral_truncatedGaussianKernel_one_aux (d := d) hτ (fun _ ↦ 1) measurable_const
  simp only [mul_one, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul] at h
  exact cancel_two_pi_neg_half h

private lemma integral_truncatedGaussianKernel_one_mul_norm_sq {d : ℕ} (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) :
    ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * ‖z‖ ^ 2 =
      (2 * Real.pi) ^ ((d : ℝ) / 2) *
        ((d : ℝ) *
          (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) + 2)).real (Set.Iic (τ ^ 2))) := by
  refine cancel_two_pi_neg_half ?_
  rw [integral_truncatedGaussianKernel_one_aux (d := d) hτ (fun r ↦ r) measurable_id]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hrhs : (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) + 2)).real (Set.Iic (τ ^ 2)) =
      ∫ r : ℝ, Set.indicator (Set.Iic (τ ^ 2)) (fun _ ↦ (1 : ℝ)) r
        ∂(TauCeti.Probability.chiSquaredMeasure ((d : ℝ) + 2)) := by
    rw [integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one]
  rw [hrhs, TauCeti.Probability.chiSquaredMeasure_eq_withDensity hd_pos,
    TauCeti.Probability.chiSquaredMeasure_eq_withDensity hd2_pos,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_chiSquaredPDF (d : ℝ))
      (Filter.Eventually.of_forall fun r ↦ by
        rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_chiSquaredPDF ((d : ℝ) + 2))
      (Filter.Eventually.of_forall fun r ↦ by
        rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ r : ℝ ∂volume, r ≠ 0)] with r hr0
  rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal, TauCeti.Probability.chiSquaredPDF_eq_ofReal,
    ENNReal.toReal_ofReal (TauCeti.Probability.chiSquaredPDFReal_nonneg hd_pos.le r),
    ENNReal.toReal_ofReal (TauCeti.Probability.chiSquaredPDFReal_nonneg hd2_pos.le r)]
  by_cases hr_iic : r ∈ Set.Iic (τ ^ 2)
  · simp only [Set.indicator_of_mem hr_iic, smul_eq_mul, mul_one]
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · simp [TauCeti.Probability.chiSquaredPDFReal_of_neg hr_neg]
    · exact False.elim (hr0 rfl)
    · rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hr_pos.le,
        TauCeti.Probability.chiSquaredPDFReal_of_nonneg hr_pos.le,
        show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring, Real.Gamma_add_one (by positivity),
        show (d : ℝ) / 2 + 1 - 1 = 1 + ((d : ℝ) / 2 - 1) by ring,
        Real.rpow_add hr_pos, Real.rpow_one,
        show (d : ℝ) / 2 + 1 = 1 + (d : ℝ) / 2 by ring, Real.rpow_add two_pos, Real.rpow_one]
      have hgam_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have h2_ne : (2 : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp
  · simp [hr_iic]

private lemma truncatedGaussianKernel_smul_left {d : ℕ} {σ τ : ℝ} (hσ : 0 < σ)
    (z : EuclideanSpace ℝ (Fin d)) :
    truncatedGaussianKernel σ τ (σ • z) = truncatedGaussianKernel 1 τ z := by
  simp only [truncatedGaussianKernel_def, norm_smul, Real.norm_of_nonneg hσ.le,
    mul_comm σ ‖z‖, mul_le_mul_iff_of_pos_right hσ, mul_one]
  by_cases hz : ‖z‖ ≤ τ
  · simp only [hz, ↓reduceIte, gaussianKernel_def, norm_smul, Real.norm_of_nonneg hσ.le]
    congr 1; have hσne : σ ≠ 0 := hσ.ne'; field_simp
  · simp [hz]

private lemma integral_truncatedGaussianKernel {d : ℕ} {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel σ τ z =
      (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) *
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real (Set.Iic (τ ^ 2)) := by
  rw [integral_euclidean_smul_left hσ]; simp_rw [truncatedGaussianKernel_smul_left hσ]
  rw [smul_eq_mul, integral_truncatedGaussianKernel_one hτ, ← mul_assoc,
    pow_eq_sq_rpow_half hσ d, ← Real.mul_rpow (by positivity) (by positivity), mul_comm (σ ^ 2)]

private lemma integral_truncatedGaussianKernel_one_mul_coord {d : ℕ} (hd : 1 ≤ d)
    {τ : ℝ} (hτ : 0 < τ) (i j : Fin d) :
    ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z i * z j =
      (if i = j then truncFactor d τ else 0) *
        ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hswap : ∀ k : Fin d,
        ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z k ^ 2 =
        ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z i ^ 2 := fun k ↦ by
      rw [integral_euclidean_eq_pi, integral_euclidean_eq_pi,
        ← integral_pi_swap_coord k i
          (fun x : Fin d → ℝ ↦ truncatedGaussianKernel 1 τ (WithLp.toLp 2 x) * x i ^ 2)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      have hnorm : ‖WithLp.toLp 2 (fun a ↦ x (Equiv.swap k i a))‖ = ‖WithLp.toLp 2 x‖ := by
        have hsq : ‖WithLp.toLp 2 (fun a ↦ x (Equiv.swap k i a))‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          exact Equiv.sum_comp (Equiv.swap k i) (fun a : Fin d ↦ x a ^ 2)
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun a ↦ x (Equiv.swap k i a))),
          norm_nonneg (WithLp.toLp 2 x)]
      simp only [Equiv.swap_apply_right]
      rw [truncatedGaussianKernel_def, truncatedGaussianKernel_def, gaussianKernel_def,
        gaussianKernel_def, hnorm]
    have hint_k : ∀ k : Fin d,
        Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ truncatedGaussianKernel 1 τ z * z k ^ 2)
          volume := fun k ↦
      (integrable_gaussianKernel_mul_sq zero_lt_one k).mono'
        ((integrable_truncatedGaussianKernel d (τ := τ) zero_lt_one).aestronglyMeasurable.mul
          (by fun_prop))
        (Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (truncatedGaussianKernel_nonneg 1 τ z) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right
            (truncatedGaussianKernel_le_gaussianKernel 1 τ z) (sq_nonneg _))
    have hsum_eq : (d : ℝ) *
        ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z i ^ 2 =
        ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * ‖z‖ ^ 2 := by
      have hfin : (∑ _k : Fin d,
          ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z i ^ 2) =
          ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * ‖z‖ ^ 2 := by
        rw [← funext hswap, ← integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
        dsimp only; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      simpa using hfin
    rw [integral_truncatedGaussianKernel_one_mul_norm_sq hd hτ] at hsum_eq
    rw [integral_truncatedGaussianKernel_one hτ, truncFactor_def]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchi_ne : (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real (Set.Iic (τ ^ 2)) ≠ 0 :=
      (chiSquared_Iic_pos hd hτ).ne'
    have hsq_eq : (fun z : EuclideanSpace ℝ (Fin d) ↦ truncatedGaussianKernel 1 τ z * z i * z i) =
        fun z ↦ truncatedGaussianKernel 1 τ z * z i ^ 2 := by ext z; ring
    rw [hsq_eq]
    calc ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z i ^ 2
        = ((d : ℝ) * ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z i ^ 2) /
            (d : ℝ) := by field_simp
      _ = ((2 * Real.pi) ^ ((d : ℝ) / 2) * ((d : ℝ) *
            (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) + 2)).real (Set.Iic (τ ^ 2)))) /
            (d : ℝ) := by rw [hsum_eq]
      _ = _ := by field_simp
  · have hoff : ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z i * z j = 0 := by
      convert integral_radial_mul_coord_ne_zero
        (fun r ↦ if r ≤ τ then Real.exp (-r ^ 2 / 2) else 0) hij using 2 with z
      simp [truncatedGaussianKernel_def, gaussianKernel_def]
    simp [hij, hoff]

private lemma localMean_even_kernel_volume {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (heven : ∀ u, K (-u) = K u) (hintK : Integrable K volume)
    (hintKu : Integrable (fun u ↦ K u • u) volume)
    (hpos : 0 < ∫ u, K u) (x : EuclideanSpace ℝ (Fin d)) :
    localMean K volume x = x := by
  rw [localMean_def]
  have hodd : ∫ u : EuclideanSpace ℝ (Fin d), K u • u = 0 := by
    have hneg := integral_neg_eq_self (fun u : EuclideanSpace ℝ (Fin d) ↦ K u • u) volume
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ K (-u) • (-u)) = fun u ↦ -(K u • u) := by
      ext u; rw [heven, smul_neg]
    rw [heq, integral_neg] at hneg
    have h2 : (2 : ℝ) • ∫ u : EuclideanSpace ℝ (Fin d), K u • u = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hshift : ∫ y : EuclideanSpace ℝ (Fin d), K (x - y) • y =
      smoothedIntensity K volume x • x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ K (x - y) • y) =
        fun y ↦ K (x - y) • (x - (x - y)) := by ext y; rw [sub_sub_cancel]
    rw [heq, MeasureTheory.integral_sub_left_eq_self
      (fun u : EuclideanSpace ℝ (Fin d) ↦ K u • (x - u)) volume x]
    have hsplit : (fun u : EuclideanSpace ℝ (Fin d) ↦ K u • (x - u)) =
        fun u ↦ K u • x - K u • u := by ext u; rw [smul_sub]
    rw [hsplit, integral_sub (hintK.smul_const x) hintKu, integral_smul_const, hodd, sub_zero,
      smoothedIntensity_def, MeasureTheory.integral_sub_left_eq_self K volume x]
  have hL : smoothedIntensity K volume x ≠ 0 := by
    rw [smoothedIntensity_def, MeasureTheory.integral_sub_left_eq_self K volume x]; exact hpos.ne'
  rw [hshift, smul_smul, inv_mul_cancel₀ hL, one_smul]

private lemma localCov_even_kernel_volume {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (hmean : localMean K volume x = x) (c : ℝ)
    (hmom : ∀ i j, ∫ u, K u * u i * u j = (if i = j then c else 0) * ∫ u, K u)
    (hpos : 0 < ∫ u, K u) :
    localCov K volume x = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j
  rw [localCov_apply, hmean, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    smoothedIntensity_def, MeasureTheory.integral_sub_left_eq_self K volume x]
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ K (x - y) * (y i - x i) * (y j - x j)) =
      fun y ↦ K (x - y) * ((x - y) i) * ((x - y) j) := by
    ext y; simp only [PiLp.sub_apply]; ring
  rw [heq, MeasureTheory.integral_sub_left_eq_self
    (fun u : EuclideanSpace ℝ (Fin d) ↦ K u * u i * u j) volume x, hmom i j]
  have hne : (∫ u, K u) ≠ 0 := hpos.ne'
  by_cases hij : i = j
  · simp [hij]; field_simp
  · simp [hij]

/-- CSR smoothed intensity for the untruncated Gaussian kernel (Theorem 3.1). -/
theorem smoothedIntensity_gaussianKernel_csr {d : ℕ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    smoothedIntensity (gaussianKernel σ) ((ENNReal.ofReal ρ) • volume) x =
      ρ * (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) := by
  rw [smoothedIntensity_smul_measure _ _ _ hρ, smoothedIntensity_def,
    MeasureTheory.integral_sub_left_eq_self (gaussianKernel σ) volume x,
    integral_gaussianKernel hσ]

/-- CSR locally weighted mean for the untruncated Gaussian kernel (Theorem 3.1). -/
theorem localMean_gaussianKernel_csr {d : ℕ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localMean (gaussianKernel σ) ((ENNReal.ofReal ρ) • volume) x = x := by
  rw [localMean_smul_measure _ _ _ hρ]
  exact localMean_even_kernel_volume (gaussianKernel_neg σ) (integrable_gaussianKernel d hσ)
    (integrable_gaussianKernel_smul d hσ) (by rw [integral_gaussianKernel hσ]; positivity) x

/-- CSR locally weighted covariance for the untruncated Gaussian kernel (Theorem 3.1). -/
theorem localCov_gaussianKernel_csr {d : ℕ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localCov (gaussianKernel σ) ((ENNReal.ofReal ρ) • volume) x =
      (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [localCov_smul_measure _ _ _ hρ]
  have hmean : localMean (gaussianKernel σ) volume x = x := by
    have h1 := localMean_gaussianKernel_csr hρ hσ x; rwa [localMean_smul_measure _ _ _ hρ] at h1
  refine localCov_even_kernel_volume x hmean (σ ^ 2) (fun i j ↦ ?_)
    (by rw [integral_gaussianKernel hσ]; positivity)
  rw [integral_gaussianKernel_mul_coord hσ i j, integral_gaussianKernel hσ]

/-- CSR total local variance for the untruncated Gaussian kernel (Theorem 3.1). -/
theorem localTrace_gaussianKernel_csr {d : ℕ} {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    localTrace (gaussianKernel σ) ((ENNReal.ofReal ρ) • volume) x = (d : ℝ) * σ ^ 2 := by
  simp [localTrace_def, localCov_gaussianKernel_csr hρ hσ x, mul_comm]

/-- CSR inter-scale contrast for untruncated Gaussian kernels equals `M_0` (Theorem 3.1). -/
theorem interScaleContrast_gaussianKernel_csr {d : ℕ} (hd : 1 ≤ d) {ρ σ_S σ_L : ℝ}
    (hρ : 0 < ρ) (hS : 0 < σ_S) (hL : 0 < σ_L) (x : EuclideanSpace ℝ (Fin d)) :
    interScaleContrast (localTrace (gaussianKernel σ_S) ((ENNReal.ofReal ρ) • volume) x)
      (localTrace (gaussianKernel σ_L) ((ENNReal.ofReal ρ) • volume) x) =
    csrNullContrast σ_S σ_L := by
  rw [localTrace_gaussianKernel_csr hρ hS x, localTrace_gaussianKernel_csr hρ hL x,
    interScaleContrast_def, csrNullContrast_def]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : σ_S ≠ 0 := hS.ne'
  rw [show ((d : ℝ) * σ_L ^ 2) / ((d : ℝ) * σ_S ^ 2) = (σ_L / σ_S) ^ 2 by field_simp,
    Real.log_pow]; congr 1; push_cast; ring

/-- CSR smoothed intensity for the `τ`-truncated Gaussian kernel (Theorem 3.1). -/
theorem smoothedIntensity_truncatedGaussianKernel_csr {d : ℕ} {ρ σ τ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothedIntensity (truncatedGaussianKernel σ τ) ((ENNReal.ofReal ρ) • volume) x =
      ρ * (2 * Real.pi * σ ^ 2) ^ ((d : ℝ) / 2) *
        (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real (Set.Iic (τ ^ 2)) := by
  rw [smoothedIntensity_smul_measure _ _ _ hρ, smoothedIntensity_def,
    MeasureTheory.integral_sub_left_eq_self (truncatedGaussianKernel σ τ) volume x,
    integral_truncatedGaussianKernel hσ hτ]; ring

/-- CSR locally weighted mean for the `τ`-truncated Gaussian kernel (Theorem 3.1). -/
theorem localMean_truncatedGaussianKernel_csr {d : ℕ} (hd : 1 ≤ d) {ρ σ τ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    localMean (truncatedGaussianKernel σ τ) ((ENNReal.ofReal ρ) • volume) x = x := by
  rw [localMean_smul_measure _ _ _ hρ]
  have hchi := chiSquared_Iic_pos hd hτ
  exact localMean_even_kernel_volume (fun u ↦ by simp [truncatedGaussianKernel_def])
    (integrable_truncatedGaussianKernel d hσ) (integrable_truncatedGaussianKernel_smul d hσ)
    (by rw [integral_truncatedGaussianKernel hσ hτ]; positivity) x

/-- CSR locally weighted covariance for the `τ`-truncated Gaussian kernel (Theorem 3.1). -/
theorem localCov_truncatedGaussianKernel_csr {d : ℕ} (hd : 1 ≤ d) {ρ σ τ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    localCov (truncatedGaussianKernel σ τ) ((ENNReal.ofReal ρ) • volume) x =
      (σ ^ 2 * truncFactor d τ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [localCov_smul_measure _ _ _ hρ]
  have hmean : localMean (truncatedGaussianKernel σ τ) volume x = x := by
    have h1 := localMean_truncatedGaussianKernel_csr hd hρ hσ hτ x
    rwa [localMean_smul_measure _ _ _ hρ] at h1
  have hchi := chiSquared_Iic_pos hd hτ
  refine localCov_even_kernel_volume x hmean (σ ^ 2 * truncFactor d τ) (fun i j ↦ ?_)
    (by rw [integral_truncatedGaussianKernel hσ hτ]; positivity)
  conv_lhs => rw [integral_euclidean_smul_left hσ]
  conv_rhs => rw [integral_euclidean_smul_left hσ]
  rw [smul_eq_mul, smul_eq_mul]
  have hnum : (∫ z : EuclideanSpace ℝ (Fin d),
        truncatedGaussianKernel σ τ (σ • z) * (σ • z) i * (σ • z) j) =
      σ ^ 2 * ∫ z : EuclideanSpace ℝ (Fin d), truncatedGaussianKernel 1 τ z * z i * z j := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only; rw [truncatedGaussianKernel_smul_left hσ]
    simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hnum]; simp_rw [truncatedGaussianKernel_smul_left hσ]
  rw [integral_truncatedGaussianKernel_one_mul_coord hd hτ i j]; split_ifs <;> ring

/-- CSR total local variance for the `τ`-truncated Gaussian kernel (Theorem 3.1). -/
theorem localTrace_truncatedGaussianKernel_csr {d : ℕ} (hd : 1 ≤ d) {ρ σ τ : ℝ}
    (hρ : 0 < ρ) (hσ : 0 < σ) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    localTrace (truncatedGaussianKernel σ τ) ((ENNReal.ofReal ρ) • volume) x =
      (d : ℝ) * σ ^ 2 * truncFactor d τ := by
  simp [localTrace_def, localCov_truncatedGaussianKernel_csr hd hρ hσ hτ x]; ring

/-- CSR inter-scale contrast for `τ`-truncated Gaussian kernels equals `M_0` (Theorem 3.1). -/
theorem interScaleContrast_truncatedGaussianKernel_csr {d : ℕ} (hd : 1 ≤ d) {ρ σ_S σ_L τ : ℝ}
    (hρ : 0 < ρ) (hS : 0 < σ_S) (hL : 0 < σ_L) (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin d)) :
    interScaleContrast (localTrace (truncatedGaussianKernel σ_S τ) ((ENNReal.ofReal ρ) • volume) x)
      (localTrace (truncatedGaussianKernel σ_L τ) ((ENNReal.ofReal ρ) • volume) x) =
    csrNullContrast σ_S σ_L := by
  rw [localTrace_truncatedGaussianKernel_csr hd hρ hS hτ x,
    localTrace_truncatedGaussianKernel_csr hd hρ hL hτ x,
    interScaleContrast_def, csrNullContrast_def]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS_ne : σ_S ≠ 0 := hS.ne'
  have hC_ne : truncFactor d τ ≠ 0 := (truncFactor_pos_of_one_le hd hτ).ne'
  rw [show ((d : ℝ) * σ_L ^ 2 * truncFactor d τ) / ((d : ℝ) * σ_S ^ 2 * truncFactor d τ) =
      (σ_L / σ_S) ^ 2 by field_simp, Real.log_pow]; congr 1; push_cast; ring

end ClosedFormCSR

end Papers.arxiv_2609_16497
