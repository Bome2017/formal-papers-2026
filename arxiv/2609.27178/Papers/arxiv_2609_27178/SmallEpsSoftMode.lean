module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mulyanto, Afif Jalu Pradipta, Ardian Nata
   Atmaja, Bobby Eka Gunara, "Heun Spectrum, Threshold Hierarchy, and One-Loop Quantum Mass of
   the Christ--Lee Kink", arXiv:2609.27178 (v1), https://arxiv.org/abs/2609.27178v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27178.SmallEpsCavity

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Small-ε Soft Relative-Translation Mode (`ω_rel / m = O(ε)`)

Explicit SUSY trial construction and Picone–Rayleigh proof of the soft relative-translation
mode `ω_rel / m = O(ε)` (`main.tex`, `arXiv:2609.27178v1`,
Section 4.4) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27178

open Filter MeasureTheory Set
open scoped ContDiff Topology

private lemma isCaratheodorySLSolOn_of_contDiff {eps lam a b : ℝ} (hab : a < b) {y : ℝ → ℝ}
    (hy : ContDiff ℝ 2 y) (hode : ∀ x, deriv (deriv y) x = (hessianPotential eps x - lam) * y x) :
    ODE.IsCaratheodorySLSolOn (hessianPotential eps) lam a b y (deriv y) := by
  rw [ODE.isCaratheodorySLSolOn_iff_contDiffOn_two hab
    (contDiff_hessianPotential eps).continuous.continuousOn]
  exact ⟨hy.contDiffOn, fun x hx ↦ ((hy.differentiable (by norm_num) x).hasDerivAt
      |>.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hab x hx),
    fun x hx ↦ by rw [((hy.differentiable_deriv_two x).hasDerivAt.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc hab x hx), hode x]⟩


private lemma oddMode_cd {eps : ℝ} (heps : 0 < eps) (σ : ℝ) :
    ContDiff ℝ 2 (oddBoundMode 1 (1 / Real.sqrt 2) eps σ) :=
  (contDiff_oddBoundMode 1 (1 / Real.sqrt 2) heps.ne' σ).of_le (by simp)

private lemma oddMode_ode {eps : ℝ} (heps : 0 < eps) (σ x : ℝ) :
    deriv (deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps σ)) x =
      (hessianPotential eps x - (1 - σ ^ 2)) * oddBoundMode 1 (1 / Real.sqrt 2) eps σ x := by
  have h := deriv_deriv_oddBoundMode_sub zero_lt_one (by positivity : (0 : ℝ) < 1 / Real.sqrt 2)
    heps σ x
  rw [vacuumMass_unit, dimLocalizedWell_unit, one_mul] at h; rw [h, hessianPotential_def]; ring


private lemma oddMode_eq_slFundamentalS {eps b : ℝ} (heps : 0 < eps) (hb : 0 < b) (σ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 b) :
    oddBoundMode 1 (1 / Real.sqrt 2) eps σ t =
        ODE.slFundamentalS (hessianPotential eps) (1 - σ ^ 2) 0 b t ∧
      deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps σ) t =
        ODE.slFundamentalSDeriv (hessianPotential eps) (1 - σ ^ 2) 0 b t := by
  have h := ODE.eqOn_of_isCaratheodorySLSolOn
    (isCaratheodorySLSolOn_of_contDiff hb (oddMode_cd heps σ) (oddMode_ode heps σ))
    (ODE.isCaratheodorySLSolOn_slFundamentalS hb.le
      (integrableOn_hessianPotential eps 0 b) (1 - σ ^ 2))
    (left_mem_Icc.mpr hb.le) (by rw [oddBoundMode_zero, ODE.slFundamentalS_initial])
    (by rw [deriv_oddBoundMode_zero zero_lt_one (by positivity) eps σ,
      ODE.slFundamentalSDeriv_initial])
  exact ⟨h.1 ht, h.2 ht⟩


private lemma mul_div_lt_of_nonneg {a r E : ℝ} (ha : 0 ≤ a) (hr : 0 < r) (hE : 0 < E) :
    a * (r / (a * E + 1)) * E < r := by
  rw [show a * (r / (a * E + 1)) * E = r * (a * E) / (a * E + 1) by ring,
    div_lt_iff₀ (by positivity)]; nlinarith


/-! ### 2. Soft Relative-Translation Mode (`ω_rel / m = O(ε)`) -/

/-- Explicit antisymmetric small-`ε` trial mode `ψ(X) = tanh(X / 2) g₀(X)` approximating the
relative translation of the two subkink interfaces (`eq:relative-mode-overlap`). -/
noncomputable def relativeTrialMode (eps X : ℝ) : ℝ :=
  Real.tanh (X / 2) * dimlessZeroMode eps X
theorem relativeTrialMode_def (eps X : ℝ) :
    relativeTrialMode eps X = Real.tanh (X / 2) * dimlessZeroMode eps X := by rfl
@[simp] theorem relativeTrialMode_apply (eps X : ℝ) :
    relativeTrialMode eps X = Real.tanh (X / 2) * dimlessZeroMode eps X := by rfl

/-- Odd parity `ψ(-X) = -ψ(X)` of `relativeTrialMode`. -/
theorem relativeTrialMode_neg (eps X : ℝ) :
    relativeTrialMode eps (-X) = -relativeTrialMode eps X := by
  simp [relativeTrialMode_apply, neg_div, Real.tanh_neg]

/-- Origin vanishing `ψ(0) = 0` of `relativeTrialMode`. -/
theorem relativeTrialMode_zero (eps : ℝ) : relativeTrialMode eps 0 = 0 := by
  simp [relativeTrialMode_apply]

private lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv ?_
  field_simp [(Real.cosh_pos x).ne']
  linear_combination Real.cosh_sq_sub_sinh_sq x

/-- Global `C^∞` smoothness of `relativeTrialMode eps`. -/
theorem contDiff_relativeTrialMode (eps : ℝ) : ContDiff ℝ ∞ (relativeTrialMode eps) := by
  have h : relativeTrialMode eps = fun X ↦
      Real.sinh (X / 2) / Real.cosh (X / 2) * dimlessZeroMode eps X := by
    ext X; rw [relativeTrialMode_apply, Real.tanh_eq_sinh_div_cosh]
  rw [h]
  exact (((by fun_prop : ContDiff ℝ ∞ fun X : ℝ ↦ Real.sinh (X / 2)).div (by fun_prop)
    fun X ↦ (Real.cosh_pos _).ne').mul (contDiff_dimlessZeroMode eps))

/-- Dimensionless SUSY lowering operator `A_dimless φ(X) = φ'(X) - (g₀'(X) / g₀(X)) φ(X)`. -/
noncomputable def susyA_dimless (eps : ℝ) (φ : ℝ → ℝ) (X : ℝ) : ℝ :=
  deriv φ X - (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * φ X
theorem susyA_dimless_def (eps : ℝ) (φ : ℝ → ℝ) : susyA_dimless eps φ =
    fun X ↦ deriv φ X - (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * φ X := by rfl
@[simp] theorem susyA_dimless_apply (eps : ℝ) (φ : ℝ → ℝ) (X : ℝ) :
    susyA_dimless eps φ X =
      deriv φ X - (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * φ X := by rfl

/-- Identification of `susyA_dimless` with unit-mass `susyA 1 (1 / √2)`. -/
theorem susyA_dimless_eq_susyA (eps : ℝ) (φ : ℝ → ℝ) (X : ℝ) :
    susyA_dimless eps φ X = susyA 1 (1 / Real.sqrt 2) eps φ X := by
  have hg : zeroMode 1 (1 / Real.sqrt 2) eps = dimlessZeroMode eps := by
    ext Y; rw [zeroMode_def, vacuumMass_unit, one_mul]
  rw [susyA_dimless_apply, susyA_apply, hg]

/-- Exact SUSY identity `A ψ(X) = g₀(X) / (2 cosh²(X / 2))` (`eq:relative-mode-overlap`). -/
theorem susyA_dimless_relativeTrialMode (eps X : ℝ) :
    susyA_dimless eps (relativeTrialMode eps) X =
      dimlessZeroMode eps X / (2 * Real.cosh (X / 2) ^ 2) := by
  have ht : HasDerivAt (fun Y ↦ Real.tanh (Y / 2)) (1 / Real.cosh (X / 2) ^ 2 * (1 / 2)) X := by
    change HasDerivAt (Real.tanh ∘ fun Y : ℝ ↦ Y / 2) _ X
    exact (hasDerivAt_tanh' (X / 2)).comp X (by simpa using (hasDerivAt_id' X).div_const 2)
  have hg := ((contDiff_dimlessZeroMode eps).differentiable (by simp) X).hasDerivAt
  have hd : deriv (relativeTrialMode eps) X = 1 / Real.cosh (X / 2) ^ 2 * (1 / 2) *
      dimlessZeroMode eps X + Real.tanh (X / 2) * deriv (dimlessZeroMode eps) X := by
    change deriv (fun Y ↦ Real.tanh (Y / 2) * dimlessZeroMode eps Y) X = _
    exact (ht.fun_mul hg).deriv
  rw [susyA_dimless_apply, hd, relativeTrialMode_apply]
  have hne := dimlessZeroMode_ne_zero eps X
  field_simp [hne]; ring

private lemma integral_even_Ioi {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (heven : ∀ x, g (-x) = g x) : Integrable g ∧ ∫ x, g x = 2 * ∫ x in Ioi 0, g x := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hemb := (Homeomorph.neg ℝ).measurableEmbedding
  have hIio : IntegrableOn g (Iio 0) := by
    have h1 := (hmp.integrableOn_comp_preimage hemb).mpr hg
    simp only [neg_preimage, neg_Ioi, neg_zero] at h1
    exact h1.congr_fun (fun x _ ↦ heven x) measurableSet_Iio
  have hIic : IntegrableOn g (Iic 0) := hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hint : Integrable g := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hg
  have hval : ∫ x in Iic 0, g x = ∫ x in Ioi 0, g x := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic]
    have h2 := hmp.setIntegral_preimage_emb hemb g (Ioi 0)
    simp only [neg_preimage, neg_Ioi, neg_zero] at h2
    rw [← h2]; exact setIntegral_congr_fun measurableSet_Iio fun x _ ↦ (heven x).symm
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2 h1)
      measurableSet_Ioi hIic hg, hval]
  exact ⟨hint, by ring⟩

private lemma dimlessZeroMode_le_two_cosh {eps : ℝ} (he : |eps| ≤ 1 / 2) (X : ℝ) :
    dimlessZeroMode eps X ≤ 2 * Real.cosh (X / 2) := by
  rw [dimlessZeroMode_apply]
  have he2 : eps ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp he]
  have hnum : (1 + eps ^ 2) ^ ((3 : ℝ) / 2) ≤ 2 := by
    have hsq : ((1 + eps ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      have : (1 + eps ^ 2) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      linarith
    nlinarith [Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + eps ^ 2) ((3 : ℝ) / 2)]
  have hden : 1 ≤ (1 + eps ^ 2 * Real.cosh (X / 2) ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by linarith [mul_nonneg (sq_nonneg eps) (sq_nonneg (Real.cosh (X / 2)))])
      (by norm_num)
  exact (div_le_self (by positivity) hden).trans (mul_le_mul_of_nonneg_right hnum
    (Real.cosh_pos _).le)

private lemma integrable_susyA_trial_sq {eps : ℝ} (he : |eps| ≤ 1 / 2) :
    Integrable (fun X ↦ susyA_dimless eps (relativeTrialMode eps) X ^ 2) ∧
      ∫ X, susyA_dimless eps (relativeTrialMode eps) X ^ 2 ≤ 8 := by
  have hexp := integral_even_Ioi (g := fun X ↦ Real.exp (-|X|))
    ((integrableOn_exp_neg_Ioi 0).congr_fun (fun x (hx : 0 < x) ↦ by rw [abs_of_pos hx])
      measurableSet_Ioi) (fun x ↦ by rw [abs_neg])
  have hexp_val : ∫ X, Real.exp (-|X|) = 2 := by
    rw [hexp.2, setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
        rw [abs_of_pos hx], integral_exp_neg_Ioi 0]; norm_num
  have hbd : ∀ X : ℝ, susyA_dimless eps (relativeTrialMode eps) X ^ 2 ≤ 4 * Real.exp (-|X|) :=
    fun X ↦ by
      rw [susyA_dimless_relativeTrialMode]
      have h1 : dimlessZeroMode eps X / (2 * Real.cosh (X / 2) ^ 2) ≤ 1 / Real.cosh (X / 2) := by
        rw [div_le_div_iff₀ (by positivity) (Real.cosh_pos _)]
        nlinarith [dimlessZeroMode_le_two_cosh he X, Real.cosh_pos (X / 2)]
      have h2 : (dimlessZeroMode eps X / (2 * Real.cosh (X / 2) ^ 2)) ^ 2 ≤
          (1 / Real.cosh (X / 2)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (dimlessZeroMode_pos _ _).le (by positivity)) h1 2
      have hc : Real.exp |X| / 4 ≤ Real.cosh (X / 2) ^ 2 := by
        have hch : Real.exp (|X| / 2) / 2 ≤ Real.cosh (X / 2) := by
          rw [← Real.cosh_abs, abs_div, Nat.abs_ofNat, Real.cosh_eq]
          linarith [Real.exp_pos (-(|X| / 2))]
        have hsq := pow_le_pow_left₀ (by positivity) hch 2
        rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (|X| / 2) = |X| by ring] at hsq
        linarith
      refine h2.trans ?_; rw [div_pow, one_pow, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (Real.exp_pos _)]; linarith
  have hcA : Continuous (susyA_dimless eps (relativeTrialMode eps)) := by
    rw [show susyA_dimless eps (relativeTrialMode eps) =
        fun X ↦ dimlessZeroMode eps X / (2 * Real.cosh (X / 2) ^ 2) from
      funext (susyA_dimless_relativeTrialMode eps)]
    exact (contDiff_dimlessZeroMode eps).continuous.div (by fun_prop) fun _ ↦ by positivity
  have hint := (hexp.1.const_mul 4).mono' (hcA.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun X ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hbd X)
  exact ⟨hint, (integral_mono hint (hexp.1.const_mul 4) hbd).trans_eq
    (by rw [integral_const_mul, hexp_val]; norm_num)⟩

private lemma integrable_trial_sq_and_lower {eps : ℝ} (heps : 0 < eps) (helt : eps < 1 / 32) :
    Integrable (fun X ↦ relativeTrialMode eps X ^ 2) ∧
      1 / (4 * eps ^ 2) ≤ ∫ X, relativeTrialMode eps X ^ 2 := by
  have hg₀_eq : dimlessZeroMode eps = zeroMode 1 (1 / Real.sqrt 2) eps := by
    ext X; rw [zeroMode_def, vacuumMass_unit, one_mul]
  have hg_int : Integrable (fun X ↦ dimlessZeroMode eps X ^ 2) := by
    rw [hg₀_eq]; exact integrable_zeroMode_sq zero_lt_one (by positivity) heps.ne'
  have hψ_bd : ∀ X, relativeTrialMode eps X ^ 2 ≤ dimlessZeroMode eps X ^ 2 := fun X ↦ by
    rw [relativeTrialMode_apply, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by
      have ht1 := Real.neg_one_lt_tanh (X / 2); have ht2 := Real.tanh_lt_one (X / 2)
      nlinarith [abs_le.mpr ⟨ht1.le, ht2.le⟩])
  have hψ_int : Integrable (fun X ↦ relativeTrialMode eps X ^ 2) :=
    hg_int.mono' ((contDiff_relativeTrialMode eps).continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun X ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hψ_bd X)
  have hnorm_ge : 1 / eps ^ 2 ≤ ∫ X, dimlessZeroMode eps X ^ 2 := by
    have hzn := zeroModeNormSq_eq zero_lt_one (by positivity : (0 : ℝ) < 1 / Real.sqrt 2) heps.ne'
    rw [zeroModeNormSq_def, vacuumMass_unit, mul_one, ← hg₀_eq] at hzn; rw [hzn]
    have hs1 : 1 < Real.sqrt (1 + eps ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by rw [one_pow]; linarith [sq_pos_of_ne_zero heps.ne'])
    have hy : 1 / Real.sqrt (1 + eps ^ 2) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [div_pos zero_lt_one (zero_lt_one.trans hs1)], (div_le_one
        (zero_lt_one.trans hs1)).mpr hs1.le⟩
    have hart : 0 ≤ Real.artanh (1 / Real.sqrt (1 + eps ^ 2)) := by
      rw [Real.artanh_eq_half_log hy]
      have hd1 : 0 < 1 - 1 / Real.sqrt (1 + eps ^ 2) := by
        linarith [(div_lt_one (zero_lt_one.trans hs1)).mpr hs1]
      exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hd1).mpr
        (by linarith [div_pos zero_lt_one (zero_lt_one.trans hs1)])))
    have hnum : 2 ≤ (1 + eps ^ 2) * (2 - eps ^ 2) := by
      have : eps ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg eps]
    have h1 := div_le_div_of_nonneg_right hnum (sq_pos_of_ne_zero heps.ne').le
    have h2 : 0 ≤ Real.sqrt (1 + eps ^ 2) * (eps ^ 2 + 4) *
        Real.artanh (1 / Real.sqrt (1 + eps ^ 2)) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity)) hart
    calc 1 / eps ^ 2 = 1 / 2 * (2 / eps ^ 2) := by ring
      _ ≤ 1 / 2 * ((1 + eps ^ 2) * (2 - eps ^ 2) / eps ^ 2 + Real.sqrt (1 + eps ^ 2) *
          (eps ^ 2 + 4) * Real.artanh (1 / Real.sqrt (1 + eps ^ 2))) := by linarith
  let f := Set.indicator (Icc (-3 : ℝ) 3) (fun _ : ℝ ↦ (42 : ℝ))
  have hf_int : Integrable f := (integrableOn_const (C := (42 : ℝ))
    (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hpt : ∀ X, 1 / 2 * dimlessZeroMode eps X ^ 2 - f X ≤ relativeTrialMode eps X ^ 2 := by
    intro X; by_cases hX : X ∈ Icc (-3 : ℝ) 3
    · have hfX : f X = 42 := Set.indicator_of_mem hX _
      have hg_bd : dimlessZeroMode eps X ≤ 2 * Real.exp (3 / 2) := by
        refine (dimlessZeroMode_le_two_cosh (by rw [abs_of_pos heps]; linarith) X).trans ?_
        have h3 : |X| / 2 ≤ 3 / 2 := div_le_div_of_nonneg_right (abs_le.mpr hX) zero_le_two
        have hc : Real.cosh (X / 2) ≤ Real.exp (|X| / 2) := by
          rw [← Real.cosh_abs, abs_div, Nat.abs_ofNat, Real.cosh_eq]
          linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg X] : -(|X| / 2) ≤ |X| / 2)]
        exact mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr h3)) zero_le_two
      have he3 : Real.exp 3 < 21 := by
        have h := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
        rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
      have hg_sq : dimlessZeroMode eps X ^ 2 ≤ 4 * Real.exp 3 := by
        have h := pow_le_pow_left₀ (dimlessZeroMode_pos eps X).le hg_bd 2
        rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * ((3 : ℝ) / 2) = 3 by norm_num] at h
        linarith
      rw [hfX]; linarith [sq_nonneg (relativeTrialMode eps X)]
    · have hfX : f X = 0 := Set.indicator_of_notMem hX _
      have hX3 : 3 ≤ |X| := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hX
        rcases hX with h | h <;> [linarith [neg_abs_le X]; linarith [le_abs_self X]]
      have hch : Real.exp (|X| / 2) / 2 ≤ Real.cosh (X / 2) := by
        rw [← Real.cosh_abs, abs_div, Nat.abs_ofNat, Real.cosh_eq]
        linarith [Real.exp_pos (-(|X| / 2))]
      have h8 : (8 : ℝ) < Real.exp 3 := lt_trans (by norm_num)
        (exp_gt_two_seven_pow (n := 3) (by decide))
      have hc2 : 2 ≤ Real.cosh (X / 2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hch 2
        rw [div_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (|X| / 2) = |X| by ring] at h1
        linarith [Real.exp_le_exp.mpr hX3]
      have htanh : 1 / 2 ≤ Real.tanh (X / 2) ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_pow, show Real.sinh (X / 2) ^ 2 =
          Real.cosh (X / 2) ^ 2 - 1 by linear_combination -Real.cosh_sq_sub_sinh_sq (X / 2)]
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [hfX, sub_zero, relativeTrialMode_apply, mul_pow]
      exact mul_le_mul_of_nonneg_right htanh (sq_nonneg _)
  have hint_sub : Integrable (fun X ↦ 1 / 2 * dimlessZeroMode eps X ^ 2 - f X) :=
    (hg_int.const_mul (1 / 2)).sub hf_int
  have hint_le := integral_mono hint_sub hψ_int hpt
  rw [integral_sub (hg_int.const_mul (1 / 2)) hf_int, integral_const_mul,
    integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le
      (by norm_num), smul_eq_mul,
    show (3 - -3 : ℝ) * 42 = 252 by norm_num] at hint_le
  have h32 : 252 ≤ 1 / (4 * eps ^ 2) := by
    have h1 : eps ^ 2 < (1 / 32) ^ 2 := pow_lt_pow_left₀ helt heps.le two_ne_zero
    rw [le_div_iff₀ (by positivity)]; nlinarith
  exact ⟨hψ_int, by
    linarith [show (1 : ℝ) / (4 * eps ^ 2) = 1 / 2 * (1 / eps ^ 2) - 1 / (4 * eps ^ 2) by ring]⟩

/-- Rayleigh quotient upper bound `∫ (A ψ)² / ∫ ψ² ≤ C ε²` for `relativeTrialMode` (`C = 32`,
`eps0 = 1 / 32`, `eq:relative-mode-overlap`). -/
theorem relativeTrialMode_rayleigh_bound :
    ∃ C > 0, ∃ eps0 > 0, ∀ eps ∈ Ioo 0 eps0,
      (∫ X, susyA_dimless eps (relativeTrialMode eps) X ^ 2) /
        (∫ X, relativeTrialMode eps X ^ 2) ≤ C * eps ^ 2 := by
  refine ⟨32, by norm_num, 1 / 32, by norm_num, fun eps ⟨heps, helt⟩ ↦ ?_⟩
  have hnum := (integrable_susyA_trial_sq (by rw [abs_of_pos heps]; linarith)).2
  have hden := (integrable_trial_sq_and_lower heps helt).2
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
  calc ∫ X, susyA_dimless eps (relativeTrialMode eps) X ^ 2 ≤ 8 := hnum
    _ = 32 * eps ^ 2 * (1 / (4 * eps ^ 2)) := by field_simp [heps.ne']; ring
    _ ≤ 32 * eps ^ 2 * ∫ X, relativeTrialMode eps X ^ 2 :=
      mul_le_mul_of_nonneg_left hden (by positivity)

private lemma picone_susy_Ioo {eps lam b : ℝ} (_heps : 0 < eps) (hb : 0 < b) {φ y y' : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hy_sl : ODE.IsCaratheodorySLSolOn (hessianPotential eps) lam 0 b y y')
    (hy_ne : ∀ X ∈ Ioo 0 b, y X ≠ 0) (hφ0 : φ 0 = 0) (hy0 : y 0 = 0) (hy'0 : y' 0 ≠ 0) :
    (∀ R ∈ Ioo 0 b,
      φ R ^ 2 * (y' R / y R - deriv (dimlessZeroMode eps) R / dimlessZeroMode eps R) ≤
        ∫ X in (0 : ℝ)..R, (susyA_dimless eps φ X ^ 2 - lam * φ X ^ 2)) ∧
    (φ b = 0 → y b = 0 → y' b ≠ 0 →
      lam * ∫ X in (0 : ℝ)..b, φ X ^ 2 ≤ ∫ X in (0 : ℝ)..b, susyA_dimless eps φ X ^ 2) := by
  let g₀ := dimlessZeroMode eps
  let P : ℝ → ℝ := fun X ↦ φ X ^ 2 * (y' X / y X - deriv g₀ X / g₀ X)
  let G : ℝ → ℝ := fun X ↦ susyA_dimless eps φ X ^ 2 - lam * φ X ^ 2
  have hq : Continuous (hessianPotential eps) := (contDiff_hessianPotential eps).continuous
  have hg₀_cd : ContDiff ℝ 2 g₀ := (contDiff_dimlessZeroMode eps).of_le (by simp)
  have hG_c : Continuous G := by
    have hA_c : Continuous (susyA_dimless eps φ) := by
      rw [show susyA_dimless eps φ = fun X ↦ deriv φ X - (deriv g₀ X / g₀ X) * φ X from
        funext (susyA_dimless_apply eps φ)]
      exact ((contDiff_succ_iff_deriv (n := 1)).mp hφ).2.2.continuous.sub
        ((((((contDiff_succ_iff_deriv (n := 1)).mp hg₀_cd).2.2.continuous).div
          hg₀_cd.continuous (dimlessZeroMode_ne_zero eps)).mul hφ.continuous))
    exact (hA_c.pow 2).sub (continuous_const.mul (hφ.continuous.pow 2))
  have hP_d : ∀ X ∈ Ioo 0 b, HasDerivAt P
      (G X - (deriv φ X - (y' X / y X) * φ X) ^ 2) X := fun X hX ↦ by
    have hm := Icc_mem_nhds hX.1 hX.2
    have hy1 := (hy_sl.hasDerivWithinAt_left (Ioo_subset_Icc_self hX)).hasDerivAt hm
    have hy2 := (hy_sl.hasDerivWithinAt_right_of_continuousOn hq.continuousOn
      (Ioo_subset_Icc_self hX)).hasDerivAt hm
    have hg1 := (hg₀_cd.differentiable (by norm_num) X).hasDerivAt
    have hg2 := (hg₀_cd.differentiable_deriv_two X).hasDerivAt
    have hφ1 := (hφ.differentiable (by norm_num) X).hasDerivAt
    have hge := dimlessFluctOp_dimlessZeroMode_eq_zero eps X; rw [dimlessFluctOp_apply] at hge
    have hy_neX := hy_ne X hX; have hg_neX := dimlessZeroMode_ne_zero eps X
    have hq1 : HasDerivAt (fun t ↦ y' t / y t)
        (hessianPotential eps X - lam - (y' X / y X) ^ 2) X := by
      refine (hy2.fun_div hy1 hy_neX).congr_deriv ?_; field_simp [hy_neX]
    have hq2 : HasDerivAt (fun t ↦ deriv g₀ t / g₀ t)
        (hessianPotential eps X - (deriv g₀ X / g₀ X) ^ 2) X := by
      refine (hg2.fun_div hg1 hg_neX).congr_deriv ?_
      have hd2 : deriv (deriv g₀) X = hessianPotential eps X * g₀ X := by linarith
      dsimp only [g₀] at hd2 ⊢; rw [hd2]; field_simp [hg_neX]
    refine ((hφ1.fun_pow 2).fun_mul (hq1.sub hq2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, G, susyA_dimless_apply]
    dsimp only [g₀]; field_simp [hy_neX, hg_neX]; ring
  have hlim_end : ∀ c ∈ Icc 0 b, ∀ f : Filter ℝ, f ≤ 𝓝[Icc 0 b \ {c}] c →
      φ c = 0 → y c = 0 → y' c ≠ 0 → Tendsto P f (𝓝 0) := fun c hc f hf hφc hyc hy'c ↦ by
    have hφ_sl : Tendsto (slope φ c) f (𝓝 (deriv φ c)) :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp
        ((hφ.differentiable (by norm_num) c).hasDerivAt.hasDerivWithinAt
          (s := Icc 0 b))).mono_left hf)
    have hy_sl' : Tendsto (slope y c) f (𝓝 (y' c)) :=
      ((hasDerivWithinAt_iff_tendsto_slope.mp
        (hy_sl.hasDerivWithinAt_left hc)).mono_left hf)
    have hφ_lim : Tendsto φ f (𝓝 0) :=
      hφc ▸ ((hφ.continuous.continuousAt.tendsto).mono_left (hf.trans nhdsWithin_le_nhds))
    have hy'_lim : Tendsto y' f (𝓝 (y' c)) :=
      (hy_sl.continuousOn_right c hc).tendsto.mono_left (hf.trans (nhdsWithin_mono _ sdiff_subset))
    have hdiv : Tendsto (fun t ↦ slope φ c t / slope y c t) f (𝓝 (deriv φ c / y' c)) :=
      hφ_sl.div hy_sl' hy'c
    have hterm1 : Tendsto (fun t ↦ φ t * (φ t / y t) * y' t) f (𝓝 0) := by
      have h0 : Tendsto (fun t ↦ φ t * (slope φ c t / slope y c t) * y' t) f (𝓝 0) := by
        simpa using (hφ_lim.mul hdiv).mul hy'_lim
      refine h0.congr' ?_
      filter_upwards [hf self_mem_nhdsWithin] with t ht
      rw [slope_def_field, slope_def_field, hφc, hyc, sub_zero, sub_zero,
        div_div_div_cancel_right₀ (sub_ne_zero.mpr ht.2)]
    have hg_c : Continuous (fun t ↦ deriv g₀ t / g₀ t) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hg₀_cd).2.2.continuous.div hg₀_cd.continuous
        (dimlessZeroMode_ne_zero eps)
    have hterm2 : Tendsto (fun t ↦ φ t ^ 2 * (deriv g₀ t / g₀ t)) f (𝓝 0) := by
      simpa using (hφ_lim.pow 2).mul (hg_c.continuousAt.tendsto.mono_left
        (hf.trans nhdsWithin_le_nhds))
    simpa only [sub_zero] using (hterm1.sub hterm2).congr fun t ↦ by dsimp only [P]; ring
  have hle_Ioc : ∀ a c, 0 < a → a ≤ c → c < b → P c - P a ≤ ∫ X in a..c, G X :=
    fun a c ha hac hcb ↦ by
      have hP_c : ContinuousOn P (Icc a c) :=
        fun X hX ↦ (hP_d X ⟨ha.trans_le hX.1, hX.2.trans_lt hcb⟩).continuousAt.continuousWithinAt
      have hsub_c : ContinuousOn (fun X ↦ G X - (deriv φ X - y' X / y X * φ X) ^ 2) (Icc a c) :=
        hG_c.continuousOn.sub ((ContinuousOn.sub ((contDiff_succ_iff_deriv (n := 1)).mp
          hφ).2.2.continuous.continuousOn (((hy_sl.continuousOn_right.mono
            (Icc_subset_Icc ha.le hcb.le)).div (hy_sl.continuousOn_left.mono
              (Icc_subset_Icc ha.le hcb.le)) fun X hX ↦ hy_ne X ⟨ha.trans_le hX.1,
                hX.2.trans_lt hcb⟩).mul hφ.continuous.continuousOn)).pow 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hP_c
        (fun X hX ↦ hP_d X ⟨ha.trans hX.1, hX.2.trans hcb⟩) (hsub_c.intervalIntegrable_of_Icc hac)
      rw [← hftc]; exact intervalIntegral.integral_mono_on hac
        (hsub_c.intervalIntegrable_of_Icc hac) (hG_c.intervalIntegrable a c)
        fun X _ ↦ sub_le_self _ (sq_nonneg _)
  have hleft : ∀ R ∈ Ioo 0 b, P R ≤ ∫ X in (0 : ℝ)..R, G X := fun R hR ↦ by
    have hP0 : Tendsto P (𝓝[>] 0) (𝓝 0) := hlim_end 0 (left_mem_Icc.mpr hb.le) (𝓝[>] 0)
      (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hb)
        fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩)) hφ0 hy0 hy'0
    have hI0 : Tendsto (fun a ↦ ∫ X in a..R, G X) (𝓝[>] 0) (𝓝 (∫ X in (0 : ℝ)..R, G X)) :=
      (intervalIntegral.integral_hasDerivAt_left (hG_c.intervalIntegrable 0 R)
        (hG_c.stronglyMeasurableAtFilter volume (𝓝 0)) hG_c.continuousAt).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds
    have hsub := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hP0) hI0
      (eventually_of_mem (Ioo_mem_nhdsGT hR.1) fun a ha ↦ hle_Ioc a R ha.1 ha.2.le hR.2)
    simpa only [sub_zero] using hsub
  refine ⟨hleft, fun hφb hyb hy'b ↦ ?_⟩
  have hPb : Tendsto P (𝓝[<] b) (𝓝 0) := hlim_end b (right_mem_Icc.mpr hb.le) (𝓝[<] b)
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hb)
      fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ht.2.ne⟩)) hφb hyb hy'b
  have hIb : Tendsto (fun R ↦ ∫ X in (0 : ℝ)..R, G X) (𝓝[<] b) (𝓝 (∫ X in (0 : ℝ)..b, G X)) :=
    (intervalIntegral.integral_hasDerivAt_right (hG_c.intervalIntegrable 0 b)
      (hG_c.stronglyMeasurableAtFilter volume (𝓝 b)) hG_c.continuousAt).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds
  have h0_le : 0 ≤ ∫ X in (0 : ℝ)..b, G X := le_of_tendsto_of_tendsto hPb hIb
    (eventually_of_mem (Ioo_mem_nhdsLT hb) fun R hR ↦ hleft R hR)
  have hsplit : ∫ X in (0 : ℝ)..b, G X =
      (∫ X in (0 : ℝ)..b, susyA_dimless eps φ X ^ 2) - lam * ∫ X in (0 : ℝ)..b, φ X ^ 2 := by
    have hA2 : Continuous (fun X ↦ susyA_dimless eps φ X ^ 2) :=
      (hG_c.add (continuous_const.mul (hφ.continuous.pow 2))).congr fun X ↦ by dsimp [G]; ring
    rw [show (∫ X in (0 : ℝ)..b, G X) = ∫ X in (0 : ℝ)..b,
        (susyA_dimless eps φ X ^ 2 - lam * φ X ^ 2) from rfl,
      intervalIntegral.integral_sub (f := fun X ↦ susyA_dimless eps φ X ^ 2)
        (g := fun X ↦ lam * φ X ^ 2) (hA2.intervalIntegrable 0 b)
        ((continuous_const.mul (hφ.continuous.pow 2)).intervalIntegrable 0 b)]
    simp only [intervalIntegral.integral_const_mul]
  linarith

/-- Upper bound `ω_rel / m ≤ √C ε` (`C = 32`) on ANY odd bound state `O_σ` (`0 < σ < 1`)
positive on `(0, ∞)` (`eq:relative-mode-overlap`). -/
theorem oddGroundState_freq_le_mul_eps :
    ∃ C > 0, ∃ eps0 > 0, ∀ eps ∈ Ioo 0 eps0, ∀ σ ∈ Ioo 0 1,
      (∀ X > 0, 0 < oddBoundMode 1 (1 / Real.sqrt 2) eps σ X) →
      1 - σ ^ 2 ≤ C * eps ^ 2 ∧ Real.sqrt (1 - σ ^ 2) ≤ Real.sqrt C * eps := by
  obtain ⟨C, hC, eps0, heps0, hray⟩ := relativeTrialMode_rayleigh_bound
  refine ⟨C, hC, min eps0 (1 / 32), lt_min heps0 (by norm_num),
    fun eps ⟨heps, helt⟩ σ hσ hy_pos ↦ ?_⟩
  have heps0_lt : eps < eps0 := helt.trans_le (min_le_left _ _)
  have heps32 : eps < 1 / 32 := helt.trans_le (min_le_right _ _)
  let y := oddBoundMode 1 (1 / Real.sqrt 2) eps σ; let ψ := relativeTrialMode eps
  let g₀ := dimlessZeroMode eps
  have hlog_ge : ∀ X > 0, 0 ≤ deriv y X + σ * y X := fun X hX ↦ by
    by_contra! hneg
    let h : ℝ → ℝ := fun t ↦ Real.exp (-σ * t) * (deriv y t + σ * y t)
    let f : ℝ → ℝ := fun t ↦ Real.exp (σ * t) * y t
    have hf_d : ∀ t, HasDerivAt f (Real.exp (2 * σ * t) * h t) t := fun t ↦
      (((((hasDerivAt_id' t).const_mul σ).exp).fun_mul
        ((oddMode_cd heps σ).differentiable (by norm_num) t).hasDerivAt).congr_deriv (by
          dsimp only [h]
          have hexp : Real.exp (2 * σ * t) * Real.exp (-σ * t) = Real.exp (σ * t) := by
            rw [← Real.exp_add]; congr 1; ring
          linear_combination -(deriv y t + σ * y t) * hexp))
    have hh_d : ∀ t, HasDerivAt h (-Real.exp (-σ * t) * localizedWell eps t * y t) t := fun t ↦ by
      have hy1 := ((oddMode_cd heps σ).differentiable (by norm_num) t).hasDerivAt
      have hy2 := ((oddMode_cd heps σ).differentiable_deriv_two t).hasDerivAt
      refine (((((hasDerivAt_id' t).const_mul (-σ)).exp).fun_mul
        (hy2.add (hy1.const_mul σ))).congr_deriv ?_)
      have hode := oddMode_ode heps σ t; rw [hessianPotential_def] at hode
      dsimp only [y]; rw [show deriv (deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps σ)) t =
        (σ ^ 2 - localizedWell eps t) * oddBoundMode 1 (1 / Real.sqrt 2) eps σ t by linarith]
      simp only [Pi.add_apply]; ring
    have hh_c : Continuous h := (Real.continuous_exp.comp (by fun_prop)).mul
      (((contDiff_succ_iff_deriv (n := 1)).mp (oddMode_cd heps σ)).2.2.continuous.add
        (continuous_const.mul (oddMode_cd heps σ).continuous))
    have hanti : AntitoneOn h (Ici X) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici X)
      hh_c.continuousOn (fun t _ ↦ (hh_d t).hasDerivWithinAt)
      fun t ht ↦ by
        have ht0 : 0 < t := hX.trans (by rw [interior_Ici] at ht; exact ht)
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Real.exp_pos _).le) (localizedWell_nonneg eps t)) (hy_pos t ht0).le
    have hhX_pos : 0 < -h X := neg_pos.mpr (mul_neg_of_pos_of_neg (Real.exp_pos _) hneg)
    let T := X + (Real.exp (σ * X) * y X + 1) / (-h X)
    have hXT : X < T := by
      have : 0 < Real.exp (σ * X) * y X + 1 := by
        linarith [mul_pos (Real.exp_pos (σ * X)) (hy_pos X hX)]
      dsimp only [T]; linarith [div_pos this hhX_pos]
    obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope f (fun t ↦ Real.exp (2 * σ * t) * h t) hXT
      (Continuous.mul (by fun_prop) (oddMode_cd heps σ).continuous).continuousOn
      fun t _ ↦ hf_d t
    have h1 : Real.exp (2 * σ * c) * h c ≤ Real.exp (2 * σ * c) * h X :=
      mul_le_mul_of_nonneg_left (hanti le_rfl hc.1.le hc.1.le) (Real.exp_pos _).le
    have h2 : 1 ≤ Real.exp (2 * σ * c) :=
      Real.one_le_exp (by nlinarith [hσ.1, hX, hc.1.le])
    have hfc : Real.exp (2 * σ * c) * h c ≤ h X := h1.trans (by nlinarith [hhX_pos])
    have hfT : f T ≤ f X + h X * (T - X) := by
      rw [eq_div_iff (by linarith : T - X ≠ 0)] at hce; nlinarith
    have hfT_eq : f X + h X * (T - X) = -1 := by
      have hhX_ne : h X ≠ 0 := by linarith
      dsimp only [T, f]; field_simp [hhX_ne]; ring
    linarith [mul_pos (Real.exp_pos (σ * T)) (hy_pos T (hX.trans hXT))]
  have hP_bd : ∀ R > 0, (1 - σ ^ 2) * ∫ X in (0 : ℝ)..R, ψ X ^ 2 ≤
      (∫ X in (0 : ℝ)..R, susyA_dimless eps ψ X ^ 2) + 2 * ψ R ^ 2 := fun R hR ↦ by
    have hp := (picone_susy_Ioo (b := R + 1) heps (by linarith)
      ((contDiff_relativeTrialMode eps).of_le (by simp))
      (isCaratheodorySLSolOn_of_contDiff (by linarith) (oddMode_cd heps σ) (oddMode_ode heps σ))
      (fun X hX ↦ (hy_pos X hX.1).ne') (relativeTrialMode_zero eps)
      (oddBoundMode_zero 1 _ eps σ) (by
        rw [deriv_oddBoundMode_zero zero_lt_one (by positivity)]; exact one_ne_zero)).1
      R ⟨hR, by linarith⟩
    have hlog_R : -2 ≤ deriv y R / y R - deriv g₀ R / g₀ R := by
      have h1 : -σ ≤ deriv y R / y R := by
        rw [le_div_iff₀ (hy_pos R hR)]; linarith [hlog_ge R hR]
      have h2 := (abs_le.mp (dimlessZeroMode_logDeriv_bounded eps R)).2
      linarith [hσ.2]
    have hP_ge : -2 * ψ R ^ 2 ≤ ψ R ^ 2 * (deriv y R / y R - deriv g₀ R / g₀ R) :=
      calc -2 * ψ R ^ 2 = ψ R ^ 2 * (-2) := by ring
        _ ≤ ψ R ^ 2 * (deriv y R / y R - deriv g₀ R / g₀ R) :=
          mul_le_mul_of_nonneg_left hlog_R (sq_nonneg (ψ R))
    have hsub : ∫ X in (0 : ℝ)..R, (susyA_dimless eps ψ X ^ 2 - (1 - σ ^ 2) * ψ X ^ 2) =
        (∫ X in (0 : ℝ)..R, susyA_dimless eps ψ X ^ 2) -
          (1 - σ ^ 2) * ∫ X in (0 : ℝ)..R, ψ X ^ 2 := by
      have hc1 : Continuous (susyA_dimless eps ψ) := by
        rw [show susyA_dimless eps ψ = fun X ↦ dimlessZeroMode eps X / (2 * Real.cosh (X / 2) ^ 2)
          from funext (susyA_dimless_relativeTrialMode eps)]
        exact (contDiff_dimlessZeroMode eps).continuous.div (by fun_prop) fun _ ↦ by positivity
      have hc2 : Continuous (fun X ↦ (1 - σ ^ 2) * ψ X ^ 2) :=
        continuous_const.mul ((contDiff_relativeTrialMode eps).continuous.pow 2)
      rw [intervalIntegral.integral_sub (f := fun X ↦ susyA_dimless eps ψ X ^ 2)
        (g := fun X ↦ (1 - σ ^ 2) * ψ X ^ 2) ((hc1.pow 2).intervalIntegrable 0 R)
        (hc2.intervalIntegrable 0 R)]
      simp only [intervalIntegral.integral_const_mul]
    linarith
  obtain ⟨hA_int, _⟩ := integrable_susyA_trial_sq (by rw [abs_of_pos heps]; linarith)
  obtain ⟨hψ_int, hψ_lo⟩ := integrable_trial_sq_and_lower heps heps32
  have hψ_lim : Tendsto (fun R : ℝ ↦ 2 * ψ R ^ 2) atTop (𝓝 0) := by
    let C₀ := 4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3
    have hexp : Tendsto (fun R : ℝ ↦ 2 * (C₀ * Real.exp (-R)) ^ 2) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul C₀ |>.pow
        2).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (sq_nonneg _))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_) hexp
    have h1 : |ψ R| ≤ g₀ R := by
      rw [show ψ R = Real.tanh (R / 2) * g₀ R from relativeTrialMode_apply eps R, abs_mul,
        abs_of_pos (dimlessZeroMode_pos eps R)]
      exact mul_le_of_le_one_left (dimlessZeroMode_pos _ _).le (abs_le.mpr
        ⟨(Real.neg_one_lt_tanh (R / 2)).le, (Real.tanh_lt_one (R / 2)).le⟩)
    have h2 := dimlessZeroMode_le_exp heps.ne' R; rw [abs_of_nonneg hR] at h2
    rw [← sq_abs (ψ R)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2) zero_le_two
  have hA_even : ∀ X, susyA_dimless eps ψ (-X) ^ 2 = susyA_dimless eps ψ X ^ 2 := fun X ↦ by
    rw [susyA_dimless_relativeTrialMode, susyA_dimless_relativeTrialMode, dimlessZeroMode_neg,
      neg_div, Real.cosh_neg]
  have hψ_even : ∀ X, ψ (-X) ^ 2 = ψ X ^ 2 := fun X ↦ by
    rw [show ψ (-X) = -ψ X from relativeTrialMode_neg eps X, neg_sq]
  have hA_eq := (integral_even_Ioi hA_int.integrableOn hA_even).2
  have hψ_eq := (integral_even_Ioi hψ_int.integrableOn hψ_even).2
  have hL := (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    hψ_int.integrableOn tendsto_id).const_mul (1 - σ ^ 2)
  have hR := (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    hA_int.integrableOn tendsto_id).add hψ_lim
  rw [add_zero] at hR
  have hineq := le_of_tendsto_of_tendsto hL hR (eventually_gt_atTop (0 : ℝ) |>.mono hP_bd)
  have hineq2 : (1 - σ ^ 2) * ∫ X, ψ X ^ 2 ≤ ∫ X, susyA_dimless eps ψ X ^ 2 := by
    rw [hA_eq, hψ_eq]; linarith
  have hψ_pos : 0 < ∫ X, ψ X ^ 2 := lt_of_lt_of_le (by positivity) hψ_lo
  have hbd : 1 - σ ^ 2 ≤ C * eps ^ 2 := by
    have hr := hray eps ⟨heps, heps0_lt⟩
    rw [div_le_iff₀ hψ_pos] at hr; nlinarith [hineq2, hr]
  refine ⟨hbd, (Real.sqrt_le_sqrt hbd).trans_eq ?_⟩
  rw [Real.sqrt_mul hC.le, Real.sqrt_sq heps.le]

private lemma slDirichletEigenfun_pos_Ioo {q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hq : IntegrableOn q (Icc a b)) {x : ℝ} (hx : x ∈ Ioo a b) :
    0 < ODE.slDirichletEigenfun q a b 1 x := by
  rw [ODE.slDirichletEigenfun_def,
    ODE.slFundamentalS_eq_mul_sin_slPruferPhase hab.le hq (Ioo_subset_Icc_self hx)]
  have h1 := ODE.slPruferPhase_pos_of_mem_Ioc (lam := ODE.slDirichletEigenvalue q a b 1)
    hq ⟨hx.1, hx.2.le⟩
  have h2 := ODE.slPruferPhase_lt_of_eq_nat_mul_pi (k := 1) hq (right_mem_Icc.mpr hab.le)
    (by simpa using ODE.slPruferPhase_slDirichletEigenvalue_terminal hab hq le_rfl) ⟨hx.1.le, hx.2⟩
  exact div_pos (mul_pos (ODE.slPruferAmp_pos _ _ _ _ _)
    (Real.sin_pos_of_pos_of_lt_pi h1 (by simpa using h2))) (ODE.slDirichletNorm_pos hab hq)

private lemma slDirichletEigenfunDeriv_right_neg {q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hq : IntegrableOn q (Icc a b)) : ODE.slDirichletEigenfunDeriv q a b 1 b < 0 := by
  rw [ODE.slDirichletEigenfunDeriv_def,
    ODE.slFundamentalSDeriv_eq_mul_cos_slPruferPhase hab.le hq (right_mem_Icc.mpr hab.le),
    ODE.slPruferPhase_slDirichletEigenvalue_terminal hab hq le_rfl, Nat.cast_one, one_mul,
    Real.cos_pi, mul_neg_one]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (ODE.slPruferAmp_pos _ _ _ _ _))
    (ODE.slDirichletNorm_pos hab hq)

private lemma deriv_dimlessZeroMode_zero (eps : ℝ) : deriv (dimlessZeroMode eps) 0 = 0 := by
  have h := deriv_comp_mul_left (-1 : ℝ) (dimlessZeroMode eps) 0
  rw [show (fun t ↦ dimlessZeroMode eps ((-1 : ℝ) * t)) = dimlessZeroMode eps from
    funext fun t ↦ by simp only [neg_one_mul, dimlessZeroMode_neg], mul_zero, neg_smul,
    one_smul] at h
  linarith

private lemma slDirichletEigenvalue_one_pos {eps L : ℝ} (hL : 0 < L) :
    0 < ODE.slDirichletEigenvalue (hessianPotential eps) 0 L 1 := by
  let q := hessianPotential eps; let lam := ODE.slDirichletEigenvalue q 0 L 1
  have hq := integrableOn_hessianPotential eps 0 L
  let y := ODE.slDirichletEigenfun q 0 L 1; let y' := ODE.slDirichletEigenfunDeriv q 0 L 1
  let g₀ := dimlessZeroMode eps
  have hg₀_cd : ContDiff ℝ 2 g₀ := (contDiff_dimlessZeroMode eps).of_le (by simp)
  have hg₀_sl : ODE.IsCaratheodorySLSolOn q 0 0 L g₀ (deriv g₀) :=
    isCaratheodorySLSolOn_of_contDiff hL hg₀_cd fun x ↦ by
      have h := dimlessFluctOp_dimlessZeroMode_eq_zero eps x
      rw [dimlessFluctOp_apply] at h; linarith
  have hgr := ODE.green_lagrange_wronskian hg₀_sl
    (ODE.isCaratheodorySLSolOn_slDirichletEigenfun (m := 1) hL hq) (left_mem_Icc.mpr hL.le)
    (right_mem_Icc.mpr hL.le) hL.le
  rw [show g₀ 0 = 1 from dimlessZeroMode_zero eps,
    show deriv g₀ 0 = 0 from deriv_dimlessZeroMode_zero eps,
    ODE.slDirichletEigenfun_left, ODE.slDirichletEigenfun_right hL hq le_rfl,
    one_mul, zero_mul, sub_zero, mul_zero, sub_zero] at hgr
  have hlhs : g₀ L * y' L - y' 0 < 0 := by
    have h1 := mul_neg_of_pos_of_neg (dimlessZeroMode_pos eps L)
      (slDirichletEigenfunDeriv_right_neg hL hq)
    have h2 := ODE.slDirichletEigenfunDeriv_left_pos (m := 1) hL hq
    change _ < y' 0 at h2; linarith
  by_contra! hle
  have hrhs : 0 ≤ ∫ t in (0 : ℝ)..L, ((q t - q t) - (lam - 0)) * g₀ t * y t := by
    refine intervalIntegral.integral_nonneg hL.le fun t ht ↦ ?_
    have hy_nn : 0 ≤ y t := by
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · rw [show y 0 = 0 from ODE.slDirichletEigenfun_left q 0 L 1]
      · rcases eq_or_lt_of_le ht.2 with htL | h1
        · rw [htL, show y L = 0 from ODE.slDirichletEigenfun_right hL hq le_rfl]
        · exact (slDirichletEigenfun_pos_Ioo hL hq ⟨h0, h1⟩).le
    rw [sub_self, zero_sub, sub_zero]
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hle) (dimlessZeroMode_pos eps t).le) hy_nn
  linarith

private lemma slDirichletEigenvalue_one_strictAnti {eps : ℝ} :
    StrictAntiOn (fun L ↦ ODE.slDirichletEigenvalue (hessianPotential eps) 0 L 1) (Ioi 0) := by
  intro L₁ hL₁ L₂ hL₂ h12; change 0 < L₁ at hL₁; change 0 < L₂ at hL₂
  let q := hessianPotential eps; let lam₁ := ODE.slDirichletEigenvalue q 0 L₁ 1
  rw [← ODE.nat_mul_pi_lt_slPruferPhase_terminal_iff_slDirichletEigenvalue_lt hL₂
    (integrableOn_hessianPotential eps 0 L₂) le_rfl]
  have heq := (ODE.slPruferPhase_and_amp_eq_of_le (q := q) (lam := lam₁) hL₁.le h12.le
    (integrableOn_hessianPotential eps 0 L₂)).1 ⟨hL₁.le, le_rfl⟩
  have hterm : ODE.slPruferPhase q lam₁ 0 L₂ L₁ = ((1 : ℕ) : ℝ) * Real.pi := by
    rw [← heq]; exact ODE.slPruferPhase_slDirichletEigenvalue_terminal hL₁
      (integrableOn_hessianPotential eps 0 L₁) le_rfl
  simpa using ODE.slPruferPhase_gt_of_eq_nat_mul_pi (integrableOn_hessianPotential eps 0 L₂)
    ⟨hL₁.le, h12.le⟩ hterm ⟨h12, le_rfl⟩

private lemma slDirichletEigenvalue_one_rayleigh_le {eps L : ℝ} (heps : 0 < eps)
    (_heps32 : eps < 1 / 32) (hL : 1 ≤ L) :
    ODE.slDirichletEigenvalue (hessianPotential eps) 0 L 1 *
        (1 / 2 * (∫ X in (0 : ℝ)..L, relativeTrialMode eps X ^ 2) -
          L * relativeTrialMode eps L ^ 2) ≤
      3 / 2 * (∫ X in (0 : ℝ)..L, susyA_dimless eps (relativeTrialMode eps) X ^ 2) +
        27 * L * relativeTrialMode eps L ^ 2 := by
  let ψ := relativeTrialMode eps; let q := hessianPotential eps; have hL_pos : 0 < L := by linarith
  have hq := integrableOn_hessianPotential eps 0 L; let φ : ℝ → ℝ := fun X ↦ ψ X - (X / L) * ψ L
  have hφ_cd : ContDiff ℝ 2 φ := ((contDiff_relativeTrialMode eps).of_le (by simp)).sub
    ((contDiff_id.div_const L).mul contDiff_const)
  have hφ_pic := (picone_susy_Ioo (b := L) heps hL_pos hφ_cd
    (ODE.isCaratheodorySLSolOn_slDirichletEigenfun (m := 1) hL_pos hq)
    (fun X hX ↦ (slDirichletEigenfun_pos_Ioo hL_pos hq hX).ne')
    (by dsimp [φ, ψ]; rw [relativeTrialMode_zero]; ring) (ODE.slDirichletEigenfun_left q 0 L 1)
    (ODE.slDirichletEigenfunDeriv_left_pos (m := 1) hL_pos hq).ne').2
    (by dsimp [φ]; rw [div_self hL_pos.ne', one_mul, sub_self])
    (ODE.slDirichletEigenfun_right hL_pos hq le_rfl)
    (slDirichletEigenfunDeriv_right_neg hL_pos hq).ne
  have hA_eq : ∀ X, susyA_dimless eps φ X = susyA_dimless eps ψ X -
      (ψ L / L) * (1 - X * deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) := fun X ↦ by
    have hψ_d := ((contDiff_relativeTrialMode eps).differentiable (by simp) X).hasDerivAt
    have hlin_d : HasDerivAt (fun t : ℝ ↦ (t / L) * ψ L) (ψ L / L) X :=
      (((hasDerivAt_id' X).div_const L).mul_const (ψ L)).congr_deriv (by ring)
    have hφ_d : deriv φ X = deriv ψ X - ψ L / L := (hψ_d.sub hlin_d).deriv
    simp only [susyA_dimless_apply, hφ_d, φ]; ring
  have hAφ_c : Continuous (susyA_dimless eps φ) := by
    have hg₀_cd : ContDiff ℝ 2 (dimlessZeroMode eps) :=
      (contDiff_dimlessZeroMode eps).of_le (by simp)
    rw [show susyA_dimless eps φ = fun X ↦ deriv φ X -
        (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X) * φ X from
      funext (susyA_dimless_apply eps φ)]
    exact ((contDiff_succ_iff_deriv (n := 1)).mp hφ_cd).2.2.continuous.sub
      (((((contDiff_succ_iff_deriv (n := 1)).mp hg₀_cd).2.2.continuous).div
        hg₀_cd.continuous (dimlessZeroMode_ne_zero eps)).mul hφ_cd.continuous)
  have hA_c : Continuous (susyA_dimless eps (relativeTrialMode eps)) := by
    rw [show susyA_dimless eps (relativeTrialMode eps) =
        fun X ↦ dimlessZeroMode eps X / (2 * Real.cosh (X / 2) ^ 2) from
      funext (susyA_dimless_relativeTrialMode eps)]
    exact (contDiff_dimlessZeroMode eps).continuous.div (by fun_prop) fun _ ↦ by positivity
  have hrhs_le : ∫ X in (0 : ℝ)..L, susyA_dimless eps φ X ^ 2 ≤
      3 / 2 * (∫ X in (0 : ℝ)..L, susyA_dimless eps ψ X ^ 2) + 27 * L * ψ L ^ 2 := by
    have hpt : ∀ X ∈ Icc (0 : ℝ) L, susyA_dimless eps φ X ^ 2 ≤
        3 / 2 * susyA_dimless eps ψ X ^ 2 + 27 * ψ L ^ 2 := fun X hX ↦ by
      rw [hA_eq]
      let b := (ψ L / L) * (1 - X * deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X)
      have hb_abs : |b| ≤ 3 * |ψ L| := by
        dsimp only [b]; rw [abs_mul, abs_div, abs_of_pos hL_pos]
        have h1 : |1 - X * deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X| ≤ 3 * L := by
          have hm : |X * (deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X)| ≤ L * 1 := by
            rw [abs_mul, abs_of_nonneg hX.1]
            exact mul_le_mul hX.2 (dimlessZeroMode_logDeriv_bounded eps X) (abs_nonneg _) hL_pos.le
          rw [mul_div_assoc]; rw [abs_le] at hm ⊢; constructor <;> linarith
        calc |ψ L| / L * |1 - X * deriv (dimlessZeroMode eps) X / dimlessZeroMode eps X|
            ≤ |ψ L| / L * (3 * L) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 3 * |ψ L| := by field_simp [hL_pos.ne']
      have hb2 : b ^ 2 ≤ 9 * ψ L ^ 2 := by
        rw [← sq_abs b, ← sq_abs (ψ L)]; nlinarith [abs_nonneg b, abs_nonneg (ψ L)]
      nlinarith [sq_nonneg (susyA_dimless eps ψ X + 2 * b)]
    have hm := intervalIntegral.integral_mono_on (μ := volume) hL_pos.le
      ((hAφ_c.pow 2).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun X ↦ 3 / 2 * susyA_dimless eps ψ X ^ 2 +
        27 * ψ L ^ 2).intervalIntegrable 0 L) hpt
    rw [intervalIntegral.integral_add (μ := volume)
        ((by fun_prop : Continuous fun X ↦ 3 / 2 * susyA_dimless eps ψ X ^ 2).intervalIntegrable
          0 L) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hm
    dsimp only [Pi.pow_apply] at hm
    linarith [show (27 * ψ L ^ 2) * L = 27 * L * ψ L ^ 2 by ring]
  have hlhs_le : 1 / 2 * (∫ X in (0 : ℝ)..L, ψ X ^ 2) - L * ψ L ^ 2 ≤
      ∫ X in (0 : ℝ)..L, φ X ^ 2 := by
    have hpt : ∀ X ∈ Icc (0 : ℝ) L, 1 / 2 * ψ X ^ 2 - ψ L ^ 2 ≤ φ X ^ 2 := fun X hX ↦ by
      dsimp only [φ]
      have hsq : ((X / L) * ψ L) ^ 2 ≤ ψ L ^ 2 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (div_nonneg hX.1 hL_pos.le) ((div_le_one hL_pos).mpr hX.2))
      nlinarith [sq_nonneg (ψ X - 2 * ((X / L) * ψ L))]
    have hψ2_c : Continuous (fun X ↦ ψ X ^ 2) := (contDiff_relativeTrialMode eps).continuous.pow 2
    have hm := intervalIntegral.integral_mono_on (μ := volume) hL_pos.le
      (f := fun X ↦ 1 / 2 * ψ X ^ 2 - ψ L ^ 2) (g := fun X ↦ φ X ^ 2)
      (((hψ2_c.const_mul (1 / 2)).sub continuous_const).intervalIntegrable 0 L)
      ((hφ_cd.continuous.pow 2).intervalIntegrable 0 L) hpt
    rw [intervalIntegral.integral_sub (μ := volume) (f := fun X ↦ 1 / 2 * ψ X ^ 2)
        (g := fun _ ↦ ψ L ^ 2) ((hψ2_c.const_mul (1 / 2)).intervalIntegrable 0 L)
        intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hm
    linarith [show ψ L ^ 2 * L = L * ψ L ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_left hlhs_le
    (slDirichletEigenvalue_one_pos (eps := eps) hL_pos).le).trans (hφ_pic.trans hrhs_le)

private lemma slDirichletEigenfun_exp_decay {eps L μ : ℝ} (heps : 0 < eps) (heps1 : eps ≤ 1)
    (hμ_lt : μ < 1 / 4) (hL : subkinkCenter eps + 3 < L)
    (hμ : μ = ODE.slDirichletEigenvalue (hessianPotential eps) 0 L 1) :
    ∀ x ∈ Icc (subkinkCenter eps + 3) L,
      ODE.slDirichletEigenfun (hessianPotential eps) 0 L 1 x ≤
        3 * Real.exp (-(x - (subkinkCenter eps + 3)) / 2) := by
  let q := hessianPotential eps; let R₀ := subkinkCenter eps + 3
  have hX0_nn := subkinkCenter_nonneg heps (by linarith); have hR₀_pos : 0 < R₀ := by linarith
  have hL_pos : 0 < L := by linarith
  have hq := integrableOn_hessianPotential eps 0 L
  have hqc := (contDiff_hessianPotential eps).continuous
  let y := ODE.slDirichletEigenfun q 0 L 1; let y' := ODE.slDirichletEigenfunDeriv q 0 L 1
  have hys := ODE.isCaratheodorySLSolOn_slDirichletEigenfun (m := 1) hL_pos hq; rw [← hμ] at hys
  have hy'_int : ∫ t in (0 : ℝ)..L, y' t ^ 2 ≤ 4 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun t ↦ y' t ^ 2 + (q t - μ) * y t ^ 2) hL_pos.le
      (hys.continuousOn_left.mul hys.continuousOn_right)
      (fun t ht ↦ by
        have hm := Icc_mem_nhds ht.1 ht.2
        exact (((hys.hasDerivWithinAt_left (Ioo_subset_Icc_self ht)).hasDerivAt hm).mul
          ((hys.hasDerivWithinAt_right_of_continuousOn hqc.continuousOn
            (Ioo_subset_Icc_self ht)).hasDerivAt hm)).congr_deriv (by ring))
      (((hys.continuousOn_right.pow 2).add
        ((hqc.continuousOn.sub continuousOn_const).mul
          (hys.continuousOn_left.pow 2))).intervalIntegrable_of_Icc hL_pos.le)
    dsimp only [Pi.mul_apply] at hftc
    rw [show y L * y' L - y 0 * y' 0 = 0 by
      dsimp only [y]
      rw [ODE.slDirichletEigenfun_left, ODE.slDirichletEigenfun_right hL_pos hq le_rfl]
      ring] at hftc
    have hsp : ∫ t in (0 : ℝ)..L, (y' t ^ 2 + (q t - μ) * y t ^ 2) =
        (∫ t in (0 : ℝ)..L, y' t ^ 2) + ∫ t in (0 : ℝ)..L, (q t - μ) * y t ^ 2 :=
      intervalIntegral.integral_add ((hys.continuousOn_right.pow 2).intervalIntegrable_of_Icc
        hL_pos.le) (((hqc.continuousOn.sub continuousOn_const).mul
          (hys.continuousOn_left.pow 2)).intervalIntegrable_of_Icc hL_pos.le)
    have hle4 : ∫ t in (0 : ℝ)..L, (μ - q t) * y t ^ 2 ≤ ∫ t in (0 : ℝ)..L, 4 * y t ^ 2 :=
      intervalIntegral.integral_mono_on hL_pos.le
        (((continuousOn_const.sub hqc.continuousOn).mul
          (hys.continuousOn_left.pow 2)).intervalIntegrable_of_Icc hL_pos.le)
        ((continuousOn_const.mul (hys.continuousOn_left.pow 2)).intervalIntegrable_of_Icc
          hL_pos.le)
        fun t _ ↦ mul_le_mul_of_nonneg_right (by
          have := localizedWell_le_nine_halves eps t; dsimp [q]
          rw [hessianPotential_def]; linarith)
          (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul,
      ODE.intervalIntegral_slDirichletEigenfun_sq (m := 1) hL_pos hq] at hle4
    have hneg :
        ∫ t in (0 : ℝ)..L, (μ - q t) * y t ^ 2 = -∫ t in (0 : ℝ)..L, (q t - μ) * y t ^ 2 := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t _ ↦ by ring
    linarith
  have hy_bd : ∀ x ∈ Icc (0 : ℝ) L, y x ≤ 3 := fun x hx ↦ by
    have h2c : ContinuousOn (fun t ↦ 2 * y t * y' t) (Icc 0 x) :=
      ((hys.continuousOn_left.mono (Icc_subset_Icc_right hx.2)).const_mul 2).mul
        (hys.continuousOn_right.mono (Icc_subset_Icc_right hx.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f' := fun t ↦ 2 * y t * y' t) hx.1
      (hys.continuousOn_left.mono (Icc_subset_Icc_right hx.2) |>.pow 2)
      (fun t ht ↦ by
        have hm := Icc_mem_nhds ht.1 (ht.2.trans_le hx.2)
        refine (((hys.hasDerivWithinAt_left
          (Ioo_subset_Icc_self ⟨ht.1, ht.2.trans_le hx.2⟩)).hasDerivAt hm).fun_pow 2).congr_deriv
          ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      (h2c.intervalIntegrable_of_Icc hx.1)
    dsimp only [Pi.pow_apply] at hftc
    rw [show y 0 ^ 2 = 0 by dsimp [y]; rw [ODE.slDirichletEigenfun_left]; ring, sub_zero] at hftc
    have h1 : ∫ t in (0 : ℝ)..x, 2 * y t * y' t ≤ ∫ t in (0 : ℝ)..x, (y t ^ 2 + y' t ^ 2) :=
      intervalIntegral.integral_mono_on hx.1 (h2c.intervalIntegrable_of_Icc hx.1)
        (((hys.continuousOn_left.pow 2).add (hys.continuousOn_right.pow 2)).mono
          (Icc_subset_Icc_right hx.2) |>.intervalIntegrable_of_Icc hx.1)
        fun t _ ↦ by nlinarith [sq_nonneg (y t - y' t)]
    have h2 : ∫ t in (0 : ℝ)..x, (y t ^ 2 + y' t ^ 2) ≤ ∫ t in (0 : ℝ)..L, (y t ^ 2 + y' t ^ 2) :=
      intervalIntegral.integral_mono_interval (le_rfl : (0 : ℝ) ≤ 0) hx.1 hx.2
        (ae_of_all _ fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
        (((hys.continuousOn_left.pow 2).add
          (hys.continuousOn_right.pow 2)).intervalIntegrable_of_Icc hL_pos.le)
    have h3 : ∫ t in (0 : ℝ)..L, (y t ^ 2 + y' t ^ 2) ≤ 5 := by
      rw [intervalIntegral.integral_add (μ := volume) (f := fun t ↦ y t ^ 2)
          (g := fun t ↦ y' t ^ 2) ((hys.continuousOn_left.pow 2).intervalIntegrable_of_Icc
            hL_pos.le) ((hys.continuousOn_right.pow 2).intervalIntegrable_of_Icc hL_pos.le),
        ODE.intervalIntegral_slDirichletEigenfun_sq (m := 1) hL_pos hq]; linarith
    nlinarith [sq_nonneg (y x - 3)]
  let e : ℝ → ℝ := fun x ↦ 3 * Real.exp (-(x - R₀) / 2)
  let z : ℝ → ℝ := fun x ↦ y x - e x
  let z' : ℝ → ℝ := fun x ↦ y' x + 3 / 2 * Real.exp (-(x - R₀) / 2)
  have hz_c : ContinuousOn z (Icc R₀ L) :=
    (hys.continuousOn_left.mono (Icc_subset_Icc_left hR₀_pos.le)).sub (by fun_prop)
  intro x hx; by_contra! hgt
  obtain ⟨c, hc, hc_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hz_c
  have hzc_pos : 0 < z c := lt_of_lt_of_le (sub_pos.mpr hgt) (hc_max hx)
  have hc_ne_R₀ : c ≠ R₀ := fun h0 ↦ by
    have := hy_bd R₀ ⟨hR₀_pos.le, hL.le⟩; dsimp [z, e] at hzc_pos
    rw [h0, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one] at hzc_pos; linarith
  have hc_ne_L : c ≠ L := fun h0 ↦ by
    dsimp [z, e, y] at hzc_pos; rw [h0, ODE.slDirichletEigenfun_right hL_pos hq le_rfl] at hzc_pos
    linarith [Real.exp_pos (-(L - R₀) / 2)]
  have hc_oo : c ∈ Ioo R₀ L := ⟨lt_of_le_of_ne hc.1 hc_ne_R₀.symm, lt_of_le_of_ne hc.2 hc_ne_L⟩
  have hz_d : ∀ t ∈ Ioo R₀ L, HasDerivAt z (z' t) t := fun t ht ↦ by
    have hm := Icc_mem_nhds (hR₀_pos.le.trans_lt ht.1) ht.2
    have he1 : HasDerivAt e (-3 / 2 * Real.exp (-(t - R₀) / 2)) t :=
      ((((((hasDerivAt_id' t).sub_const R₀).fun_neg.div_const 2).exp).const_mul 3).congr_deriv
        (by ring))
    exact ((hys.hasDerivWithinAt_left ⟨hR₀_pos.le.trans ht.1.le, ht.2.le⟩).hasDerivAt hm |>.sub
      he1).congr_deriv (by dsimp [z']; ring)
  have hz'_d : HasDerivAt z' ((q c - μ) * y c - 3 / 4 * Real.exp (-(c - R₀) / 2)) c := by
    have hm := Icc_mem_nhds (hR₀_pos.le.trans_lt hc_oo.1) hc_oo.2
    have he2 : HasDerivAt (fun t ↦ 3 / 2 * Real.exp (-(t - R₀) / 2))
        (-3 / 4 * Real.exp (-(c - R₀) / 2)) c :=
      ((((((hasDerivAt_id' c).sub_const R₀).fun_neg.div_const 2).exp).const_mul
        (3 / 2)).congr_deriv (by ring))
    exact ((hys.hasDerivWithinAt_right_of_continuousOn hqc.continuousOn
      ⟨hR₀_pos.le.trans hc_oo.1.le, hc_oo.2.le⟩).hasDerivAt hm |>.add he2).congr_deriv (by ring)
  have hzc'_zero : z' c = 0 :=
    (hc_max.isLocalMax (Icc_mem_nhds hc_oo.1 hc_oo.2)).hasDerivAt_eq_zero (hz_d c hc_oo)
  have hq_ge : 1 / 2 < q c := by
    have h1 := abs_hessianPotential_sub_outer_le heps heps1 (R := 3) (X := c)
      (by rw [abs_of_nonneg (by linarith [hR₀_pos, hc_oo.1] : 0 ≤ c)]
          dsimp [R₀] at hc_oo; linarith [hc_oo.1])
    rw [smallEpsOuterPlateau_def, abs_le] at h1
    have h3 : (12 : ℝ) < Real.exp ((3 : ℕ) : ℝ) :=
      lt_trans (by norm_num) (exp_gt_two_seven_pow (n := 3) (by decide))
    have h6 : 6 * Real.exp (-3) < 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
      norm_num at h3; linarith
    linarith [h1.1]
  have hy_pos_c := slDirichletEigenfun_pos_Ioo hL_pos hq ⟨hR₀_pos.trans hc_oo.1, hc_oo.2⟩
  have hzc''_pos : 0 < (q c - μ) * y c - 3 / 4 * Real.exp (-(c - R₀) / 2) := by
    have h1 : 1 / 4 * y c < (q c - μ) * y c := by nlinarith
    dsimp [z, e] at hzc_pos; linarith
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hasDerivAt_iff_tendsto_slope.mp hz'_d).eventually (lt_mem_nhds hzc''_pos)).filter_mono
      (nhdsGT_le_nhdsNE c))
  let t := min (c + δ / 2) ((c + L) / 2)
  have hct : c < t := lt_min (by linarith) (by linarith [hc_oo.2])
  have htL : t < L := (min_le_right _ _).trans_lt (by linarith [hc_oo.2])
  obtain ⟨s, hs, hse⟩ := exists_hasDerivAt_eq_slope z z' hct
    (hz_c.mono (Icc_subset_Icc hc_oo.1.le htL.le)) fun u hu ↦
      hz_d u ⟨hc_oo.1.trans hu.1, hu.2.trans htL⟩
  have hs_sl : 0 < slope z' c s := hδ_pos ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
    exact (sub_lt_sub_right (hs.2.trans_le (min_le_left _ _)) c).trans_le (by ring_nf; linarith),
    hs.1⟩
  have hzs_pos : 0 < z' s := by
    rwa [slope_def_field, hzc'_zero, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hs.1)] at
      hs_sl
  have hzt_gt : z c < z t := by
    have h := (div_pos_iff_of_pos_right (sub_pos.mpr hct)).mp (hse.symm ▸ hzs_pos); linarith
  exact hzt_gt.not_ge (hc_max ⟨hc_oo.1.le.trans hct.le, htL.le⟩)

private lemma slFundamentalS_sub_le {q₁ q₂ : ℝ → ℝ} (hq₁ : Continuous q₁) (hq₂ : Continuous q₂)
    {lam₁ lam₂ b M D B : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hS₂ : ∀ t ∈ Icc 0 b, |ODE.slFundamentalS q₂ lam₂ 0 b t| ≤ M)
    (hd : ∀ t ∈ Icc 0 b, |(q₁ t - lam₁) - (q₂ t - lam₂)| ≤ D)
    (hB : ∀ t ∈ Icc 0 b, 1 + |q₁ t - lam₁| ≤ B) {x : ℝ} (hx : x ∈ Icc 0 b) :
    |ODE.slFundamentalS q₁ lam₁ 0 b x - ODE.slFundamentalS q₂ lam₂ 0 b x| ≤
      b * D * M * Real.exp (B * b) := by
  have hS₂_c := (ODE.isCaratheodorySLSolOn_slFundamentalS hb
    hq₂.continuousOn.integrableOn_Icc lam₂).continuousOn_left
  have hbd := ODE.norm_slIVPSol_sub_le hq₁.continuousOn.integrableOn_Icc
    hq₂.continuousOn.integrableOn_Icc (lam₁ := lam₁) (lam₂ := lam₂) (y₁ := 0) (v₁ := 1)
    (y₂ := 0) (v₂ := 1) hx
  rw [← ODE.slFundamentalS_def, ← ODE.slFundamentalS_def, ← ODE.slFundamentalSDeriv_def,
    ← ODE.slFundamentalSDeriv_def] at hbd
  simp only [sub_self, norm_zero, zero_add] at hbd
  have hint_le : ∫ t in (0 : ℝ)..b, ‖(q₁ t - lam₁) - (q₂ t - lam₂)‖ *
      ‖ODE.slFundamentalS q₂ lam₂ 0 b t‖ ≤ b * D * M := by
    have hc : ContinuousOn (fun t ↦ ‖(q₁ t - lam₁) - (q₂ t - lam₂)‖ *
        ‖ODE.slFundamentalS q₂ lam₂ 0 b t‖) (Icc 0 b) :=
      (((hq₁.continuousOn.sub continuousOn_const).sub
        (hq₂.continuousOn.sub continuousOn_const)).norm).mul hS₂_c.norm
    refine (intervalIntegral.integral_mono_on hb (hc.intervalIntegrable_of_Icc hb)
      (intervalIntegrable_const (c := D * M)) fun t ht ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring)
    simpa only [Real.norm_eq_abs] using mul_le_mul (hd t ht) (hS₂ t ht) (abs_nonneg _) hD
  have hexp_le : ∫ t in (0 : ℝ)..b, (1 + ‖q₁ t - lam₁‖) ≤ B * b :=
    (intervalIntegral.integral_mono_on hb ((continuousOn_const.add
      (hq₁.continuousOn.sub continuousOn_const).norm).intervalIntegrable_of_Icc hb)
      intervalIntegrable_const fun t ht ↦ by
        simpa only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs] using hB t ht).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm])
  rw [← Real.norm_eq_abs]
  exact ((le_add_of_nonneg_right (norm_nonneg _) |>.trans hbd).trans (mul_le_mul hint_le
    (Real.exp_le_exp.mpr hexp_le) (Real.exp_pos _).le (by positivity)))

private lemma slFundamentalS_continuousAt_lam {q : ℝ → ℝ} (hq : Continuous q) {b x lam₀ : ℝ}
    (hb : 0 ≤ b) (hx : x ∈ Icc 0 b) :
    ContinuousAt (fun lam ↦ ODE.slFundamentalS q lam 0 b x) lam₀ := by
  rw [Metric.continuousAt_iff]; intro r hr
  have hS_c := (ODE.isCaratheodorySLSolOn_slFundamentalS hb hq.continuousOn.integrableOn_Icc
    lam₀).continuousOn_left
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn hS_c
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn hq.continuousOn
  have hM' : ∀ t ∈ Icc 0 b, |ODE.slFundamentalS q lam₀ 0 b t| ≤ M := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hM t ht
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM' 0 ⟨le_rfl, hb⟩)
  have hN_nn : 0 ≤ N := (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hN 0 ⟨le_rfl, hb⟩)
  let E := Real.exp ((1 + N + |lam₀| + 1) * b); let d := r / (b * (M + 1) * E + 1)
  refine ⟨min d 1, lt_min (by positivity) one_pos, fun {lam} hdist ↦ ?_⟩
  have hd : |lam - lam₀| < d := by simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _)
  have hlam1 : |lam - lam₀| < 1 := by simpa [Real.dist_eq] using hdist.trans_le (min_le_right _ _)
  have hsub := slFundamentalS_sub_le hq hq (B := 1 + N + |lam₀| + 1) hb
    (by positivity : 0 ≤ M + 1) (by positivity : 0 ≤ d)
    (fun t ht ↦ (hM' t ht).trans (by linarith))
    (fun t _ ↦ by
      rw [show (q t - lam) - (q t - lam₀) = -(lam - lam₀) by ring, abs_neg]; exact hd.le)
    (fun t ht ↦ by
      have hqt : |q t| ≤ N := by simpa [Real.norm_eq_abs] using hN t ht
      have h1 := abs_sub_le (q t) 0 lam; rw [sub_zero, zero_sub, abs_neg] at h1
      have h2 := abs_sub_le lam lam₀ 0; rw [sub_zero, sub_zero] at h2; linarith) hx
  rw [mul_right_comm b d (M + 1)] at hsub; rw [Real.dist_eq]
  exact hsub.trans_lt (mul_div_lt_of_nonneg (a := b * (M + 1)) (E := E) (by positivity) hr
    (Real.exp_pos _))

private lemma slFundamentalS_bound_Icc {q : ℝ → ℝ} (hq : Continuous q) {b : ℝ} (hb : 0 ≤ b) :
    ∃ K > 0, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc 0 b, |ODE.slFundamentalS q μ 0 b x| ≤ K := by
  have hS0_c := (ODE.isCaratheodorySLSolOn_slFundamentalS hb
    hq.continuousOn.integrableOn_Icc 0).continuousOn_left
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn hS0_c
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn hq.continuousOn
  have hM' : ∀ t ∈ Icc 0 b, |ODE.slFundamentalS q 0 0 b t| ≤ M := fun t ht ↦ by
    simpa [Real.norm_eq_abs] using hM t ht
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM' 0 ⟨le_rfl, hb⟩)
  have hN_nn : 0 ≤ N := (abs_nonneg _).trans (by simpa [Real.norm_eq_abs] using hN 0 ⟨le_rfl, hb⟩)
  refine ⟨M + 1 + b * 1 * M * Real.exp ((2 + N) * b), by positivity, fun μ hμ x hx ↦ ?_⟩
  have hsub := slFundamentalS_sub_le hq hq (B := 2 + N) hb hM_nn zero_le_one hM'
    (fun t _ ↦ by
      rw [show (q t - μ) - (q t - 0) = -μ by ring, abs_neg, abs_of_nonneg hμ.1]; exact hμ.2)
    (fun t ht ↦ by
      have hqt : |q t| ≤ N := by simpa [Real.norm_eq_abs] using hN t ht
      have h1 := abs_sub_le (q t) 0 μ
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hμ.1] at h1; linarith [hμ.2]) hx
  linarith [abs_sub_abs_le_abs_sub (ODE.slFundamentalS q μ 0 b x) (ODE.slFundamentalS q 0 0 b x),
    hM' x hx, hsub]

private lemma memLp_oddBoundMode_of_exp_decay {eps σ R₀ M : ℝ} (heps : 0 < eps)
    (_hR₀ : 0 ≤ R₀) (hbd : ∀ x ≥ R₀, |oddBoundMode 1 (1 / Real.sqrt 2) eps σ x| ≤
      M * Real.exp (-(x - R₀) / 2)) :
    MemLp (oddBoundMode 1 (1 / Real.sqrt 2) eps σ) 2 volume := by
  let y := oddBoundMode 1 (1 / Real.sqrt 2) eps σ; have hc := (oddMode_cd heps σ).continuous
  have h2 : IntegrableOn (fun x ↦ y x ^ 2) (Ici R₀) := by
    have hexp : IntegrableOn (fun x : ℝ ↦ M ^ 2 * Real.exp (-(x - R₀))) (Ici R₀) := by
      rw [show (fun x : ℝ ↦ M ^ 2 * Real.exp (-(x - R₀))) =
          fun x ↦ (M ^ 2 * Real.exp R₀) * Real.exp (-x) from
        funext fun x ↦ by rw [show -(x - R₀) = R₀ + -x by ring, Real.exp_add]; ring]
      exact ((integrableOn_exp_neg_Ioi R₀).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul _
    refine hexp.mono' ((hc.pow 2).aestronglyMeasurable.mono_measure Measure.restrict_le_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x (hx : R₀ ≤ x)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (y x)]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hbd x hx) 2
    rwa [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(x - R₀) / 2) = -(x - R₀) by
      push_cast; ring] at hsq
  have hIoi : IntegrableOn (fun x ↦ y x ^ 2) (Ioi 0) :=
    ((hc.pow 2).continuousOn.integrableOn_Icc.union h2).mono_set fun x hx ↦ by
      rcases le_or_gt x R₀ with h | h <;> [exact Or.inl ⟨hx.le, h⟩; exact Or.inr h.le]
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (integral_even_Ioi hIoi fun x ↦ by dsimp [y]; rw [oddBoundMode_neg, neg_sq]).1

/-- Existence of the lowest odd bound state `σ_rel ∈ (√3 / 2, 1)` (`ω_rel < m / 2`) in the
sub-cavity gap satisfying `O_{σ_rel} ∈ L²(ℝ)`, `O_{σ_rel}(X) > 0` on `(0, ∞)`, and
`ω_rel / m = √(1 - σ_rel²) ≤ √C ε` (`eq:relative-mode-overlap`). -/
theorem exists_oddGroundState_in_Ioo :
    ∃ C > 0, ∃ eps1 > 0, ∀ eps ∈ Ioo 0 eps1,
      ∃ σ ∈ Ioo (Real.sqrt 3 / 2) 1,
        MemLp (oddBoundMode 1 (1 / Real.sqrt 2) eps σ) 2 volume ∧
        (∀ X > 0, 0 < oddBoundMode 1 (1 / Real.sqrt 2) eps σ X) ∧
        1 - σ ^ 2 ≤ C * eps ^ 2 ∧
        Real.sqrt (1 - σ ^ 2) ≤ Real.sqrt C * eps := by
  obtain ⟨C, hC, eps0, heps0, hfreq⟩ := oddGroundState_freq_le_mul_eps
  refine ⟨C, hC, min eps0 (1 / 32), lt_min heps0 (by norm_num), fun eps ⟨heps, helt⟩ ↦ ?_⟩
  have heps0_lt : eps < eps0 := helt.trans_le (min_le_left _ _)
  have heps32 : eps < 1 / 32 := helt.trans_le (min_le_right _ _)
  have heps1 : eps ≤ 1 := by linarith
  let q := hessianPotential eps; have hqc := (contDiff_hessianPotential eps).continuous
  let L_seq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let μ : ℕ → ℝ := fun n ↦ ODE.slDirichletEigenvalue q 0 (L_seq n) 1
  have hL_pos : ∀ n, 0 < L_seq n := fun n ↦ by dsimp [L_seq]; positivity
  have hμ_pos : ∀ n, 0 < μ n := fun n ↦ slDirichletEigenvalue_one_pos (hL_pos n)
  have hμ_anti : StrictAnti μ := fun m n hmn ↦
    slDirichletEigenvalue_one_strictAnti (hL_pos m) (hL_pos n)
      (by dsimp [L_seq]; exact_mod_cast (Nat.add_lt_add_right hmn 1))
  have hμ_bdd : BddBelow (range μ) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hμ_pos n).le⟩
  let lam_inf := iInf μ; have hlam_nn : 0 ≤ lam_inf := le_ciInf fun n ↦ (hμ_pos n).le
  have hμ_tend : Tendsto μ atTop (𝓝 lam_inf) := tendsto_atTop_ciInf hμ_anti.antitone hμ_bdd
  let ψ := relativeTrialMode eps
  obtain ⟨hA_int, hA_le⟩ := integrable_susyA_trial_sq (by rw [abs_of_pos heps]; linarith)
  obtain ⟨hψ_int, hψ_lo⟩ := integrable_trial_sq_and_lower heps heps32
  have hψ_Ioi := (integral_even_Ioi hψ_int.integrableOn fun X ↦ by
    rw [relativeTrialMode_neg, neg_sq]).2
  have hA_Ioi := (integral_even_Ioi hA_int.integrableOn fun X ↦ by
    rw [susyA_dimless_relativeTrialMode, susyA_dimless_relativeTrialMode,
      dimlessZeroMode_neg, neg_div, Real.cosh_neg]).2
  have hT_lim : Tendsto (fun L : ℝ ↦ L * ψ L ^ 2) atTop (𝓝 0) := by
    let C₀ := 4 * (1 + eps ^ 2) ^ ((3 : ℝ) / 2) / |eps| ^ 3
    refine squeeze_zero'
      (eventually_ge_atTop (0 : ℝ) |>.mono fun L hL ↦ mul_nonneg hL (sq_nonneg _))
      (eventually_ge_atTop (0 : ℝ) |>.mono fun L hL ↦ ?_) (by
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul (C₀ ^ 2 / 2))
    have h1 : |ψ L| ≤ dimlessZeroMode eps L := by
      dsimp [ψ]; rw [relativeTrialMode_apply, abs_mul, abs_of_pos (dimlessZeroMode_pos eps L)]
      exact mul_le_of_le_one_left (dimlessZeroMode_pos _ _).le (abs_le.mpr
        ⟨(Real.neg_one_lt_tanh (L / 2)).le, (Real.tanh_lt_one (L / 2)).le⟩)
    have h2 := dimlessZeroMode_le_exp heps.ne' L; rw [abs_of_nonneg hL] at h2
    have hsq : ψ L ^ 2 ≤ C₀ ^ 2 * Real.exp (-(2 * L)) := by
      rw [← sq_abs (ψ L)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2).trans_eq (by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring)
    exact (mul_le_mul_of_nonneg_left hsq hL).trans_eq (by ring)
  have hL_atTop : Tendsto L_seq atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hT_seq := hT_lim.comp hL_atTop
  have hIψ_seq : Tendsto (fun n ↦ ∫ X in (0 : ℝ)..(L_seq n), ψ X ^ 2) atTop
      (𝓝 (∫ X in Ioi 0, ψ X ^ 2)) :=
    (intervalIntegral_tendsto_integral_Ioi (a := 0) hψ_int.integrableOn tendsto_id).comp hL_atTop
  have hIA_seq : Tendsto (fun n ↦ ∫ X in (0 : ℝ)..(L_seq n), susyA_dimless eps ψ X ^ 2) atTop
      (𝓝 (∫ X in Ioi 0, susyA_dimless eps ψ X ^ 2)) :=
    (intervalIntegral_tendsto_integral_Ioi (a := 0) hA_int.integrableOn tendsto_id).comp hL_atTop
  have hlim_ineq := le_of_tendsto_of_tendsto
    (hμ_tend.mul ((hIψ_seq.const_mul (1 / 2)).sub hT_seq))
    ((hIA_seq.const_mul (3 / 2)).add (hT_seq.const_mul 27))
    (Eventually.of_forall fun n ↦ by
      simpa only [mul_assoc, Function.comp_apply] using
        slDirichletEigenvalue_one_rayleigh_le (L := L_seq n) heps heps32
          (by dsimp [L_seq]; linarith))
  rw [sub_zero, mul_zero, add_zero] at hlim_ineq
  have hlam_96 : lam_inf ≤ 96 * eps ^ 2 := by
    have hden_ge : 1 / (8 * eps ^ 2) ≤ ∫ X in Ioi 0, ψ X ^ 2 := by
      dsimp only [ψ]; linarith [show (1 : ℝ) / (4 * eps ^ 2) = 2 * (1 / (8 * eps ^ 2)) by ring]
    have hnum_le : ∫ X in Ioi 0, susyA_dimless eps ψ X ^ 2 ≤ 4 := by dsimp only [ψ]; linarith
    have hprod : lam_inf * (1 / (16 * eps ^ 2)) ≤ 6 := calc
      lam_inf * (1 / (16 * eps ^ 2)) = lam_inf * (1 / 2 * (1 / (8 * eps ^ 2))) := by ring
      _ ≤ lam_inf * (1 / 2 * ∫ X in Ioi 0, ψ X ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ge (by norm_num)) hlam_nn
      _ ≤ 3 / 2 * ∫ X in Ioi 0, susyA_dimless eps ψ X ^ 2 := hlim_ineq
      _ ≤ 6 := by linarith
    calc lam_inf = lam_inf * (1 / (16 * eps ^ 2)) * (16 * eps ^ 2) := by field_simp [heps.ne']
      _ ≤ 6 * (16 * eps ^ 2) := mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = 96 * eps ^ 2 := by ring
  have hlam_quarter : lam_inf < 1 / 4 := by
    have : eps ^ 2 < (1 / 32) ^ 2 := pow_lt_pow_left₀ heps32 heps.le two_ne_zero; linarith
  let R₀ := subkinkCenter eps + 3; let M := R₀ + 4
  have hX0_nn := subkinkCenter_nonneg heps (by linarith)
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
  have hM_pos : 0 < M := by dsimp [M]; linarith
  obtain ⟨N₀, hN₀⟩ := (hμ_tend.eventually (gt_mem_nhds hlam_quarter)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (hL_atTop.eventually (eventually_gt_atTop M)).exists_forall_of_atTop
  let N₁ := max N₀ N₂; obtain ⟨K_M, hK_M_pos, hK_M⟩ := slFundamentalS_bound_Icc hqc hM_pos.le
  let c₁ : ℝ := 1 / (Real.sqrt (2 * M) * K_M); have hc₁_pos : 0 < c₁ := by positivity
  have hO_est : ∀ n ≥ N₁,
      let σ_n := Real.sqrt (1 - μ n)
      (∀ x ∈ Ioo 0 (L_seq n), 0 < oddBoundMode 1 (1 / Real.sqrt 2) eps σ_n x) ∧
      (∀ x ∈ Icc R₀ (L_seq n), oddBoundMode 1 (1 / Real.sqrt 2) eps σ_n x ≤
        (3 / c₁) * Real.exp (-(x - R₀) / 2)) := by
    intro n hn σ_n
    have hμ_lt : μ n < 1 / 4 := hN₀ n ((le_max_left _ _).trans hn)
    have hML : M < L_seq n := hN₂ n ((le_max_right _ _).trans hn)
    have hR₀L : R₀ < L_seq n := by dsimp [M] at hML; linarith
    have hq_L := integrableOn_hessianPotential eps 0 (L_seq n)
    have hσ_n_sq : 1 - σ_n ^ 2 = μ n := by dsimp [σ_n]; rw [Real.sq_sqrt (by linarith)]; ring
    let y_n := ODE.slDirichletEigenfun q 0 (L_seq n) 1
    let y'_n := ODE.slDirichletEigenfunDeriv q 0 (L_seq n) 1
    have hy_sl := ODE.isCaratheodorySLSolOn_slDirichletEigenfun (m := 1) (hL_pos n) hq_L
    have hy'_0 : 0 < y'_n 0 := ODE.slDirichletEigenfunDeriv_left_pos (m := 1) (hL_pos n) hq_L
    have hy_eq_O : ∀ x ∈ Icc 0 (L_seq n), y_n x = y'_n 0 *
        oddBoundMode 1 (1 / Real.sqrt 2) eps σ_n x := fun x hx ↦ by
      have hO_sl2 : ODE.IsCaratheodorySLSolOn q (μ n) 0 (L_seq n)
          (fun t ↦ y'_n 0 * oddBoundMode 1 (1 / Real.sqrt 2) eps σ_n t)
          (fun t ↦ y'_n 0 * deriv (oddBoundMode 1 (1 / Real.sqrt 2) eps σ_n) t) := by
        simpa only [hσ_n_sq] using (isCaratheodorySLSolOn_of_contDiff (hL_pos n)
          (oddMode_cd heps σ_n) (oddMode_ode heps σ_n)).const_mul (y'_n 0)
      exact (ODE.eqOn_of_isCaratheodorySLSolOn hy_sl hO_sl2 (left_mem_Icc.mpr (hL_pos n).le)
        (by rw [ODE.slDirichletEigenfun_left, oddBoundMode_zero, mul_zero])
        (by rw [deriv_oddBoundMode_zero zero_lt_one (by positivity), mul_one])).1 hx
    have hdec := slDirichletEigenfun_exp_decay heps heps1 hμ_lt hR₀L rfl
    have htail_le : ∫ x in M..(L_seq n), y_n x ^ 2 ≤ 1 / 2 := by
      have hbd : ∀ x ∈ Icc M (L_seq n), y_n x ^ 2 ≤ 9 * Real.exp (-(x - R₀)) := fun x hx ↦ by
        have h1 := hdec x ⟨by dsimp [M] at hx; linarith [hx.1], hx.2⟩
        have hnn : 0 ≤ y_n x := by
          rcases eq_or_lt_of_le hx.2 with rfl | hlt
          · rw [show y_n (L_seq n) = 0 from ODE.slDirichletEigenfun_right (hL_pos n) hq_L le_rfl]
          · exact (slDirichletEigenfun_pos_Ioo (hL_pos n) hq_L ⟨by linarith [hx.1], hlt⟩).le
        have hsq := pow_le_pow_left₀ hnn h1 2
        rw [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-(x - R₀) / 2) = -(x - R₀) by
          push_cast; ring] at hsq
        norm_num at hsq; simpa only [show R₀ - x = -(x - R₀) by ring] using hsq
      have hm := intervalIntegral.integral_mono_on (μ := volume) hML.le
        ((hy_sl.continuousOn_left.mono (Icc_subset_Icc_left hM_pos.le)).pow 2
          |>.intervalIntegrable_of_Icc hML.le)
        ((by fun_prop : Continuous fun x ↦ 9 * Real.exp (-(x - R₀))).intervalIntegrable M
          (L_seq n)) hbd
      dsimp only [Pi.pow_apply] at hm
      have hexp_int : ∫ x in M..(L_seq n), 9 * Real.exp (-(x - R₀)) =
          9 * (Real.exp (-4) - Real.exp (-(L_seq n - R₀))) := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ -9 * Real.exp (-(x - R₀))) (a := M) (b := L_seq n)
          (fun x _ ↦ (((((hasDerivAt_id' x).sub_const R₀).fun_neg.exp).const_mul (-9)).congr_deriv
            (by ring)))
          ((by fun_prop : Continuous fun x ↦ 9 * Real.exp (-(x - R₀))).intervalIntegrable M
            (L_seq n)), show -(M - R₀) = -4 by dsimp [M]; ring]
        ring
      have h4 : 9 * Real.exp (-4) < 1 / 2 := by
        have hp : (18 : ℝ) < Real.exp ((4 : ℕ) : ℝ) :=
          lt_trans (by norm_num) (exp_gt_two_seven_pow (n := 4) (by decide))
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
        norm_num at hp; linarith
      linarith [hm, hexp_int, Real.exp_pos (-(L_seq n - R₀))]
    have hfront_ge : 1 / 2 ≤ ∫ x in (0 : ℝ)..M, y_n x ^ 2 := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hy_sl.continuousOn_left.mono (Icc_subset_Icc_right hML.le)).pow 2
          |>.intervalIntegrable_of_Icc hM_pos.le)
        ((hy_sl.continuousOn_left.mono (Icc_subset_Icc_left hM_pos.le)).pow 2
          |>.intervalIntegrable_of_Icc hML.le)
      dsimp only [Pi.pow_apply] at hadj
      rw [ODE.intervalIntegral_slDirichletEigenfun_sq (m := 1) (hL_pos n) hq_L] at hadj; linarith
    have hfront_le : ∫ x in (0 : ℝ)..M, y_n x ^ 2 ≤ y'_n 0 ^ 2 * (M * K_M ^ 2) := by
      have h1 : ∫ x in (0 : ℝ)..M, y_n x ^ 2 =
          y'_n 0 ^ 2 * ∫ x in (0 : ℝ)..M, oddBoundMode 1 (1 / Real.sqrt 2) eps σ_n x ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le hM_pos.le] at hx; rw [hy_eq_O x ⟨hx.1, hx.2.trans hML.le⟩]; ring
      have h2 := intervalIntegral.integral_mono_on (μ := volume) hM_pos.le
        (((oddMode_cd heps σ_n).continuous.pow 2).intervalIntegrable 0 M)
        (intervalIntegrable_const (c := K_M ^ 2)) fun x hx ↦ by
          dsimp only [Pi.pow_apply]
          rw [(oddMode_eq_slFundamentalS heps hM_pos σ_n hx).1, hσ_n_sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hK_M (μ n) ⟨(hμ_pos n).le, by linarith⟩ x hx) 2
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
      dsimp only [Pi.pow_apply] at h2
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    have hc₁_le : c₁ ≤ y'_n 0 := by
      have hsq : c₁ ^ 2 ≤ y'_n 0 ^ 2 := by
        dsimp [c₁]; rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity),
          div_le_iff₀ (by positivity)]; linarith
      exact le_of_sq_le_sq hsq hy'_0.le
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have h1 : 0 < y_n x := slDirichletEigenfun_pos_Ioo (hL_pos n) hq_L hx
      rw [hy_eq_O x (Ioo_subset_Icc_self hx)] at h1; exact (mul_pos_iff_of_pos_left hy'_0).mp h1
    · have h1 := (hy_eq_O x ⟨hR₀_pos.le.trans hx.1, hx.2⟩).symm.le.trans (hdec x hx)
      rw [← le_div_iff₀' hy'_0] at h1
      exact h1.trans ((div_le_div_of_nonneg_left (by positivity) hc₁_pos hc₁_le).trans_eq
        (by ring))
  let σ := Real.sqrt (1 - lam_inf)
  have hσ_gt : Real.sqrt 3 / 2 < σ := by
    rw [show Real.sqrt 3 / 2 = Real.sqrt (3 / 4) by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hσ_le1 : σ ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hσ_sq : 1 - σ ^ 2 = lam_inf := by dsimp [σ]; rw [Real.sq_sqrt (by linarith)]; ring
  have hO_tend : ∀ x ≥ 0,
      Tendsto (fun n ↦ oddBoundMode 1 (1 / Real.sqrt 2) eps (Real.sqrt (1 - μ n)) x)
        atTop (𝓝 (oddBoundMode 1 (1 / Real.sqrt 2) eps σ x)) := fun x hx ↦ by
    let b := max x 1; have hb : 0 < b := lt_max_of_lt_right zero_lt_one
    have hbx : x ∈ Icc 0 b := ⟨hx, le_max_left _ _⟩
    have hlim := (slFundamentalS_continuousAt_lam hqc hb.le hbx).tendsto.comp hμ_tend
    rw [← hσ_sq, ← (oddMode_eq_slFundamentalS heps hb σ hbx).1] at hlim
    refine hlim.congr' (eventually_ge_atTop N₀ |>.mono fun n hn ↦ ?_)
    exact (congr_arg (fun l ↦ ODE.slFundamentalS (hessianPotential eps) l 0 b x)
      (by rw [Real.sq_sqrt (by linarith [hN₀ n hn])]; ring)).trans
      (oddMode_eq_slFundamentalS heps hb (Real.sqrt (1 - μ n)) hbx).1.symm
  have hO_nn : ∀ x ≥ 0, 0 ≤ oddBoundMode 1 (1 / Real.sqrt 2) eps σ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [oddBoundMode_zero]
    · obtain ⟨K, hK⟩ := (hL_atTop.eventually (eventually_gt_atTop x)).exists_forall_of_atTop
      exact ge_of_tendsto (hO_tend x hx) (eventually_ge_atTop (max N₁ K) |>.mono fun n hn ↦
        ((hO_est n ((le_max_left _ _).trans hn)).1 x
          ⟨hx_pos, hK n ((le_max_right _ _).trans hn)⟩).le)
  have hO_pos : ∀ X > 0, 0 < oddBoundMode 1 (1 / Real.sqrt 2) eps σ X := fun X hX ↦ by
    refine lt_of_le_of_ne (hO_nn X hX.le) (fun h0 ↦ ?_); have hb : 0 < X + 1 := by linarith
    have hmin : IsLocalMin (oddBoundMode 1 (1 / Real.sqrt 2) eps σ) X := by
      filter_upwards [Ioo_mem_nhds hX (by linarith : X < X + 1)] with t ht
      rw [← h0]; exact hO_nn t ht.1.le
    have hzero := (ODE.eqOn_zero_of_isCaratheodorySLSolOn
      (isCaratheodorySLSolOn_of_contDiff hb (oddMode_cd heps σ) (oddMode_ode heps σ))
      ⟨hX.le, by linarith⟩ h0.symm hmin.deriv_eq_zero).2 (left_mem_Icc.mpr hb.le)
    have hd1 := deriv_oddBoundMode_zero zero_lt_one (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)
      eps σ
    rw [Pi.zero_apply] at hzero; linarith
  have hO_memLp : MemLp (oddBoundMode 1 (1 / Real.sqrt 2) eps σ) 2 volume :=
    memLp_oddBoundMode_of_exp_decay heps hR₀_pos.le fun x hx ↦ by
      rw [abs_of_nonneg (hO_nn x (hR₀_pos.le.trans hx))]
      obtain ⟨K, hK⟩ := (hL_atTop.eventually (eventually_ge_atTop x)).exists_forall_of_atTop
      exact le_of_tendsto (hO_tend x (hR₀_pos.le.trans hx))
        (eventually_ge_atTop (max N₁ K) |>.mono fun n hn ↦
          (hO_est n ((le_max_left _ _).trans hn)).2 x ⟨hx, hK n ((le_max_right _ _).trans hn)⟩)
  have hσ_lt1 : σ < 1 := lt_of_le_of_ne hσ_le1 fun h1 ↦ by
    have hAo : oddBoundGrowCoeff 1 (1 / Real.sqrt 2) eps 1 = 0 := by
      rw [h1] at hO_memLp
      exact (memLp_oddBoundMode_iff_eq_zero zero_lt_one (by positivity) heps one_pos).mp hO_memLp
    exact boundMode_jost_nonzero zero_lt_one (by positivity) heps one_pos
      ⟨evenBoundGrowCoeff_one_eq_zero zero_lt_one (by positivity) heps, hAo⟩
  obtain ⟨h1, h2⟩ := hfreq eps ⟨heps, heps0_lt⟩ σ ⟨lt_trans (by positivity) hσ_gt, hσ_lt1⟩ hO_pos
  exact ⟨σ, ⟨hσ_gt, hσ_lt1⟩, hO_memLp, hO_pos, h1, h2⟩

/-- Soft relative-translation odd bound state for general kink parameters (`0 < lam, v`):
for `ε ∈ (0, eps1)`, there exists `σ ∈ (√3 / 2, 1)` such that `O_σ ∈ L²(ℝ)` is positive on
`(0, ∞)`, solves `𝓚̂_ε O_σ = ω_σ² O_σ`, and satisfies `ω_σ ≤ √C m ε`
(`eq:relative-mode-overlap`). -/
theorem exists_soft_relative_mode :
    ∃ C > 0, ∃ eps1 > 0, ∀ {lam v : ℝ}, 0 < lam → 0 < v → ∀ eps ∈ Ioo 0 eps1,
      ∃ σ ∈ Ioo (Real.sqrt 3 / 2) 1,
        MemLp (oddBoundMode lam v eps σ) 2 volume ∧
        (∀ x > 0, 0 < oddBoundMode lam v eps σ x) ∧
        (∀ x, fluctOp lam v eps (oddBoundMode lam v eps σ) x =
          boundFreq (vacuumMass lam v) σ ^ 2 * oddBoundMode lam v eps σ x) ∧
        boundFreq (vacuumMass lam v) σ ≤ Real.sqrt C * vacuumMass lam v * eps := by
  obtain ⟨C, hC, eps1, heps1, h⟩ := exists_oddGroundState_in_Ioo
  refine ⟨C, hC, eps1, heps1, fun {lam v} hlam hv eps heps ↦ ?_⟩
  obtain ⟨σ, hσ, hmem, hpos, _, hfreq⟩ := h eps heps
  let m := vacuumMass lam v; have hm : 0 < m := vacuumMass_pos hlam hv
  have hscale : oddBoundMode lam v eps σ =
      fun x ↦ m⁻¹ * oddBoundMode 1 (1 / Real.sqrt 2) eps σ (m * x) := by
    ext x
    simp only [oddBoundMode_apply, vacuumMass_unit, heunDenom_def, heunCoord_def, one_mul,
      inv_eq_one_div]
    change _ = 1 / m * _; ring
  have hmem_gen : MemLp (oddBoundMode lam v eps σ) 2 volume := by
    rw [memLp_two_iff_integrable_sq
      (contDiff_oddBoundMode lam v heps.1.ne' σ).continuous.aestronglyMeasurable]
    have hsq := (memLp_two_iff_integrable_sq
      (oddMode_cd heps.1 σ).continuous.aestronglyMeasurable).mp hmem
    exact (((integrable_comp_mul_left_iff (fun X ↦ oddBoundMode 1 (1 / Real.sqrt 2) eps σ X ^ 2)
      hm.ne').mpr hsq).const_mul (m⁻¹ ^ 2)).congr
      (Eventually.of_forall fun x ↦ by rw [hscale]; dsimp; ring)
  refine ⟨σ, hσ, hmem_gen, fun x hx ↦ by
    rw [hscale]; exact mul_pos (inv_pos.mpr hm) (hpos (m * x) (mul_pos hm hx)),
    fun x ↦ fluctOp_oddBoundMode hlam hv heps.1 (by
      have h1 : 0 < σ := (by positivity : (0 : ℝ) < Real.sqrt 3 / 2).trans hσ.1
      nlinarith [hσ.2]) x, ?_⟩
  rw [boundFreq_apply, show Real.sqrt C * m * eps = m * (Real.sqrt C * eps) by ring]
  exact mul_le_mul_of_nonneg_left hfreq hm.le

end Papers.arxiv_2609_27178
