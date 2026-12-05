module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Fast Convergence for
   Weighted Least Squares Estimates", arXiv:2605.00198, https://arxiv.org/abs/2605.00198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00198.WeightsAndScales
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Moments.Chebyshev

/-!
# WLS/MLE Optimality, Exact Normal Representation, Fisher Information, and Regular CLT

This module establishes the finite-sample optimality, conditional distribution, Fisher
information, and regular-regime asymptotic normality results from `arXiv:2605.00198` ("Fast
Convergence for Weighted Least Squares Estimates" by Andrey Sarantsev) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_00198.wlsObjective_eq_min_add`,
  `Papers.arxiv_2605_00198.wlsEstimate_unique_min_wlsObjective`,
  `Papers.arxiv_2605_00198.gaussianLogLikelihood_eq_sub`,
  `Papers.arxiv_2605_00198.wlsEstimate_unique_max_gaussianLogLikelihood`:
  strict optimality of the weighted least squares estimate and the Gaussian MLE.
- `Papers.arxiv_2605_00198.stdNormalScaleError`,
  `Papers.arxiv_2605_00198.wlsEstimate_sub_eq_div_sqrt`,
  `Papers.arxiv_2605_00198.hasLaw_wlsEstimate_given_weights`,
  `Papers.arxiv_2605_00198.condDistrib_wlsEstimate_ae_eq`,
  `Papers.arxiv_2605_00198.hasLaw_and_indepFun_stdNormalScaleError`: exact representation
  `eq:final-repr` and conditional Gaussian distribution Lemma 1 (`lemma:tech`).
- `Papers.arxiv_2605_00198.measureReal_sqrt_invWeightSum_mul_abs_sub_ge_le`,
  `Papers.arxiv_2605_00198.measureReal_abs_sub_ge_split`: conditional second-moment Chebyshev
  bounds for general non-Gaussian noise `Z`.
- `Papers.arxiv_2605_00198.fisherInfoENN_gaussian_eq_expInvWENN`,
  `Papers.arxiv_2605_00198.integral_sq_scoreGaussian_eq_integral_inv_W`,
  `Papers.arxiv_2605_00198.fisherInfoENN_eq_top`: Gaussian Fisher information `eq:F`
  (`Σ = E[(X - μ)^2 / W^2] = E[1/W]`) and infinite Fisher information Lemma 3 (`lemma:Fisher`)
  when `g_Z` is differentiable and `E[1/W] = ∞`.
- `Papers.arxiv_2605_00198.tendstoInDistribution_sqrt_mul_wlsEstimate_sub_of_expInvWENN_ne_top`:
  regular `√n`-CLT Lemma 4 (`lemma:reg`) when `E[1/W] < ∞`.

## Source correspondence

Corresponds to `sts-review.tex` (`arXiv:2605.00198`), Sections 3.2,
3.3, and 4: `\label{eq:F}`, and `\label{lemma:reg}`.
-/

public section

namespace Papers.arxiv_2605_00198

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### 1. Optimality of WLS & Gaussian MLE -/

/-- Bias-variance decomposition of the weighted least squares objective around the WLS estimator
`μ̂_n` (`eq:objective`, `eq:MLE`). -/
theorem wlsObjective_eq_min_add {X W : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hW : ∀ i < n, 0 < W i) (μ' : ℝ) :
    wlsObjective X W n μ' =
      wlsObjective X W n (wlsEstimate (fun i _ ↦ X i) (fun i _ ↦ W i) n ()) +
        (∑ i ∈ Finset.range n, (W i)⁻¹) *
          (wlsEstimate (fun i _ ↦ X i) (fun i _ ↦ W i) n () - μ') ^ 2 := by
  let μhat : ℝ := wlsEstimate (fun i _ ↦ X i) (fun i _ ↦ W i) n ()
  let S : ℝ := ∑ i ∈ Finset.range n, (W i)⁻¹
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i hi ↦ inv_pos.mpr (hW i (Finset.mem_range.mp hi)))
      ⟨0, Finset.mem_range.mpr hn⟩
  have hμhat_mul : μhat * S = ∑ i ∈ Finset.range n, X i / W i := by
    dsimp only [μhat, S]
    rw [wlsEstimate_def, invWeightSum_def, div_mul_cancel₀ _ hS_pos.ne']
  have hcross : ∑ i ∈ Finset.range n, (X i - μhat) / W i = 0 := by
    calc ∑ i ∈ Finset.range n, (X i - μhat) / W i
        = (∑ i ∈ Finset.range n, X i / W i) -
            ∑ i ∈ Finset.range n, μhat * (W i)⁻¹ := by
          simp_rw [sub_div, Finset.sum_sub_distrib, div_eq_mul_inv]
      _ = (∑ i ∈ Finset.range n, X i / W i) - μhat * S := by
          rw [← Finset.mul_sum]
      _ = 0 := by rw [hμhat_mul, sub_self]
  have hterm : ∀ i ∈ Finset.range n,
      (X i - μ') ^ 2 / W i =
        (X i - μhat) ^ 2 / W i + 2 * (μhat - μ') * ((X i - μhat) / W i) +
          (μhat - μ') ^ 2 * (W i)⁻¹ := fun i _ ↦ by
    rw [show X i - μ' = (X i - μhat) + (μhat - μ') by ring, div_eq_mul_inv]
    ring
  rw [wlsObjective_def, wlsObjective_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero, ← Finset.mul_sum,
    mul_comm ((μhat - μ') ^ 2) _]

/-- For `n ≥ 1` and positive weights, `wlsEstimate` is the unique strict global minimizer of
`wlsObjective` (`eq:objective`, `eq:MLE`). -/
theorem wlsEstimate_unique_min_wlsObjective {X W : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hW : ∀ i < n, 0 < W i) {μ' : ℝ}
    (hne : μ' ≠ wlsEstimate (fun i _ ↦ X i) (fun i _ ↦ W i) n ()) :
    wlsObjective X W n (wlsEstimate (fun i _ ↦ X i) (fun i _ ↦ W i) n ()) <
      wlsObjective X W n μ' := by
  rw [wlsObjective_eq_min_add hn hW μ']
  have hS : 0 < ∑ i ∈ Finset.range n, (W i)⁻¹ :=
    Finset.sum_pos (fun i hi ↦ inv_pos.mpr (hW i (Finset.mem_range.mp hi)))
      ⟨0, Finset.mem_range.mpr hn⟩
  have hdiff : wlsEstimate (fun i _ ↦ X i) (fun i _ ↦ W i) n () - μ' ≠ 0 :=
    sub_ne_zero.mpr hne.symm
  linarith [mul_pos hS (sq_pos_of_ne_zero hdiff)]

/-- Exact relation between the Gaussian log-likelihood and the weighted least squares objective
(`eq:LL`, `eq:objective`). -/
theorem gaussianLogLikelihood_eq_sub {gW : ℝ → ℝ} {X W : ℕ → ℝ} {n : ℕ}
    (hW : ∀ i < n, 0 < W i) (hgW : ∀ i < n, 0 < gW (W i)) (μ' : ℝ) :
    gaussianLogLikelihood gW X W n μ' =
      (∑ i ∈ Finset.range n, Real.log (gW (W i) / (√(W i) * √(2 * π)))) -
        wlsObjective X W n μ' / 2 := by
  rw [gaussianLogLikelihood_def, wlsObjective_def, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hwi : 0 < W i := hW i hin
  have hsw : 0 < √(W i) := Real.sqrt_pos.mpr hwi
  have hsp : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hgwi : 0 < gW (W i) := hgW i hin
  rw [jointDensity_of_pos hwi, gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero, div_pow, Real.sq_sqrt hwi.le]
  rw [Real.log_mul (div_pos hgwi hsw).ne' (mul_pos (inv_pos.mpr hsp) (Real.exp_pos _)).ne',
    Real.log_mul (inv_pos.mpr hsp).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_inv,
    Real.log_div hgwi.ne' hsw.ne', Real.log_div hgwi.ne' (mul_pos hsw hsp).ne',
    Real.log_mul hsw.ne' hsp.ne']
  ring

/-- For `n ≥ 1`, positive weights, and positive density `gW (W i)`, `wlsEstimate` is the unique
strict global maximizer of `gaussianLogLikelihood` (`eq:LL`, `eq:MLE`). -/
theorem wlsEstimate_unique_max_gaussianLogLikelihood {gW : ℝ → ℝ} {X W : ℕ → ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hW : ∀ i < n, 0 < W i) (hgW : ∀ i < n, 0 < gW (W i)) {μ' : ℝ}
    (hne : μ' ≠ wlsEstimate (fun i _ ↦ X i) (fun i _ ↦ W i) n ()) :
    gaussianLogLikelihood gW X W n μ' <
      gaussianLogLikelihood gW X W n (wlsEstimate (fun i _ ↦ X i) (fun i _ ↦ W i) n ()) := by
  rw [gaussianLogLikelihood_eq_sub hW hgW μ', gaussianLogLikelihood_eq_sub hW hgW _]
  linarith [wlsEstimate_unique_min_wlsObjective hn hW hne]

/-! ### 2. Exact Representation (`eq:final-repr`) and Conditional Gaussian Lemma 1 -/

/-- Pivotal normalized error `V_n = (∑_{i<n} Z_i / √W_i) / √S(n)` in `eq:final-repr`. -/
noncomputable def stdNormalScaleError {Ω : Type*} (Z W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Z i ω / √(W i ω)) / √(invWeightSum W n ω)

/-- Definitional unfolding of `stdNormalScaleError`. -/
lemma stdNormalScaleError_def {Ω : Type*} (Z W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stdNormalScaleError Z W n ω =
      (∑ i ∈ Finset.range n, Z i ω / √(W i ω)) / √(invWeightSum W n ω) := by rfl

/-- Measurability of `stdNormalScaleError`. -/
lemma measurable_stdNormalScaleError {Ω : Type*} [MeasurableSpace Ω] {Z W : ℕ → Ω → ℝ}
    (hZ : ∀ i, Measurable (Z i)) (hW : ∀ i, Measurable (W i)) (n : ℕ) :
    Measurable (stdNormalScaleError Z W n) := by
  have heq : stdNormalScaleError Z W n =
      fun ω ↦ (∑ i ∈ Finset.range n, Z i ω / √(W i ω)) / √(invWeightSum W n ω) :=
    funext (stdNormalScaleError_def Z W n)
  rw [heq]
  exact (Finset.measurable_sum _ fun i _ ↦ (hZ i).div (hW i).sqrt).div
    (measurable_invWeightSum hW n).sqrt

/-- Algebraic representation `μ̂_n - μ = (∑_{i<n} Z_i / √W_i) / S(n)`. -/
theorem wlsEstimate_sub_eq_sum_div_invWeightSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X W Z : ℕ → Ω → ℝ} {μ : ℝ} (hiid : IsIidSample P X W Z μ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    wlsEstimate X W n ω - μ =
      (∑ i ∈ Finset.range n, Z i ω / √(W i ω)) / invWeightSum W n ω := by
  have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn ω
  have hterm : ∀ i ∈ Finset.range n,
      X i ω / W i ω = μ * (W i ω)⁻¹ + Z i ω / √(W i ω) := fun i _ ↦ by
    have hwi : 0 < W i ω := hiid.pos_W i ω
    have hsw : 0 < √(W i ω) := Real.sqrt_pos.mpr hwi
    rw [hiid.repr i ω, add_div, mul_div_assoc, div_eq_mul_inv μ,
      show √(W i ω) * (Z i ω / W i ω) = Z i ω / √(W i ω) by
        field_simp [hwi.ne', hsw.ne']; rw [Real.sq_sqrt hwi.le]; ring]
  rw [wlsEstimate_def, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← invWeightSum_def, add_div, mul_div_cancel_right₀ μ hSpos.ne', add_sub_cancel_left]

/-- Exact representation `μ̂_n - μ = V_n / √S(n)` (`eq:final-repr`). -/
theorem wlsEstimate_sub_eq_div_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X W Z : ℕ → Ω → ℝ} {μ : ℝ} (hiid : IsIidSample P X W Z μ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    wlsEstimate X W n ω - μ = stdNormalScaleError Z W n ω / √(invWeightSum W n ω) := by
  have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn ω
  rw [wlsEstimate_sub_eq_sum_div_invWeightSum hiid hn ω, stdNormalScaleError_def, div_div,
    Real.mul_self_sqrt hSpos.le]

private lemma hasLaw_finset_sum_mul_pi_gaussianReal {n : ℕ} (a : Fin n → ℝ)
    (s : Finset (Fin n)) :
    HasLaw (fun z : Fin n → ℝ ↦ ∑ i ∈ s, a i * z i)
      (gaussianReal 0 (NNReal.mk (∑ i ∈ s, a i ^ 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  classical
  let πZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  induction s using Finset.induction_on with
  | empty =>
      have hv0 : NNReal.mk (∑ i ∈ (∅ : Finset (Fin n)), a i ^ 2)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) = 0 := by ext; simp
      rw [hv0, gaussianReal_zero_var]
      simpa using hasLaw_dirac_of_ae_eq (P := πZ) (x := (0 : ℝ)) (ae_of_all _ fun _ ↦ rfl)
  | insert i s hi ih =>
      let f : Fin n → (Fin n → ℝ) → ℝ := fun j z ↦ a j * z j
      have hf_meas : ∀ j, Measurable (f j) :=
        fun j ↦ measurable_const.mul (measurable_pi_apply j)
      have hi_indep : iIndepFun f πZ :=
        iIndepFun_pi (fun j ↦ (measurable_const.mul measurable_id).aemeasurable)
      have hind_sum : IndepFun (∑ j ∈ s, f j) (f i) πZ :=
        hi_indep.indepFun_finsetSum_of_notMem hf_meas hi
      have hcoord : HasLaw (fun z : Fin n → ℝ ↦ z i) (gaussianReal 0 1) πZ :=
        (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
      have hfi_law : HasLaw (f i) (gaussianReal 0 (NNReal.mk (a i ^ 2) (sq_nonneg _))) πZ := by
        simpa [f, mul_one, mul_zero] using gaussianReal_const_mul hcoord (a i)
      have hih : HasLaw (∑ j ∈ s, f j)
          (gaussianReal 0 (NNReal.mk (∑ j ∈ s, a j ^ 2)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) πZ := by
        convert ih using 1
        ext z
        simp [f]
      have hm_ins : Measurable (fun z : Fin n → ℝ ↦ ∑ j ∈ insert i s, a j * z j) :=
        Finset.measurable_sum _ fun j _ ↦ hf_meas j
      refine ⟨hm_ins.aemeasurable, ?_⟩
      have hfun_eq : (fun z : Fin n → ℝ ↦ ∑ j ∈ insert i s, a j * z j) =
          (∑ j ∈ s, f j) + f i := by
        ext z
        simp [f, Finset.sum_insert hi, add_comm]
      have hsum_eq : NNReal.mk (∑ j ∈ insert i s, a j ^ 2)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) =
          NNReal.mk (∑ j ∈ s, a j ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) +
            NNReal.mk (a i ^ 2) (sq_nonneg _) := by
        ext; simp [Finset.sum_insert hi, add_comm]
      rw [hfun_eq, hsum_eq]
      simpa using gaussianReal_add_gaussianReal_of_indepFun hind_sum hih hfi_law

/-- Conditional distribution for deterministic positive weights `w : Fin n → ℝ` (`n ≥ 1`):
under `Measure.pi (fun _ ↦ gaussianReal 0 1)`, the WLS linear combination has law
`gaussianReal μ (∑ (w i)⁻¹)⁻¹` and the standardized sum has law `gaussianReal 0 1`. -/
theorem hasLaw_wlsEstimate_given_weights {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) :
    HasLaw (fun z : Fin n → ℝ ↦ μ + (∑ i : Fin n, z i / √(w i)) / (∑ i : Fin n, (w i)⁻¹))
      (gaussianReal μ (NNReal.mk (∑ i : Fin n, (w i)⁻¹)⁻¹
        (inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hw i)).le))))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) ∧
    HasLaw (fun z : Fin n → ℝ ↦ (∑ i : Fin n, z i / √(w i)) / √(∑ i : Fin n, (w i)⁻¹))
      (gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let S : ℝ := ∑ i : Fin n, (w i)⁻¹
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hw i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum_sq : NNReal.mk (∑ i : Fin n, ((√(w i))⁻¹) ^ 2)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) =
      NNReal.mk S hS_pos.le := by
    ext
    change ∑ i : Fin n, ((√(w i))⁻¹) ^ 2 = ∑ i : Fin n, (w i)⁻¹
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inv_pow, Real.sq_sqrt (hw i).le]
  have hnum : HasLaw (fun z : Fin n → ℝ ↦ ∑ i : Fin n, z i / √(w i))
      (gaussianReal 0 (NNReal.mk S hS_pos.le))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    have hraw :=
      hasLaw_finset_sum_mul_pi_gaussianReal (fun i : Fin n ↦ (√(w i))⁻¹) (Finset.univ : Finset _)
    rw [hsum_sq] at hraw
    simpa only [div_eq_inv_mul] using hraw
  constructor
  · have hdiv := gaussianReal_div_const hnum S
    have hadd := gaussianReal_const_add hdiv μ
    have hv : NNReal.mk S hS_pos.le / NNReal.mk (S ^ 2) (sq_nonneg S) =
        NNReal.mk S⁻¹ (inv_nonneg.mpr hS_pos.le) := by
      ext; simp [sq]
    rw [zero_div, zero_add, hv] at hadd
    exact hadd
  · have hdiv := gaussianReal_div_const hnum (√S)
    have hv : NNReal.mk S hS_pos.le / NNReal.mk ((√S) ^ 2) (sq_nonneg (√S)) = 1 := by
      ext; simp [Real.sq_sqrt hS_pos.le, div_self hS_pos.ne']
    rw [zero_div, hv] at hdiv
    exact hdiv

private lemma map_prodMk_W_Z_fin_and_pos_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (n : ℕ) :
    P.map (fun ω ↦ ((fun ω' (i : Fin n) ↦ W i ω') ω, (fun ω' (i : Fin n) ↦ Z i ω') ω)) =
        (Measure.pi fun _ : Fin n ↦ P.map (W 0)).prod
          (Measure.pi fun _ : Fin n ↦ P.map (Z 0)) ∧
      P.map (fun ω (i : Fin n) ↦ W i ω) = Measure.pi (fun _ : Fin n ↦ P.map (W 0)) ∧
      ∀ᵐ w ∂(Measure.pi fun _ : Fin n ↦ P.map (W 0)), ∀ i : Fin n, 0 < w i := by
  let Wfin : Ω → (Fin n → ℝ) := fun ω i ↦ W i ω
  let Zfin : Ω → (Fin n → ℝ) := fun ω i ↦ Z i ω
  let πW : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P.map (W 0)
  let πZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P.map (Z 0)
  have hmWfin : Measurable Wfin := Measurable.of_eval fun i ↦ hiid.measurable_W i.1
  have hmZfin : Measurable Zfin := Measurable.of_eval fun i ↦ hiid.measurable_Z i.1
  have hWZ_map : P.map (fun ω ↦ (Wfin ω, Zfin ω)) = πW.prod πZ := by
    have hcomp : (fun ω ↦ (Wfin ω, Zfin ω)) = Prod.swap ∘ (fun ω ↦ (Zfin ω, Wfin ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_swap (hmZfin.prodMk hmWfin),
      (hiid.hasLaw_prodMk_Z_W_fin hbasic.indepFun n).map_eq, Measure.prod_swap]
  have hWfin_map : P.map Wfin = πW := by
    have hcomp : Wfin = Prod.fst ∘ (fun ω ↦ (Wfin ω, Zfin ω)) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (hmWfin.prodMk hmZfin), hWZ_map,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hW_pos_ae : ∀ᵐ w ∂πW, ∀ i : Fin n, 0 < w i := by
    rw [← hWfin_map, ae_map_iff hmWfin.aemeasurable]
    · exact ae_of_all P fun ω i ↦ hiid.pos_W i.1 ω
    · simp_rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)
  exact ⟨hWZ_map, hWfin_map, hW_pos_ae⟩

/-- Lemma 1 (`lemma:tech`, `eq:conditional`): for Gaussian `Z ~ N(0, 1)`, the regular conditional
distribution of `wlsEstimate X W n` given `(W_0, ..., W_{n-1})` is a.s.
`N(μ, (∑_{i<n} W_i⁻¹)⁻¹)`. -/
theorem condDistrib_wlsEstimate_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ} {n : ℕ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hZgauss : HasLaw (Z 0) (gaussianReal 0 1) P) (hn : 1 ≤ n) :
    ⇑(condDistrib (wlsEstimate X W n) (fun ω (i : Fin n) ↦ W i ω) P) =ᵐ[
        P.map (fun ω (i : Fin n) ↦ W i ω)]
      fun w ↦ gaussianReal μ (Real.toNNReal (∑ i : Fin n, (w i)⁻¹)⁻¹) := by
  let Wfin : Ω → (Fin n → ℝ) := fun ω i ↦ W i ω
  let Zfin : Ω → (Fin n → ℝ) := fun ω i ↦ Z i ω
  have hmWfin : Measurable Wfin := Measurable.of_eval fun i ↦ hiid.measurable_W i.1
  have hmZfin : Measurable Zfin := Measurable.of_eval fun i ↦ hiid.measurable_Z i.1
  have hmX : ∀ i, Measurable (X i) := hiid.measurable_X
  have hmWLS : Measurable (wlsEstimate X W n) :=
    measurable_wlsEstimate hmX hiid.measurable_W n
  let πZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let πW : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P.map (W 0)
  obtain ⟨hWZ_map, hWfin_map, hW_pos_ae⟩ := map_prodMk_W_Z_fin_and_pos_ae hbasic hiid n
  change P.map (fun ω ↦ (Wfin ω, Zfin ω)) =
    πW.prod (Measure.pi fun _ : Fin n ↦ P.map (Z 0)) at hWZ_map
  rw [hZgauss.map_eq] at hWZ_map
  let Φ : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × ℝ := fun p ↦
    (p.1, μ + (∑ i : Fin n, p.2 i / √(p.1 i)) / (∑ i : Fin n, (p.1 i)⁻¹))
  have hmΦ : Measurable Φ :=
    measurable_fst.prodMk (measurable_const.add
      ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
        |>.div ((measurable_pi_apply i).comp measurable_fst).sqrt).div
        (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp measurable_fst).inv)))
  have hcomp_WLS : (fun ω ↦ (Wfin ω, wlsEstimate X W n ω)) =
      Φ ∘ (fun ω ↦ (Wfin ω, Zfin ω)) := by
    ext ω
    · rfl
    · dsimp only [Function.comp_apply, Φ, Wfin, Zfin]
      rw [← sub_eq_iff_eq_add', wlsEstimate_sub_eq_sum_div_invWeightSum hiid hn ω,
        invWeightSum_def, Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω / √(W i ω)),
        Fin.sum_univ_eq_sum_range (fun i ↦ (W i ω)⁻¹)]
  let κ : Kernel (Fin n → ℝ) ℝ :=
    Kernel.mk (fun w ↦ gaussianReal μ (Real.toNNReal (∑ i : Fin n, (w i)⁻¹)⁻¹))
      (measurable_gaussianReal.comp (measurable_const.prodMk
        (measurable_real_toNNReal.comp
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).inv).inv)))
  have : IsMarkovKernel κ := ⟨fun w ↦ by
    change IsProbabilityMeasure (gaussianReal μ (Real.toNNReal (∑ i : Fin n, (w i)⁻¹)⁻¹))
    infer_instance⟩
  have hκ_eq : P.map (fun ω ↦ (Wfin ω, wlsEstimate X W n ω)) = P.map Wfin ⊗ₘ κ := by
    rw [hcomp_WLS, ← Measure.map_map hmΦ (hmWfin.prodMk hmZfin), hWZ_map, hWfin_map]
    refine Measure.ext fun S hS ↦ ?_
    classical
    rw [Measure.map_apply hmΦ hS, ← lintegral_indicator_one (hmΦ hS),
      Measure.compProd_apply hS]
    have h_ind_eq : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
        (Φ ⁻¹' S).indicator 1 p = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ p) :=
      fun p ↦ by rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage]; rfl
    rw [lintegral_congr h_ind_eq]
    have hm_comp : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ p)) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS).comp hmΦ
    rw [lintegral_prod _ hm_comp.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hW_pos_ae] with w hw
    have hlaw_w := (hasLaw_wlsEstimate_given_weights hn μ hw).1
    have hmap_w : πZ.map (fun z ↦ (Φ (w, z)).2) = κ w := by
      have heq_var : NNReal.mk (∑ i : Fin n, (w i)⁻¹)⁻¹
            (inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hw i)).le)) =
          Real.toNNReal (∑ i : Fin n, (w i)⁻¹)⁻¹ := by
        ext
        simp [inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (hw i)).le)]
      change (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
          (fun z : Fin n → ℝ ↦ μ + (∑ i : Fin n, z i / √(w i)) / (∑ i : Fin n, (w i)⁻¹)) =
        gaussianReal μ (Real.toNNReal (∑ i : Fin n, (w i)⁻¹)⁻¹)
      rw [← heq_var]
      exact hlaw_w.map_eq
    have hm_slice : Measurable (fun y : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, y)) :=
      (measurable_one.indicator hS).comp (measurable_const.prodMk measurable_id)
    have hm_z : Measurable (fun z : Fin n → ℝ ↦ (Φ (w, z)).2) :=
      hmΦ.snd.comp (measurable_const.prodMk measurable_id)
    calc ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ (w, z)) ∂πZ
        = ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, (Φ (w, z)).2) ∂πZ := rfl
      _ = ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, y) ∂(πZ.map fun z ↦ (Φ (w, z)).2) :=
          (lintegral_map hm_slice hm_z).symm
      _ = ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, y) ∂(κ w) := by rw [hmap_w]
      _ = κ w (Prod.mk w ⁻¹' S) := by
          rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
          refine lintegral_congr fun y ↦ ?_
          rw [Set.indicator_apply, Set.indicator_apply]; rfl
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hmWfin hmWLS hκ_eq

/-- Exact normal scale-error representation (`eq:final-repr`): when `Z_0 ~ N(0, 1)` and `n ≥ 1`,
`stdNormalScaleError Z W n` has law `N(0, 1)` and is independent of `(W_0, ..., W_{n-1})`. -/
theorem hasLaw_and_indepFun_stdNormalScaleError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ} {n : ℕ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hZgauss : HasLaw (Z 0) (gaussianReal 0 1) P) (hn : 1 ≤ n) :
    HasLaw (stdNormalScaleError Z W n) (gaussianReal 0 1) P ∧
      IndepFun (stdNormalScaleError Z W n) (fun ω (i : Fin n) ↦ W i ω) P := by
  let Wfin : Ω → (Fin n → ℝ) := fun ω i ↦ W i ω
  let Zfin : Ω → (Fin n → ℝ) := fun ω i ↦ Z i ω
  have hmWfin : Measurable Wfin := Measurable.of_eval fun i ↦ hiid.measurable_W i.1
  have hmZfin : Measurable Zfin := Measurable.of_eval fun i ↦ hiid.measurable_Z i.1
  have hmV : Measurable (stdNormalScaleError Z W n) :=
    measurable_stdNormalScaleError hiid.measurable_Z hiid.measurable_W n
  let πZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let πW : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P.map (W 0)
  obtain ⟨hWZ_map, hWfin_map, hW_pos_ae⟩ := map_prodMk_W_Z_fin_and_pos_ae hbasic hiid n
  change P.map (fun ω ↦ (Wfin ω, Zfin ω)) =
    πW.prod (Measure.pi fun _ : Fin n ↦ P.map (Z 0)) at hWZ_map
  rw [hZgauss.map_eq] at hWZ_map
  let Φ' : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × ℝ := fun p ↦
    (p.1, (∑ i : Fin n, p.2 i / √(p.1 i)) / √(∑ i : Fin n, (p.1 i)⁻¹))
  have hmΦ' : Measurable Φ' :=
    measurable_fst.prodMk
      ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
        |>.div ((measurable_pi_apply i).comp measurable_fst).sqrt).div
        (Finset.measurable_sum _ fun i _ ↦
          ((measurable_pi_apply i).comp measurable_fst).inv).sqrt)
  have hcomp_V : (fun ω ↦ (Wfin ω, stdNormalScaleError Z W n ω)) =
      Φ' ∘ (fun ω ↦ (Wfin ω, Zfin ω)) := by
    ext ω
    · rfl
    · dsimp only [Function.comp_apply, Φ', Wfin, Zfin]
      rw [stdNormalScaleError_def, invWeightSum_def,
        Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω / √(W i ω)),
        Fin.sum_univ_eq_sum_range (fun i ↦ (W i ω)⁻¹)]
  have hjoint : HasLaw (fun ω ↦ (Wfin ω, stdNormalScaleError Z W n ω))
      (πW.prod (gaussianReal 0 1)) P := by
    refine ⟨(hmWfin.prodMk hmV).aemeasurable, ?_⟩
    rw [hcomp_V, ← Measure.map_map hmΦ' (hmWfin.prodMk hmZfin), hWZ_map]
    refine Measure.ext fun S hS ↦ ?_
    classical
    rw [Measure.map_apply hmΦ' hS, ← lintegral_indicator_one (hmΦ' hS),
      Measure.prod_apply hS]
    have h_ind_eq : ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
        (Φ' ⁻¹' S).indicator 1 p = S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ' p) :=
      fun p ↦ by rw [Set.indicator_apply, Set.indicator_apply, Set.mem_preimage]; rfl
    rw [lintegral_congr h_ind_eq]
    have hm_comp : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ' p)) :=
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS).comp hmΦ'
    rw [lintegral_prod _ hm_comp.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hW_pos_ae] with w hw
    have hlaw_w := (hasLaw_wlsEstimate_given_weights hn μ hw).2
    have hm_slice : Measurable (fun y : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, y)) :=
      (measurable_one.indicator hS).comp (measurable_const.prodMk measurable_id)
    have hm_z : Measurable (fun z : Fin n → ℝ ↦ (Φ' (w, z)).2) :=
      hmΦ'.snd.comp (measurable_const.prodMk measurable_id)
    calc ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Φ' (w, z)) ∂πZ
        = ∫⁻ z, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, (Φ' (w, z)).2) ∂πZ := rfl
      _ = ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, y) ∂(πZ.map fun z ↦ (Φ' (w, z)).2) :=
          (lintegral_map hm_slice hm_z).symm
      _ = ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (w, y) ∂(gaussianReal 0 1) := by
          rw [hlaw_w.map_eq]
      _ = gaussianReal 0 1 (Prod.mk w ⁻¹' S) := by
          rw [← lintegral_indicator_one (measurable_prodMk_left hS)]
          refine lintegral_congr fun y ↦ ?_
          rw [Set.indicator_apply, Set.indicator_apply]; rfl
  have hV_law : HasLaw (stdNormalScaleError Z W n) (gaussianReal 0 1) P := by
    refine ⟨hmV.aemeasurable, ?_⟩
    have hcomp_snd : stdNormalScaleError Z W n =
        Prod.snd ∘ (fun ω ↦ (Wfin ω, stdNormalScaleError Z W n ω)) := rfl
    rw [hcomp_snd, ← Measure.map_map measurable_snd (hmWfin.prodMk hmV), hjoint.map_eq,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hW_law : HasLaw Wfin πW P := ⟨hmWfin.aemeasurable, hWfin_map⟩
  have hind_WV : IndepFun Wfin (stdNormalScaleError Z W n) P :=
    (indepFun_iff_hasLaw_prodMk_prod hW_law hV_law).mpr hjoint
  exact ⟨hV_law, hind_WV.symm⟩

/-- Corollary of `hasLaw_and_indepFun_stdNormalScaleError`: `stdNormalScaleError Z W n` is
independent of the precision sum `invWeightSum W n`. -/
theorem indepFun_stdNormalScaleError_invWeightSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ}
    {μ : ℝ} {n : ℕ} (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ)
    (hZgauss : HasLaw (Z 0) (gaussianReal 0 1) P) (hn : 1 ≤ n) :
    IndepFun (stdNormalScaleError Z W n) (invWeightSum W n) P := by
  have hind := (hasLaw_and_indepFun_stdNormalScaleError hbasic hiid hZgauss hn).2
  have heq : invWeightSum W n =
      (fun w : Fin n → ℝ ↦ ∑ i : Fin n, (w i)⁻¹) ∘ (fun ω (i : Fin n) ↦ W i ω) := by
    ext ω
    dsimp only [Function.comp_apply]
    rw [invWeightSum_def, Fin.sum_univ_eq_sum_range (fun i ↦ (W i ω)⁻¹)]
  rw [heq]
  exact hind.comp measurable_id
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).inv)

/-! ### 3. General-Case Conditional Chebyshev Bound -/

private lemma integrable_sq_and_integral_sq_stdNormalScaleError {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ}
    {μ : ℝ} {n : ℕ} (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ) (hn : 1 ≤ n) :
    Integrable (fun ω ↦ (stdNormalScaleError Z W n ω) ^ 2) P ∧
      ∫ ω, (stdNormalScaleError Z W n ω) ^ 2 ∂P = 1 := by
  let Wfin : Ω → (Fin n → ℝ) := fun ω i ↦ W i ω
  let Zfin : Ω → (Fin n → ℝ) := fun ω i ↦ Z i ω
  have hmWfin : Measurable Wfin := Measurable.of_eval fun i ↦ hiid.measurable_W i.1
  have hmZfin : Measurable Zfin := Measurable.of_eval fun i ↦ hiid.measurable_Z i.1
  have hmV : Measurable (stdNormalScaleError Z W n) :=
    measurable_stdNormalScaleError hiid.measurable_Z hiid.measurable_W n
  let μZ : Measure ℝ := P.map (Z 0)
  let πZ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ μZ
  let πW : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P.map (W 0)
  obtain ⟨hWZ_map, _, hW_pos_ae⟩ := map_prodMk_W_Z_fin_and_pos_ae hbasic hiid n
  let V : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun w z ↦
    (∑ i : Fin n, z i / √(w i)) / √(∑ i : Fin n, (w i)⁻¹)
  have hmV_prod : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ V p.1 p.2) :=
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd
      |>.div ((measurable_pi_apply i).comp measurable_fst).sqrt).div
      (Finset.measurable_sum _ fun i _ ↦ ((measurable_pi_apply i).comp measurable_fst).inv).sqrt
  have hcoord_eval : ∀ i : Fin n, MeasurePreserving (Function.eval i) πZ μZ :=
    fun i ↦ measurePreserving_eval (fun _ : Fin n ↦ μZ) i
  have hcoord_int : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ ↦ z i) πZ := fun i ↦ by
    have hmp := (hcoord_eval i).integrable_comp_of_integrable (g := id)
    have hid : Integrable id μZ :=
      (integrable_map_measure aestronglyMeasurable_id (hbasic.measurable_Z.aemeasurable)).mpr
        hbasic.integrable_Z
    exact hmp hid
  have hcoord_sq_int : ∀ i : Fin n, Integrable (fun z : Fin n → ℝ ↦ (z i) ^ 2) πZ := fun i ↦ by
    have hmp := (hcoord_eval i).integrable_comp_of_integrable (g := fun x : ℝ ↦ x ^ 2)
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) μZ :=
      (integrable_map_measure (continuous_pow 2).aestronglyMeasurable
        (hbasic.measurable_Z.aemeasurable)).mpr hbasic.integrable_Z_sq
    exact hmp hsq
  have hcoord_mean : ∀ i : Fin n, ∫ z : Fin n → ℝ, z i ∂πZ = 0 := fun i ↦ by
    have hmap_i : πZ.map (fun z : Fin n → ℝ ↦ z i) = μZ := (hcoord_eval i).map_eq
    have hm_i : Measurable (fun z : Fin n → ℝ ↦ z i) := measurable_pi_apply i
    have h_int_eq : ∫ z : Fin n → ℝ, z i ∂πZ =
        ∫ x : ℝ, id x ∂(πZ.map (fun z : Fin n → ℝ ↦ z i)) :=
      (integral_map (f := (id : ℝ → ℝ)) hm_i.aemeasurable aestronglyMeasurable_id).symm
    rw [h_int_eq, hmap_i]
    change ∫ x : ℝ, id x ∂(P.map (Z 0)) = 0
    rw [integral_map hbasic.measurable_Z.aemeasurable aestronglyMeasurable_id]
    exact hbasic.integral_Z
  have hcoord_sq_mean : ∀ i : Fin n, ∫ z : Fin n → ℝ, (z i) ^ 2 ∂πZ = 1 := fun i ↦ by
    have hmap_i : πZ.map (fun z : Fin n → ℝ ↦ z i) = μZ := (hcoord_eval i).map_eq
    have hm_i : Measurable (fun z : Fin n → ℝ ↦ z i) := measurable_pi_apply i
    have h_int_eq : ∫ z : Fin n → ℝ, (z i) ^ 2 ∂πZ =
        ∫ x : ℝ, x ^ 2 ∂(πZ.map (fun z : Fin n → ℝ ↦ z i)) :=
      (integral_map (f := fun x : ℝ ↦ x ^ 2) hm_i.aemeasurable
        (continuous_pow 2).aestronglyMeasurable).symm
    rw [h_int_eq, hmap_i]
    change ∫ x, x ^ 2 ∂(P.map (Z 0)) = 1
    rw [integral_map hbasic.measurable_Z.aemeasurable (continuous_pow 2).aestronglyMeasurable]
    exact hbasic.integral_Z_sq
  have hind_coord : iIndepFun (fun i (z : Fin n → ℝ) ↦ z i) πZ :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hslice_int : ∀ w : Fin n → ℝ, (∀ i, 0 < w i) →
      Integrable (fun z : Fin n → ℝ ↦ (V w z) ^ 2) πZ ∧
        ∫ z : Fin n → ℝ, (V w z) ^ 2 ∂πZ = 1 := fun w hw ↦ by
    let S : ℝ := ∑ i : Fin n, (w i)⁻¹
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hw i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let c : Fin n → ℝ := fun i ↦ (√(w i) * √S)⁻¹
    have hV_eq : ∀ z : Fin n → ℝ, V w z = ∑ i : Fin n, c i * z i := fun z ↦ by
      dsimp only [V, c, S]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_div, div_eq_mul_inv, mul_comm (z i)]
    have hsq_eq : (fun z : Fin n → ℝ ↦ (V w z) ^ 2) =
        fun z ↦ ∑ i : Fin n, ∑ j : Fin n, (c i * c j) * (z i * z j) := by
      ext z
      rw [hV_eq z, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hij_int : ∀ i j : Fin n,
        Integrable (fun z : Fin n → ℝ ↦ (c i * c j) * (z i * z j)) πZ := fun i j ↦ by
      refine Integrable.const_mul ?_ _
      by_cases hij : i = j
      · subst hij; simpa only [sq] using hcoord_sq_int i
      · exact IndepFun.integrable_mul (hind_coord.indepFun hij) (hcoord_int i) (hcoord_int j)
    have hij_val : ∀ i j : Fin n,
        ∫ z : Fin n → ℝ, (c i * c j) * (z i * z j) ∂πZ = if i = j then (c i) ^ 2 else 0 :=
      fun i j ↦ by
        rw [integral_const_mul]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ← sq, hcoord_sq_mean i, mul_one]
        · simp only [hij, ↓reduceIte]
          have hmul := IndepFun.integral_mul_eq_mul_integral (hind_coord.indepFun hij)
            (hcoord_int i).aestronglyMeasurable (hcoord_int j).aestronglyMeasurable
          change ∫ z : Fin n → ℝ, (fun z' ↦ z' i) z * (fun z' ↦ z' j) z ∂πZ = _ at hmul
          rw [hmul, hcoord_mean i, hcoord_mean j, mul_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · rw [hsq_eq]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j
    · rw [hsq_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hij_int i j]
      calc ∑ i : Fin n, ∫ z : Fin n → ℝ, ∑ j : Fin n, (c i * c j) * (z i * z j) ∂πZ
          = ∑ i : Fin n, ∑ j : Fin n, ∫ z : Fin n → ℝ, (c i * c j) * (z i * z j) ∂πZ := by
            refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hij_int i j
        _ = ∑ i : Fin n, ∑ j : Fin n, if i = j then (c i) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hij_val i j
        _ = ∑ i : Fin n, (c i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ by simp
        _ = (∑ i : Fin n, (w i)⁻¹) / S := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [c]
            rw [inv_pow, mul_pow, Real.sq_sqrt (hw i).le, Real.sq_sqrt hS_pos.le, mul_inv,
              div_eq_mul_inv]
        _ = 1 := div_self hS_pos.ne'
  have hV_comp : (fun ω ↦ (stdNormalScaleError Z W n ω) ^ 2) =
      (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (V p.1 p.2) ^ 2) ∘
        (fun ω ↦ (Wfin ω, Zfin ω)) := by
    ext ω
    dsimp only [Function.comp_apply, V, Wfin, Zfin]
    rw [stdNormalScaleError_def, invWeightSum_def,
      Fin.sum_univ_eq_sum_range (fun i ↦ Z i ω / √(W i ω)),
      Fin.sum_univ_eq_sum_range (fun i ↦ (W i ω)⁻¹)]
  have hlint : ∫⁻ ω, ENNReal.ofReal ((stdNormalScaleError Z W n ω) ^ 2) ∂P = 1 := by
    have hpt : ∀ ω, (stdNormalScaleError Z W n ω) ^ 2 = (V (Wfin ω) (Zfin ω)) ^ 2 :=
      fun ω ↦ congrFun hV_comp ω
    simp_rw [hpt]
    have hm_sq :
        Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal ((V p.1 p.2) ^ 2)) :=
      (hmV_prod.pow_const 2).ennreal_ofReal
    change ∫⁻ ω, (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ENNReal.ofReal ((V p.1 p.2) ^ 2))
        (Wfin ω, Zfin ω) ∂P = 1
    rw [← lintegral_map hm_sq (hmWfin.prodMk hmZfin), hWZ_map,
      lintegral_prod _ hm_sq.aemeasurable]
    have hae : (fun w ↦ ∫⁻ z, ENNReal.ofReal ((V w z) ^ 2) ∂πZ) =ᵐ[πW] fun _ ↦ 1 := by
      filter_upwards [hW_pos_ae] with w hw
      obtain ⟨hw_int, hw_eq⟩ := hslice_int w hw
      rw [← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ fun z ↦ sq_nonneg _), hw_eq,
        ENNReal.ofReal_one]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have h_int_sq : Integrable (fun ω ↦ (stdNormalScaleError Z W n ω) ^ 2) P := by
    refine ⟨(hmV.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ ω, ‖(stdNormalScaleError Z W n ω) ^ 2‖ₑ ∂P =
        ∫⁻ ω, ENNReal.ofReal ((stdNormalScaleError Z W n ω) ^ 2) ∂P :=
      lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [heq, hlint]
    exact ENNReal.one_lt_top
  refine ⟨h_int_sq, ?_⟩
  have h1 := hlint
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_sq (ae_of_all _ fun ω ↦ sq_nonneg _),
    ← ENNReal.ofReal_one] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω ↦ sq_nonneg _) zero_le_one).mp h1

/-- Conditional Chebyshev inequality (`eq:est-1`): for general noise `Z` with `E[Z] = 0` and
`E[Z^2] = 1`, `P(√S(n) |μ̂_n - μ| ≥ M) ≤ 1 / M^2`. -/
theorem measureReal_sqrt_invWeightSum_mul_abs_sub_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ}
    {μ : ℝ} {n : ℕ} (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW)
    (hiid : IsIidSample P X W Z μ) (hn : 1 ≤ n) {M : ℝ} (hM : 0 < M) :
    P.real {ω | M ≤ √(invWeightSum W n ω) * |wlsEstimate X W n ω - μ|} ≤ 1 / M ^ 2 := by
  obtain ⟨h_int_sq, h_eq_one⟩ := integrable_sq_and_integral_sq_stdNormalScaleError hbasic hiid hn
  have h_norm_eq : ∀ ω, √(invWeightSum W n ω) * |wlsEstimate X W n ω - μ| =
      ‖stdNormalScaleError Z W n ω‖ := fun ω ↦ by
    have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn ω
    rw [wlsEstimate_sub_eq_div_sqrt hiid hn ω, abs_div,
      abs_of_pos (Real.sqrt_pos.mpr hSpos),
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr hSpos).ne', Real.norm_eq_abs]
  have h_norm_sq : Integrable (fun ω ↦ ‖stdNormalScaleError Z W n ω‖ ^ 2) P := by
    simpa only [Real.norm_eq_abs, sq_abs] using h_int_sq
  have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq h_norm_sq hM
  simp only [Real.norm_eq_abs, sq_abs, h_eq_one] at hcheb
  have hset : {ω | M ≤ √(invWeightSum W n ω) * |wlsEstimate X W n ω - μ|} =
      {ω | M ≤ ‖stdNormalScaleError Z W n ω‖} := by
    ext ω
    simp only [mem_ofPred_eq, h_norm_eq ω]
  rw [hset, Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb

/-- Probability splitting bound for Theorem 2:
`P(√c |μ̂_n - μ| ≥ ε) ≤ δ / ε^2 + P(c / S(n) > δ)`. -/
theorem measureReal_abs_sub_ge_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ} {n : ℕ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (hn : 1 ≤ n) {c δ ε : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hε : 0 < ε) :
    P.real {ω | ε ≤ √c * |wlsEstimate X W n ω - μ|} ≤
      δ / ε ^ 2 + P.real {ω | δ < c / invWeightSum W n ω} := by
  have hsub : {ω | ε ≤ √c * |wlsEstimate X W n ω - μ|} ⊆
      {ω | ε / √δ ≤ √(invWeightSum W n ω) * |wlsEstimate X W n ω - μ|} ∪
        {ω | δ < c / invWeightSum W n ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_cases hgt : δ < c / invWeightSum W n ω
    · exact Or.inr hgt
    · left
      have hle : c / invWeightSum W n ω ≤ δ := not_lt.mp hgt
      have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn ω
      have hsw_pos : 0 < √(invWeightSum W n ω) := Real.sqrt_pos.mpr hSpos
      have hsqrt_le : √c / √(invWeightSum W n ω) ≤ √δ := by
        rw [← Real.sqrt_div hc.le]
        exact Real.sqrt_le_sqrt hle
      have heq : √c * |wlsEstimate X W n ω - μ| =
          (√c / √(invWeightSum W n ω)) *
            (√(invWeightSum W n ω) * |wlsEstimate X W n ω - μ|) := by
        field_simp [hsw_pos.ne']
      have hmul : √c * |wlsEstimate X W n ω - μ| ≤
          √δ * (√(invWeightSum W n ω) * |wlsEstimate X W n ω - μ|) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_right hsqrt_le (mul_nonneg hsw_pos.le (abs_nonneg _))
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hδ)).mpr (by linarith)
  have hcheb := measureReal_sqrt_invWeightSum_mul_abs_sub_ge_le hbasic hiid hn
    (div_pos hε (Real.sqrt_pos.mpr hδ))
  have hsimp : 1 / (ε / √δ) ^ 2 = δ / ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt hδ.le, one_div_div]
  rw [hsimp] at hcheb
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hcheb le_rfl))

/-! ### 4. Infinite Fisher Information Lemma 3 (`lemma:Fisher`) -/

/-- A differentiable function `f : ℝ → ℝ` with Lebesgue-a.e. zero derivative is constant. -/
lemma isConst_of_differentiable_deriv_ae_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hderiv : deriv f =ᵐ[volume] 0) (a b : ℝ) : f a = f b := by
  by_contra hne
  suffices hlt : ∀ x y : ℝ, f x < f y → False by
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hlt a b hab
    · exact hlt b a hba
  intro x y hxy
  have hha : volume (f '' Set.univ) ≤
      ∫⁻ z in Set.univ,
        ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (deriv f z)).det| :=
    MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume MeasurableSet.univ
      fun z _ ↦ (hf z).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  have hdet : (fun z ↦ ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (deriv f z)).det|) =
      fun z ↦ ENNReal.ofReal |deriv f z| := by
    ext z
    rw [ContinuousLinearMap.det_toSpanSingleton]
  have hae0 : (fun z ↦ ENNReal.ofReal |deriv f z|) =ᵐ[volume] 0 := by
    filter_upwards [hderiv] with z hz
    simp [hz]
  rw [setLIntegral_univ, hdet, lintegral_congr_ae hae0] at hha
  simp only [Pi.zero_apply, lintegral_zero] at hha
  have himg_zero : volume (f '' Set.univ) = 0 := le_antisymm hha zero_le
  have hivt : Icc (f x) (f y) ⊆ f '' Set.univ := by
    have hsub := intermediate_value_uIcc (hf.continuous.continuousOn) (a := x) (b := y)
    have hIcc : Icc (f x) (f y) ⊆ Set.uIcc (f x) (f y) := Icc_subset_uIcc
    exact hIcc.trans (hsub.trans (Set.image_mono (Set.subset_univ _)))
  have hpos : 0 < volume (Icc (f x) (f y)) := by
    rw [Real.volume_Icc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hxy
  have hle0 : volume (Icc (f x) (f y)) ≤ 0 := (measure_mono hivt).trans_eq himg_zero
  exact not_lt_of_ge hle0 hpos

/-- Lemma 3 (`lemma:Fisher`): if `gZ` is differentiable and `E[1/W] = ∞`, then the Fisher
information `fisherInfoENN P Z W gZ μ` is `∞`. -/
theorem fisherInfoENN_eq_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) (hdiff : Differentiable ℝ gZ)
    (htop : expInvWENN P W = ⊤) (μ : ℝ) :
    fisherInfoENN P Z W gZ μ = ⊤ := by
  rw [fisherInfoENN_eq_lintegral P hbasic.pos_W gZ μ]
  let ψ : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal w⁻¹
  let φ : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((deriv (Real.log ∘ gZ) z) ^ 2)
  have hmψ : Measurable ψ := measurable_inv.ennreal_ofReal
  have hmφ : Measurable φ := ((measurable_deriv (Real.log ∘ gZ)).pow_const 2).ennreal_ofReal
  have hZW : HasLaw (fun ω ↦ (W ω, Z ω)) ((P.map W).prod (P.map Z)) P := by
    have hWlaw : HasLaw W (P.map W) P := ⟨hbasic.measurable_W.aemeasurable, rfl⟩
    have hZlaw : HasLaw Z (P.map Z) P := ⟨hbasic.measurable_Z.aemeasurable, rfl⟩
    exact (indepFun_iff_hasLaw_prodMk_prod hWlaw hZlaw).mp hbasic.indepFun.symm
  have hprod : fisherInfoENN P Z W gZ μ =
      expInvWENN P W * ∫⁻ ω, φ (Z ω) ∂P := by
    have heq : (fun ω ↦ ENNReal.ofReal ((W ω)⁻¹ * (deriv (Real.log ∘ gZ) (Z ω)) ^ 2)) =
        fun ω ↦ ψ (W ω) * φ (Z ω) := by
      ext ω
      dsimp only [ψ, φ]
      exact ENNReal.ofReal_mul (inv_pos.mpr (hbasic.pos_W ω)).le
    rw [fisherInfoENN_eq_lintegral P hbasic.pos_W gZ μ, heq]
    have hmap : ∫⁻ ω, ψ (W ω) * φ (Z ω) ∂P =
        ∫⁻ p : ℝ × ℝ, ψ p.1 * φ p.2 ∂((P.map W).prod (P.map Z)) := by
      have hm_prod : Measurable (fun p : ℝ × ℝ ↦ ψ p.1 * φ p.2) :=
        (hmψ.comp measurable_fst).mul (hmφ.comp measurable_snd)
      change ∫⁻ ω, (fun p : ℝ × ℝ ↦ ψ p.1 * φ p.2) (W ω, Z ω) ∂P = _
      rw [← hZW.map_eq, lintegral_map hm_prod (hbasic.measurable_W.prodMk hbasic.measurable_Z)]
    rw [hmap, lintegral_prod_mul hmψ.aemeasurable hmφ.aemeasurable,
      lintegral_map hmψ hbasic.measurable_W, lintegral_map hmφ hbasic.measurable_Z,
      ← expInvWENN_def]
  rw [← fisherInfoENN_eq_lintegral P hbasic.pos_W gZ μ, hprod, htop]
  refine ENNReal.top_mul ?_
  intro hzero
  change ∫⁻ ω, (φ ∘ Z) ω ∂P = 0 at hzero
  rw [lintegral_eq_zero_iff (hmφ.comp hbasic.measurable_Z)] at hzero
  have hae_deriv_P : ∀ᵐ ω ∂P, deriv (Real.log ∘ gZ) (Z ω) = 0 := by
    filter_upwards [hzero] with ω hω
    dsimp only [φ, Function.comp_apply] at hω
    have hsq : (deriv (Real.log ∘ gZ) (Z ω)) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hae_deriv_map : ∀ᵐ z ∂(P.map Z), deriv (Real.log ∘ gZ) z = 0 := by
    rw [ae_map_iff hbasic.measurable_Z.aemeasurable
      (measurableSet_eq_fun (measurable_deriv _) (measurable_const (a := (0 : ℝ))))]
    exact hae_deriv_P
  have hac : volume ≪ P.map Z := by
    rw [hbasic.hasLaw_Z.map_eq]
    exact withDensity_absolutelyContinuous'
      hbasic.continuous_gZ.measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z ↦ (ENNReal.ofReal_pos.mpr (hbasic.pos_gZ z)).ne')
  have hae_deriv_vol : deriv (Real.log ∘ gZ) =ᵐ[volume] 0 := hac.ae_eq hae_deriv_map
  have hlog_diff : Differentiable ℝ (Real.log ∘ gZ) :=
    fun z ↦ (Real.differentiableAt_log (hbasic.pos_gZ z).ne').comp z (hdiff z)
  have hgZ_const : ∀ z : ℝ, gZ z = gZ 0 := fun z ↦ by
    have hlog_eq := isConst_of_differentiable_deriv_ae_zero hlog_diff hae_deriv_vol z 0
    exact Real.log_injOn_pos (hbasic.pos_gZ z) (hbasic.pos_gZ 0) hlog_eq
  have hint_const : Integrable (fun _ : ℝ ↦ gZ 0) volume :=
    hbasic.integrable_gZ.congr (ae_of_all _ hgZ_const)
  have hfin_vol : IsFiniteMeasure (volume : Measure ℝ) :=
    (integrable_const_iff_isFiniteMeasure (hbasic.pos_gZ 0).ne').mp hint_const
  exact absurd hfin_vol.measure_univ_lt_top (by simp)

private lemma le_of_continuous_withDensity_eq {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_cont : Continuous g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (heq : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) (x₀ : ℝ) :
    f x₀ ≤ g x₀ := by
  by_contra hlt
  have hlt' : g x₀ < f x₀ := lt_of_not_ge hlt
  obtain ⟨δ, hδ, hδ_lt⟩ :=
    Metric.continuousAt_iff.mp ((hf_cont.sub hg_cont).continuousAt (x := x₀))
      ((f x₀ - g x₀) / 2) (half_pos (sub_pos.mpr hlt'))
  have hsub_pos : ∀ x ∈ Ioo (x₀ - δ) (x₀ + δ), 0 < f x - g x := fun x hx ↦ by
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2]
    have hbd := abs_lt.mp (by simpa [Real.dist_eq] using hδ_lt hdist)
    linarith
  let I : Set ℝ := Ioo (x₀ - δ) (x₀ + δ)
  have hint_f : IntegrableOn f I volume :=
    hf_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_g : IntegrableOn g I volume :=
    hg_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint_sub : IntegrableOn (fun x ↦ f x - g x) I volume := hint_f.sub hint_g
  have hpos_int : 0 < ∫ x in I, (f x - g x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ (hsub_pos x hx).le) hint_sub]
    refine lt_of_lt_of_le ?_
      (measure_mono fun x hx ↦ ⟨(hsub_pos x hx).ne', hx⟩)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  have hlt_int : ∫ x in I, g x < ∫ x in I, f x := by
    rw [← sub_pos, ← integral_sub hint_f hint_g]
    exact hpos_int
  have hmeas_eq := congrArg (fun μ : Measure ℝ ↦ μ I) heq
  rw [withDensity_apply _ measurableSet_Ioo, withDensity_apply _ measurableSet_Ioo,
    ← ofReal_integral_eq_lintegral_ofReal hint_f
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ hf_nn x),
    ← ofReal_integral_eq_lintegral_ofReal hint_g
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦ hg_nn x)] at hmeas_eq
  have hlt_enn : ENNReal.ofReal (∫ x in I, g x) < ENNReal.ofReal (∫ x in I, f x) :=
    (ENNReal.ofReal_lt_ofReal_iff
      ((setIntegral_nonneg measurableSet_Ioo fun x _ ↦ hg_nn x).trans_lt hlt_int)).mpr hlt_int
  exact hlt_enn.ne hmeas_eq.symm

private lemma eq_of_continuous_withDensity_eq {f g : ℝ → ℝ} (hf_cont : Continuous f)
    (hg_cont : Continuous g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (heq : volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    f = g :=
  funext fun x ↦ le_antisymm
    (le_of_continuous_withDensity_eq hf_cont hg_cont hf_nn hg_nn heq x)
    (le_of_continuous_withDensity_eq hg_cont hf_cont hg_nn hf_nn heq.symm x)

/-- Algebraic identity `(scoreGaussian x w μ)^2 = (x - μ)^2 / w^2` (`eq:F`). -/
lemma scoreGaussian_sq (x w μ : ℝ) :
    (scoreGaussian x w μ) ^ 2 = (x - μ) ^ 2 / w ^ 2 := by
  rw [scoreGaussian_def, div_pow]

/-- Equation `(3)` (`eq:F`), Gaussian Fisher information identity: when `Z ~ N(0, 1)`,
`fisherInfoENN P Z W gZ μ = expInvWENN P W` in `[0, ∞]`. -/
theorem fisherInfoENN_gaussian_eq_expInvWENN {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW)
    (hZgauss : HasLaw Z (gaussianReal 0 1) P) (μ : ℝ) :
    fisherInfoENN P Z W gZ μ = expInvWENN P W := by
  have hgZ_eq : gZ = gaussianPDFReal 0 1 := by
    refine eq_of_continuous_withDensity_eq hbasic.continuous_gZ
      (by rw [gaussianPDFReal_def]; fun_prop) (fun z ↦ (hbasic.pos_gZ z).le)
      (fun z ↦ (gaussianPDFReal_pos 0 1 z one_ne_zero).le) ?_
    rw [← hbasic.hasLaw_Z.map_eq, hZgauss.map_eq]
    refine Measure.ext fun s hs ↦ ?_
    rw [gaussianReal_apply 0 one_ne_zero s, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun z _ ↦ ?_
    rw [gaussianPDF_def]
  subst hgZ_eq
  rw [fisherInfoENN_gaussian_eq_lintegral_inv_mul_sq P hbasic.pos_W μ]
  let ψ : ℝ → ℝ≥0∞ := fun w ↦ ENNReal.ofReal w⁻¹
  let φ : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (z ^ 2)
  have hmψ : Measurable ψ := measurable_inv.ennreal_ofReal
  have hmφ : Measurable φ := (measurable_id.pow_const 2).ennreal_ofReal
  have hZW : HasLaw (fun ω ↦ (W ω, Z ω)) ((P.map W).prod (P.map Z)) P :=
    (indepFun_iff_hasLaw_prodMk_prod
      ⟨hbasic.measurable_W.aemeasurable, rfl⟩ ⟨hbasic.measurable_Z.aemeasurable, rfl⟩).mp
      hbasic.indepFun.symm
  have heq : (fun ω ↦ ENNReal.ofReal ((W ω)⁻¹ * (Z ω) ^ 2)) =
      fun ω ↦ ψ (W ω) * φ (Z ω) := by
    ext ω
    dsimp only [ψ, φ]
    exact ENNReal.ofReal_mul (inv_pos.mpr (hbasic.pos_W ω)).le
  have hmap : ∫⁻ ω, ψ (W ω) * φ (Z ω) ∂P =
      ∫⁻ p : ℝ × ℝ, ψ p.1 * φ p.2 ∂((P.map W).prod (P.map Z)) := by
    have hm_prod : Measurable (fun p : ℝ × ℝ ↦ ψ p.1 * φ p.2) :=
      (hmψ.comp measurable_fst).mul (hmφ.comp measurable_snd)
    change ∫⁻ ω, (fun p : ℝ × ℝ ↦ ψ p.1 * φ p.2) (W ω, Z ω) ∂P = _
    rw [← hZW.map_eq, lintegral_map hm_prod (hbasic.measurable_W.prodMk hbasic.measurable_Z)]
  have hZ_one : ∫⁻ ω, φ (Z ω) ∂P = 1 := by
    dsimp only [φ]
    rw [← ofReal_integral_eq_lintegral_ofReal hbasic.integrable_Z_sq
      (ae_of_all _ fun ω ↦ sq_nonneg (Z ω)), hbasic.integral_Z_sq, ENNReal.ofReal_one]
  rw [heq, hmap, lintegral_prod_mul hmψ.aemeasurable hmφ.aemeasurable,
    lintegral_map hmψ hbasic.measurable_W, lintegral_map hmφ hbasic.measurable_Z,
    ← expInvWENN_def, hZ_one, mul_one]

/-- Equation `(3)` (`eq:F`), finite-expectation form: when `E[1/W] < ∞`,
`E[scoreGaussian (μ + √W Z) W μ ^ 2] = E[(μ + √W Z - μ)^2 / W^2] = E[1/W]`. -/
theorem integral_sq_scoreGaussian_eq_integral_inv_W {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z W : Ω → ℝ} {gZ gW : ℝ → ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) (hfin : expInvWENN P W ≠ ⊤) (μ : ℝ) :
    ∫ ω, (scoreGaussian (μ + √(W ω) * Z ω) (W ω) μ) ^ 2 ∂P = ∫ ω, (W ω)⁻¹ ∂P := by
  have hint_W : Integrable (fun ω ↦ (W ω)⁻¹) P :=
    (integrable_inv_W_iff_expInvWENN_ne_top hbasic.pos_W hbasic.measurable_W).mpr hfin
  have hind : IndepFun (fun ω ↦ (Z ω) ^ 2) (fun ω ↦ (W ω)⁻¹) P :=
    hbasic.indepFun.comp (measurable_id.pow_const 2) measurable_inv
  have hpt : (fun ω ↦ (scoreGaussian (μ + √(W ω) * Z ω) (W ω) μ) ^ 2) =
      fun ω ↦ (Z ω) ^ 2 * (W ω)⁻¹ := by
    ext ω
    have hw := hbasic.pos_W ω
    rw [scoreGaussian_sq, add_sub_cancel_left, mul_pow, Real.sq_sqrt hw.le]
    field_simp [hw.ne']
  have hmul := IndepFun.integral_mul_eq_mul_integral hind
    hbasic.integrable_Z_sq.aestronglyMeasurable hint_W.aestronglyMeasurable
  dsimp only [Pi.mul_apply] at hmul
  rw [hpt, hmul, hbasic.integral_Z_sq, one_mul]

/-- Equation `(3)` (`eq:F`), explicit `(X - μ)^2 / W^2` form when `E[1/W] < ∞`. -/
theorem integral_div_sq_eq_integral_inv_W {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Z W : Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ}
    (hbasic : IsBasicAssumption P Z W gZ gW) (hrepr : ∀ ω, X ω = μ + √(W ω) * Z ω)
    (hfin : expInvWENN P W ≠ ⊤) :
    ∫ ω, (X ω - μ) ^ 2 / (W ω) ^ 2 ∂P = ∫ ω, (W ω)⁻¹ ∂P := by
  simpa only [← scoreGaussian_sq, hrepr] using
    integral_sq_scoreGaussian_eq_integral_inv_W hbasic hfin μ

/-! ### 5. Regular CLT Lemma 4 (`lemma:reg`) -/

/-- Strict positivity `0 < ∫ ω, (W ω)⁻¹ ∂P` when `W > 0` and `E[1/W] < ∞`. -/
lemma integral_inv_W_pos_of_expInvWENN_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hpos : ∀ ω, 0 < W ω) (hmW : Measurable W)
    (hfin : expInvWENN P W ≠ ⊤) :
    0 < ∫ ω, (W ω)⁻¹ ∂P := by
  have hint := (integrable_inv_W_iff_expInvWENN_ne_top hpos hmW).mpr hfin
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun ω ↦ (inv_pos.mpr (hpos ω)).le) hint]
  have hsupp : Function.support (fun ω ↦ (W ω)⁻¹) = Set.univ := by
    ext ω
    simp [(hpos ω).ne']
  simp [hsupp]

/-- Lemma 4 (`lemma:reg`): in the regular regime `E[1/W] < ∞`, the WLS estimate is
`√n`-asymptotically normal with limiting variance `(E[1/W])⁻¹`. -/
theorem tendstoInDistribution_sqrt_mul_wlsEstimate_sub_of_expInvWENN_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X W Z : ℕ → Ω → ℝ} {gZ gW : ℝ → ℝ} {μ : ℝ}
    (hbasic : IsBasicAssumption P (Z 0) (W 0) gZ gW) (hiid : IsIidSample P X W Z μ)
    (hfin : expInvWENN P (W 0) ≠ ⊤) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) * (wlsEstimate X W n ω - μ)) atTop
      (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (∫ ω, (W 0 ω)⁻¹ ∂P)⁻¹
        (inv_nonneg.mpr (integral_nonneg fun ω ↦ (inv_pos.mpr (hbasic.pos_W ω)).le)))) := by
  let m : ℝ := ∫ ω, (W 0 ω)⁻¹ ∂P
  have hm_pos : 0 < m :=
    integral_inv_W_pos_of_expInvWENN_ne_top hbasic.pos_W hbasic.measurable_W hfin
  have hsm_pos : 0 < √m := Real.sqrt_pos.mpr hm_pos
  have hint_invW : Integrable (fun ω ↦ (W 0 ω)⁻¹) P :=
    (integrable_inv_W_iff_expInvWENN_ne_top hbasic.pos_W hbasic.measurable_W).mpr hfin
  let ξ : ℕ → Ω → ℝ := fun i ω ↦ (Z i ω / √(W i ω)) / √m
  have hm_invSqrt : Measurable (fun ω ↦ (√(W 0 ω))⁻¹) := hbasic.measurable_W.sqrt.inv
  have hξ_mean : P[ξ 0] = 0 := by
    have hind : IndepFun (Z 0) (fun ω ↦ (√(W 0 ω))⁻¹) P :=
      hbasic.indepFun.comp measurable_id measurable_id.sqrt.inv
    have hmul : ∫ ω, Z 0 ω * (√(W 0 ω))⁻¹ ∂P =
        (∫ ω, Z 0 ω ∂P) * ∫ ω, (√(W 0 ω))⁻¹ ∂P :=
      IndepFun.integral_mul_eq_mul_integral hind hbasic.measurable_Z.aestronglyMeasurable
        hm_invSqrt.aestronglyMeasurable
    have hξ_eq : ξ 0 = fun ω ↦ (Z 0 ω * (√(W 0 ω))⁻¹) / √m := by
      ext ω; simp [ξ, div_eq_mul_inv]
    change ∫ ω, ξ 0 ω ∂P = 0
    rw [hξ_eq, integral_div, hmul, hbasic.integral_Z, zero_mul, zero_div]
  have hξ_sq_mean : P[ξ 0 ^ 2] = 1 := by
    have hind : IndepFun (fun ω ↦ (Z 0 ω) ^ 2) (fun ω ↦ (W 0 ω)⁻¹) P :=
      hbasic.indepFun.comp (measurable_id.pow_const 2) measurable_inv
    have hmul : ∫ ω, (Z 0 ω) ^ 2 * (W 0 ω)⁻¹ ∂P =
        (∫ ω, (Z 0 ω) ^ 2 ∂P) * ∫ ω, (W 0 ω)⁻¹ ∂P :=
      IndepFun.integral_mul_eq_mul_integral hind
        (hbasic.measurable_Z.pow_const 2).aestronglyMeasurable
        hbasic.measurable_W.inv.aestronglyMeasurable
    have hξ_sq_eq : (ξ 0) ^ 2 = fun ω ↦ ((Z 0 ω) ^ 2 * (W 0 ω)⁻¹) / m := by
      ext ω
      dsimp only [Pi.pow_apply, ξ]
      rw [div_pow, div_pow, Real.sq_sqrt (hbasic.pos_W ω).le, Real.sq_sqrt hm_pos.le,
        div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    change ∫ ω, (ξ 0 ^ 2) ω ∂P = 1
    rw [hξ_sq_eq, integral_div, hmul, hbasic.integral_Z_sq, one_mul, div_self hm_pos.ne']
  have hξ_indep : iIndepFun ξ P :=
    hiid.iIndepFun_pair.comp (fun _ p ↦ (p.1 / √p.2) / √m)
      fun _ ↦ (measurable_fst.div measurable_snd.sqrt).div_const _
  have hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P :=
    fun i ↦ (hiid.identDistrib_pair i).comp
      ((measurable_fst.div measurable_snd.sqrt).div_const _)
  have hCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ξ k ω) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    tendstoInDistribution_inv_sqrt_mul_sum HasLaw.id hξ_mean hξ_sq_mean hξ_indep hξ_ident
  let s : ℕ → Ω → ℝ := fun n ω ↦ (invWeightSum W n ω / (n : ℝ)) / m
  have hs_meas : ∀ n, Measurable (s n) :=
    fun n ↦ ((measurable_invWeightSum hiid.measurable_W n).div_const _).div_const _
  have hU_indep : Pairwise fun i j ↦
      IndepFun (fun ω ↦ (W i ω)⁻¹) (fun ω ↦ (W j ω)⁻¹) P :=
    fun _ _ hij ↦
      (hiid.iIndepFun_W.comp (fun _ ↦ (·)⁻¹) (fun _ ↦ measurable_inv)).indepFun hij
  have hU_ident : ∀ i, IdentDistrib (fun ω ↦ (W i ω)⁻¹) (fun ω ↦ (W 0 ω)⁻¹) P P :=
    fun i ↦ (hiid.identDistrib_W i).comp measurable_inv
  have hs_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ s n ω) atTop (𝓝 1) := by
    filter_upwards [strong_law_ae_real (fun i ω ↦ (W i ω)⁻¹) hint_invW hU_indep hU_ident]
      with ω hω
    have hm_div : (∫ x, (W 0 x)⁻¹ ∂P) / m = 1 := div_self hm_pos.ne'
    have hω' := hω.div_const m
    rw [hm_div] at hω'
    simpa only [s, invWeightSum_def] using hω'
  have hs_in_meas : TendstoInMeasure P s atTop (fun _ ↦ (1 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hs_meas n).aestronglyMeasurable) hs_ae
  have hsc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |s n ω - 1|}) atTop (𝓝 0) := by
    intro ε hε
    have h_enn := (tendstoInMeasure_iff_dist.mp hs_in_meas) ε hε
    have h_real : Tendsto (fun n ↦ (P {ω | ε ≤ dist (s n ω) 1}).toReal) atTop
        (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h_enn
    rw [ENNReal.toReal_zero] at h_real
    refine h_real.congr fun n ↦ ?_
    simp only [Measure.real_def, Real.dist_eq]
  have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (gaussianReal 0 1) := by
    have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; simp
    rw [hv]
    exact HasLaw.id
  have hdiv : TendstoInDistribution
      (fun (n : ℕ) ω ↦ ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ξ k ω) / s n ω) atTop
      (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    tendstoInDistribution_div_gaussianReal_std zero_lt_one hCLT
      hZ_law HasLaw.id (fun n ↦ (hs_meas n).aemeasurable) hsc
  have hscaled := hdiv.continuous_comp (g := fun x : ℝ ↦ x / √m) (continuous_id.div_const _)
  have hfun_eq : (fun (n : ℕ) ↦ (fun x : ℝ ↦ x / √m) ∘
        fun ω ↦ ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, ξ k ω) / s n ω) =
      fun (n : ℕ) ω ↦ √(n : ℝ) * (wlsEstimate X W n ω - μ) := by
    ext n ω
    dsimp only [Function.comp_apply]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ξ, s]
    · have hSpos : 0 < invWeightSum W n ω := invWeightSum_pos hiid.pos_W hn ω
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsum_ξ : ∑ k ∈ Finset.range n, ξ k ω =
          (∑ k ∈ Finset.range n, Z k ω / √(W k ω)) / √m := by
        simp_rw [ξ, Finset.sum_div]
      rw [wlsEstimate_sub_eq_sum_div_invWeightSum hiid hn ω, hsum_ξ]
      dsimp only [s]
      field_simp [hSpos.ne', hn_pos.ne', hsn_pos.ne', hm_pos.ne', hsm_pos.ne']
      rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hn_pos.le]
      ring
  rw [hfun_eq] at hscaled
  let v₀ : ℝ≥0 :=
    NNReal.mk m⁻¹ (inv_nonneg.mpr (integral_nonneg fun ω ↦ (inv_pos.mpr (hbasic.pos_W ω)).le))
  have hlim_law : HasLaw (fun x : ℝ ↦ x / √m) (gaussianReal 0 v₀) (gaussianReal 0 1) := by
    have hv : (1 : ℝ≥0) / NNReal.mk ((√m) ^ 2) (sq_nonneg (√m)) = v₀ := by
      ext; simp [v₀, Real.sq_sqrt hm_pos.le]
    simpa only [id_eq, zero_div, hv] using
      gaussianReal_div_const (HasLaw.id (μ := gaussianReal 0 1)) (√m)
  refine ⟨hscaled.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hlim_eq : (⟨(gaussianReal 0 1).map ((fun x : ℝ ↦ x / √m) ∘ id), inferInstance⟩ :
        ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 v₀).map (id : ℝ → ℝ), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (by simp [hlim_law.map_eq])
  exact hlim_eq ▸ hscaled.tendsto

end Papers.arxiv_2605_00198
