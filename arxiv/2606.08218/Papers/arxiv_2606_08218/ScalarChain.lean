module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "How Deep Are
   Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs",
   arXiv:2606.08218 (v1), https://arxiv.org/abs/2606.08218. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Papers.arxiv_2606_08218.ChiSquaredLog

import PaperLib.MeasureTheory.Group.TranslationOverlap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Simulation
import TauCeti.Probability.StrongLaw

/-!
# Sharp Threshold Dichotomy for the Scalar Pairwise-Distance Chain

This module formalizes the single-pair reduction and the sharp supercritical/subcritical dichotomy
for the scalar squared-distance Markov chain `u_{i+1} = F(u_i) * X_i` (`X_i ~ χ²_d`) from Mark
Kozdoba and Shie Mannor, *How Deep Are Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit
for Compositional GPs* (`arXiv:2606.08218v1`):

* **GP pair reduction (`eq:kernel_corr_converegnce_d`)**: pushing forward
  `gpStepLaw r (pairwiseSqDist z)` along `w ↦ ‖w s - w t‖ ^ 2` (`s ≠ t`, `1 ≤ d`, `0 < r`)
  recovers `(scalarNonnegKernel r d ⟨‖z s - z t‖ ^ 2, sq_nonneg _⟩).map Subtype.val`, and
  `(scalarChainKernel r d ...).map Subtype.val` when `z s ≠ z t`.
* **Supercritical dichotomy (`thm:sync_v_convergence_d` (i), `rem:sync_initial_condition`)**: for
  `1 ≤ d` and `criticalRadius d < r`, `criticalRate r d < 0` and from every initial `v₁ : ℝ^d`,
  almost surely `‖v_i‖^2 → 0` and `limsup (1 / i) * log ‖v_i‖^2 ≤ criticalRate r d < 0` with an
  initial-condition-independent rate bound.
* **Subcritical dichotomy (`thm:sync_v_convergence_d` (ii))**: for `1 ≤ d`,
  `0 < r < criticalRadius d`, and `v₁ ≠ 0`, almost surely `‖v_i‖^2` returns infinitely often above
  `δ = exp L_* > 0` (so `‖v_i‖^2 ↛ 0`), while `scalarChainKernel r d` admits a unique stationary
  probability measure `stationaryScalarLaw r d` on `(0, ∞)` with `∫ |log u| dπ < ∞`,
  `π (Ioi δ) > 0`, and total-variation convergence
  `tvDist (((scalarChainKernel r d) ^ i) u₁) (stationaryScalarLaw r d) → 0`.
* **One-dimensional specialization (`prop:sync_v_convergence`, `eq:kernel_corr_converegnce`)**:
  specialization of both regimes to `d = 1` and `criticalRadiusOne`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Kronecker RealInnerProductSpace Topology

namespace Papers.arxiv_2606_08218

instance instIsMarkovKernel_scalarNonnegKernel (r : ℝ) (d : ℕ) :
    IsMarkovKernel (scalarNonnegKernel r d) :=
  isMarkovKernel_scalarNonnegKernel r d

/-! ### 1. GP Pair Reduction (`eq:kernel_corr_converegnce_d`) -/

private def pairDiffCLM (n d : ℕ) (s t : Fin n) :
    EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap :=
    { toFun := fun x ↦ gpConfigEquiv n d x s - gpConfigEquiv n d x t
      map_add' := fun x y ↦ by ext k; simp; ring
      map_smul' := fun c x ↦ by ext k; simp; ring }
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    (PiLp.continuous_apply 2 _ (s, k)).sub (PiLp.continuous_apply 2 _ (t, k)))

/-- Distribution of the one-step difference `w s - w t` (`s ≠ t`) under
`gpStepLaw r (pairwiseSqDist z)`. -/
theorem gpStepLaw_map_sub_eq_pi {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) {s t : Fin n} (hst : s ≠ t) :
    (gpStepLaw r (d := d) (pairwiseSqDist z)).map (fun w ↦ w s - w t) =
      (Measure.pi fun _ : Fin d ↦
        gaussianReal 0 ⟨rbfStepVariance r (‖z s - z t‖ ^ 2),
          rbfStepVariance_nonneg hr (sq_nonneg _)⟩).map (WithLp.toLp 2) := by
  set u := pairwiseSqDist z
  let v : ℝ≥0 := ⟨rbfStepVariance r (‖z s - z t‖ ^ 2), rbfStepVariance_nonneg hr (sq_nonneg _)⟩
  have hcov_psd : (jointCovMatrix r d u).PosSemidef := by
    rw [jointCovMatrix_def, show u = pairwiseSqDist z from rfl,
      corrMatrix_pairwiseSqDist_eq_gramMatrix]
    exact ((isStrictPdKernel_rbfKernel hr d).isPsdKernel.posSemidef_gramMatrix z).kronecker
      Matrix.PosSemidef.one
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) := inferInstance
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mpr inferInstance
  have hmap_eq : (gpStepLaw r (d := d) u).map (fun w ↦ w s - w t) =
      (multivariateGaussian 0 (jointCovMatrix r d u)).map (pairDiffCLM n d s t) := by
    rw [gpStepLaw_def, Measure.map_map (by fun_prop) (gpConfigEquiv n d).measurable]; rfl
  rw [hmap_eq]; refine Measure.ext_of_charFun (funext fun ξ ↦ ?_); rw [MeasureTheory.charFun_apply]
  let η : EuclideanSpace ℝ (Fin n × Fin d) :=
    WithLp.toLp 2 fun sk ↦ (if sk.1 = s then ξ sk.2 else 0) - (if sk.1 = t then ξ sk.2 else 0)
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n × Fin d),
      ⟪pairDiffCLM n d s t x, ξ⟫ = ⟪x, η⟫ := fun x ↦ by
    have happ : ∀ k : Fin d, (pairDiffCLM n d s t x) k = x (s, k) - x (t, k) := fun _ ↦ rfl
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, happ, η, Fintype.sum_prod_type]
    have hsum : ∀ k : Fin d, (∑ a : Fin n,
        ((if a = s then ξ.ofLp k else 0) - (if a = t then ξ.ofLp k else 0)) * x.ofLp (a, k)) =
        ξ.ofLp k * (x.ofLp (s, k) - x.ofLp (t, k)) := fun k ↦ by
      simp_rw [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]; ring
    rw [Finset.sum_comm]; simp_rw [hsum]
  have hint1 : ∫ y : EuclideanSpace ℝ (Fin d), Complex.exp (⟪y, ξ⟫ * Complex.I)
        ∂((multivariateGaussian 0 (jointCovMatrix r d u)).map (pairDiffCLM n d s t)) =
      charFun (multivariateGaussian 0 (jointCovMatrix r d u)) η := by
    rw [integral_map (pairDiffCLM n d s t).continuous.measurable.aemeasurable
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (⟪y, ξ⟫ * Complex.I)).aestronglyMeasurable, MeasureTheory.charFun_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hinner x])
  rw [hint1, ProbabilityTheory.charFun_multivariateGaussian hcov_psd η]
  have h2_corr : 2 * (1 - corrMatrix r u s t) = (v : ℝ) := by
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · rw [corrMatrix_lt r _ hlt]; rfl
    · exact absurd rfl hst
    · rw [corrMatrix_gt r _ hgt]; dsimp only [u, v]; rw [pairwiseSqDist_apply, norm_sub_rev]; rfl
  have hquad : η.ofLp ⬝ᵥ (jointCovMatrix r d u) *ᵥ η.ofLp =
      (v : ℝ) * ∑ k : Fin d, (ξ.ofLp k) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, jointCovMatrix_apply, η, Fintype.sum_prod_type]
    have hrow : ∀ (a : Fin n) (k : Fin d),
        (∑ b : Fin n, ∑ l : Fin d, corrMatrix r u a b * (1 : Matrix (Fin d) (Fin d) ℝ) k l *
          ((if b = s then ξ.ofLp l else 0) - (if b = t then ξ.ofLp l else 0))) =
        (corrMatrix r u a s - corrMatrix r u a t) * ξ.ofLp k := fun a k ↦ by
      simp_rw [show ∀ b : Fin n, (∑ l : Fin d,
          corrMatrix r u a b * (1 : Matrix (Fin d) (Fin d) ℝ) k l *
            ((if b = s then ξ.ofLp l else 0) - (if b = t then ξ.ofLp l else 0))) =
          corrMatrix r u a b * ((if b = s then ξ.ofLp k else 0) -
            (if b = t then ξ.ofLp k else 0)) from fun b ↦ by simp [Matrix.one_apply]]
      simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]; ring
    simp_rw [hrow]
    have houter : ∀ k : Fin d, (∑ a : Fin n,
          ((if a = s then ξ.ofLp k else 0) - (if a = t then ξ.ofLp k else 0)) *
            ((corrMatrix r u a s - corrMatrix r u a t) * ξ.ofLp k)) =
        (2 * (1 - corrMatrix r u s t)) * (ξ.ofLp k) ^ 2 := fun k ↦ by
      simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, corrMatrix_diag]; rw [corrMatrix_symm r u t s]; ring
    rw [Finset.sum_comm]; simp_rw [houter, ← Finset.mul_sum, h2_corr]
  have hrhs : charFun ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2)) ξ =
      ∏ k : Fin d, charFun (gaussianReal 0 v) (ξ.ofLp k) := by
    simpa using MeasureTheory.charFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 v) ξ
  have hprod : (∏ k : Fin d, charFun (gaussianReal 0 v) (ξ.ofLp k)) =
      Complex.exp (-((v : ℂ) * ∑ k : Fin d, (ξ.ofLp k : ℂ) ^ 2) / 2) := by
    simp_rw [show ∀ k : Fin d, charFun (gaussianReal 0 v) (ξ.ofLp k) =
        Complex.exp (-((v : ℂ) * (ξ.ofLp k : ℂ) ^ 2 / 2)) from fun k ↦ by
      rw [ProbabilityTheory.charFun_gaussianReal]; congr 1; push_cast; ring, ← Complex.exp_sum]
    congr 1; rw [Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  rw [hrhs, hprod]; congr 1; rw [inner_zero_right, hquad]; push_cast; ring

/-- **GP pair reduction (`eq:kernel_corr_converegnce_d`)**: for `0 < r` and any `n`-point
configuration `z : Fin n → ℝ^d` with `s ≠ t`, pushing forward the one-step GP law
`gpStepLaw r (pairwiseSqDist z)` along `w ↦ ‖w s - w t‖ ^ 2` gives the one-step law of
`scalarNonnegKernel r d` started at `‖z s - z t‖ ^ 2`. -/
theorem gpStepLaw_pairwiseSqDist_map_norm_sq {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) {s t : Fin n} (hst : s ≠ t) :
    (gpStepLaw r (d := d) (pairwiseSqDist z)).map (fun w ↦ ‖w s - w t‖ ^ 2) =
      (scalarNonnegKernel r d ⟨‖z s - z t‖ ^ 2, sq_nonneg _⟩).map Subtype.val := by
  let v : ℝ≥0 := ⟨rbfStepVariance r (‖z s - z t‖ ^ 2), rbfStepVariance_nonneg hr (sq_nonneg _)⟩
  have hnorm_sq : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ∘ WithLp.toLp 2 =
      fun c : Fin d → ℝ ↦ ∑ k : Fin d, c k ^ 2 := funext fun _ ↦ by
    simp [EuclideanSpace.real_norm_sq_eq]
  rw [scalarNonnegKernel_apply_val hr d,
    show (fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ ‖w s - w t‖ ^ 2) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ∘ (fun w ↦ w s - w t) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gpStepLaw_map_sub_eq_pi hr z hst,
    Measure.map_map (by fun_prop) (by fun_prop), hnorm_sq,
    TauCeti.Probability.map_sum_sq_pi_gaussianReal v]
  simp only [Fintype.card_fin]; rfl

/-- Strict-positivity specialization of `gpStepLaw_pairwiseSqDist_map_norm_sq` onto
`scalarChainKernel r d` when `1 ≤ d` and `z s ≠ z t`. -/
theorem gpStepLaw_pairwiseSqDist_map_norm_sq_of_ne {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) {s t : Fin n} (hst : s ≠ t) (hzst : z s ≠ z t) :
    (gpStepLaw r (d := d) (pairwiseSqDist z)).map (fun w ↦ ‖w s - w t‖ ^ 2) =
      (scalarChainKernel r d
        ⟨‖z s - z t‖ ^ 2, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzst))⟩).map
        Subtype.val := by
  rw [gpStepLaw_pairwiseSqDist_map_norm_sq hr z hst, scalarNonnegKernel_apply_val hr d,
    scalarChainKernel_apply_val hr hd]

/-- One-dimensional Gaussian specialization (`eq:kernel_corr_converegnce`): for `0 < r` and
`v : ℝ`, pushing forward `gaussianReal 0 1` along `g ↦ (√(2 * (1 - φ(v))) * g) ^ 2` gives
`(scalarNonnegKernel r 1 ⟨v ^ 2, sq_nonneg v⟩).map Subtype.val`. -/
theorem gaussianReal_map_step_sq_eq_scalarNonnegKernel {r : ℝ} (hr : 0 < r) (v : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).map
        (fun g : ℝ ↦ (Real.sqrt (2 * (1 - rbfCorrelation r v)) * g) ^ 2) =
      (scalarNonnegKernel r 1 ⟨v ^ 2, sq_nonneg v⟩).map Subtype.val := by
  have h1 : (fun g : ℝ ↦ (Real.sqrt (2 * (1 - rbfCorrelation r v)) * g) ^ 2) =
      (fun x : ℝ ↦ rbfStepVariance r (v ^ 2) * x) ∘ (fun g : ℝ ↦ g ^ 2) := funext fun g ↦ by
    simp only [Function.comp_apply, mul_pow, Real.sq_sqrt
      (rbfStepVariance_nonneg hr (sq_nonneg v)), rbfCorrelation_sq_eq_rbfStepVariance]
  rw [h1, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.gaussianReal_map_sq, scalarNonnegKernel_apply_val hr 1]
  simp

/-! ### 2. Path Representation and Supercritical Dichotomy (`thm:sync_v_convergence_d` (i)) -/

/-- Canonical inclusion `PosReal → NonnegReal`. -/
def posToNonneg (u : PosReal) : NonnegReal := ⟨u.1, u.2.le⟩

@[simp]
theorem posToNonneg_val (u : PosReal) : (posToNonneg u).1 = u.1 := rfl

theorem measurable_posToNonneg : Measurable posToNonneg := measurable_subtype_coe.subtype_mk

theorem scalarChainKernel_map_posToNonneg {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (u : PosReal) :
    (scalarChainKernel r d u).map posToNonneg = scalarNonnegKernel r d (posToNonneg u) := by
  have hemb : MeasurableEmbedding (Subtype.val : NonnegReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hval : ((scalarChainKernel r d u).map posToNonneg).map Subtype.val =
      (scalarNonnegKernel r d (posToNonneg u)).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe measurable_posToNonneg,
      show Subtype.val ∘ posToNonneg = (Subtype.val : PosReal → ℝ) from funext posToNonneg_val,
      scalarChainKernel_apply_val hr hd u,
      scalarNonnegKernel_apply_val hr d (posToNonneg u), posToNonneg_val]
  rw [← hemb.comap_map ((scalarChainKernel r d u).map posToNonneg), hval, hemb.comap_map]

theorem markovChainLaw_scalarChainKernel_map_posToNonneg {r : ℝ} (hr : 0 < r) {d : ℕ}
    (hd : 1 ≤ d) (u₁ : PosReal) :
    (@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
        (isMarkovKernel_scalarChainKernel hd r)).map (fun ω i ↦ posToNonneg (ω i)) =
      TauCeti.Probability.markovChainLaw (Measure.dirac (posToNonneg u₁))
        (scalarNonnegKernel r d) := by
  let _ := isMarkovKernel_scalarChainKernel hd r
  rw [Measure.markovChainLaw_map_comp (Measure.dirac u₁) (scalarChainKernel r d)
    (scalarNonnegKernel r d) measurable_posToNonneg (scalarChainKernel_map_posToNonneg hr hd),
    Measure.map_dirac' measurable_posToNonneg]

/-- Zero is an absorbing state for `scalarNonnegKernel r d` when `0 < r`. -/
theorem scalarNonnegKernel_zero {r : ℝ} (hr : 0 < r) (d : ℕ) :
    scalarNonnegKernel r d ⟨0, le_rfl⟩ = Measure.dirac ⟨0, le_rfl⟩ := by
  have hemb : MeasurableEmbedding (Subtype.val : NonnegReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure d) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
  have hval : (scalarNonnegKernel r d ⟨0, le_rfl⟩).map Subtype.val =
      (Measure.dirac (⟨0, le_rfl⟩ : NonnegReal)).map Subtype.val := by
    rw [scalarNonnegKernel_apply_val hr d, Measure.map_dirac' measurable_subtype_coe]
    simp [Measure.map_const]
  rw [← hemb.comap_map (scalarNonnegKernel r d ⟨0, le_rfl⟩), hval, hemb.comap_map]

theorem ae_eq_zero_markovChainLaw_scalarNonnegKernel_zero {r : ℝ} (hr : 0 < r) (d : ℕ) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw
      (Measure.dirac (⟨0, le_rfl⟩ : NonnegReal)) (scalarNonnegKernel r d)),
      ∀ i : ℕ, ω i = ⟨0, le_rfl⟩ := by
  let P := TauCeti.Probability.markovChainLaw
    (Measure.dirac (⟨0, le_rfl⟩ : NonnegReal)) (scalarNonnegKernel r d)
  have hstep : ∀ i : ℕ, P.map (fun ω ↦ ω i) = Measure.dirac ⟨0, le_rfl⟩ := fun i ↦ by
    induction i with
    | zero => exact TauCeti.Probability.markovChainLaw_map_eval_zero _ _
    | succ i ih =>
      rw [TauCeti.Probability.markovChainLaw_map_eval_succ, ih,
        Measure.dirac_bind (scalarNonnegKernel r d).measurable, scalarNonnegKernel_zero hr d]
  exact ae_all_iff.mpr fun i ↦ by
    rw [← ae_map_iff (measurable_pi_apply i).aemeasurable (measurableSet_singleton _), hstep i]
    simp

private def logTraj (r L₀ : ℝ) (x : ℕ → PosReal) : ℕ → ℝ :=
  TauCeti.Probability.randomizedChain (fun _ ↦ L₀)
    (fun L y ↦ L + logDriftFn r L + Real.log y.1) x

private lemma logTraj_succ (r L₀ : ℝ) (x : ℕ → PosReal) (i : ℕ) :
    logTraj r L₀ x (i + 1) =
      logTraj r L₀ x i + logDriftFn r (logTraj r L₀ x i) + Real.log (x (i + 1)).1 :=
  TauCeti.Probability.randomizedChain_succ _ _ x i

private lemma measurable_logTraj {r : ℝ} (hr : 0 < r) (L₀ : ℝ) : Measurable (logTraj r L₀) :=
  TauCeti.Probability.measurable_randomizedChain measurable_const
    ((measurable_fst.add ((measurable_logDriftFn hr).comp measurable_fst)).add
      (Real.measurable_log.comp (measurable_subtype_coe.comp measurable_snd)))

private lemma map_logTraj_eq_markovChainLaw {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d) (L₀ : ℝ) :
    (Measure.infinitePi fun _ : ℕ ↦ chiSquaredPosMeasure d).map (logTraj r L₀) =
      @TauCeti.Probability.markovChainLaw _ _ (Measure.dirac L₀) (logChainKernel r d)
        (isMarkovKernel_logChainKernel hd r) := by
  let _ := isMarkovKernel_logChainKernel hd r; let _ := isProbabilityMeasure_chiSquaredPosMeasure hd
  set P := Measure.infinitePi fun _ : ℕ ↦ chiSquaredPosMeasure d
  have hlaw : ∀ i : ℕ, HasLaw (fun x : ℕ → PosReal ↦ x i) (chiSquaredPosMeasure d) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ chiSquaredPosMeasure d) i).map_eq⟩
  have hind : iIndepFun (fun i (x : ℕ → PosReal) ↦ x i) P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (y : PosReal) ↦ y) fun _ ↦ measurable_id
  exact (TauCeti.Probability.hasLaw_randomizedChain measurable_const
    ((measurable_fst.add ((measurable_logDriftFn hr).comp measurable_fst)).add
      (Real.measurable_log.comp (measurable_subtype_coe.comp measurable_snd)))
    (fun i ↦ measurable_pi_apply i) hind hlaw (Measure.dirac L₀) (logChainKernel r d)
    (by simp [Measure.map_const]) (fun L ↦ (logChainKernel_apply r d L).symm)).map_eq

private lemma logTraj_le_sum {r : ℝ} (hr : 0 < r) (L₀ : ℝ) (x : ℕ → PosReal) (n : ℕ) :
    logTraj r L₀ x n ≤ L₀ + ∑ j ∈ Finset.range n, (-2 * Real.log r + Real.log (x (j + 1)).1) := by
  induction n with
  | zero => simp [logTraj]
  | succ n ih =>
    rw [Finset.sum_range_succ, logTraj_succ]; linarith [logDriftFn_le hr (logTraj r L₀ x n)]

private lemma logDriftFn_ge_of_le_log_two_mul_sq {r L : ℝ} (hr : 0 < r)
    (hL : L ≤ Real.log (2 * r ^ 2)) : -Real.log (2 * r ^ 2) ≤ logDriftFn r L := by
  have hexp : Real.exp L ≤ 2 * r ^ 2 := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * r ^ 2)]; exact Real.exp_le_exp.mpr hL
  have h1 : Real.exp L / (4 * r ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hlow2 : Real.exp L * (2 * r ^ 2)⁻¹ ≤ rbfStepVariance r (Real.exp L) := by
    have hmul : Real.exp L / r ^ 2 * (1 / 2) ≤
        Real.exp L / r ^ 2 * (1 - Real.exp L / (4 * r ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (Real.exp_nonneg L) (sq_nonneg r))
    have hid : Real.exp L * (2 * r ^ 2)⁻¹ = Real.exp L / r ^ 2 * (1 / 2) := by
      field_simp [hr.ne']
    linarith [rbfStepVariance_ge_one_sub_sq hr (Real.exp_nonneg L)]
  rw [logDriftFn_def, ← Real.log_inv (2 * r ^ 2)]
  refine Real.log_le_log (inv_pos.mpr (by positivity)) ?_
  rw [le_div_iff₀ (Real.exp_pos L), mul_comm]; exact hlow2

private lemma slln_shifted {d : ℕ} (hd : 1 ≤ d) {f : PosReal → ℝ}
    (hint : Integrable f (chiSquaredPosMeasure d)) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ ↦ chiSquaredPosMeasure d),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f (x (j + 1))) atTop
        (nhds (∫ y, f y ∂(chiSquaredPosMeasure d))) := by
  let _ := isProbabilityMeasure_chiSquaredPosMeasure hd
  filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi (chiSquaredPosMeasure d) hint]
    with x hx
  simp only [smul_eq_mul] at hx
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have hcon : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ (1 : ℝ) + (n : ℝ)⁻¹ :=
      eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hne]
    rw [tendsto_congr' hcon]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
  have hinv_f : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * f (x 0)) atTop (nhds 0) := by
    simpa only [zero_mul] using hinv.mul_const (f (x 0))
  have hprod := (hratio.mul (hx.comp (tendsto_add_atTop_nat 1))).sub hinv_f
  rw [one_mul, sub_zero] at hprod
  refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_apply]; rw [Finset.sum_range_succ']; field_simp [hn0, hn1]; ring

private lemma tendsto_shifted_Ico_avg {u : ℕ → ℝ} {μ : ℝ} (c₀ : ℝ)
    (hu : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, u j) atTop (nhds μ)) (N : ℕ) :
    Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹ * (c₀ + ∑ j ∈ Finset.Ico N (N + m), u j))
      atTop (nhds μ) := by
  have hshift : Tendsto (fun m : ℕ ↦ N + m) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat N
  have hinv_c : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹ * (c₀ - ∑ j ∈ Finset.range N, u j))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hshift)
    simpa only [zero_mul] using h0.mul_const _
  rw [show (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹ * (c₀ + ∑ j ∈ Finset.Ico N (N + m), u j)) =
      fun m ↦ ((N + m : ℕ) : ℝ)⁻¹ * (c₀ - ∑ j ∈ Finset.range N, u j) +
        ((N + m : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (N + m), u j from
    funext fun m ↦ by rw [← Finset.sum_range_add_sum_Ico u (by omega : N ≤ N + m)]; ring,
    ← zero_add μ]
  exact hinv_c.add (hu.comp hshift)

private lemma logChainKernel_supercritical {r : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hrc : criticalRadius d < r) (L₀ : ℝ) :
    ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac L₀) (logChainKernel r d)
        (isMarkovKernel_logChainKernel hd r)),
      Tendsto ω atTop atBot ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * ω i) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * ω i) ∧
      Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * ω i) atTop ≤ criticalRate r d := by
  let _ := isProbabilityMeasure_chiSquaredPosMeasure hd
  have hr : 0 < r := lt_trans (criticalRadius_pos d) hrc
  have hρ_neg : criticalRate r d < 0 := (criticalRate_lt_zero_iff hr d).mpr hrc
  let f : PosReal → ℝ := fun y ↦ -2 * Real.log r + Real.log y.1
  let g : PosReal → ℝ := fun y ↦ -Real.log (2 * r ^ 2) + Real.log y.1
  have hint_f : Integrable f (chiSquaredPosMeasure d) :=
    (integrable_const _).add (integrable_log_chiSquaredPosMeasure hd)
  have hint_g : Integrable g (chiSquaredPosMeasure d) :=
    (integrable_const _).add (integrable_log_chiSquaredPosMeasure hd)
  have hmean_f : ∫ y : PosReal, f y ∂(chiSquaredPosMeasure d) = criticalRate r d := by
    rw [integral_add (integrable_const _) (integrable_log_chiSquaredPosMeasure hd),
      integral_const, probReal_univ, one_smul, integral_log_chiSquaredPosMeasure hd,
      criticalRate_def]; ring
  have hslln_f := slln_shifted hd hint_f; have hslln_g := slln_shifted hd hint_g
  rw [hmean_f] at hslln_f
  let E₁ : Set (ℕ → ℝ) := {ω | ∀ k : ℕ, ∃ N : ℕ, ∀ i ≥ N,
    (1 / (i : ℝ)) * ω i ≤ criticalRate r d + 1 / ((k : ℝ) + 1)}
  let E₂ : Set (ℕ → ℝ) := {ω | ∃ B : ℤ, ∃ N : ℕ, ∀ i ≥ N, (B : ℝ) ≤ (1 / (i : ℝ)) * ω i}
  have hE_meas : MeasurableSet (E₁ ∩ E₂) := by
    have hm1 : MeasurableSet E₁ := by
      rw [show E₁ = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ i ≥ N,
          {ω : ℕ → ℝ | (1 / (i : ℝ)) * ω i ≤ criticalRate r d + 1 / ((k : ℝ) + 1)} from by
        ext; simp [E₁]]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun _ ↦
          measurableSet_le (measurable_const.mul (measurable_pi_apply i)) measurable_const
    have hm2 : MeasurableSet E₂ := by
      rw [show E₂ = ⋃ B : ℤ, ⋃ N : ℕ, ⋂ i ≥ N,
          {ω : ℕ → ℝ | (B : ℝ) ≤ (1 / (i : ℝ)) * ω i} from by ext; simp [E₂]]
      exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun i ↦
        MeasurableSet.iInter fun _ ↦
          measurableSet_le measurable_const (measurable_const.mul (measurable_pi_apply i))
    exact hm1.inter hm2
  have hAE_E : ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac L₀)
      (logChainKernel r d) (isMarkovKernel_logChainKernel hd r)), ω ∈ E₁ ∩ E₂ := by
    rw [← map_logTraj_eq_markovChainLaw hr hd L₀]
    refine (ae_map_iff (measurable_logTraj hr L₀).aemeasurable hE_meas).mpr ?_
    filter_upwards [hslln_f, hslln_g] with x hxf hxg
    have hinv_L : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ * L₀) atTop (nhds 0) := by
      have h0 : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [zero_mul] using h0.mul_const L₀
    have havg_tend : Tendsto (fun i : ℕ ↦ (i : ℝ)⁻¹ * (L₀ + ∑ j ∈ Finset.range i, f (x (j + 1))))
        atTop (nhds (criticalRate r d)) := by
      rw [show (fun i : ℕ ↦ (i : ℝ)⁻¹ * (L₀ + ∑ j ∈ Finset.range i, f (x (j + 1)))) =
        fun i : ℕ ↦ (i : ℝ)⁻¹ * L₀ + (i : ℝ)⁻¹ * ∑ j ∈ Finset.range i, f (x (j + 1)) from
        funext fun i ↦ by ring, ← zero_add (criticalRate r d)]
      exact hinv_L.add hxf
    refine ⟨fun k ↦ ?_, ?_⟩
    · obtain ⟨N, hN⟩ := (eventually_atTop (α := ℕ)).mp
        (havg_tend.eventually (gt_mem_nhds (lt_add_of_le_of_pos le_rfl
          (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))))
      refine ⟨max N 1, fun i hi ↦ ?_⟩
      have hipos : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
      rw [one_div]
      exact (mul_le_mul_of_nonneg_left (logTraj_le_sum hr L₀ x i) (inv_nonneg.mpr hipos.le)).trans
        (hN i (le_trans (le_max_left _ _) hi)).le
    · obtain ⟨N₀, hN₀⟩ := (eventually_atTop (α := ℕ)).mp
        (havg_tend.eventually (gt_mem_nhds (by linarith : criticalRate r d < criticalRate r d / 2)))
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max 1 (-2 * Real.log (2 * r ^ 2) / (-criticalRate r d)))
      let N := max N₀ N₁
      have hbelow : ∀ m : ℕ, logTraj r L₀ x (N + m) ≤ Real.log (2 * r ^ 2) := fun m ↦ by
        have hi1 : (N₁ : ℝ) ≤ (N + m : ℕ) :=
          Nat.cast_le.mpr (le_trans (le_max_right _ _) (Nat.le_add_right N m))
        have hipos : (0 : ℝ) < (N + m : ℕ) := lt_of_lt_of_le (by positivity) (le_trans hN₁.le hi1)
        have h1 := (inv_mul_lt_iff₀ hipos).mp
          (hN₀ (N + m) (le_trans (le_max_left _ _) (Nat.le_add_right N m)))
        have hb1 : -2 * Real.log (2 * r ^ 2) / (-criticalRate r d) < (N + m : ℕ) :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₁ hi1)
        rw [div_lt_iff₀ (neg_pos.mpr hρ_neg)] at hb1
        exact (logTraj_le_sum hr L₀ x (N + m)).trans (le_trans h1.le (by nlinarith))
      have hlow_sum : ∀ m : ℕ,
          logTraj r L₀ x N + ∑ j ∈ Finset.Ico N (N + m), g (x (j + 1)) ≤
            logTraj r L₀ x (N + m) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : N ≤ N + m), logTraj_succ]
          have hdrift := logDriftFn_ge_of_le_log_two_mul_sq hr (hbelow m)
          dsimp only [g]; linarith
      let μg := ∫ y : PosReal, g y ∂(chiSquaredPosMeasure d)
      obtain ⟨M, hM⟩ := (eventually_atTop (α := ℕ)).mp
        ((tendsto_shifted_Ico_avg (logTraj r L₀ x N) hxg N).eventually
          (lt_mem_nhds (sub_one_lt μg)))
      obtain ⟨B, hB⟩ := exists_int_lt (μg - 1)
      refine ⟨B, N + M, fun i hi ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
      have h1 : (B : ℝ) ≤ ((N + (M + m) : ℕ) : ℝ)⁻¹ *
          (logTraj r L₀ x N + ∑ j ∈ Finset.Ico N (N + (M + m)), g (x (j + 1))) :=
        le_trans hB.le (hM (M + m) (Nat.le_add_right M m)).le
      have h2 := mul_le_mul_of_nonneg_left (hlow_sum (M + m))
        (by positivity : (0 : ℝ) ≤ ((N + (M + m) : ℕ) : ℝ)⁻¹)
      simp only [one_div, Nat.add_assoc] at h1 h2 ⊢; linarith
  filter_upwards [hAE_E] with ω ⟨hup, B, N_low, hlow⟩
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * ω i) := by
    obtain ⟨N₀, hN₀⟩ := hup 0
    exact ⟨criticalRate r d + 1, eventually_atTop.mpr ⟨N₀, fun i hi ↦ by simpa using hN₀ i hi⟩⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * ω i) :=
    Filter.isCoboundedUnder_le_of_eventually_le atTop (eventually_atTop.mpr ⟨N_low, hlow⟩)
  refine ⟨?_, hbdd, hcobdd, ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_gt (2 / (-criticalRate r d)); obtain ⟨N, hN⟩ := hup k
    have hrate_neg : criticalRate r d + 1 / ((k : ℝ) + 1) ≤ criticalRate r d / 2 := by
      have h1 : 2 < (k : ℝ) * (-criticalRate r d) := (div_lt_iff₀ (neg_pos.mpr hρ_neg)).mp hk
      have hdiv : 1 / ((k : ℝ) + 1) ≤ -criticalRate r d / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    refine tendsto_atBot.mpr fun b ↦ ?_
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max 1 (-2 * b / (-criticalRate r d)))
    refine eventually_atTop.mpr ⟨max N N₂, fun i hi ↦ ?_⟩
    have hi2 : (N₂ : ℝ) ≤ i := Nat.cast_le.mpr (le_trans (le_max_right _ _) hi)
    have hipos : (0 : ℝ) < i := lt_of_lt_of_le (by positivity) (le_trans hN₂.le hi2)
    have h1 := (hN i (le_trans (le_max_left _ _) hi)).trans hrate_neg
    rw [one_div, inv_mul_le_iff₀ hipos] at h1
    have hb1 : -2 * b / (-criticalRate r d) < i :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN₂ hi2)
    rw [div_lt_iff₀ (neg_pos.mpr hρ_neg)] at hb1; nlinarith
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have h1k : 1 / ((k : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk; nlinarith
    obtain ⟨N, hN⟩ := hup k
    exact (limsup_le_of_le hcobdd (eventually_atTop.mpr ⟨N, hN⟩)).trans (by linarith)

private lemma map_exp_markovChainLaw {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d) (u₁ : PosReal) :
    (@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac (Real.log u₁.1)) (logChainKernel r d)
        (isMarkovKernel_logChainKernel hd r)).map (fun ω i ↦ expPosRealHomeomorph (ω i)) =
      @TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
        (isMarkovKernel_scalarChainKernel hd r) := by
  let _ := isMarkovKernel_logChainKernel hd r; let _ := isMarkovKernel_scalarChainKernel hd r
  have hstep : ∀ L : ℝ, (logChainKernel r d L).map expPosRealHomeomorph =
      scalarChainKernel r d (expPosRealHomeomorph L) := fun L ↦ by
    have hL : L = Real.log (expPosRealHomeomorph L).1 := by simp
    conv_lhs => rw [hL]; exact logChainKernel_map_exp hr hd (expPosRealHomeomorph L)
  have hdir : Measure.dirac (expPosRealHomeomorph (Real.log u₁.1)) = Measure.dirac u₁ :=
    congrArg Measure.dirac (Subtype.ext (Real.exp_log u₁.2))
  rw [Measure.markovChainLaw_map_comp (Measure.dirac (Real.log u₁.1)) (logChainKernel r d)
      (scalarChainKernel r d) expPosRealHomeomorph.continuous.measurable hstep,
    Measure.map_dirac' expPosRealHomeomorph.continuous.measurable, hdir]

private lemma measurableSet_bounded_cobounded_limsup_le {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (c : ℝ) :
    MeasurableSet {ω : Ω |
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun i ↦ f i ω) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun i ↦ f i ω) ∧
      Filter.limsup (fun i ↦ f i ω) atTop ≤ c} := by
  have heq : {ω : Ω |
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun i ↦ f i ω) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun i ↦ f i ω) ∧
      Filter.limsup (fun i ↦ f i ω) atTop ≤ c} =
      (⋂ k : ℕ, ⋃ N : ℕ, ⋂ i ≥ N, {ω : Ω | f i ω ≤ c + 1 / ((k : ℝ) + 1)}) ∩
      (⋃ B : ℤ, ⋂ N : ℕ, ⋃ i ≥ N, {ω : Ω | (B : ℝ) ≤ f i ω}) := by
    ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    refine ⟨fun ⟨hb, hc, hlim⟩ ↦ ⟨fun k ↦ ?_, ?_⟩, fun ⟨hup, B, hfreq⟩ ↦ ?_⟩
    · obtain ⟨N, hN⟩ := (eventually_atTop (α := ℕ)).mp (eventually_lt_of_limsup_lt
        (lt_add_of_le_of_pos hlim (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))) hb)
      exact ⟨N, fun i hi ↦ (hN i hi).le⟩
    · obtain ⟨b, hb'⟩ := hc; obtain ⟨B, hB⟩ := exists_int_lt b
      refine ⟨B, fun N ↦ ?_⟩
      have hfreq : ∃ᶠ i in atTop, (B : ℝ) ≤ f i ω := by
        by_contra hnot; rw [not_frequently] at hnot
        exact not_le_of_gt hB (hb' (B : ℝ) (hnot.mono fun _ h ↦ le_of_not_ge h))
      obtain ⟨i, hi, hBi⟩ := frequently_atTop.mp hfreq N; exact ⟨i, hi, hBi⟩
    · have hb : Filter.IsBoundedUnder (· ≤ ·) atTop (fun i ↦ f i ω) := by
        obtain ⟨N, hN⟩ := hup 0
        exact ⟨c + 1, eventually_atTop.mpr ⟨N, fun i hi ↦ by simpa using hN i hi⟩⟩
      have hc : Filter.IsCoboundedUnder (· ≤ ·) atTop (fun i ↦ f i ω) := by
        refine ⟨B, fun a ha ↦ ?_⟩
        obtain ⟨N, hN⟩ := eventually_atTop.mp ha; obtain ⟨i, hi, hBi⟩ := hfreq N
        exact le_trans hBi (hN i hi)
      refine ⟨hb, hc, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
      have h1k : 1 / ((k : ℝ) + 1) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk; nlinarith
      obtain ⟨N, hN⟩ := hup k
      exact (limsup_le_of_le hc (eventually_atTop.mpr ⟨N, hN⟩)).trans (by linarith)
  rw [heq]
  exact (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hf i) measurable_const).inter
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_le measurable_const (hf i))

private lemma scalarChain_supercritical_aux {r : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hrc : criticalRadius d < r) (u₁ : PosReal) :
    ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
        (isMarkovKernel_scalarChainKernel hd r)),
      Tendsto (fun i ↦ (ω i).1) atTop (nhds 0) ∧
      Filter.IsBoundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) ∧
      Filter.IsCoboundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) ∧
      Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) atTop ≤ criticalRate r d := by
  have hr : 0 < r := lt_trans (criticalRadius_pos d) hrc
  let S : Set (ℕ → PosReal) :=
    {ω | Tendsto (fun i ↦ (ω i).1) atTop (nhds 0)} ∩
    {ω | Filter.IsBoundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) ∧
         Filter.IsCoboundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) ∧
         Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) atTop ≤ criticalRate r d}
  have hS_meas : MeasurableSet S :=
    (MeasureTheory.measurableSet_tendsto_fun
      (fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const).inter
    (measurableSet_bounded_cobounded_limsup_le
      (fun i ↦ measurable_const.mul
        (Real.measurable_log.comp (measurable_subtype_coe.comp (measurable_pi_apply i)))) _)
  have hAE_S : ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁)
      (scalarChainKernel r d) (isMarkovKernel_scalarChainKernel hd r)), ω ∈ S := by
    rw [← map_exp_markovChainLaw hr hd u₁]
    refine (ae_map_iff (Measurable.of_eval fun i ↦
      expPosRealHomeomorph.continuous.measurable.comp (measurable_pi_apply i)).aemeasurable
      hS_meas).mpr ?_
    filter_upwards [logChainKernel_supercritical hd hrc (Real.log u₁.1)]
      with ω ⟨hbot, hb, hc, hlim⟩
    exact ⟨by simpa [Function.comp_def] using Real.tendsto_exp_atBot.comp hbot,
      by simpa using hb, by simpa using hc, by simpa using hlim⟩
  filter_upwards [hAE_S] with ω ⟨ht, hb, hc, hlim⟩; exact ⟨ht, hb, hc, hlim⟩

/-- **Supercritical dichotomy (`thm:sync_v_convergence_d` (i), positive initial distance)**:
for `1 ≤ d`, `criticalRadius d < r`, and any `u₁ : PosReal`, under
`markovChainLaw (Measure.dirac u₁) (scalarChainKernel r d)`, almost surely `(ω i).1 → 0`
exponentially fast with `limsup (1 / i) * log (ω i).1 ≤ criticalRate r d < 0`. -/
theorem scalarChain_supercritical {r : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hrc : criticalRadius d < r) (u₁ : PosReal) :
    ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
        (isMarkovKernel_scalarChainKernel hd r)),
      Tendsto (fun i ↦ (ω i).1) atTop (nhds 0) ∧
      Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) atTop ≤ criticalRate r d := by
  filter_upwards [scalarChain_supercritical_aux hd hrc u₁] with ω ⟨ht, _, _, hlim⟩
  exact ⟨ht, hlim⟩

/-- **Supercritical dichotomy (`thm:sync_v_convergence_d` (i) and `rem:sync_initial_condition`)**:
for `1 ≤ d`, `criticalRadius d < r`, and ANY initial `v₁ : ℝ^d` (including `v₁ = 0`), under
`markovChainLaw (Measure.dirac ⟨‖v₁‖ ^ 2, sq_nonneg _⟩) (scalarNonnegKernel r d)`, almost surely
`(ω i).1 → 0`, `(1 / i) * log (ω i).1` has `limsup ≤ ρ_d < 0` when `v₁ ≠ 0`, and uniformly in
`EReal` (`ENNReal.log 0 = ⊥`)
`limsup ((i : ℝ)⁻¹ * ENNReal.log (ENNReal.ofReal (ω i).1)) ≤ criticalRate r d < 0`. -/
theorem scalarNonnegChain_supercritical {r : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hrc : criticalRadius d < r) (v₁ : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw
      (Measure.dirac ⟨‖v₁‖ ^ 2, sq_nonneg _⟩) (scalarNonnegKernel r d)),
      Tendsto (fun i ↦ (ω i).1) atTop (nhds 0) ∧
      Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (ω i).1))
        atTop ≤ (criticalRate r d : EReal) ∧
      (v₁ ≠ 0 →
        Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) atTop ≤ criticalRate r d) := by
  have hr : 0 < r := lt_trans (criticalRadius_pos d) hrc
  by_cases hv : v₁ = 0
  · subst hv
    rw [show (⟨‖(0 : EuclideanSpace ℝ (Fin d))‖ ^ 2, sq_nonneg _⟩ : NonnegReal) = ⟨0, le_rfl⟩ from
      by ext; simp]
    filter_upwards [ae_eq_zero_markovChainLaw_scalarNonnegKernel_zero hr d] with ω hω
    refine ⟨by simp [hω], limsup_le_of_le (by isBoundedDefault)
      (eventually_ge_atTop 1 |>.mono fun i hi ↦ ?_), fun hne ↦ absurd rfl hne⟩
    rw [hω i, ENNReal.ofReal_zero, ENNReal.log_zero,
      EReal.coe_mul_bot_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hi))]; exact bot_le
  · let u₁ : PosReal := ⟨‖v₁‖ ^ 2, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)⟩
    let S : Set (ℕ → NonnegReal) :=
      {ω | Tendsto (fun i ↦ (ω i).1) atTop (nhds 0)} ∩
      ({ω | Filter.limsup (fun i : ℕ ↦
              (((i : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (ω i).1))
            atTop ≤ (criticalRate r d : EReal)} ∩
       {ω | Filter.IsBoundedUnder (· ≤ ·) atTop (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) ∧
            Filter.IsCoboundedUnder (· ≤ ·) atTop
              (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) ∧
            Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) atTop ≤
              criticalRate r d})
    have hS_meas : MeasurableSet S :=
      (MeasureTheory.measurableSet_tendsto_fun
        (fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const).inter
      ((measurableSet_le (Measurable.limsup fun i : ℕ ↦ measurable_const.mul
        (ENNReal.measurable_log.comp (ENNReal.measurable_ofReal.comp
          (measurable_subtype_coe.comp (measurable_pi_apply i))))) measurable_const).inter
       (measurableSet_bounded_cobounded_limsup_le (Ω := ℕ → NonnegReal)
        (fun i : ℕ ↦ measurable_const.mul
          (Real.measurable_log.comp (measurable_subtype_coe.comp (measurable_pi_apply i))))
        (criticalRate r d)))
    have hAE_S : ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw
        (Measure.dirac ⟨‖v₁‖ ^ 2, sq_nonneg _⟩) (scalarNonnegKernel r d)), ω ∈ S := by
      rw [show (⟨‖v₁‖ ^ 2, sq_nonneg _⟩ : NonnegReal) = posToNonneg u₁ from rfl,
        ← markovChainLaw_scalarChainKernel_map_posToNonneg hr hd u₁]
      refine (ae_map_iff (Measurable.of_eval fun i ↦
        measurable_posToNonneg.comp (measurable_pi_apply i)).aemeasurable hS_meas).mpr ?_
      filter_upwards [scalarChain_supercritical_aux hd hrc u₁] with ω ⟨htend, hb, hc, hlim⟩
      refine ⟨htend, ?_, hb, hc, hlim⟩
      have heq : (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (ENNReal.ofReal (posToNonneg (ω i)).1)) =
          fun i : ℕ ↦ (((1 / (i : ℝ)) * Real.log (ω i).1 : ℝ) : EReal) := by
        funext i; rw [posToNonneg_val, ENNReal.log_ofReal_of_pos (ω i).2, ← EReal.coe_mul]
        congr 1; ring
      change Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (posToNonneg (ω i)).1)) atTop ≤ (criticalRate r d : EReal)
      rw [heq]
      have hlim_eq : Filter.limsup (fun i : ℕ ↦ (((1 / (i : ℝ)) * Real.log (ω i).1 : ℝ) : EReal))
          atTop = ((Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) atTop : ℝ) :
            EReal) :=
        (Monotone.map_limsup_of_continuousAt (F := atTop) (f := fun x : ℝ ↦ (x : EReal))
          EReal.coe_strictMono.monotone (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1)
          continuous_coe_real_ereal.continuousAt hb hc).symm
      rw [hlim_eq]; exact EReal.coe_le_coe_iff.mpr hlim
    filter_upwards [hAE_S] with ω ⟨ht, he, _, _, hlim⟩; exact ⟨ht, he, fun _ ↦ hlim⟩

/-! ### 3. Subcritical Non-Convergence (`thm:sync_v_convergence_d` (ii), part 1) -/

/-- Left-tail boundary threshold `L_* < 0` in the subcritical regime `0 < r < r_c(d)` such that
`H(L) ≥ -2 log r - ρ_d / 2` for all `L ≤ L_*`. -/
def subcritLeftThreshold (r : ℝ) (d : ℕ) : ℝ :=
  if h : 0 < r ∧ r < criticalRadius d then
    min (-1) (Classical.choose (eventually_atBot.mp
      ((tendsto_logDriftFn_atBot h.1).eventually
        (le_mem_nhds (sub_lt_self (-2 * Real.log r)
          (half_pos ((criticalRate_pos_iff h.1 d).mpr h.2)))))))
  else -1

theorem subcritLeftThreshold_neg (r : ℝ) (d : ℕ) : subcritLeftThreshold r d < 0 := by
  by_cases h : 0 < r ∧ r < criticalRadius d
  · rw [subcritLeftThreshold, dite_eq_left h]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · rw [subcritLeftThreshold, dite_eq_right h]; norm_num

theorem logDriftFn_ge_of_le_subcritLeftThreshold {r : ℝ} (hr : 0 < r) {d : ℕ}
    (hrc : r < criticalRadius d) {L : ℝ} (hL : L ≤ subcritLeftThreshold r d) :
    -2 * Real.log r - criticalRate r d / 2 ≤ logDriftFn r L := by
  have hcond : 0 < r ∧ r < criticalRadius d := ⟨hr, hrc⟩
  rw [subcritLeftThreshold, dite_eq_left hcond] at hL
  have hspec := Classical.choose_spec (eventually_atBot.mp
    ((tendsto_logDriftFn_atBot hr).eventually
      (le_mem_nhds (sub_lt_self (-2 * Real.log r)
        (half_pos ((criticalRate_pos_iff hr d).mpr hrc))))))
  exact hspec L (le_trans hL (min_le_right _ _))

/-- **Subcritical non-convergence (`thm:sync_v_convergence_d` (ii))**: for `1 ≤ d`,
`0 < r < criticalRadius d`, and any `u₁ : PosReal`, under
`markovChainLaw (Measure.dirac u₁) (scalarChainKernel r d)`, almost surely `(ω i).1 > exp L_* > 0`
infinitely often, so `(ω i).1 ↛ 0`. -/
theorem scalarChain_subcritical_not_tendsto_zero {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (hrc : r < criticalRadius d) (u₁ : PosReal) :
    (∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
        (isMarkovKernel_scalarChainKernel hd r)),
      ∃ᶠ i in atTop, Real.exp (subcritLeftThreshold r d) < (ω i).1) ∧
    (∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
        (isMarkovKernel_scalarChainKernel hd r)),
      ¬ Tendsto (fun i ↦ (ω i).1) atTop (nhds 0)) := by
  let _ := isProbabilityMeasure_chiSquaredPosMeasure hd
  have hρ : 0 < criticalRate r d := (criticalRate_pos_iff hr d).mpr hrc
  let Lstar := subcritLeftThreshold r d
  let f : PosReal → ℝ := fun y ↦ -2 * Real.log r - criticalRate r d / 2 + Real.log y.1
  have hint : Integrable f (chiSquaredPosMeasure d) :=
    (integrable_const _).add (integrable_log_chiSquaredPosMeasure hd)
  have hmean : ∫ y : PosReal, f y ∂(chiSquaredPosMeasure d) = criticalRate r d / 2 := by
    rw [integral_add (integrable_const _) (integrable_log_chiSquaredPosMeasure hd),
      integral_const, probReal_univ, one_smul, integral_log_chiSquaredPosMeasure hd,
      criticalRate_def]; ring
  have hslln := slln_shifted hd hint; rw [hmean] at hslln
  let pathExp : (ℕ → PosReal) → (ℕ → PosReal) :=
    fun x i ↦ expPosRealHomeomorph (logTraj r (Real.log u₁.1) x i)
  have hm1 : Measurable (fun ω : ℕ → ℝ ↦ fun i : ℕ ↦ expPosRealHomeomorph (ω i)) :=
    Measurable.of_eval fun i ↦
      expPosRealHomeomorph.continuous.measurable.comp (measurable_pi_apply i)
  have hpath_meas : Measurable pathExp := hm1.comp (measurable_logTraj hr (Real.log u₁.1))
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ chiSquaredPosMeasure d).map pathExp =
      @TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
        (isMarkovKernel_scalarChainKernel hd r) := by
    rw [show pathExp = (fun ω i ↦ expPosRealHomeomorph (ω i)) ∘ logTraj r (Real.log u₁.1) from
        rfl, ← Measure.map_map hm1 (measurable_logTraj hr (Real.log u₁.1)),
      map_logTraj_eq_markovChainLaw hr hd (Real.log u₁.1), map_exp_markovChainLaw hr hd u₁]
  have hmeas_freq : MeasurableSet
      {ω : ℕ → PosReal | ∃ᶠ i in atTop, Real.exp Lstar < (ω i).1} := by
    rw [show {ω : ℕ → PosReal | ∃ᶠ i in atTop, Real.exp Lstar < (ω i).1} =
      ⋂ N : ℕ, ⋃ i ≥ N, {ω : ℕ → PosReal | Real.exp Lstar < (ω i).1} from by
        ext ω; simp only [mem_ofPred_eq, frequently_atTop, ge_iff_le, mem_iInter, mem_iUnion,
          exists_prop]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_lt measurable_const (measurable_subtype_coe.comp (measurable_pi_apply i))
  have hfreq : ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁)
      (scalarChainKernel r d) (isMarkovKernel_scalarChainKernel hd r)),
      ∃ᶠ i in atTop, Real.exp Lstar < (ω i).1 := by
    rw [← hmap]
    refine (ae_map_iff hpath_meas.aemeasurable hmeas_freq).mpr ?_
    filter_upwards [hslln] with x hx
    by_contra hnot; rw [not_frequently] at hnot
    obtain ⟨N, hN⟩ := (eventually_atTop (α := ℕ)).mp hnot
    have hlow : ∀ m : ℕ,
        logTraj r (Real.log u₁.1) x N + ∑ j ∈ Finset.Ico N (N + m), f (x (j + 1)) ≤
          logTraj r (Real.log u₁.1) x (N + m) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega : N ≤ N + m), logTraj_succ]
        have hle_L : logTraj r (Real.log u₁.1) x (N + m) ≤ Lstar :=
          Real.exp_le_exp.mp (le_of_not_gt (hN (N + m) (by omega)))
        have hdrift := logDriftFn_ge_of_le_subcritLeftThreshold hr hrc hle_L
        dsimp only [f]; linarith
    have hlim_lhs := tendsto_shifted_Ico_avg (logTraj r (Real.log u₁.1) x N) hx N
    have hinv_L : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹ * Lstar) atTop (nhds 0) := by
      have h0 : Tendsto (fun m : ℕ ↦ ((N + m : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          (by simpa [Nat.add_comm] using tendsto_add_atTop_nat N))
      simpa only [zero_mul] using h0.mul_const Lstar
    have hupper : ∀ m : ℕ, ((N + m : ℕ) : ℝ)⁻¹ *
        (logTraj r (Real.log u₁.1) x N + ∑ j ∈ Finset.Ico N (N + m), f (x (j + 1))) ≤
        ((N + m : ℕ) : ℝ)⁻¹ * Lstar := fun m ↦
      mul_le_mul_of_nonneg_left ((hlow m).trans (Real.exp_le_exp.mp
        (le_of_not_gt (hN (N + m) (by omega))))) (by positivity)
    linarith [le_of_tendsto_of_tendsto hlim_lhs hinv_L (Eventually.of_forall hupper)]
  refine ⟨hfreq, ?_⟩
  filter_upwards [hfreq] with ω hω htend
  obtain ⟨i, hi1, hi2⟩ :=
    (hω.and_eventually (htend.eventually (gt_mem_nhds (Real.exp_pos Lstar)))).exists
  linarith

/-! ### 4. Exponential Tent Lyapunov Drift and Small-Set Minorization -/

/-- Exponential tent Lyapunov function
`W(L) = exp (θ * (max 0 (L₀ - L) + max 0 (L - L_hi)))` on `ℝ`. -/
def logTentWeight (L₀ L_hi θ L : ℝ) : ℝ :=
  Real.exp (θ * (max 0 (L₀ - L) + max 0 (L - L_hi)))

theorem logTentWeight_def (L₀ L_hi θ L : ℝ) :
    logTentWeight L₀ L_hi θ L = Real.exp (θ * (max 0 (L₀ - L) + max 0 (L - L_hi))) := rfl

theorem measurable_logTentWeight (L₀ L_hi θ : ℝ) : Measurable (logTentWeight L₀ L_hi θ) := by
  unfold logTentWeight; fun_prop

theorem logTentWeight_nonneg {L₀ L_hi θ : ℝ} (hθ : 0 ≤ θ) (L : ℝ) :
    0 ≤ logTentWeight L₀ L_hi θ L :=
  le_trans zero_le_one (by
    rw [logTentWeight_def]
    exact Real.one_le_exp (mul_nonneg hθ (add_nonneg (le_max_left _ _) (le_max_left _ _))))

private lemma logTentWeight_le_exp_add_exp {L₀ L_hi θ : ℝ} (hL : L₀ ≤ L_hi) (L : ℝ) :
    logTentWeight L₀ L_hi θ L ≤
      1 + Real.exp (θ * (L₀ - L)) + Real.exp (θ * (L - L_hi)) := by
  rw [logTentWeight_def]
  rcases lt_or_ge L L₀ with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]
    linarith [Real.exp_pos (θ * (L - L_hi))]
  · rcases le_or_gt L L_hi with h2 | h2
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero, mul_zero, Real.exp_zero]
      linarith [Real.exp_pos (θ * (L₀ - L)), Real.exp_pos (θ * (L - L_hi))]
    · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_add]
      linarith [Real.exp_pos (θ * (L₀ - L))]

private lemma hasDerivAt_log_gamma_half_sub {d : ℕ} (hd : 1 ≤ d) :
    HasDerivAt (fun θ : ℝ ↦ Real.log (Real.Gamma ((d : ℝ) / 2 - θ)))
      (-Real.digamma ((d : ℝ) / 2)) 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  have h1 : HasDerivAt (fun θ : ℝ ↦ (d : ℝ) / 2 - θ) (-1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_sub ((d : ℝ) / 2)).congr_deriv (by ring)
  have h2 : HasDerivAt Real.Gamma (Real.Gamma ((d : ℝ) / 2) * Real.digamma ((d : ℝ) / 2))
      ((d : ℝ) / 2 - 0) := by
    have h := Real.hasDerivAt_Gamma_of_pos hd_pos
    have hdig : ∫ t : ℝ in Ioi (0 : ℝ), t ^ ((d : ℝ) / 2 - 1) * (Real.log t * Real.exp (-t)) =
        Real.Gamma ((d : ℝ) / 2) * Real.digamma ((d : ℝ) / 2) := by
      rw [← integral_log_mul_gammaKernel hd_pos]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hdig] at h; simpa [sub_zero] using h
  have hgam_ne : Real.Gamma ((d : ℝ) / 2 - 0) ≠ 0 := by
    rw [sub_zero]; exact (Real.Gamma_pos_of_pos hd_pos).ne'
  refine ((h2.comp (0 : ℝ) h1).log hgam_ne).congr_deriv ?_
  change Real.Gamma ((d : ℝ) / 2) * Real.digamma ((d : ℝ) / 2) * -1 /
      Real.Gamma ((d : ℝ) / 2 - 0) = -Real.digamma ((d : ℝ) / 2)
  rw [sub_zero]; field_simp [(Real.Gamma_pos_of_pos hd_pos).ne']

private lemma exists_subcrit_contraction_theta {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (hrc : r < criticalRadius d) :
    ∃ θ ∈ Ioo (0 : ℝ) (1 / 4),
      Real.exp (θ * (2 * Real.log r + criticalRate r d / 2)) *
        ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d) < 1 := by
  have hρ : 0 < criticalRate r d := (criticalRate_pos_iff hr d).mpr hrc
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_half : (0 : ℝ) < (d : ℝ) / 2 := by positivity
  let g : ℝ → ℝ := fun θ ↦
    θ * (2 * Real.log r + criticalRate r d / 2 - Real.log 2) +
      Real.log (Real.Gamma ((d : ℝ) / 2 - θ)) - Real.log (Real.Gamma ((d : ℝ) / 2))
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : HasDerivAt g (-criticalRate r d / 2) 0 := by
    have hlin : HasDerivAt (fun θ : ℝ ↦ θ * (2 * Real.log r + criticalRate r d / 2 - Real.log 2))
        (2 * Real.log r + criticalRate r d / 2 - Real.log 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const _
    refine ((hlin.add (hasDerivAt_log_gamma_half_sub hd)).sub_const _).congr_deriv ?_
    rw [criticalRate_def]; ring
  have hev := ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono 0 fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).eventually
    (gt_mem_nhds (by linarith : -criticalRate r d / 2 < 0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set θ : ℝ := min (1 / 8) (δ / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hδ)
  have hθ_lt : θ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hneg_slope := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)) hθ_pos
  simp only [slope_def_field, hg0, sub_zero] at hneg_slope
  have hg_neg : g θ < 0 := by have hmul := (div_lt_iff₀ hθ_pos).mp hneg_slope; linarith
  have h1le_d : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hint_eq : ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d) =
      2 ^ (-θ) * Real.Gamma ((d : ℝ) / 2 - θ) / Real.Gamma ((d : ℝ) / 2) := by
    have h :=
      TauCeti.Probability.integral_rpow_chiSquaredMeasure hd_pos (by linarith : -((d : ℝ) / 2) < -θ)
    rw [← map_coe_chiSquaredPosMeasure hd,
      integral_map (f := fun x : ℝ ↦ x ^ (-θ)) measurable_subtype_coe.aemeasurable
        (measurable_id.pow_const (-θ)).aestronglyMeasurable] at h
    simpa [sub_eq_add_neg] using h
  have hgam_pos : 0 < Real.Gamma ((d : ℝ) / 2 - θ) := Real.Gamma_pos_of_pos (by linarith)
  have hgam0_pos : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos hd_half
  have hexp_g : Real.exp (g θ) =
      Real.exp (θ * (2 * Real.log r + criticalRate r d / 2)) *
        ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d) := by
    rw [hint_eq]
    have h1 : Real.log (Real.Gamma ((d : ℝ) / 2 - θ)) - Real.log (Real.Gamma ((d : ℝ) / 2)) =
        Real.log (Real.Gamma ((d : ℝ) / 2 - θ) / Real.Gamma ((d : ℝ) / 2)) :=
      (Real.log_div hgam_pos.ne' hgam0_pos.ne').symm
    have h2 : θ * (2 * Real.log r + criticalRate r d / 2 - Real.log 2) =
        θ * (2 * Real.log r + criticalRate r d / 2) + Real.log 2 * (-θ) := by ring
    dsimp only [g]
    rw [add_sub_assoc, h1, h2, add_assoc, Real.exp_add, Real.exp_add,
      Real.exp_log (div_pos hgam_pos hgam0_pos), ← Real.rpow_def_of_pos two_pos]
    ring
  exact ⟨θ, ⟨hθ_pos, hθ_lt⟩, hexp_g ▸ Real.exp_lt_one_iff.mpr hg_neg⟩

/-- Existence of geometric tent Lyapunov drift parameters for `logChainKernel r d` when
`0 < r < r_c(d)`. -/
theorem logChainKernel_drift_exists {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (hrc : r < criticalRadius d) :
    ∃ (L₀ L_hi θ γ K : ℝ),
      L₀ < L_hi ∧ 0 < θ ∧ θ < 1 / 4 ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ K ∧
      ∀ L : ℝ, Integrable (logTentWeight L₀ L_hi θ) (logChainKernel r d L) ∧
        ∫ y, logTentWeight L₀ L_hi θ y ∂(logChainKernel r d L) ≤
          γ * logTentWeight L₀ L_hi θ L + K := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hγ_lt⟩ := exists_subcrit_contraction_theta hr hd hrc
  let _ := isProbabilityMeasure_chiSquaredPosMeasure hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set Lstar : ℝ := subcritLeftThreshold r d; set L₀ : ℝ := Lstar; set L_hi : ℝ := max 1 (L₀ + 1)
  have hL_ord : L₀ < L_hi := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set γ : ℝ := Real.exp (θ * (2 * Real.log r + criticalRate r d / 2)) *
    ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d)
  have hint_nn_neg : 0 ≤ ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d) :=
    integral_nonneg fun x : PosReal ↦ Real.rpow_nonneg x.2.le (-θ)
  have hγ0 : 0 ≤ γ := mul_nonneg (Real.exp_nonneg _) hint_nn_neg
  have hint_rpow : ∀ q : ℝ, -((d : ℝ) / 2) < q →
      Integrable (fun x : PosReal ↦ (x.1 : ℝ) ^ q) (chiSquaredPosMeasure d) := fun q hq ↦ by
    have h := (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos q).mpr hq
    rw [← map_coe_chiSquaredPosMeasure hd] at h
    exact (integrable_map_measure (measurable_id.pow_const q).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp h
  have h1le_d : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hint_neg := hint_rpow (-θ) (by linarith); have hint_pos := hint_rpow θ (by linarith)
  set C_right : ℝ := 1 + Real.exp (-θ * L_hi) * (2 : ℝ) ^ θ *
    ∫ x : PosReal, (x.1 : ℝ) ^ θ ∂(chiSquaredPosMeasure d)
  set C_mid : ℝ := Real.exp (θ * (L₀ - Real.log (rbfStepVariance r (Real.exp Lstar)))) *
    ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d)
  have hC_mid_nn : 0 ≤ C_mid := mul_nonneg (Real.exp_nonneg _) hint_nn_neg
  set K : ℝ := C_right + C_mid
  have hK0 : 0 ≤ K := add_nonneg (by
    have : 0 ≤ ∫ x : PosReal, (x.1 : ℝ) ^ θ ∂(chiSquaredPosMeasure d) :=
      integral_nonneg fun x : PosReal ↦ Real.rpow_nonneg x.2.le θ
    dsimp only [C_right]; positivity) hC_mid_nn
  refine ⟨L₀, L_hi, θ, γ, K, hL_ord, hθ0, hθ1, hγ0, hγ_lt, hK0, fun L ↦ ?_⟩
  let step : PosReal → ℝ := fun x ↦ L + logDriftFn r L + Real.log x.1
  have hstep_meas : Measurable step :=
    measurable_const.add (Real.measurable_log.comp measurable_subtype_coe)
  let g1 : PosReal → ℝ := fun _ ↦ 1
  let g2 : PosReal → ℝ := fun x ↦ Real.exp (θ * (L₀ - (L + logDriftFn r L))) * (x.1 : ℝ) ^ (-θ)
  let g3 : PosReal → ℝ := fun x ↦ Real.exp (-θ * L_hi) * (2 : ℝ) ^ θ * (x.1 : ℝ) ^ θ
  have hdom_fn : ∀ x : PosReal, logTentWeight L₀ L_hi θ (step x) ≤ g1 x + g2 x + g3 x := fun x ↦ by
    refine (logTentWeight_le_exp_add_exp hL_ord.le (step x)).trans ?_
    have h1 : Real.exp (θ * (L₀ - step x)) = g2 x := by
      dsimp only [step, g2]
      rw [show θ * (L₀ - (L + logDriftFn r L + Real.log x.1)) =
        θ * (L₀ - (L + logDriftFn r L)) + Real.log x.1 * (-θ) from by ring,
        Real.exp_add, ← Real.rpow_def_of_pos x.2]
    have h2 : Real.exp (θ * (step x - L_hi)) ≤ g3 x := by
      dsimp only [step, g3]
      rw [logDriftFn_eq_log_sub hr L, show θ * (L + (Real.log (rbfStepVariance r (Real.exp L)) -
          L) + Real.log x.1 - L_hi) = -θ * L_hi + Real.log (rbfStepVariance r (Real.exp L)) * θ +
          Real.log x.1 * θ from by ring, Real.exp_add, Real.exp_add,
        ← Real.rpow_def_of_pos (rbfStepVariance_pos hr (Real.exp_pos L)),
        ← Real.rpow_def_of_pos x.2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (rbfStepVariance_nonneg hr (Real.exp_nonneg L))
          (rbfStepVariance_lt_two r (Real.exp L)).le hθ0.le) (Real.exp_pos _).le)
        (Real.rpow_nonneg x.2.le θ)
    dsimp only [g1]; linarith
  have hg12_int : Integrable (fun x ↦ g1 x + g2 x) (chiSquaredPosMeasure d) :=
    (integrable_const 1).add (hint_neg.const_mul _)
  have hint_dom : Integrable (fun x ↦ g1 x + g2 x + g3 x) (chiSquaredPosMeasure d) :=
    hg12_int.add (hint_pos.const_mul _)
  have hint_comp : Integrable (fun x : PosReal ↦ logTentWeight L₀ L_hi θ (step x))
      (chiSquaredPosMeasure d) :=
    hint_dom.mono' ((measurable_logTentWeight L₀ L_hi θ).comp hstep_meas).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (logTentWeight_nonneg hθ0.le _)]; exact hdom_fn x)
  have hint_W : Integrable (logTentWeight L₀ L_hi θ) (logChainKernel r d L) := by
    rw [logChainKernel_apply]
    exact (integrable_map_measure (measurable_logTentWeight L₀ L_hi θ).aestronglyMeasurable
      hstep_meas.aemeasurable).mpr hint_comp
  refine ⟨hint_W, ?_⟩
  rw [logChainKernel_apply,
    integral_map hstep_meas.aemeasurable (measurable_logTentWeight L₀ L_hi θ).aestronglyMeasurable]
  have hmono : ∫ x : PosReal, logTentWeight L₀ L_hi θ (step x) ∂(chiSquaredPosMeasure d) ≤
      C_right + Real.exp (θ * (L₀ - (L + logDriftFn r L))) *
        ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d) := by
    refine (integral_mono hint_comp hint_dom hdom_fn).trans_eq ?_
    rw [integral_add hg12_int (hint_pos.const_mul _),
      integral_add (integrable_const 1) (hint_neg.const_mul _)]
    dsimp only [g1, g2, g3, C_right]
    rw [integral_const, integral_const_mul, integral_const_mul, probReal_univ, one_smul]; ring
  by_cases hL : L ≤ Lstar
  · have hdrift_L := logDriftFn_ge_of_le_subcritLeftThreshold hr hrc hL
    have hW_L : logTentWeight L₀ L_hi θ L = Real.exp (θ * (L₀ - L)) := by
      rw [logTentWeight_def, max_eq_right (by linarith : 0 ≤ L₀ - L),
        max_eq_left (by linarith : L - L_hi ≤ 0), add_zero]
    have hexp_le : Real.exp (θ * (L₀ - (L + logDriftFn r L))) ≤
        Real.exp (θ * (2 * Real.log r + criticalRate r d / 2)) * logTentWeight L₀ L_hi θ L := by
      rw [hW_L, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      rw [show θ * (2 * Real.log r + criticalRate r d / 2) + θ * (L₀ - L) =
        θ * (L₀ - (L + (-2 * Real.log r - criticalRate r d / 2))) from by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) hθ0.le
    have hterm1 : Real.exp (θ * (L₀ - (L + logDriftFn r L))) *
        ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d) ≤
        γ * logTentWeight L₀ L_hi θ L :=
      (mul_le_mul_of_nonneg_right hexp_le hint_nn_neg).trans_eq (by dsimp [γ]; ring)
    linarith [hmono, hC_mid_nn, hterm1]
  · push Not at hL
    have hL_drift : Real.log (rbfStepVariance r (Real.exp Lstar)) ≤ L + logDriftFn r L := by
      rw [logDriftFn_eq_log_sub hr L]
      linarith [Real.log_le_log (rbfStepVariance_pos hr (Real.exp_pos Lstar))
        ((rbfStepVariance_strictMono hr).monotone (Real.exp_le_exp.mpr hL.le))]
    have hterm1 : Real.exp (θ * (L₀ - (L + logDriftFn r L))) *
        ∫ x : PosReal, (x.1 : ℝ) ^ (-θ) ∂(chiSquaredPosMeasure d) ≤ C_mid :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith) hθ0.le)) hint_nn_neg
    have hW_nn := logTentWeight_nonneg hθ0.le L (L₀ := L₀) (L_hi := L_hi)
    linarith [hmono, hterm1, mul_nonneg hγ0 hW_nn]

private lemma chiSquaredPDF_lower_bound_on_Icc {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ c > 0, ∀ x ∈ Icc a b, ENNReal.ofReal c ≤ TauCeti.Probability.chiSquaredPDF d x := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hgam : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  set c : ℝ := min (a ^ ((d : ℝ) / 2 - 1)) (b ^ ((d : ℝ) / 2 - 1)) *
    Real.exp (-b / 2) / (2 ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))
  refine ⟨c, div_pos (mul_pos (lt_min (Real.rpow_pos_of_pos ha _)
    (Real.rpow_pos_of_pos hb _)) (Real.exp_pos _)) (by positivity), fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal,
    TauCeti.Probability.chiSquaredPDFReal_of_nonneg hx_pos.le]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
  have hpow : min (a ^ ((d : ℝ) / 2 - 1)) (b ^ ((d : ℝ) / 2 - 1)) ≤ x ^ ((d : ℝ) / 2 - 1) := by
    rcases le_total 0 ((d : ℝ) / 2 - 1) with hnn | hnp
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hx.1 hnn)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hx_pos hx.2 hnp)
  exact mul_le_mul hpow (Real.exp_le_exp.mpr (by linarith [hx.2]))
    (Real.exp_nonneg _) (Real.rpow_nonneg hx_pos.le _)

private lemma logChainKernel_minorized_on_sublevel {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    {L₀ L_hi θ R : ℝ} (hL : L₀ ≤ L_hi) (hθ : 0 < θ) (hR : 1 ≤ R) :
    ∃ α > 0, ∃ ν : Measure ℝ,
      ProbabilityTheory.IsSmallSetDoeblinMinorized (logChainKernel r d)
        {L | logTentWeight L₀ L_hi θ L ≤ R} α ν := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let _ := isProbabilityMeasure_chiSquaredPosMeasure hd
  set B : ℝ := Real.log R / θ; have hB : 0 ≤ B := div_nonneg (Real.log_nonneg hR) hθ.le
  set a : ℝ := L₀ - B; set b : ℝ := L_hi + B; have hab : a ≤ b := by dsimp [a, b]; linarith
  have hsub : {L | logTentWeight L₀ L_hi θ L ≤ R} ⊆ Icc a b := fun L hL_mem ↦ by
    rw [mem_ofPred_eq, logTentWeight_def,
      ← Real.le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one hR)] at hL_mem
    have hdiv : max 0 (L₀ - L) + max 0 (L - L_hi) ≤ B := (le_div_iff₀' hθ).mpr hL_mem
    exact ⟨by dsimp [a]; linarith [le_max_left 0 (L - L_hi), le_max_right 0 (L₀ - L)],
      by dsimp [b]; linarith [le_max_left 0 (L₀ - L), le_max_right 0 (L - L_hi)]⟩
  set m_min : ℝ := Real.log (rbfStepVariance r (Real.exp a))
  set m_max : ℝ := Real.log (rbfStepVariance r (Real.exp b))
  have hm_bounds : ∀ L ∈ Icc a b, m_min ≤ L + logDriftFn r L ∧ L + logDriftFn r L ≤ m_max := by
    intro L hL_mem
    rw [logDriftFn_eq_log_sub hr L, show L + (Real.log (rbfStepVariance r (Real.exp L)) - L) =
      Real.log (rbfStepVariance r (Real.exp L)) from by ring]
    exact ⟨Real.log_le_log (rbfStepVariance_pos hr (Real.exp_pos a))
      ((rbfStepVariance_strictMono hr).monotone (Real.exp_le_exp.mpr hL_mem.1)),
      Real.log_le_log (rbfStepVariance_pos hr (Real.exp_pos L))
      ((rbfStepVariance_strictMono hr).monotone (Real.exp_le_exp.mpr hL_mem.2))⟩
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]; rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  set x_lo : ℝ := Real.exp (-m_max); set x_hi : ℝ := Real.exp (1 - m_min)
  have hx_lo_pos : 0 < x_lo := Real.exp_pos _
  have hx_le_hi : x_lo ≤ x_hi := Real.exp_le_exp.mpr
    (by linarith [(hm_bounds a ⟨le_rfl, hab⟩).1, (hm_bounds a ⟨le_rfl, hab⟩).2])
  obtain ⟨c_pdf, hc_pdf_pos, hpdf_lb⟩ := chiSquaredPDF_lower_bound_on_Icc hd hx_lo_pos hx_le_hi
  set α : ℝ := c_pdf * x_lo; have hα_pos : 0 < α := mul_pos hc_pdf_pos hx_lo_pos
  refine ⟨α, hα_pos, ν, (isSmallSetDoeblinMinorized_iff).mpr
    ⟨hα_pos.le, hν_prob, fun L hL_mem C hC ↦ ?_⟩⟩
  have hm_lo := (hm_bounds L (hsub hL_mem)).1; have hm_hi := (hm_bounds L (hsub hL_mem)).2
  set m : ℝ := L + logDriftFn r L
  have hshift_meas : Measurable (fun x : ℝ ↦ m + Real.log x) :=
    measurable_const.add Real.measurable_log
  have hmap_eq : (chiSquaredPosMeasure d).map
      (fun x : PosReal ↦ L + logDriftFn r L + Real.log x.1) =
      ((chiSquaredPosMeasure d).map Subtype.val).map (fun x : ℝ ↦ m + Real.log x) := by
    rw [Measure.map_map hshift_meas measurable_subtype_coe]; rfl
  rw [logChainKernel_apply, hmap_eq, map_coe_chiSquaredPosMeasure hd,
    Measure.map_apply hshift_meas hC]
  set s : Set ℝ := C ∩ Icc 0 1; have hs_meas : MeasurableSet s := hC.inter measurableSet_Icc
  let f : ℝ → ℝ := fun y ↦ Real.exp (y - m)
  have hf_sub : f '' s ⊆ (fun x : ℝ ↦ m + Real.log x) ⁻¹' C := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_preimage, show m + Real.log (f y) = y from by dsimp [f]; rw [Real.log_exp]; ring]
    exact hy.1
  have hf_mono : MonotoneOn f s := fun _ _ _ _ hxy ↦ Real.exp_le_exp.mpr (sub_le_sub_right hxy m)
  have hf_deriv : ∀ y ∈ s, HasDerivWithinAt f (f y) s y := fun y _ ↦
    (by simpa using ((hasDerivAt_id y).sub_const m).exp :
      HasDerivAt f (Real.exp (y - m)) y).hasDerivWithinAt
  have hpoint : ∀ y ∈ s, ENNReal.ofReal α ≤
      ENNReal.ofReal (f y) * TauCeti.Probability.chiSquaredPDF d (f y) := fun y hy ↦ by
    have hfy_ge : x_lo ≤ f y := by
      dsimp only [x_lo, f]; exact Real.exp_le_exp.mpr (by linarith [hy.2.1])
    have hfy_le : f y ≤ x_hi := by
      dsimp only [x_hi, f]; exact Real.exp_le_exp.mpr (by linarith [hy.2.2])
    rw [show ENNReal.ofReal α = ENNReal.ofReal x_lo * ENNReal.ofReal c_pdf from by
      rw [show α = x_lo * c_pdf from mul_comm c_pdf x_lo, ENNReal.ofReal_mul hx_lo_pos.le]]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hfy_ge) (hpdf_lb (f y) ⟨hfy_ge, hfy_le⟩)
  rw [show ν C = volume s from Measure.restrict_apply hC]
  calc
    ENNReal.ofReal α * volume s
        = ∫⁻ _ in s, ENNReal.ofReal α := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in s, ENNReal.ofReal (f y) * TauCeti.Probability.chiSquaredPDF d (f y) :=
            setLIntegral_mono' hs_meas hpoint
      _ = ∫⁻ x in f '' s, TauCeti.Probability.chiSquaredPDF d x :=
            (lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hs_meas hf_deriv hf_mono
              (TauCeti.Probability.chiSquaredPDF d)).symm
      _ = (TauCeti.Probability.chiSquaredMeasure d) (f '' s) := by
            rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hd_pos,
              withDensity_apply _ (hs_meas.image_of_monotoneOn hf_mono)]
      _ ≤ (TauCeti.Probability.chiSquaredMeasure d)
            ((fun x : ℝ ↦ m + Real.log x) ⁻¹' C) := measure_mono hf_sub

/-! ### 5. Unique Invariant Distribution and TV Ergodicity (`thm:sync_v_convergence_d` (ii)) -/

private lemma integrable_pow_of_drift {κ : Kernel ℝ ℝ} [IsMarkovKernel κ]
    {V : ℝ → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {γ K : ℝ}
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂(κ x) ≤ γ * V x + K) (x₀ : ℝ) :
    ∀ n : ℕ, Integrable V ((κ ^ n) x₀) := fun n ↦ by
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    exact integrable_dirac' hV.stronglyMeasurable (by simp)
  | succ n ih =>
    rw [show (κ ^ (n + 1) : Kernel ℝ ℝ) x₀ = κ ∘ₘ ((κ ^ n) x₀) from
        by rw [pow_succ']; exact Kernel.comp_apply κ (κ ^ n) x₀,
      Measure.integrable_comp_iff hV.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hdrift x).1,
      ((ih.const_mul γ).add (integrable_const K)).mono'
        hV.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
    have hnorm : (∫ y, ‖V y‖ ∂κ x) = ∫ y, V y ∂κ x :=
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; exact abs_of_nonneg (hV0 y))
    rw [Real.norm_eq_abs, hnorm, abs_of_nonneg (integral_nonneg hV0)]; exact (hdrift x).2

private lemma logChainKernel_drift_minorization_setup {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d) :
    ∃ (L₀ L_hi θ γ K R α : ℝ) (ν : Measure ℝ),
      0 < θ ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 ≤ K ∧ 2 * K / (1 - γ) < R ∧ 0 < α ∧
      (∀ L : ℝ, Integrable (logTentWeight L₀ L_hi θ) (logChainKernel r d L) ∧
        ∫ y, logTentWeight L₀ L_hi θ y ∂(logChainKernel r d L) ≤
          γ * logTentWeight L₀ L_hi θ L + K) ∧
      ProbabilityTheory.IsSmallSetDoeblinMinorized (logChainKernel r d)
        {L | logTentWeight L₀ L_hi θ L ≤ R} α ν := by
  let _ := isMarkovKernel_logChainKernel hd r
  obtain ⟨L₀, L_hi, θ, γ, K, hL_ord, hθ0, _, hγ0, hγ1, hK0, hdrift⟩ :=
    logChainKernel_drift_exists hr0 hd hr1
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set R : ℝ := 2 * K / (1 - γ) + 1
  have hR_ge1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (by positivity : 0 ≤ 2 * K) h1γ.le]
  obtain ⟨α, hα0, ν, hmin⟩ := logChainKernel_minorized_on_sublevel hr0 hd hL_ord.le hθ0 hR_ge1
  exact ⟨L₀, L_hi, θ, γ, K, R, α, ν, hθ0, hγ0, hγ1, hK0, by dsimp [R]; linarith, hα0, hdrift, hmin⟩

theorem existsUnique_invariant_logChainKernel {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧ (logChainKernel r d).Invariant μ := by
  let _ := isMarkovKernel_logChainKernel hd r
  obtain ⟨L₀, L_hi, θ, γ, K, R, α, ν, hθ0, hγ0, hγ1, hK0, hR, hα0, hdrift, hmin⟩ :=
    logChainKernel_drift_minorization_setup hr0 hr1 hd
  exact ProbabilityTheory.existsUnique_invariant_of_drift_minorization
    (measurable_logTentWeight L₀ L_hi θ) (logTentWeight_nonneg hθ0.le)
    hγ0 hγ1 hK0 hR hα0 hdrift hmin

private lemma logChainKernel_comp_map_exp {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (ν : Measure ℝ) :
    ((logChainKernel r d) ∘ₘ ν).map expPosRealMeasurableEquiv =
      (scalarChainKernel r d) ∘ₘ (ν.map expPosRealMeasurableEquiv) := by
  let _ := isMarkovKernel_logChainKernel hd r; let _ := isMarkovKernel_scalarChainKernel hd r
  ext A hA
  rw [Measure.map_apply expPosRealMeasurableEquiv.measurable hA,
    Measure.bind_apply (expPosRealMeasurableEquiv.measurable hA) (logChainKernel r d).aemeasurable,
    Measure.bind_apply hA (scalarChainKernel r d).aemeasurable,
    lintegral_map (Kernel.measurable_coe _ hA) expPosRealMeasurableEquiv.measurable]
  refine lintegral_congr fun L ↦ ?_
  rw [← Measure.map_apply expPosRealMeasurableEquiv.measurable hA]
  have hL : (logChainKernel r d L).map expPosRealMeasurableEquiv =
      scalarChainKernel r d (expPosRealMeasurableEquiv L) := by
    have hL' : L = Real.log (expPosRealMeasurableEquiv L).1 := by simp
    conv_lhs => rw [hL']
    exact logChainKernel_map_exp hr hd (expPosRealMeasurableEquiv L)
  exact congrArg (fun m ↦ m A) hL

private lemma pow_logChainKernel_map_exp {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (L : ℝ) (n : ℕ) :
    (((logChainKernel r d) ^ n) L).map expPosRealMeasurableEquiv =
      ((scalarChainKernel r d) ^ n) (expPosRealMeasurableEquiv L) := by
  let _ := isMarkovKernel_logChainKernel hd r; let _ := isMarkovKernel_scalarChainKernel hd r
  induction n with
  | zero =>
    simp [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.map_dirac' expPosRealMeasurableEquiv.measurable]
  | succ n ih =>
    have h1 : ((logChainKernel r d) ^ (n + 1)) L =
        (logChainKernel r d) ∘ₘ (((logChainKernel r d) ^ n) L) := by
      rw [pow_succ']; exact Kernel.comp_apply (logChainKernel r d) ((logChainKernel r d) ^ n) L
    have h2 : ((scalarChainKernel r d) ^ (n + 1)) (expPosRealMeasurableEquiv L) =
        (scalarChainKernel r d) ∘ₘ
          (((scalarChainKernel r d) ^ n) (expPosRealMeasurableEquiv L)) := by
      rw [pow_succ']
      exact Kernel.comp_apply (scalarChainKernel r d) ((scalarChainKernel r d) ^ n) _
    rw [h1, h2, logChainKernel_comp_map_exp hr hd, ih]

/-- Unique invariant probability distribution `π^{\mathbf{v}}` on `PosReal = (0, ∞)` of the
squared-distance Markov chain `scalarChainKernel r d` in the subcritical regime
`0 < r < r_c(d)`. -/
def stationaryScalarLaw (r : ℝ) (d : ℕ) : Measure PosReal :=
  if h : 0 < r ∧ r < criticalRadius d ∧ 1 ≤ d then
    (Classical.choose (existsUnique_invariant_logChainKernel h.1 h.2.1 h.2.2)).map
      expPosRealMeasurableEquiv
  else
    Measure.dirac ⟨1, zero_lt_one⟩

private lemma stationaryScalarLaw_eq_map {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d) :
    ∃ (L₀ L_hi θ : ℝ) (μ : Measure ℝ),
      0 < θ ∧ IsProbabilityMeasure μ ∧ (logChainKernel r d).Invariant μ ∧
      (∀ μ' : Measure ℝ, IsProbabilityMeasure μ' → (logChainKernel r d).Invariant μ' → μ' = μ) ∧
      Integrable (logTentWeight L₀ L_hi θ) μ ∧
      (∀ n : ℕ, ∀ L : ℝ, Integrable (logTentWeight L₀ L_hi θ) (((logChainKernel r d) ^ n) L)) ∧
      (∃ M > 0, ∃ ρ ∈ Ioo (0 : ℝ) 1, ∀ (L : ℝ) (n : ℕ),
        ProbabilityTheory.weightedTVDist (fun y ↦ 1 + logTentWeight L₀ L_hi θ y)
          (((logChainKernel r d) ^ n) L) μ ≤ M * (1 + logTentWeight L₀ L_hi θ L) * ρ ^ n) ∧
      stationaryScalarLaw r d = μ.map expPosRealMeasurableEquiv := by
  let _ := isMarkovKernel_logChainKernel hd r
  have hcond : 0 < r ∧ r < criticalRadius d ∧ 1 ≤ d := ⟨hr0, hr1, hd⟩
  set μ : Measure ℝ := Classical.choose (existsUnique_invariant_logChainKernel hr0 hr1 hd)
  have hμ_spec := Classical.choose_spec (existsUnique_invariant_logChainKernel hr0 hr1 hd)
  have _ : IsProbabilityMeasure μ := hμ_spec.1.1
  obtain ⟨L₀, L_hi, θ, γ, K, R, α, ν, hθ0, hγ0, hγ1, hK0, hR, hα0, hdrift, hmin⟩ :=
    logChainKernel_drift_minorization_setup hr0 hr1 hd
  exact ⟨L₀, L_hi, θ, μ, hθ0, hμ_spec.1.1, hμ_spec.1.2, fun μ' h1 h2 ↦ hμ_spec.2 μ' ⟨h1, h2⟩,
    (ProbabilityTheory.integrable_and_integral_le_of_drift_invariant
      (measurable_logTentWeight L₀ L_hi θ) (logTentWeight_nonneg hθ0.le)
      hγ1 hK0 hdrift hμ_spec.1.2).1,
    fun n L ↦ integrable_pow_of_drift (measurable_logTentWeight L₀ L_hi θ)
      (logTentWeight_nonneg hθ0.le) hdrift L n,
    ProbabilityTheory.weightedTVDist_pow_invariant_le_of_drift_minorization
      (measurable_logTentWeight L₀ L_hi θ) (logTentWeight_nonneg hθ0.le)
      hγ0 hγ1 hK0 hR hα0 hdrift hmin hμ_spec.1.2,
    by rw [stationaryScalarLaw, dite_eq_left hcond]⟩

/-- `stationaryScalarLaw r d` is a probability measure on `PosReal`. -/
theorem isProbabilityMeasure_stationaryScalarLaw (r : ℝ) (d : ℕ) :
    IsProbabilityMeasure (stationaryScalarLaw r d) := by
  by_cases h : 0 < r ∧ r < criticalRadius d ∧ 1 ≤ d
  · obtain ⟨_, _, _, μ, _, hμ_prob, _, _, _, _, _, hdef⟩ :=
      stationaryScalarLaw_eq_map h.1 h.2.1 h.2.2
    rw [hdef]
    exact (Measure.isProbabilityMeasure_map_iff
      expPosRealMeasurableEquiv.measurable.aemeasurable).mpr hμ_prob
  · rw [stationaryScalarLaw, dite_eq_right h]; infer_instance

/-- Invariance of `stationaryScalarLaw r d` under `scalarChainKernel r d` when
`0 < r < criticalRadius d` and `1 ≤ d`. -/
theorem invariant_stationaryScalarLaw {r : ℝ} {d : ℕ} (hr0 : 0 < r) (hr1 : r < criticalRadius d)
    (hd : 1 ≤ d) :
    (scalarChainKernel r d).Invariant (stationaryScalarLaw r d) := by
  obtain ⟨_, _, _, μ, _, _, hμ_inv, _, _, _, _, hdef⟩ := stationaryScalarLaw_eq_map hr0 hr1 hd
  rw [ProbabilityTheory.Kernel.Invariant, hdef, ← logChainKernel_comp_map_exp hr0 hd μ, hμ_inv.def]

/-- Uniqueness of the invariant probability distribution on `PosReal` in the subcritical regime
`0 < r < criticalRadius d`. -/
theorem eq_stationaryScalarLaw_of_invariant {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d) {ν : Measure PosReal}
    (hν_prob : IsProbabilityMeasure ν) (hν_inv : (scalarChainKernel r d).Invariant ν) :
    ν = stationaryScalarLaw r d := by
  obtain ⟨_, _, _, μ, _, _, _, hμ_uniq, _, _, _, hdef⟩ := stationaryScalarLaw_eq_map hr0 hr1 hd
  let μ' : Measure ℝ := ν.map expPosRealMeasurableEquiv.symm
  have hμ'_prob : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff
      expPosRealMeasurableEquiv.symm.measurable.aemeasurable).mpr hν_prob
  have hsymm : μ'.map expPosRealMeasurableEquiv = ν := by
    dsimp [μ']; rw [Measure.map_map expPosRealMeasurableEquiv.measurable
      expPosRealMeasurableEquiv.symm.measurable]; simp
  have hμ'_inv : (logChainKernel r d).Invariant μ' := by
    rw [ProbabilityTheory.Kernel.Invariant]
    have hback : (logChainKernel r d ∘ₘ μ').map expPosRealMeasurableEquiv =
        μ'.map expPosRealMeasurableEquiv := by
      rw [logChainKernel_comp_map_exp hr0 hd μ', hsymm, hν_inv.def]
    calc
      logChainKernel r d ∘ₘ μ'
          = ((logChainKernel r d ∘ₘ μ').map expPosRealMeasurableEquiv).map
              expPosRealMeasurableEquiv.symm := (MeasurableEquiv.map_map_symm _).symm
      _ = (μ'.map expPosRealMeasurableEquiv).map expPosRealMeasurableEquiv.symm := by rw [hback]
      _ = μ' := MeasurableEquiv.map_map_symm _
  rw [hdef, ← hμ_uniq μ' hμ'_prob hμ'_inv, hsymm]

/-- Total-variation convergence `tvDist (((scalarChainKernel r d) ^ i) u₁) (stationaryScalarLaw r d)
→ 0` from every initial state `u₁ : PosReal` when `0 < r < criticalRadius d` and `1 ≤ d`. -/
theorem tendsto_tvDist_pow_scalarChainKernel {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d) (u₁ : PosReal) :
    Tendsto
      (fun i : ℕ ↦ MeasureTheory.tvDist (((scalarChainKernel r d) ^ i) u₁)
        (stationaryScalarLaw r d))
      atTop (nhds 0) := by
  let _ := isMarkovKernel_logChainKernel hd r
  obtain ⟨L₀, L_hi, θ, μ, hθ0, hμ_prob, _, _, hVμ, hVn, ⟨M, _, ρ, ⟨hρ0, hρ1⟩, hgeom⟩, hdef⟩ :=
    stationaryScalarLaw_eq_map hr0 hr1 hd
  set L₁ : ℝ := Real.log u₁.1
  have hu₁_eq : expPosRealMeasurableEquiv L₁ = u₁ := Subtype.ext (Real.exp_log u₁.2)
  have htv_eq : ∀ i : ℕ,
      MeasureTheory.tvDist (((scalarChainKernel r d) ^ i) u₁) (stationaryScalarLaw r d) =
        MeasureTheory.tvDist (((logChainKernel r d) ^ i) L₁) μ := fun i ↦ by
    rw [hdef, ← hu₁_eq, ← pow_logChainKernel_map_exp hr0 hd L₁ i]
    exact MeasureTheory.tvDist_map_eq_of_measurableEquiv expPosRealMeasurableEquiv _ _
  simp_rw [htv_eq]
  have hW1 : ∀ y : ℝ, 1 ≤ 1 + logTentWeight L₀ L_hi θ y := fun y ↦ by
    linarith [logTentWeight_nonneg (L₀ := L₀) (L_hi := L_hi) hθ0.le y]
  refine squeeze_zero (fun _ ↦ MeasureTheory.tvDist_nonneg) (fun i ↦
    (ProbabilityTheory.tvDist_le_weightedTVDist hW1
      ((integrable_const 1).add (hVn i L₁)) ((integrable_const 1).add hVμ)).trans (hgeom L₁ i))
    ?_
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul
    (M * (1 + logTentWeight L₀ L_hi θ L₁))

/-- Integrability of `|log u|` under the unique stationary distribution `stationaryScalarLaw r d`
in the subcritical regime `0 < r < criticalRadius d` (`1 ≤ d`). -/
theorem integrable_abs_log_stationaryScalarLaw {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d) :
    Integrable (fun u : PosReal ↦ |Real.log u.1|) (stationaryScalarLaw r d) := by
  obtain ⟨L₀, L_hi, θ, μ, hθ0, hμ_prob, _, _, hVμ, _, _, hdef⟩ :=
    stationaryScalarLaw_eq_map hr0 hr1 hd
  set C : ℝ := max |L₀| |L_hi|
  have hdom_le : ∀ L : ℝ, |L| ≤ C + θ⁻¹ * logTentWeight L₀ L_hi θ L := fun L ↦ by
    have hW_nn := logTentWeight_nonneg (L₀ := L₀) (L_hi := L_hi) hθ0.le L
    have hbound : ∀ a : ℝ, a ≤ max 0 (L₀ - L) + max 0 (L - L_hi) →
        a ≤ θ⁻¹ * logTentWeight L₀ L_hi θ L := fun a ha ↦ by
      have hexp : 1 + θ * a ≤ logTentWeight L₀ L_hi θ L := by
        rw [logTentWeight_def]
        exact (by linarith [Real.add_one_le_exp (θ * a)] : 1 + θ * a ≤ Real.exp (θ * a)).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha hθ0.le))
      rw [inv_mul_eq_div, le_div_iff₀' hθ0]; linarith
    rcases le_or_gt L L₀ with h1 | h1
    · have := hbound (L₀ - L) (by linarith [le_max_right 0 (L₀ - L), le_max_left 0 (L - L_hi)])
      have habs : |L| ≤ |L₀| + (L₀ - L) := by
        rcases le_total 0 L with hL0 | hL0
        · rw [abs_of_nonneg hL0]; linarith [le_abs_self L₀]
        · rw [abs_of_nonpos hL0]; linarith [neg_abs_le L₀]
      linarith [le_max_left |L₀| |L_hi|]
    · rcases le_or_gt L_hi L with h2 | h2
      · have := hbound (L - L_hi) (by linarith [le_max_left 0 (L₀ - L), le_max_right 0 (L - L_hi)])
        have habs : |L| ≤ |L_hi| + (L - L_hi) := by
          rcases le_total 0 L with hL0 | hL0
          · rw [abs_of_nonneg hL0]; linarith [le_abs_self L_hi]
          · rw [abs_of_nonpos hL0]; linarith [neg_abs_le L_hi]
        linarith [le_max_right |L₀| |L_hi|]
      · have habs : |L| ≤ C := abs_le.mpr ⟨by linarith [neg_abs_le L₀, le_max_left |L₀| |L_hi|],
          by linarith [le_abs_self L_hi, le_max_right |L₀| |L_hi|]⟩
        linarith [mul_nonneg (inv_nonneg.mpr hθ0.le) hW_nn]
  have hlog_int : Integrable (fun L : ℝ ↦ |L|) μ :=
    ((integrable_const C).add (hVμ.const_mul θ⁻¹)).mono'
      continuous_abs.measurable.aestronglyMeasurable
      (ae_of_all _ fun L ↦ by rw [Real.norm_of_nonneg (abs_nonneg L)]; exact hdom_le L)
  have hmeas_abs : Measurable (fun u : PosReal ↦ |Real.log u.1|) :=
    continuous_abs.measurable.comp (Real.measurable_log.comp measurable_subtype_coe)
  rw [hdef, integrable_map_measure hmeas_abs.aestronglyMeasurable
    expPosRealMeasurableEquiv.measurable.aemeasurable]
  exact hlog_int.congr (ae_of_all _ fun L ↦ by simp)

/-- Non-degeneracy of `stationaryScalarLaw r d`: the stationary distribution assigns strictly
positive probability to `(exp (subcritLeftThreshold r d), ∞) ⊂ (0, ∞)`. -/
theorem stationaryScalarLaw_Ioi_pos {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d) :
    0 < stationaryScalarLaw r d
      (Ioi (⟨Real.exp (subcritLeftThreshold r d), Real.exp_pos _⟩ : PosReal)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨_, _, _, μ, _, hμ_prob, hμ_inv, _, _, _, _, hdef⟩ := stationaryScalarLaw_eq_map hr0 hr1 hd
  set L_thr : ℝ := subcritLeftThreshold r d
  have hpre : expPosRealMeasurableEquiv ⁻¹'
      Ioi (⟨Real.exp L_thr, Real.exp_pos _⟩ : PosReal) = Ioi L_thr := by
    ext L; simp [← Subtype.coe_lt_coe]
  rw [hdef, Measure.map_apply expPosRealMeasurableEquiv.measurable measurableSet_Ioi, hpre]
  by_contra hzero; rw [not_lt, nonpos_iff_eq_zero] at hzero
  have hbind : (∫⁻ L : ℝ, (logChainKernel r d L) (Ioi L_thr) ∂μ) = 0 := by
    rw [← Measure.bind_apply measurableSet_Ioi (logChainKernel r d).aemeasurable, hμ_inv.def, hzero]
  obtain ⟨L, hL0⟩ := ((lintegral_eq_zero_iff
    (ProbabilityTheory.Kernel.measurable_coe _ measurableSet_Ioi)).mp hbind).exists
  have hpos_step : 0 < (logChainKernel r d L) (Ioi L_thr) := by
    set m : ℝ := L + logDriftFn r L; set x₀ : ℝ := Real.exp (L_thr - m + 1)
    have hx₀_pos : 0 < x₀ := Real.exp_pos _
    have hm : Measurable (fun x : ℝ ↦ m + Real.log x) := measurable_const.add Real.measurable_log
    have hmap_eq : (chiSquaredPosMeasure d).map
        (fun x : PosReal ↦ L + logDriftFn r L + Real.log x.1) =
        ((chiSquaredPosMeasure d).map Subtype.val).map (fun x : ℝ ↦ m + Real.log x) := by
      rw [Measure.map_map hm measurable_subtype_coe]; rfl
    rw [logChainKernel_apply, hmap_eq, map_coe_chiSquaredPosMeasure hd,
      Measure.map_apply hm measurableSet_Ioi]
    have hsub : Icc x₀ (x₀ + 1) ⊆ (fun x : ℝ ↦ m + Real.log x) ⁻¹' Ioi L_thr := fun x hx ↦ by
      rw [mem_preimage, mem_Ioi]
      linarith [(Real.log_exp (L_thr - m + 1)).symm ▸ Real.log_le_log hx₀_pos hx.1]
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hd_pos,
      withDensity_apply _ measurableSet_Icc]
    obtain ⟨c₀, hc₀_pos, hpt⟩ :=
      chiSquaredPDF_lower_bound_on_Icc hd hx₀_pos (le_add_of_nonneg_right zero_le_one)
    calc
      0 < ENNReal.ofReal c₀ * volume (Icc x₀ (x₀ + 1)) := by
            rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
            exact ENNReal.ofReal_pos.mpr hc₀_pos
      _ = ∫⁻ _ in Icc x₀ (x₀ + 1), ENNReal.ofReal c₀ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in Icc x₀ (x₀ + 1), TauCeti.Probability.chiSquaredPDF d x :=
            setLIntegral_mono' measurableSet_Icc hpt
  exact hpos_step.ne' hL0

/-- **Subcritical dichotomy (`thm:sync_v_convergence_d` (ii))**: for `1 ≤ d`, `0 < r < r_c(d)`,
and `v₁ ≠ 0`, the chain `v_i` does not converge to `0` almost surely, and the squared-distance
chain `u_i = ‖v_i‖^2` has the unique invariant probability distribution
`stationaryScalarLaw r d` (`π^{\mathbf{v}}`) on `(0, ∞)`, converges to `stationaryScalarLaw r d`
in total variation from every initial `u₁ > 0`, satisfies `𝔼_{π^{\mathbf{v}}}[|log u|] < ∞`,
and assigns positive probability to `(exp (subcritLeftThreshold r d), ∞)`. -/
theorem scalarChain_subcritical_ergodic {r : ℝ} {d : ℕ} (hr0 : 0 < r)
    (hr1 : r < criticalRadius d) (hd : 1 ≤ d) {v₁ : EuclideanSpace ℝ (Fin d)} (hv₁ : v₁ ≠ 0) :
    let u₁ : PosReal := ⟨‖v₁‖ ^ 2, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₁)⟩
    (∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r d)
        (isMarkovKernel_scalarChainKernel hd r)),
      ¬ Tendsto (fun i ↦ (ω i).1) atTop (nhds 0)) ∧
    IsProbabilityMeasure (stationaryScalarLaw r d) ∧
    (scalarChainKernel r d).Invariant (stationaryScalarLaw r d) ∧
    (∀ ν : Measure PosReal, IsProbabilityMeasure ν → (scalarChainKernel r d).Invariant ν →
      ν = stationaryScalarLaw r d) ∧
    (∀ u₀ : PosReal, Tendsto
      (fun i : ℕ ↦ MeasureTheory.tvDist (((scalarChainKernel r d) ^ i) u₀)
        (stationaryScalarLaw r d))
      atTop (nhds 0)) ∧
    Integrable (fun u : PosReal ↦ |Real.log u.1|) (stationaryScalarLaw r d) ∧
    0 < stationaryScalarLaw r d
      (Ioi (⟨Real.exp (subcritLeftThreshold r d), Real.exp_pos _⟩ : PosReal)) := by
  intro u₁
  exact ⟨(scalarChain_subcritical_not_tendsto_zero hr0 hd hr1 u₁).2,
    isProbabilityMeasure_stationaryScalarLaw r d, invariant_stationaryScalarLaw hr0 hr1 hd,
    fun _ h1 h2 ↦ eq_stationaryScalarLaw_of_invariant hr0 hr1 hd h1 h2,
    tendsto_tvDist_pow_scalarChainKernel hr0 hr1 hd,
    integrable_abs_log_stationaryScalarLaw hr0 hr1 hd, stationaryScalarLaw_Ioi_pos hr0 hr1 hd⟩

/-! ### 6. One-Dimensional Specialization (`prop:sync_v_convergence`, `d = 1`) -/

/-- Explicit one-dimensional critical log-rate `ρ_1 = -γ - log 2 - 2 log r`. -/
theorem criticalRate_one (r : ℝ) :
    criticalRate r 1 = -Real.eulerMascheroniConstant - Real.log 2 - 2 * Real.log r := by
  rw [criticalRate_def, show ((1 : ℕ) : ℝ) / 2 = 1 / 2 from by norm_num,
    real_digamma_one_half]; ring

/-- **One-dimensional supercritical dichotomy (`prop:sync_v_convergence` (i) and
`rem:sync_initial_condition`, `d = 1`)**: when `r > r_c(1) = 1 / (√2 e^{γ/2})`, for any initial
`v₁ : EuclideanSpace ℝ (Fin 1)`, `v_i^2 → 0` almost surely and
`limsup_{i → ∞} i⁻¹ log(v_i^2) ≤ ρ_1 < 0`. -/
theorem scalarNonnegChain_supercritical_one {r : ℝ} (hrc : criticalRadiusOne < r)
    (v₁ : EuclideanSpace ℝ (Fin 1)) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw
      (Measure.dirac ⟨‖v₁‖ ^ 2, sq_nonneg _⟩) (scalarNonnegKernel r 1)),
      Tendsto (fun i ↦ (ω i).1) atTop (nhds 0) ∧
      Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (ω i).1)) atTop ≤ (criticalRate r 1 : EReal) ∧
      (v₁ ≠ 0 →
        Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) atTop ≤ criticalRate r 1) :=
  scalarNonnegChain_supercritical le_rfl (by rwa [criticalRadius_one_eq]) v₁

/-- **One-dimensional supercritical dichotomy on `(0, ∞)` (`prop:sync_v_convergence` (i))**:
when `r > r_c(1)` and `v₁ ≠ 0`, `v_i^2 → 0` almost surely and
`limsup_{i → ∞} (1 / i) log(v_i^2) ≤ ρ_1 < 0`. -/
theorem scalarChain_supercritical_one {r : ℝ} (hrc : criticalRadiusOne < r)
    {v₁ : EuclideanSpace ℝ (Fin 1)} (hv₁ : v₁ ≠ 0) :
    ∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _
        (Measure.dirac ⟨‖v₁‖ ^ 2, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₁)⟩)
        (scalarChainKernel r 1) (isMarkovKernel_scalarChainKernel le_rfl r)),
      Tendsto (fun i ↦ (ω i).1) atTop (nhds 0) ∧
      Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i).1) atTop ≤ criticalRate r 1 :=
  scalarChain_supercritical le_rfl (by rwa [criticalRadius_one_eq])
    ⟨‖v₁‖ ^ 2, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₁)⟩

/-- **One-dimensional subcritical dichotomy (`prop:sync_v_convergence` (ii), `d = 1`)**:
when `0 < r < r_c(1)` and `v₁ ≠ 0`, `v_i` does not converge to `0` almost surely and `u_i = v_i^2`
converges in total variation to the unique invariant probability distribution
`stationaryScalarLaw r 1` on `(0, ∞)`. -/
theorem scalarChain_subcritical_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < criticalRadiusOne)
    {v₁ : EuclideanSpace ℝ (Fin 1)} (hv₁ : v₁ ≠ 0) :
    let u₁ : PosReal := ⟨‖v₁‖ ^ 2, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv₁)⟩
    (∀ᵐ ω ∂(@TauCeti.Probability.markovChainLaw _ _ (Measure.dirac u₁) (scalarChainKernel r 1)
        (isMarkovKernel_scalarChainKernel le_rfl r)),
      ¬ Tendsto (fun i ↦ (ω i).1) atTop (nhds 0)) ∧
    IsProbabilityMeasure (stationaryScalarLaw r 1) ∧
    (scalarChainKernel r 1).Invariant (stationaryScalarLaw r 1) ∧
    (∀ ν : Measure PosReal, IsProbabilityMeasure ν → (scalarChainKernel r 1).Invariant ν →
      ν = stationaryScalarLaw r 1) ∧
    (∀ u₀ : PosReal, Tendsto
      (fun i : ℕ ↦ MeasureTheory.tvDist (((scalarChainKernel r 1) ^ i) u₀)
        (stationaryScalarLaw r 1))
      atTop (nhds 0)) ∧
    Integrable (fun u : PosReal ↦ |Real.log u.1|) (stationaryScalarLaw r 1) ∧
    0 < stationaryScalarLaw r 1
      (Ioi (⟨Real.exp (subcritLeftThreshold r 1), Real.exp_pos _⟩ : PosReal)) :=
  scalarChain_subcritical_ergodic hr0 (by rwa [criticalRadius_one_eq]) le_rfl hv₁

end Papers.arxiv_2606_08218
