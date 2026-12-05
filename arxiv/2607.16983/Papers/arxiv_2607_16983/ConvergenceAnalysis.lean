module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
   Taejoon Kim, Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector
   Design for OTA-FL with Imperfect CSI", arXiv:2607.16983 (v1),
   https://arxiv.org/abs/2607.16983. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_16983/README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2607_16983.ConvergenceDriftLemmas
public import Papers.arxiv_2607_16983.ConvergenceErrorBounds
public import Papers.arxiv_2607_16983.SystemModel

import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence Analysis for Over-the-Air Federated Learning with Imperfect CSI

Formalization of the single-round descent inequality, multi-round non-convex convergence bound,
instantaneous-MSE specialization, and concrete finite probability-space witness for over-the-air
federated learning (OTA-FL) with non-IID local objectives, multiple local stochastic gradient
steps, and imperfect channel state information (CSI) from Xiaoyan Ma, Shahryar Zehtabi, Yinan Zou,
Taejoon Kim, and Christopher G. Brinton, "Transmit Coefficients and Receive Combining Vector Design
for OTA-FL with Imperfect CSI", `arXiv:2607.16983v1`.

## Main declarations

* `one_step_smooth_bound`: deterministic single-round descent bound combining `L`-smoothness of
  `globalLoss F` with Young's inequalities on the aggregation-error inner products.
* `one_step_expected_descent`: expected single-round global objective descent bound under bounded
  heterogeneity, `L`-smoothness, bounded stochastic gradient variance, bounded coordinate variance,
  and the step-size threshold.
* `theorem1_convergence_bound`: multi-round non-convex convergence upper bound on the average
  expected squared gradient norm over `T` global rounds.
* `theorem1_convergence_bound_instMSE`: specialization of `theorem1_convergence_bound`
  expressing the wireless aggregation distortion term via `instMSEFormula`.
* `exists_theorem1_witness`: explicit finite probability-space witness (`T = 2`, `K = 2`, `N = 2`,
  `I = 2`) proving joint satisfiability of all convergence hypotheses with non-IID losses, nonzero
  gradient noise, and nonzero OTA aggregation error.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.16983v1`):
* Section III-A (Theorem 1) and Appendix A: `one_step_smooth_bound`, `one_step_expected_descent`,
  `theorem1_convergence_bound`, `theorem1_convergence_bound_instMSE`, and
  `exists_theorem1_witness`.

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped BigOperators InnerProductSpace MeasureTheory ProbabilityTheory
open Filter Finset MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2607_16983

/-! ### 1. One-Step Descent and Multi-Round Convergence Theorem -/

section ConvergenceBounds

private lemma integral_add_four {Ω : Type*} [MeasureSpace Ω] {a b c d : Ω → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) (hd : Integrable d) :
    ∫ ω, (a ω + b ω + c ω + d ω) = (∫ ω, a ω) + (∫ ω, b ω) + (∫ ω, c ω) + (∫ ω, d ω) := by
  have h1 := integral_add ((ha.add hb).add hc) hd
  have h2 := integral_add (ha.add hb) hc
  have h3 := integral_add ha hb
  dsimp only [Pi.add_apply] at h1 h2 h3
  rw [h1, h2, h3]

private lemma integrable_norm_add_sq {Ω E : Type*} [MeasureSpace Ω] [NormedAddCommGroup E]
    {f g : Ω → E} (hf_m : AEStronglyMeasurable f) (hg_m : AEStronglyMeasurable g)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2)) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2)) :
    Integrable (fun ω ↦ ‖f ω + g ω‖ ^ 2) := by
  refine ((hf.add hg).const_mul 2).mono' (((hf_m.add hg_m).norm).pow 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f ω) (g ω)) 2
  nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]

private lemma integrable_norm_sub_sq {Ω E : Type*} [MeasureSpace Ω] [NormedAddCommGroup E]
    {f g : Ω → E} (hf_m : AEStronglyMeasurable f) (hg_m : AEStronglyMeasurable g)
    (hf : Integrable (fun ω ↦ ‖f ω‖ ^ 2)) (hg : Integrable (fun ω ↦ ‖g ω‖ ^ 2)) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) := by
  simpa [sub_eq_add_neg] using integrable_norm_add_sq hf_m hg_m.neg hf (by simpa using hg)

private lemma integrable_inner_real {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    {u v : Ω → EuclideanSpace ℝ (Fin N)}
    (hu_m : AEStronglyMeasurable u) (hv_m : AEStronglyMeasurable v)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2)) (hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2)) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) := by
  refine (hu_sq.add hv_sq).mono' (continuous_inner.comp_aestronglyMeasurable (hu_m.prodMk hv_m))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  have := abs_real_inner_le_norm (u ω) (v ω)
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖), norm_nonneg (u ω), norm_nonneg (v ω)]

private lemma integrable_smooth_loss {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {L : ℝ} (hf : IsLSmooth f L)
    {u : Ω → EuclideanSpace ℝ (Fin N)} (hu_int : Integrable u)
    (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2)) : Integrable (fun ω ↦ f (u ω)) := by
  have hL : 0 ≤ L := hf.nonneg
  refine (((integrable_const |f 0|).add (hu_int.norm.const_mul ‖gradient f 0‖)).add
    (hu_sq.const_mul (3 * L / 2))).mono'
    (hf.differentiable.continuous.comp_aestronglyMeasurable hu_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_le]
  have hUp := hf.descent_ineq 0 (u ω)
  rw [sub_zero] at hUp
  have hLow := hf.descent_ineq (u ω) 0
  rw [zero_sub, inner_neg_right, norm_neg] at hLow
  have := real_inner_le_norm (gradient f 0) (u ω)
  have hCS2 : -⟪gradient f (u ω), u ω⟫_ℝ ≤ (L * ‖u ω‖ + ‖gradient f 0‖) * ‖u ω‖ := by
    have hIn : -⟪gradient f (u ω), u ω⟫_ℝ ≤ ‖gradient f (u ω)‖ * ‖u ω‖ := by
      rw [← inner_neg_right]
      simpa using real_inner_le_norm (gradient f (u ω)) (-u ω)
    have hLip : ‖gradient f (u ω)‖ ≤ L * ‖u ω‖ + ‖gradient f 0‖ := by
      have h1 := norm_add_le (gradient f (u ω) - gradient f 0) (gradient f 0)
      simp only [sub_add_cancel] at h1
      have h2 := hf.lipschitz (u ω) 0
      rw [sub_zero] at h2
      linarith
    exact hIn.trans (mul_le_mul_of_nonneg_right hLip (norm_nonneg _))
  exact ⟨by linarith [le_abs_self (-f 0), neg_abs_le (f 0), mul_nonneg hL (sq_nonneg ‖u ω‖)],
    by linarith [le_abs_self (f 0), mul_nonneg hL (sq_nonneg ‖u ω‖)]⟩

private lemma integrable_step_update {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    {w d : Ω → EuclideanSpace ℝ (Fin N)} (lam : ℝ)
    (hw1 : Integrable w) (hw2 : Integrable (fun ω ↦ ‖w ω‖ ^ 2))
    (hd1 : Integrable d) (hd2 : Integrable (fun ω ↦ ‖d ω‖ ^ 2)) :
    Integrable (fun ω ↦ w ω - lam • d ω) ∧ Integrable (fun ω ↦ ‖w ω - lam • d ω‖ ^ 2) :=
  ⟨hw1.sub (hd1.smul lam),
    integrable_norm_sub_sq hw1.aestronglyMeasurable (hd1.smul lam).aestronglyMeasurable hw2
      (by simp_rw [norm_smul, mul_pow]; exact hd2.const_mul _)⟩

/-- Deterministic single-round descent upper bound on `globalLoss F` combining `L`-smoothness
with Young's inequalities on the gradient-error and update-error inner products. -/
theorem one_step_smooth_bound {K N : ℕ} (hK : 0 < K)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {L lam : ℝ}
    (hlam : 0 ≤ lam) (hSmooth : ∀ k : Fin K, IsLSmooth (F k) L)
    (w : EuclideanSpace ℝ (Fin N))
    (thetaLocal : Fin K → EuclideanSpace ℝ (Fin N)) (sHat : Fin N → ℂ) :
    globalLoss F (w - lam • denormAggGrad thetaLocal sHat) - globalLoss F w ≤
      -lam * ⟪gradient (globalLoss F) w, avgAggGrad thetaLocal⟫_ℝ +
      (lam / 2) * ‖gradient (globalLoss F) w‖ ^ 2 +
      (lam / 2 + lam ^ 2 * L) * ‖aggGradError thetaLocal sHat‖ ^ 2 +
      lam ^ 2 * L * ‖avgAggGrad thetaLocal‖ ^ 2 := by
  have hGS := isLSmooth_globalLoss hK hSmooth
  have hL : 0 ≤ L := hGS.nonneg
  have hDesc := hGS.descent_ineq w (w - lam • denormAggGrad thetaLocal sHat)
  rw [show w - lam • denormAggGrad thetaLocal sHat - w =
      -(lam • (avgAggGrad thetaLocal + aggGradError thetaLocal sHat)) by
      rw [aggGradError_def]; abel_nf,
    inner_neg_right, real_inner_smul_right, inner_add_right, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hlam, mul_pow, norm_add_sq_real] at hDesc
  have hYA : -⟪gradient (globalLoss F) w, aggGradError thetaLocal sHat⟫_ℝ ≤
      (1 / 2) * ‖gradient (globalLoss F) w‖ ^ 2 + (1 / 2) * ‖aggGradError thetaLocal sHat‖ ^ 2 := by
    have := @norm_add_sq_real (EuclideanSpace ℝ (Fin N)) _ _
      (gradient (globalLoss F) w) (aggGradError thetaLocal sHat)
    nlinarith [sq_nonneg ‖gradient (globalLoss F) w + aggGradError thetaLocal sHat‖]
  have hYB : ⟪avgAggGrad thetaLocal, aggGradError thetaLocal sHat⟫_ℝ ≤
      (1 / 2) * ‖avgAggGrad thetaLocal‖ ^ 2 + (1 / 2) * ‖aggGradError thetaLocal sHat‖ ^ 2 := by
    have := @norm_sub_sq_real (EuclideanSpace ℝ (Fin N)) _ _
      (avgAggGrad thetaLocal) (aggGradError thetaLocal sHat)
    nlinarith [sq_nonneg ‖avgAggGrad thetaLocal - aggGradError thetaLocal sHat‖]
  have := mul_le_mul_of_nonneg_left hYA hlam
  have := mul_le_mul_of_nonneg_left hYB (by positivity : 0 ≤ lam ^ 2 * L)
  linarith

/-- Expected single-round global objective descent inequality under bounded heterogeneity,
`L`-smoothness, bounded stochastic gradient variance, bounded coordinate variance, and the
step-size threshold. -/
theorem one_step_expected_descent
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {K N I : ℕ} (hK : 0 < K) (hI : 2 ≤ I)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {L lam sigmaD2 xi2 Gamma : ℝ}
    (hL : 0 < L) (hlam : 0 ≤ lam)
    (hlam_le : lam ≤ min (1 / (2 * L * (I : ℝ)))
      (min (1 / Real.sqrt (6 * L ^ 2 * (I : ℝ) ^ 3))
        (Real.sqrt ((I : ℝ) - 1) / (4 * L * (I : ℝ)))))
    (hSmooth : ∀ k : Fin K, IsLSmooth (F k) L) (hHet : HasBoundedGradHeterogeneity F sigmaD2)
    {w : Ω → EuclideanSpace ℝ (Fin N)}
    {g : Ω → Fin K → ℕ → EuclideanSpace ℝ (Fin N)} {sHat : Ω → Fin N → ℂ}
    (hw_int : Integrable w) (hw_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2))
    (hg_int : ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ g ω k i))
    (hg_sq : ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖g ω k i‖ ^ 2))
    (hsHat_int : ∀ n : Fin N, Integrable (fun ω ↦ sHat ω n))
    (hsHat_sq : ∀ n : Fin N, Integrable (fun ω ↦ ‖sHat ω n‖ ^ 2))
    (hVar : ∀ k : Fin K, ∀ i ∈ Finset.range I,
      ∫ ω, ‖g ω k i - gradient (F k) (localIterate (w ω) (g ω k) lam i)‖ ^ 2 ≤ xi2)
    (hGamma : ∀ ω (k : Fin K), coordVar (aggLocalGrad I (g ω k)) ≤ Gamma) :
    (∫ ω, globalLoss F
        (w ω - lam • denormAggGrad (fun k ↦ aggLocalGrad I (g ω k)) (sHat ω))) -
      (∫ ω, globalLoss F (w ω)) ≤
      -(lam * ((I : ℝ) - 1) / 4) * (∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2) +
      ((4 * lam ^ 3 * L ^ 2 * (I : ℝ) ^ 3) / 3 + lam * (I : ℝ)) * xi2 +
      4 * lam ^ 3 * L ^ 2 * sigmaD2 * (I : ℝ) ^ 3 +
      ((lam * (1 + 2 * lam * L)) / 2) * (Gamma / (K : ℝ) ^ 2) *
        (∫ ω, ∑ n : Fin N,
          ‖sHat ω n - ∑ k : Fin K,
            (normalizedSignal (fun j ↦ aggLocalGrad I (g ω j)) k n : ℂ)‖ ^ 2) := by
  have hI_real : (2 : ℝ) ≤ (I : ℝ) := Nat.ofNat_le_cast.mpr hI
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hGS := isLSmooth_globalLoss hK hSmooth
  have hGG := integrable_gradient_comp hGS hw_int hw_sq
  let θLoc : Ω → Fin K → EuclideanSpace ℝ (Fin N) := fun ω k ↦ aggLocalGrad I (g ω k)
  let θ : Ω → EuclideanSpace ℝ (Fin N) := fun ω ↦ avgAggGrad (θLoc ω)
  have hDM := integrable_denormAggGrad_and_aggGradError hK hg_int hg_sq hsHat_int hsHat_sq hGamma
  have hWN := integrable_step_update lam hw_int hw_sq hDM.1 hDM.2.1
  have hLN := integrable_smooth_loss hGS hWN.1 hWN.2
  have hLC := integrable_smooth_loss hGS hw_int hw_sq
  have hθ := integrable_avgAggGrad hg_int hg_sq
  have hIn := integrable_inner_real hGG.1.aestronglyMeasurable hθ.1.aestronglyMeasurable hGG.2 hθ.2
  have hExp1 : (∫ ω, globalLoss F (w ω - lam • denormAggGrad (θLoc ω) (sHat ω))) -
      (∫ ω, globalLoss F (w ω)) ≤
      -lam * (∫ ω, ⟪gradient (globalLoss F) (w ω), θ ω⟫_ℝ) +
      (lam / 2) * (∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2) +
      (lam / 2 + lam ^ 2 * L) * (∫ ω, ‖aggGradError (θLoc ω) (sHat ω)‖ ^ 2) +
      lam ^ 2 * L * (∫ ω, ‖θ ω‖ ^ 2) := by
    have hM := integral_mono (hLN.sub hLC)
      ((((hIn.const_mul _).add (hGG.2.const_mul _)).add
        (hDM.2.2.1.const_mul _)).add (hθ.2.const_mul _)) fun ω ↦
      one_step_smooth_bound hK hlam hSmooth (w ω) (θLoc ω) (sHat ω)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hM
    rw [integral_sub hLN hLC, integral_add_four (hIn.const_mul _) (hGG.2.const_mul _)
        (hDM.2.2.1.const_mul _) (hθ.2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at hM
    exact hM
  have hLem1 := lemma1_inner_grad_aggGrad_le hK (by omega) hlam hSmooth
    hw_int hw_sq hg_int hg_sq hVar
  have hlam1 : lam ≤ 1 / (2 * L * (I : ℝ)) := (le_min_iff.mp hlam_le).1
  have hlam2 : lam ≤ 1 / Real.sqrt (6 * L ^ 2 * (I : ℝ) ^ 3) :=
    (le_min_iff.mp (le_min_iff.mp hlam_le).2).1
  have hSumDrift : (∑ k : Fin K, ∑ i ∈ Finset.range I,
      ∫ ω, ‖w ω - localIterate (w ω) (g ω k) lam i‖ ^ 2) ≤
      (K : ℝ) * ((4 * lam ^ 2 * xi2 * (I : ℝ) ^ 3) / 3 +
        4 * lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3 +
        (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 2 *
          ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2) := by
    refine (Finset.sum_le_sum fun k _ ↦
      lemma2_local_drift_sum_le_refined (by omega) k hL hlam hlam2 hSmooth hHet
        hw_int hw_sq (hg_int k) (hg_sq k) (hVar k)).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
  have hDriftAlg : (lam * L ^ 2 / (K : ℝ)) * ((K : ℝ) * ((4 * lam ^ 2 * xi2 * (I : ℝ) ^ 3) / 3 +
      4 * lam ^ 2 * sigmaD2 * (I : ℝ) ^ 3 +
      (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 2 *
        ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2)) =
      ((4 * lam ^ 3 * L ^ 2 * (I : ℝ) ^ 3) / 3) * xi2 +
      4 * lam ^ 3 * L ^ 2 * sigmaD2 * (I : ℝ) ^ 3 +
      ((8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 3 * L ^ 2) *
        ∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2 := by
    field_simp
  have hLem2 := (mul_le_mul_of_nonneg_left hSumDrift
    (by positivity : 0 ≤ lam * L ^ 2 / (K : ℝ))).trans (le_of_eq hDriftAlg)
  have hLem3 := mul_le_mul_of_nonneg_left
    (lemma3_expected_aggGradError_le hK θLoc sHat hGamma hDM.2.2.1 hDM.2.2.2)
    (by positivity : 0 ≤ lam / 2 + lam ^ 2 * L)
  have hTheta : (lam ^ 2 * L - lam / (2 * (I : ℝ))) * ∫ ω, ‖θ ω‖ ^ 2 ≤ 0 := by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    have := (le_div_iff₀ (by positivity)).mp hlam1
    rw [sub_nonpos, le_div_iff₀ (by positivity : 0 < 2 * (I : ℝ))]
    nlinarith [sq_nonneg lam]
  have hTheta' : lam ^ 2 * L * (∫ ω, ‖θ ω‖ ^ 2) -
      (lam / (2 * (I : ℝ))) * (∫ ω, ‖θ ω‖ ^ 2) ≤ 0 := by
    rw [← sub_mul]
    exact hTheta
  have hGradCoeff : -(lam * (I : ℝ) / 2) + (lam / 2) +
      (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 3 * L ^ 2 ≤
      -(lam * ((I : ℝ) - 1) / 4) := by
    have hQuad : (16 / 7 : ℝ) * L ^ 2 * lam ^ 2 * (I : ℝ) * (2 * (I : ℝ) - 1) ≤ 1 / 2 := by
      have hDP : (0 : ℝ) < 6 * L ^ 2 * (I : ℝ) ^ 3 := by positivity
      have hLS : 6 * L ^ 2 * lam ^ 2 * (I : ℝ) ^ 3 ≤ 1 := by
        have hSq := pow_le_pow_left₀ hlam hlam2 2
        rw [div_pow, one_pow, Real.sq_sqrt hDP.le, le_div_iff₀ hDP] at hSq
        linarith
      have := mul_le_mul_of_nonneg_right hLS (by linarith : 0 ≤ 2 * (I : ℝ) - 1)
      have : 16 * (2 * (I : ℝ) - 1) ≤ 21 * (I : ℝ) ^ 2 := by nlinarith [sq_nonneg ((I : ℝ) - 2)]
      refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 42 * (I : ℝ) ^ 2)
      rw [show ((16 / 7 : ℝ) * L ^ 2 * lam ^ 2 * (I : ℝ) * (2 * (I : ℝ) - 1)) * (42 * (I : ℝ) ^ 2)
        = 16 * (6 * L ^ 2 * lam ^ 2 * (I : ℝ) ^ 3 * (2 * (I : ℝ) - 1)) by ring]
      linarith
    have hFac : -(lam * (I : ℝ) / 2) + (lam / 2) +
        (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 3 * L ^ 2 -
        (-(lam * ((I : ℝ) - 1) / 4)) = -(lam * ((I : ℝ) - 1) / 2) *
          (1 / 2 - (16 / 7 : ℝ) * L ^ 2 * lam ^ 2 * (I : ℝ) * (2 * (I : ℝ) - 1)) := by ring
    linarith [mul_nonpos_of_nonpos_of_nonneg (by nlinarith : -(lam * ((I : ℝ) - 1) / 2) ≤ 0)
      (by linarith : 0 ≤ 1 / 2 - (16 / 7 : ℝ) * L ^ 2 * lam ^ 2 * (I : ℝ) * (2 * (I : ℝ) - 1))]
  have hGrad' :
      (-(lam * (I : ℝ) / 2) + (lam / 2) +
        (8 / 7 : ℝ) * ((I : ℝ) - 1) * (I : ℝ) * (2 * (I : ℝ) - 1) * lam ^ 3 * L ^ 2) *
          (∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2) ≤
        -(lam * ((I : ℝ) - 1) / 4) * (∫ ω, ‖gradient (globalLoss F) (w ω)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hGradCoeff (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [add_mul, add_mul] at hGrad'
  have hXiAlg : ((4 * lam ^ 3 * L ^ 2 * (I : ℝ) ^ 3) / 3) * xi2 + lam * (I : ℝ) * xi2 =
      ((4 * lam ^ 3 * L ^ 2 * (I : ℝ) ^ 3) / 3 + lam * (I : ℝ)) * xi2 := by ring
  have hAlg : (lam / 2 + lam ^ 2 * L) * ((Gamma / (K : ℝ) ^ 2) * ∫ ω, ∑ n : Fin N,
      ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2) =
      ((lam * (1 + 2 * lam * L)) / 2) * (Gamma / (K : ℝ) ^ 2) * ∫ ω, ∑ n : Fin N,
        ‖sHat ω n - ∑ k : Fin K, (normalizedSignal (θLoc ω) k n : ℂ)‖ ^ 2 := by ring
  change (∫ ω, globalLoss F (w ω - lam • denormAggGrad (θLoc ω) (sHat ω))) -
    (∫ ω, globalLoss F (w ω)) ≤ _
  linarith

/-- Multi-round non-convex convergence bound for OTA-FL with non-IID local losses, `I ≥ 2`
local SGD steps, and imperfect CSI. -/
theorem theorem1_convergence_bound
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {T K N I : ℕ} (hT : 0 < T) (hK : 0 < K) (hI : 2 ≤ I)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {L lam sigmaD2 xi2 Gamma : ℝ}
    (hL : 0 < L) (hlam : 0 < lam)
    (hlam_le : lam ≤ min (1 / (2 * L * (I : ℝ)))
      (min (1 / Real.sqrt (6 * L ^ 2 * (I : ℝ) ^ 3))
        (Real.sqrt ((I : ℝ) - 1) / (4 * L * (I : ℝ)))))
    (hSmooth : ∀ k : Fin K, IsLSmooth (F k) L) (hHet : HasBoundedGradHeterogeneity F sigmaD2)
    {wStar w₀ : EuclideanSpace ℝ (Fin N)} (hMin : IsGlobalMinimizer (globalLoss F) wStar)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    {g : ℕ → Ω → Fin K → ℕ → EuclideanSpace ℝ (Fin N)} {sHat : ℕ → Ω → Fin N → ℂ}
    (hw0 : ∀ ω, w 0 ω = w₀)
    (hw_step : ∀ t < T, ∀ ω,
      w (t + 1) ω =
        w t ω - lam • denormAggGrad (fun k ↦ aggLocalGrad I (g t ω k)) (sHat t ω))
    (hg_int : ∀ t < T, ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ g t ω k i))
    (hg_sq : ∀ t < T, ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖g t ω k i‖ ^ 2))
    (hsHat_int : ∀ t < T, ∀ n : Fin N, Integrable (fun ω ↦ sHat t ω n))
    (hsHat_sq : ∀ t < T, ∀ n : Fin N, Integrable (fun ω ↦ ‖sHat t ω n‖ ^ 2))
    (hVar : ∀ t < T, ∀ k : Fin K, ∀ i ∈ Finset.range I,
      ∫ ω, ‖g t ω k i - gradient (F k) (localIterate (w t ω) (g t ω k) lam i)‖ ^ 2 ≤ xi2)
    (hGamma : ∀ t < T, ∀ ω (k : Fin K), coordVar (aggLocalGrad I (g t ω k)) ≤ Gamma) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalLoss F) (w t ω)‖ ^ 2 ≤
      (4 * (globalLoss F w₀ - globalLoss F wStar)) / (lam * ((I : ℝ) - 1) * (T : ℝ)) +
      (4 * (4 * lam ^ 2 * L ^ 2 * (I : ℝ) ^ 3 + 3 * (I : ℝ))) / (3 * ((I : ℝ) - 1)) * xi2 +
      (16 * lam ^ 2 * L ^ 2 * (I : ℝ) ^ 3) / ((I : ℝ) - 1) * sigmaD2 +
      (2 * (1 + 2 * lam * L)) / ((I : ℝ) - 1) * (Gamma / (K : ℝ) ^ 2) *
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ∫ ω, ∑ n : Fin N,
            ‖sHat t ω n - ∑ k : Fin K,
              (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j)) k n : ℂ)‖ ^ 2) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hI_real : (2 : ℝ) ≤ (I : ℝ) := Nat.ofNat_le_cast.mpr hI
  have hGS := isLSmooth_globalLoss hK hSmooth
  have hwInt : ∀ t ≤ T, Integrable (w t) ∧ Integrable (fun ω ↦ ‖w t ω‖ ^ 2) := fun t ht ↦ by
    induction t with
    | zero =>
      rw [show w 0 = fun _ ↦ w₀ from funext hw0]
      exact ⟨integrable_const _, integrable_const _⟩
    | succ t ih =>
      have htLt : t < T := Nat.lt_of_succ_le ht
      have hDM := integrable_denormAggGrad_and_aggGradError hK (hg_int t htLt) (hg_sq t htLt)
        (hsHat_int t htLt) (hsHat_sq t htLt) (hGamma t htLt)
      rw [show w (t + 1) = fun ω ↦ w t ω - lam • denormAggGrad
        (fun k ↦ aggLocalGrad I (g t ω k)) (sHat t ω) from funext (hw_step t htLt)]
      exact integrable_step_update lam (ih htLt.le).1 (ih htLt.le).2 hDM.1 hDM.2.1
  have hStep : ∀ t ∈ Finset.range T,
      (∫ ω, globalLoss F (w (t + 1) ω)) - (∫ ω, globalLoss F (w t ω)) ≤
        -(lam * ((I : ℝ) - 1) / 4) * (∫ ω, ‖gradient (globalLoss F) (w t ω)‖ ^ 2) +
        ((4 * lam ^ 3 * L ^ 2 * (I : ℝ) ^ 3) / 3 + lam * (I : ℝ)) * xi2 +
        4 * lam ^ 3 * L ^ 2 * sigmaD2 * (I : ℝ) ^ 3 +
        ((lam * (1 + 2 * lam * L)) / 2) * (Gamma / (K : ℝ) ^ 2) *
          (∫ ω, ∑ n : Fin N, ‖sHat t ω n - ∑ k : Fin K,
            (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j)) k n : ℂ)‖ ^ 2) :=
    fun t ht ↦ by
      have htLt := Finset.mem_range.mp ht
      rw [show (fun ω ↦ globalLoss F (w (t + 1) ω)) = fun ω ↦
        globalLoss F (w t ω - lam • denormAggGrad
          (fun k ↦ aggLocalGrad I (g t ω k)) (sHat t ω)) from
        funext fun ω ↦ congr_arg (globalLoss F) (hw_step t htLt ω)]
      exact one_step_expected_descent hK hI hL hlam.le hlam_le hSmooth hHet
        (hwInt t htLt.le).1 (hwInt t htLt.le).2 (hg_int t htLt) (hg_sq t htLt)
        (hsHat_int t htLt) (hsHat_sq t htLt) (hVar t htLt) (hGamma t htLt)
  have hSum := Finset.sum_le_sum hStep
  rw [Finset.sum_range_sub (fun t ↦ ∫ ω, globalLoss F (w t ω)) T] at hSum
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum] at hSum
  have hMinB : globalLoss F wStar ≤ ∫ ω, globalLoss F (w T ω) := by
    simpa using integral_mono (integrable_const _)
      (integrable_smooth_loss hGS (hwInt T le_rfl).1 (hwInt T le_rfl).2) fun ω ↦ hMin (w T ω)
  have hZ0 : ∫ ω, globalLoss F (w 0 ω) = globalLoss F w₀ := by simp [hw0]
  have hI_sub : (0 : ℝ) < (I : ℝ) - 1 := by linarith
  have hMul := mul_le_mul_of_nonneg_left (by linarith :
    (lam * ((I : ℝ) - 1) / 4) * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalLoss F) (w t ω)‖ ^ 2 ≤
      (globalLoss F w₀ - globalLoss F wStar) +
      (T : ℝ) * (((4 * lam ^ 3 * L ^ 2 * (I : ℝ) ^ 3) / 3 + lam * (I : ℝ)) * xi2) +
      (T : ℝ) * (4 * lam ^ 3 * L ^ 2 * sigmaD2 * (I : ℝ) ^ 3) +
      ((lam * (1 + 2 * lam * L)) / 2) * (Gamma / (K : ℝ) ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ∑ n : Fin N,
          ‖sHat t ω n - ∑ k : Fin K,
            (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j)) k n : ℂ)‖ ^ 2)
    (by positivity : 0 ≤ 4 / (lam * ((I : ℝ) - 1) * (T : ℝ)))
  have hLhs : (4 / (lam * ((I : ℝ) - 1) * (T : ℝ))) * ((lam * ((I : ℝ) - 1) / 4) *
      ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalLoss F) (w t ω)‖ ^ 2) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalLoss F) (w t ω)‖ ^ 2 := by
    field_simp
  have hRhs : (4 / (lam * ((I : ℝ) - 1) * (T : ℝ))) * ((globalLoss F w₀ - globalLoss F wStar) +
      (T : ℝ) * (((4 * lam ^ 3 * L ^ 2 * (I : ℝ) ^ 3) / 3 + lam * (I : ℝ)) * xi2) +
      (T : ℝ) * (4 * lam ^ 3 * L ^ 2 * sigmaD2 * (I : ℝ) ^ 3) +
      ((lam * (1 + 2 * lam * L)) / 2) * (Gamma / (K : ℝ) ^ 2) *
        ∑ t ∈ Finset.range T, ∫ ω, ∑ n : Fin N,
          ‖sHat t ω n - ∑ k : Fin K,
            (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j)) k n : ℂ)‖ ^ 2) =
      (4 * (globalLoss F w₀ - globalLoss F wStar)) / (lam * ((I : ℝ) - 1) * (T : ℝ)) +
      (4 * (4 * lam ^ 2 * L ^ 2 * (I : ℝ) ^ 3 + 3 * (I : ℝ))) / (3 * ((I : ℝ) - 1)) * xi2 +
      (16 * lam ^ 2 * L ^ 2 * (I : ℝ) ^ 3) / ((I : ℝ) - 1) * sigmaD2 +
      (2 * (1 + 2 * lam * L)) / ((I : ℝ) - 1) * (Gamma / (K : ℝ) ^ 2) *
        ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ∑ n : Fin N,
          ‖sHat t ω n - ∑ k : Fin K,
            (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j)) k n : ℂ)‖ ^ 2) := by
    field_simp
    ring
  linarith

/-- Specialization of `theorem1_convergence_bound` expressing the wireless aggregation distortion
term via the analytical instantaneous MSE formula `instMSEFormula`. -/
theorem theorem1_convergence_bound_instMSE
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {T K M N I : ℕ} (hT : 0 < T) (hK : 0 < K) (hI : 2 ≤ I)
    {F : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {L lam sigmaD2 xi2 Gamma sigmaH2 sigma02 : ℝ}
    (hL : 0 < L) (hlam : 0 < lam)
    (hlam_le : lam ≤ min (1 / (2 * L * (I : ℝ)))
      (min (1 / Real.sqrt (6 * L ^ 2 * (I : ℝ) ^ 3))
        (Real.sqrt ((I : ℝ) - 1) / (4 * L * (I : ℝ)))))
    (hSmooth : ∀ k : Fin K, IsLSmooth (F k) L) (hHet : HasBoundedGradHeterogeneity F sigmaD2)
    {wStar w₀ : EuclideanSpace ℝ (Fin N)} (hMin : IsGlobalMinimizer (globalLoss F) wStar)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin N)}
    {g : ℕ → Ω → Fin K → ℕ → EuclideanSpace ℝ (Fin N)}
    (hHat : Fin T → Fin K → EuclideanSpace ℂ (Fin M)) (b : Fin T → EuclideanSpace ℂ (Fin M))
    (mu : Fin T → Fin K → ℂ) (hErr : Fin T → Ω → Fin K → EuclideanSpace ℂ (Fin M))
    (Z : Fin T → Ω → Fin M → Fin N → ℂ) (hw0 : ∀ ω, w 0 ω = w₀)
    (hw_step : ∀ (t : Fin T) (ω : Ω),
      w (t.val + 1) ω =
        w t.val ω - lam • denormAggGrad (fun k ↦ aggLocalGrad I (g t.val ω k))
          (combinedSignal (b t) (receivedSignal (fun k ↦ hHat t k - hErr t ω k) (mu t)
            (normalizedSignal (fun j ↦ aggLocalGrad I (g t.val ω j))) (Z t ω))))
    (hg_int : ∀ t < T, ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ g t ω k i))
    (hg_sq : ∀ t < T, ∀ k : Fin K, ∀ i ∈ Finset.range I, Integrable (fun ω ↦ ‖g t ω k i‖ ^ 2))
    (hVar : ∀ t < T, ∀ k : Fin K, ∀ i ∈ Finset.range I,
      ∫ ω, ‖g t ω k i - gradient (F k) (localIterate (w t ω) (g t ω k) lam i)‖ ^ 2 ≤ xi2)
    (hGamma : ∀ t < T, ∀ ω (k : Fin K), coordVar (aggLocalGrad I (g t ω k)) ≤ Gamma)
    (hs_int : ∀ (t : Fin T) (k : Fin K) (n : Fin N),
      Integrable (fun ω ↦ normalizedSignal (fun j ↦ aggLocalGrad I (g t.val ω j)) k n))
    (hhErr_int : ∀ (t : Fin T) (k : Fin K) (m : Fin M), Integrable (fun ω ↦ hErr t ω k m))
    (hZ_int : ∀ (t : Fin T) (m : Fin M) (n : Fin N), Integrable (fun ω ↦ Z t ω m n))
    (hs_sq : ∀ (t : Fin T) (k : Fin K) (n : Fin N),
      Integrable (fun ω ↦ ‖normalizedSignal (fun j ↦ aggLocalGrad I (g t.val ω j)) k n‖ ^ 2))
    (hhErr_sq : ∀ (t : Fin T) (k : Fin K) (m : Fin M), Integrable (fun ω ↦ ‖hErr t ω k m‖ ^ 2))
    (hZ_sq : ∀ (t : Fin T) (m : Fin M) (n : Fin N), Integrable (fun ω ↦ ‖Z t ω m n‖ ^ 2))
    (hIndep1 : ∀ t : Fin T, ProbabilityTheory.IndepFun (fun ω ↦ (hErr t ω, Z t ω))
      (fun ω ↦ normalizedSignal (fun j ↦ aggLocalGrad I (g t.val ω j))))
    (hIndep2 : ∀ t : Fin T, ProbabilityTheory.IndepFun (hErr t) (Z t))
    (hs_mean : ∀ (t : Fin T) (k : Fin K) (n : Fin N),
      ∫ ω, normalizedSignal (fun j ↦ aggLocalGrad I (g t.val ω j)) k n = 0)
    (hhErr_mean : ∀ (t : Fin T) (k : Fin K) (m : Fin M), ∫ ω, hErr t ω k m = 0)
    (hZ_mean : ∀ (t : Fin T) (m : Fin M) (n : Fin N), ∫ ω, Z t ω m n = 0)
    (hs_cov : ∀ (t : Fin T) (k j : Fin K) (n : Fin N),
      ∫ ω, normalizedSignal (fun q ↦ aggLocalGrad I (g t.val ω q)) k n *
          normalizedSignal (fun q ↦ aggLocalGrad I (g t.val ω q)) j n =
        if k = j then 1 else 0)
    (hhErr_cov : ∀ (t : Fin T) (k j : Fin K) (m m' : Fin M),
      ∫ ω, star (hErr t ω k m) * hErr t ω j m' = if k = j ∧ m = m' then (sigmaH2 : ℂ) else 0)
    (hZ_cov : ∀ (t : Fin T) (m m' : Fin M) (n : Fin N),
      ∫ ω, star (Z t ω m n) * Z t ω m' n = if m = m' then (sigma02 : ℂ) else 0) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient (globalLoss F) (w t ω)‖ ^ 2 ≤
      (4 * (globalLoss F w₀ - globalLoss F wStar)) / (lam * ((I : ℝ) - 1) * (T : ℝ)) +
      (4 * (4 * lam ^ 2 * L ^ 2 * (I : ℝ) ^ 3 + 3 * (I : ℝ))) / (3 * ((I : ℝ) - 1)) * xi2 +
      (16 * lam ^ 2 * L ^ 2 * (I : ℝ) ^ 3) / ((I : ℝ) - 1) * sigmaD2 +
      (2 * (1 + 2 * lam * L)) / ((I : ℝ) - 1) * (Gamma / (K : ℝ) ^ 2) *
        ((T : ℝ)⁻¹ * ∑ t : Fin T, instMSEFormula N (b t) (hHat t) (mu t) sigmaH2 sigma02) := by
  let sHat : ℕ → Ω → Fin N → ℂ := fun t ω ↦
    if ht : t < T then combinedSignal (b ⟨t, ht⟩)
      (receivedSignal (fun k ↦ hHat ⟨t, ht⟩ k - hErr ⟨t, ht⟩ ω k) (mu ⟨t, ht⟩)
        (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j))) (Z ⟨t, ht⟩ ω))
    else 0
  have hsHat_eq : ∀ t (ht : t < T) ω, sHat t ω = combinedSignal (b ⟨t, ht⟩)
      (receivedSignal (fun k ↦ hHat ⟨t, ht⟩ k - hErr ⟨t, ht⟩ ω k) (mu ⟨t, ht⟩)
        (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j))) (Z ⟨t, ht⟩ ω)) :=
    fun t ht ω ↦ by simp [sHat, ht]
  have hSP : ∀ t (ht : t < T),
      (∀ n : Fin N, Integrable (fun ω ↦ sHat t ω n)) ∧
      (∀ n : Fin N, Integrable (fun ω ↦ ‖sHat t ω n‖ ^ 2)) ∧
      ∫ ω, ∑ n : Fin N, ‖sHat t ω n - ∑ k : Fin K,
        (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j)) k n : ℂ)‖ ^ 2 =
        instMSEFormula N (b ⟨t, ht⟩) (hHat ⟨t, ht⟩) (mu ⟨t, ht⟩) sigmaH2 sigma02 := fun t ht ↦ by
    have hSlot := integrable_combinedSignal_receivedSignal (hHat ⟨t, ht⟩) (b ⟨t, ht⟩) (mu ⟨t, ht⟩)
      (hErr ⟨t, ht⟩) (fun ω ↦ normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j))) (Z ⟨t, ht⟩)
      (hs_int ⟨t, ht⟩) (hhErr_int ⟨t, ht⟩) (hZ_int ⟨t, ht⟩)
      (hs_sq ⟨t, ht⟩) (hhErr_sq ⟨t, ht⟩) (hZ_sq ⟨t, ht⟩) (hIndep1 ⟨t, ht⟩)
    have hEx := instMSEFormula_eq_exact (hHat ⟨t, ht⟩) (b ⟨t, ht⟩) (mu ⟨t, ht⟩) sigmaH2 sigma02
      (hErr ⟨t, ht⟩) (fun ω ↦ normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j))) (Z ⟨t, ht⟩)
      (hs_int ⟨t, ht⟩) (hhErr_int ⟨t, ht⟩) (hZ_int ⟨t, ht⟩)
      (hs_sq ⟨t, ht⟩) (hhErr_sq ⟨t, ht⟩) (hZ_sq ⟨t, ht⟩)
      (hIndep1 ⟨t, ht⟩) (hIndep2 ⟨t, ht⟩) (hs_mean ⟨t, ht⟩) (hhErr_mean ⟨t, ht⟩) (hZ_mean ⟨t, ht⟩)
      (hs_cov ⟨t, ht⟩) (hhErr_cov ⟨t, ht⟩) (hZ_cov ⟨t, ht⟩)
    simp_rw [hsHat_eq t ht]
    exact ⟨fun n ↦ (hSlot n).1, fun n ↦ (hSlot n).2, hEx⟩
  have hMain := theorem1_convergence_bound hT hK hI hL hlam hlam_le hSmooth hHet hMin hw0
    (fun t ht ω ↦ by rw [hsHat_eq t ht ω]; exact hw_step ⟨t, ht⟩ ω)
    hg_int hg_sq (fun t ht n ↦ (hSP t ht).1 n) (fun t ht n ↦ (hSP t ht).2.1 n) hVar hGamma
  rwa [show ∑ t ∈ Finset.range T, ∫ ω, ∑ n : Fin N, ‖sHat t ω n - ∑ k : Fin K,
        (normalizedSignal (fun j ↦ aggLocalGrad I (g t ω j)) k n : ℂ)‖ ^ 2 =
      ∑ t : Fin T, instMSEFormula N (b t) (hHat t) (mu t) sigmaH2 sigma02 from by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun t _ ↦ (hSP t.val t.isLt).2.2] at hMain

end ConvergenceBounds

/-! ### 2. Concrete Non-Vacuity Witness -/

section NonVacuityWitness

private noncomputable def witnessE (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun n : Fin 2 ↦ if n = j then (1 : ℝ) else 0)

private lemma witnessE_norm_sq (j : Fin 2) : ‖witnessE j‖ ^ 2 = 1 := by
  fin_cases j <;> simp [witnessE, EuclideanSpace.norm_sq_eq]

private lemma witnessE_norm (j : Fin 2) : ‖witnessE j‖ = 1 := by
  nlinarith [witnessE_norm_sq j, norm_nonneg (witnessE j)]

private noncomputable def witnessQuadLoss (c w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖w - c‖ ^ 2

private lemma hasGradientAt_witnessQuadLoss (c w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (witnessQuadLoss c) (w - c) w := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, show (fun h : EuclideanSpace ℝ (Fin 2) ↦
      witnessQuadLoss c (w + h) - witnessQuadLoss c w - ⟪w - c, h⟫_ℝ) =
      fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 by
      ext h
      simp only [witnessQuadLoss]
      rw [show w + h - c = (w - c) + h by abel_nf, norm_add_sq_real]
      ring,
    Asymptotics.isLittleO_iff]
  intro c' hc'
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
    (mul_pos (by norm_num : (0 : ℝ) < 2) hc')] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

private noncomputable def witnessLossF (k : Fin 2) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  if k = 0 then witnessQuadLoss (witnessE 0) else witnessQuadLoss (-witnessE 0)

private structure ConvOmega where
  val : Fin 2

private instance : Fintype ConvOmega :=
  Fintype.ofEquiv (Fin 2) ⟨ConvOmega.mk, ConvOmega.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
private instance : MeasurableSpace ConvOmega := ⊤
private instance : MeasurableSingletonClass ConvOmega := ⟨fun _ ↦ trivial⟩
private noncomputable instance : MeasureSpace ConvOmega where
  volume := (Measure.uniformOfFinset Finset.univ).map ConvOmega.mk
private instance : IsProbabilityMeasure (volume : Measure ConvOmega) := by
  have : IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
    ⟨by
      rw [Measure.uniformOfFinset_apply]
      simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      exact ENNReal.div_self (by norm_num) (by norm_num)⟩
  change IsProbabilityMeasure ((Measure.uniformOfFinset Finset.univ).map ConvOmega.mk)
  exact ⟨by rw [Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private noncomputable def witnessSgn (ω : ConvOmega) : ℝ := if ω.val = 0 then 1 else -1

private noncomputable def witnessLocalGrad (w0 : EuclideanSpace ℝ (Fin 2))
    (ω : ConvOmega) (k : Fin 2) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => gradient (witnessLossF k) w0 + ((1 / 2 : ℝ) * witnessSgn ω) • witnessE 1
  | i + 1 =>
    let gi := fun q ↦ if q ≤ i then witnessLocalGrad w0 ω k q else 0
    gradient (witnessLossF k) (localIterate w0 gi (1 / 16) (i + 1)) +
      ((1 / 2 : ℝ) * witnessSgn ω) • witnessE 1

private lemma witnessLocalGrad_eq (w0 : EuclideanSpace ℝ (Fin 2))
    (ω : ConvOmega) (k : Fin 2) (i : ℕ) :
    witnessLocalGrad w0 ω k i =
      gradient (witnessLossF k) (localIterate w0 (witnessLocalGrad w0 ω k) (1 / 16) i) +
        ((1 / 2 : ℝ) * witnessSgn ω) • witnessE 1 := by
  cases i with
  | zero => simp [witnessLocalGrad]
  | succ i =>
    have hCongr : ∀ n (g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin 2)), (∀ q < n, g₁ q = g₂ q) →
        localIterate w0 g₁ (1 / 16) n = localIterate w0 g₂ (1 / 16) n := fun n ↦ by
      induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro g₁ g₂ h
        simp only [localIterate_succ]
        rw [ih g₁ g₂ fun q hq ↦ h q (Nat.lt_succ_of_lt hq), h n (Nat.lt_succ_self n)]
    simp only [witnessLocalGrad]
    congr 2
    exact hCongr (i + 1) _ _ fun q hq ↦ by simp [Nat.lt_succ_iff.mp hq]

private noncomputable def witnessTraj (ω : ConvOmega) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => witnessE 0
  | t + 1 => witnessTraj ω t - (1 / 16 : ℝ) • denormAggGrad
      (fun k ↦ aggLocalGrad 2 (witnessLocalGrad (witnessTraj ω t) ω k)) (fun _ ↦ (1 : ℂ))

/-- Concrete finite probability space witness (`T = 2`, `K = 2`, `N = 2`, `I = 2`, `L = 1`,
`lam = 1 / 16`, `sigmaD2 = 1`, `xi2 = 1 / 4`, `Gamma = 32`) demonstrating that all hypotheses
of `theorem1_convergence_bound` are jointly satisfiable with non-IID objectives, nonzero
stochastic gradient noise, and nonzero OTA aggregation error. -/
theorem exists_theorem1_witness :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : Fintype Ω)
      (_ : IsProbabilityMeasure (volume : Measure Ω))
      (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (wStar w₀ : EuclideanSpace ℝ (Fin 2))
      (w : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (g : ℕ → Ω → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2))
      (sHat : ℕ → Ω → Fin 2 → ℂ),
      (∀ k : Fin 2, IsLSmooth (F k) 1) ∧ HasBoundedGradHeterogeneity F 1 ∧
      IsGlobalMinimizer (globalLoss F) wStar ∧ (∀ ω, w 0 ω = w₀) ∧
      (∀ t < 2, ∀ ω, w (t + 1) ω =
        w t ω - (1 / 16 : ℝ) • denormAggGrad (fun k ↦ aggLocalGrad 2 (g t ω k)) (sHat t ω)) ∧
      (∀ t < 2, ∀ k : Fin 2, ∀ i ∈ Finset.range 2, Integrable (fun ω ↦ g t ω k i)) ∧
      (∀ t < 2, ∀ k : Fin 2, ∀ i ∈ Finset.range 2, Integrable (fun ω ↦ ‖g t ω k i‖ ^ 2)) ∧
      (∀ t < 2, ∀ n : Fin 2, Integrable (fun ω ↦ sHat t ω n)) ∧
      (∀ t < 2, ∀ n : Fin 2, Integrable (fun ω ↦ ‖sHat t ω n‖ ^ 2)) ∧
      (∀ t < 2, ∀ k : Fin 2, ∀ i ∈ Finset.range 2,
        ∫ ω, ‖g t ω k i - gradient (F k) (localIterate (w t ω) (g t ω k) (1 / 16) i)‖ ^ 2 ≤
          1 / 4) ∧
      (∀ t < 2, ∀ ω (k : Fin 2), coordVar (aggLocalGrad 2 (g t ω k)) ≤ 32) ∧
      ((2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, ∫ ω, ‖gradient (globalLoss F) (w t ω)‖ ^ 2 ≤
        (4 * (globalLoss F w₀ - globalLoss F wStar)) / ((1 / 16 : ℝ) * ((2 : ℝ) - 1) * 2) +
        (4 * (4 * (1 / 16 : ℝ) ^ 2 * 1 ^ 2 * (2 : ℝ) ^ 3 + 3 * (2 : ℝ))) /
          (3 * ((2 : ℝ) - 1)) * (1 / 4) +
        (16 * (1 / 16 : ℝ) ^ 2 * 1 ^ 2 * (2 : ℝ) ^ 3) / ((2 : ℝ) - 1) * 1 +
        (2 * (1 + 2 * (1 / 16 : ℝ) * 1)) / ((2 : ℝ) - 1) * (32 / (2 : ℝ) ^ 2) *
          ((2 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, ∫ ω, ∑ n : Fin 2,
            ‖sHat t ω n - ∑ k : Fin 2,
              (normalizedSignal (fun j ↦ aggLocalGrad 2 (g t ω j)) k n : ℂ)‖ ^ 2)) := by
  let w : ℕ → ConvOmega → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ witnessTraj ω t
  let g : ℕ → ConvOmega → Fin 2 → ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun t ω k i ↦ witnessLocalGrad (w t ω) ω k i
  let sHat : ℕ → ConvOmega → Fin 2 → ℂ := fun _ _ _ ↦ 1
  have hGradF : ∀ (j : Fin 2) (u : EuclideanSpace ℝ (Fin 2)),
      gradient (witnessLossF j) u = u - (if j = 0 then witnessE 0 else -witnessE 0) := fun j u ↦ by
    fin_cases j <;> exact (hasGradientAt_witnessQuadLoss _ u).gradient
  have hSmooth : ∀ k : Fin 2, IsLSmooth (witnessLossF k) 1 := fun k ↦
    isLSmooth_of_differentiable (by norm_num)
      (fun u ↦ by fin_cases k <;> exact (hasGradientAt_witnessQuadLoss _ u).differentiableAt)
      (fun u v ↦ by
        rw [hGradF k u, hGradF k v, one_mul]
        simp only [sub_sub_sub_cancel_right]
        rfl)
  have hHet : HasBoundedGradHeterogeneity witnessLossF 1 :=
    (hasBoundedGradHeterogeneity_iff _ _).mpr fun k v ↦ by
      have hGG : gradient (globalLoss witnessLossF) v = v := by
        rw [gradient_globalLoss (fun j ↦ (hSmooth j).differentiable) v, Fin.sum_univ_two,
          hGradF 0 v, hGradF 1 v]
        ext n
        simp [PiLp.smul_apply, smul_eq_mul]
        ring
      fin_cases k <;> simp [hGradF, hGG, witnessE_norm_sq]
  have hMin : IsGlobalMinimizer (globalLoss witnessLossF) 0 := fun v ↦ by
    have hGL : ∀ x, globalLoss witnessLossF x = (1 / 2 : ℝ) * ‖x‖ ^ 2 + 1 / 2 := fun x ↦ by
      rw [globalLoss_def, Fin.sum_univ_two,
        show witnessLossF 0 = witnessQuadLoss (witnessE 0) from rfl,
        show witnessLossF 1 = witnessQuadLoss (-witnessE 0) from rfl]
      simp only [witnessQuadLoss, sub_neg_eq_add]
      have h1 := norm_add_sq_real x (witnessE 0)
      have h2 := norm_sub_sq_real x (witnessE 0)
      rw [witnessE_norm_sq] at h1 h2
      linarith
    rw [hGL 0, hGL v]
    simp
  have hVar : ∀ t < 2, ∀ k : Fin 2, ∀ i ∈ Finset.range 2,
      ∫ ω : ConvOmega,
        ‖g t ω k i - gradient (witnessLossF k) (localIterate (w t ω) (g t ω k) (1 / 16) i)‖ ^ 2 ≤
        1 / 4 := fun t _ k i _ ↦ by
    have hPt : ∀ ω : ConvOmega,
        ‖g t ω k i - gradient (witnessLossF k) (localIterate (w t ω) (g t ω k) (1 / 16) i)‖ ^ 2 =
          1 / 4 := fun ω ↦ by
      dsimp only [g]
      rw [witnessLocalGrad_eq, add_sub_cancel_left, norm_smul, mul_pow,
        witnessE_norm_sq, mul_one, Real.norm_eq_abs, sq_abs]
      rcases ω with ⟨u⟩
      fin_cases u <;> norm_num [witnessSgn]
    simp_rw [hPt]
    simp
  have hCV_le : ∀ u : EuclideanSpace ℝ (Fin 2), coordVar u ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := fun u ↦ by
    have hP := sum_coordMean_sub_sq u 0
    simp only [sub_zero, Nat.cast_ofNat] at hP
    have hSq : ∑ n : Fin 2, (u n) ^ 2 = ‖u‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (coordMean u)]
  have hAggN : ∀ v ω k, ‖aggLocalGrad 2 (witnessLocalGrad v ω k)‖ ≤ (33 / 16 : ℝ) * ‖v‖ + 25 / 8 :=
    fun v ω k ↦ by
      have hGN : ∀ j u, ‖gradient (witnessLossF j) u‖ ≤ ‖u‖ + 1 := fun j u ↦ by
        rw [hGradF j u]
        exact (norm_sub_le u _).trans (by split_ifs <;> simp [norm_neg, witnessE_norm])
      have hS : |(1 / 2 : ℝ) * witnessSgn ω| = 1 / 2 := by
        rcases ω with ⟨u⟩
        fin_cases u <;> norm_num [witnessSgn]
      have hG0 : ‖witnessLocalGrad v ω k 0‖ ≤ ‖v‖ + 3 / 2 := by
        rw [witnessLocalGrad_eq, localIterate_zero]
        exact (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_eq_abs, hS, witnessE_norm 1, mul_one]
          linarith [hGN k v])
      have hG1 : ‖witnessLocalGrad v ω k 1‖ ≤ (17 / 16 : ℝ) * ‖v‖ + 51 / 32 := by
        rw [witnessLocalGrad_eq, show localIterate v (witnessLocalGrad v ω k) (1 / 16) 1 =
          v - (1 / 16 : ℝ) • witnessLocalGrad v ω k 0 from rfl]
        have hIt : ‖v - (1 / 16 : ℝ) • witnessLocalGrad v ω k 0‖ ≤ (17 / 16 : ℝ) * ‖v‖ + 3 / 32 :=
          (norm_sub_le _ _).trans (by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith)
        exact (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_eq_abs, hS, witnessE_norm 1, mul_one]
          linarith [hGN k (v - (1 / 16 : ℝ) • witnessLocalGrad v ω k 0)])
      rw [aggLocalGrad_def, Finset.sum_range_succ, Finset.sum_range_one]
      exact (norm_add_le _ _).trans (by linarith)
  have hTraj : ∀ t < 2, ∀ ω : ConvOmega, ‖w t ω‖ ≤ 2 := fun t ht ω ↦ by
    interval_cases t
    · dsimp only [w, witnessTraj]
      linarith [witnessE_norm 0]
    · dsimp only [w, witnessTraj]
      let θ0 := fun k ↦ aggLocalGrad 2 (witnessLocalGrad (witnessE 0) ω k)
      have hN0 : ∀ k, ‖θ0 k‖ ≤ 83 / 16 := fun k ↦ by
        have := hAggN (witnessE 0) ω k
        linarith [witnessE_norm 0]
      have hV0 : globalCoordVar θ0 ≤ 16 := by
        rw [globalCoordVar_def, Fin.sum_univ_two]
        have hCV : ∀ k, coordVar (θ0 k) ≤ 16 := fun k ↦
          (hCV_le _).trans (by nlinarith [hN0 k, norm_nonneg (θ0 k)])
        linarith [hCV 0, hCV 1]
      have hM0 : |globalCoordMean θ0| ≤ 83 / 16 := by
        rw [globalCoordMean_def, Fin.sum_univ_two, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹)]
        have hCM : ∀ k, |coordMean (θ0 k)| ≤ ‖θ0 k‖ := fun k ↦ by
          rw [coordMean_def, Fin.sum_univ_two, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℕ) : ℝ)⁻¹)]
          have := PiLp.norm_apply_le (θ0 k) 0
          have := PiLp.norm_apply_le (θ0 k) 1
          rw [Real.norm_eq_abs] at *
          have := abs_add_le (θ0 k 0) (θ0 k 1)
          norm_num
          linarith
        have := abs_add_le (coordMean (θ0 0)) (coordMean (θ0 1))
        norm_num
        linarith [hCM 0, hCM 1, hN0 0, hN0 1]
      have hDen : ‖denormAggGrad θ0 (fun _ ↦ (1 : ℂ))‖ ≤ 12 := by
        have hSqV : Real.sqrt (globalCoordVar θ0) ≤ 4 := (Real.sqrt_le_sqrt hV0).trans
          (by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
        have hC : ∀ n : Fin 2, |denormAggGrad θ0 (fun _ ↦ (1 : ℂ)) n| ≤ 8 := fun n ↦ by
          rw [denormAggGrad_apply]
          simp only [Complex.one_re, mul_one, Nat.cast_ofNat]
          have hT := abs_add_le (Real.sqrt (globalCoordVar θ0) / 2) (globalCoordMean θ0)
          rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num))] at hT
          linarith
        have hSq : ‖denormAggGrad θ0 (fun _ ↦ (1 : ℂ))‖ ^ 2 ≤ 12 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          have h0 : (denormAggGrad θ0 (fun _ ↦ (1 : ℂ)) 0) ^ 2 ≤ 8 ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hC 0) 2
          have h1 : (denormAggGrad θ0 (fun _ ↦ (1 : ℂ)) 1) ^ 2 ≤ 8 ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hC 1) 2
          linarith
        nlinarith [norm_nonneg (denormAggGrad θ0 (fun _ ↦ (1 : ℂ)))]
      exact (norm_sub_le _ _).trans (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [witnessE_norm 0])
  have hGamma : ∀ t < 2, ∀ ω (k : Fin 2), coordVar (aggLocalGrad 2 (g t ω k)) ≤ 32 :=
    fun t ht ω k ↦ (hCV_le _).trans (by
      have := hAggN (w t ω) ω k
      have := hTraj t ht ω
      dsimp only [g]
      nlinarith [norm_nonneg (aggLocalGrad 2 (witnessLocalGrad (w t ω) ω k))])
  have hlam_le : (1 / 16 : ℝ) ≤ min (1 / (2 * 1 * (2 : ℝ)))
      (min (1 / Real.sqrt (6 * 1 ^ 2 * (2 : ℝ) ^ 3))
        (Real.sqrt ((2 : ℝ) - 1) / (4 * 1 * (2 : ℝ)))) := by
    refine le_min (by norm_num) (le_min ?_ (by norm_num))
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hSq : Real.sqrt (6 * 1 ^ 2 * (2 : ℝ) ^ 3) ≤ 16 :=
      (Real.sqrt_le_sqrt (by norm_num : (6 * 1 ^ 2 * (2 : ℝ) ^ 3) ≤ 256)).trans
        (by rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
    exact (mul_le_mul_of_nonneg_left hSq (by norm_num)).trans (by norm_num)
  refine ⟨ConvOmega, inferInstance, inferInstance, inferInstance, witnessLossF, 0, witnessE 0,
    w, g, sHat, hSmooth, hHet, hMin, fun _ ↦ rfl, fun t ht _ ↦ by interval_cases t <;> rfl,
    fun _ _ _ _ _ ↦ .of_finite, fun _ _ _ _ _ ↦ .of_finite,
    fun _ _ _ ↦ .of_finite, fun _ _ _ ↦ .of_finite, hVar, hGamma,
    theorem1_convergence_bound (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hlam_le hSmooth hHet hMin (fun _ ↦ rfl)
      (fun t ht _ ↦ by interval_cases t <;> rfl) (fun _ _ _ _ _ ↦ .of_finite)
      (fun _ _ _ _ _ ↦ .of_finite) (fun _ _ _ ↦ .of_finite) (fun _ _ _ ↦ .of_finite)
      hVar hGamma⟩

end NonVacuityWitness

end Papers.arxiv_2607_16983
