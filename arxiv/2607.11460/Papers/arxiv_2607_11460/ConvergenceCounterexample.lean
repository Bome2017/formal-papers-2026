module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2607_11460.Defs
public import Papers.arxiv_2607_11460.ObjectiveProperties
public import Papers.arxiv_2607_11460.MomentumSFW
public import Papers.arxiv_2607_11460.CounterexampleSetup

import all Papers.arxiv_2607_11460.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2607_11460.GradientEstimatorProduct
import Papers.arxiv_2607_11460.SupportingLemmas
import TauCeti.Probability.Independence.InfinitePi

/-!
# Formal Refutation of `thm: convergence of SFW`

Rigorous standard-Lean-axioms disproof of `thm: convergence of SFW` (`wdro.tex:697-730`) from
Villuendas, Besançon, and Malick (`arXiv:2607.11460v2`), built on the non-degenerate instance
verified in `CounterexampleSetup.lean`.

## Mathematical mechanism

On the `N = 2`, `b = 2`, `S = 1`, `X = [-1, 1]` instance (`CounterexampleSetup.lean`), the
self-normalized weights cancel at `S = 1`, giving `G_λ = 3/2 - (‖Z_{t,0}‖² + ‖Z_{t,1}‖²) / 2`
with `Z_{t,k} ~ N(0, 1)` i.i.d. and mean `1/2 > 0` independent of `(x_t, λ_t)`. Thus the
momentum gradient estimate satisfies `E[m_{λ,t}] = 1/2` and `Var(m_{λ,t}) ≤ 4 / (t + 8)^{2/3}`,
driving `P(m_{λ,t} ≤ 0) → 0` and forcing `E[λ_t] → 0`. Because `∂_λ F(0, 0) < 0` and
`F(x, λ) ≥ F(0, λ)` for all `x ∈ [-1, 1]`, any trajectory satisfying `IsMomentumSFWTrajectory`
satisfies `liminf E[F(x_t, λ_t)] ≥ F(0, 0) > F(x*, λ*)`, violating the claimed
`O((t + 9)^{-1/3})` convergence rate with `Q_corr` (`wdro.tex:705-716`) and `V_max`
(`wdro.tex:720-729`).

## Main declarations

* `Papers.arxiv_2607_11460.forall_momentum_sfw_counterexample`: quantitative lower bound
  violating `Q / (t + 9)^{1/3}` for every constant `Q : ℝ` and every valid trajectory.
* `Papers.arxiv_2607_11460.exists_momentum_sfw_counterexample`: explicit witness satisfying
  all hypotheses `MomentumSFWHypotheses` (including convex `X` via
  `MomentumSFWHypotheses.convex_X`) and violating the `O((t + 9)^{-1/3})` bound.
* `Papers.arxiv_2607_11460.thm_convergence_of_SFW_refuted`: public negation of
  `thm: convergence of SFW` under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`).

## Source correspondence

* `wdro.tex:272-274` (`X` convex, `MomentumSFWHypotheses.convex_X`), `wdro.tex:603-619`
  (`alg: Momentum stochastic FW`), and `wdro.tex:697-730` (`thm: convergence of SFW`, with
  `Q_corr` at `wdro.tex:705-716`, `V_max` at `wdro.tex:720-729`, and `μ_c` denoted `μ` in
  `sfwVMax` and `MomentumSFWHypotheses`): `forall_momentum_sfw_counterexample`,
  `exists_momentum_sfw_counterexample`, `thm_convergence_of_SFW_refuted`.

## Formalization notes

* Irreparably false key theorem: `thm: convergence of SFW` (`wdro.tex:697-730`) is refuted by
  `thm_convergence_of_SFW_refuted` because constant-budget (`S = 1`) self-normalized importance
  sampling remains systematically biased away from `∇ F`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_11460

/-! ### 1. Momentum variance decay and expectation decay `E[λ_t] → 0` -/

section VarianceAndDualDecay

private lemma ae_eval_fst_eq_univ :
    ∀ᵐ ω ∂ceProb, ∀ t : ℕ, (ω t).1 = Finset.univ := by
  rw [ae_all_iff]
  intro t
  have h1 : ∀ᵐ J ∂miniBatchMeasure 2 2, J = (Finset.univ : Finset (Fin 2)) := by
    filter_upwards [ae_card_miniBatchMeasure 2 2] with J hJ
    exact Finset.eq_univ_of_card J (by simpa using hJ)
  have h2 : ∀ᵐ p ∂mcBatchMeasure (d := 1) (N := 2) 2 1 ceXiHat 1, p.1 = Finset.univ := by
    rw [mcBatchMeasure_def]
    have : IsProbabilityMeasure (mcAllSamplesMeasure (d := 1) (N := 2) 1 ceXiHat 1) :=
      inferInstance
    exact measurePreserving_fst.quasiMeasurePreserving.ae h1
  have hmp : MeasurePreserving (fun ω : CeOmega ↦ ω t) ceProb
      (mcBatchMeasure (d := 1) (N := 2) 2 1 ceXiHat 1) := by
    rw [ceProb_def, sfwProcessMeasure_def]
    have : IsProbabilityMeasure (mcBatchMeasure (d := 1) (N := 2) 2 1 ceXiHat 1) :=
      isProbabilityMeasure_mcBatchMeasure (d := 1) (N := 2) le_rfl ceXiHat 1
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ mcBatchMeasure 2 1 ceXiHat 1) t
  exact hmp.quasiMeasurePreserving.ae h2

private lemma ceProb_mp_snd (s : ℕ) :
    MeasurePreserving (fun ω : CeOmega ↦ (ω s).2) ceProb
      (mcAllSamplesMeasure (d := 1) (N := 2) 1 ceXiHat 1) := by
  have : IsProbabilityMeasure (mcBatchMeasure (d := 1) (N := 2) 2 1 ceXiHat 1) :=
    isProbabilityMeasure_mcBatchMeasure (d := 1) (N := 2) le_rfl ceXiHat 1
  have : IsProbabilityMeasure (miniBatchMeasure 2 2) := isProbabilityMeasure_miniBatchMeasure le_rfl
  have h1 : MeasurePreserving (fun ω : CeOmega ↦ ω s) ceProb
      (mcBatchMeasure (d := 1) (N := 2) 2 1 ceXiHat 1) := by
    rw [ceProb_def, sfwProcessMeasure_def]
    exact measurePreserving_eval_infinitePi _ s
  have h2 : MeasurePreserving Prod.snd (mcBatchMeasure (d := 1) (N := 2) 2 1 ceXiHat 1)
      (mcAllSamplesMeasure (d := 1) (N := 2) 1 ceXiHat 1) := by
    rw [mcBatchMeasure_def]
    exact measurePreserving_snd
  exact h2.comp h1

private lemma ceProb_mp_coord (s : ℕ) (k : Fin 2) :
    MeasurePreserving (fun ω : CeOmega ↦ (ω s).2 k 0) ceProb
      (gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have h3 : MeasurePreserving (Function.eval k)
      (mcAllSamplesMeasure (d := 1) (N := 2) 1 ceXiHat 1)
      (mcLocalSampleMeasure (d := 1) 1 0 1) := by
    rw [mcAllSamplesMeasure_def]
    simpa only [ceXiHat_apply] using measurePreserving_eval
      (fun j : Fin 2 ↦ mcLocalSampleMeasure (d := 1) 1 (ceXiHat j) 1) k
  have h4 : MeasurePreserving (Function.eval (0 : Fin 1))
      (mcLocalSampleMeasure (d := 1) 1 0 1)
      (gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [mcLocalSampleMeasure_def]
    exact measurePreserving_eval _ 0
  exact (h4.comp h3).comp (ceProb_mp_snd s)

private def ceNoise (t : ℕ) (ω : CeOmega) : ℝ :=
  1 - (1 / 2 : ℝ) * (‖(ω t).2 0 0‖ ^ 2 + ‖(ω t).2 1 0‖ ^ 2)

private lemma ceNoise_eq_sum (t : ℕ) (ω : CeOmega) :
    ceNoise t ω = (1 / 2 : ℝ) * ∑ k : Fin 2, (1 - ‖(ω t).2 k 0‖ ^ 2) := by
  dsimp [ceNoise]
  rw [Fin.sum_univ_two]
  ring

private lemma measurable_ceNoise (t : ℕ) : Measurable (ceNoise t) := by
  unfold ceNoise
  have hev : ∀ k : Fin 2, Measurable (fun ω : CeOmega ↦ (ω t).2 k 0) := fun k ↦
    (measurable_pi_apply 0).comp ((measurable_pi_apply k).comp
      (measurable_snd.comp (measurable_pi_apply t)))
  exact measurable_const.sub (measurable_const.mul
    (((continuous_norm.pow 2).measurable.comp (hev 0)).add
      ((continuous_norm.pow 2).measurable.comp (hev 1))))

private lemma memLp_ceNoise (t : ℕ) : MemLp (ceNoise t) 2 ceProb := by
  have := isProbabilityMeasure_ceProb
  have hnorm : MemLp (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖z‖ ^ 2) 2
      (gaussianCenterMeasure 0 1) := by
    have h4 := memLp_sq_norm_sub_gaussianCenterMeasure_four (0 : EuclideanSpace ℝ (Fin 1)) 1
    have h2 : MemLp (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) 2
        (gaussianCenterMeasure 0 1) := by
      simpa using h4.mono_exponent (by norm_num)
    exact (memLp_const 1).sub h2
  have hk : ∀ k : Fin 2, MemLp (fun ω : CeOmega ↦ 1 - ‖(ω t).2 k 0‖ ^ 2) 2 ceProb :=
    fun k ↦ hnorm.comp_measurePreserving (ceProb_mp_coord t k)
  rw [show ceNoise t = fun ω ↦ (1 / 2 : ℝ) * ∑ k : Fin 2, (1 - ‖(ω t).2 k 0‖ ^ 2) from
    funext (ceNoise_eq_sum t)]
  simpa only [Fin.sum_univ_two, Pi.add_apply] using ((hk 0).add (hk 1)).const_mul (1 / 2 : ℝ)

private lemma integral_ceNoise (t : ℕ) : ∫ ω, ceNoise t ω ∂ceProb = 0 := by
  have := isProbabilityMeasure_ceProb
  have hterm : ∀ k : Fin 2, ∫ ω, (1 - ‖(ω t).2 k 0‖ ^ 2) ∂ceProb = 0 := fun k ↦ by
    have hcomp : ∫ ω : CeOmega, (1 - ‖(ω t).2 k 0‖ ^ 2) ∂ceProb =
        ∫ z : EuclideanSpace ℝ (Fin 1), (1 - ‖z‖ ^ 2) ∂gaussianCenterMeasure 0 1 := by
      rw [← (ceProb_mp_coord t k).map_eq,
        integral_map (ceProb_mp_coord t k).measurable.aemeasurable (by fun_prop)]
    rw [hcomp]
    have hi := integrable_sq_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    simp only [zero_sub, norm_neg] at hi
    rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
    have hsq := integral_sq_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    simp only [zero_sub, norm_neg, one_pow, Nat.cast_one, mul_one] at hsq
    rw [hsq, sub_self]
  have hi_k : ∀ k : Fin 2, Integrable (fun ω ↦ 1 - ‖(ω t).2 k 0‖ ^ 2) ceProb := fun k ↦ by
    have h4 := memLp_sq_norm_sub_gaussianCenterMeasure_four (0 : EuclideanSpace ℝ (Fin 1)) 1
    have h2 : MemLp (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖z‖ ^ 2) 2
        (gaussianCenterMeasure 0 1) :=
      (memLp_const 1).sub (by simpa using h4.mono_exponent (by norm_num))
    exact (h2.comp_measurePreserving (ceProb_mp_coord t k)).integrable one_le_two
  simp_rw [ceNoise_eq_sum, Fin.sum_univ_two]
  rw [integral_const_mul, integral_add (hi_k 0) (hi_k 1), hterm 0, hterm 1, add_zero, mul_zero]

private lemma integral_ceNoise_sq (t : ℕ) : ∫ ω, (ceNoise t ω) ^ 2 ∂ceProb = 1 := by
  have := isProbabilityMeasure_ceProb
  let P0 := gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
  let Ploc := mcLocalSampleMeasure (d := 1) 1 (0 : EuclideanSpace ℝ (Fin 1)) 1
  let Z : Fin 2 → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ := fun _ ζk ↦ 1 - ‖ζk 0‖ ^ 2
  have hsq_eq : (fun ω : CeOmega ↦ (ceNoise t ω) ^ 2) =
      fun ω ↦ (1 / 4 : ℝ) * (∑ k : Fin 2, Z k ((ω t).2 k)) ^ 2 := funext fun ω ↦ by
    rw [ceNoise_eq_sum, mul_pow]
    congr 1
    norm_num
  have hmeas_sum : Measurable (fun ζ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) ↦
      (∑ k : Fin 2, Z k (ζ k)) ^ 2) := by
    refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).pow_const 2
    exact measurable_const.sub ((continuous_norm.pow 2).measurable.comp
      ((measurable_pi_apply 0).comp (measurable_pi_apply k)))
  have hcomp : ∫ ω : CeOmega, (∑ k : Fin 2, Z k ((ω t).2 k)) ^ 2 ∂ceProb =
      ∫ ζ : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1), (∑ k : Fin 2, Z k (ζ k)) ^ 2
        ∂mcAllSamplesMeasure (d := 1) (N := 2) 1 ceXiHat 1 := by
    rw [← (ceProb_mp_snd t).map_eq,
      integral_map (ceProb_mp_snd t).measurable.aemeasurable hmeas_sum.aestronglyMeasurable]
  rw [hsq_eq, integral_const_mul, hcomp]
  have hpi : mcAllSamplesMeasure (d := 1) (N := 2) 1 ceXiHat 1 =
      Measure.pi (fun _ : Fin 2 ↦ Ploc) := by
    rw [mcAllSamplesMeasure_def]
    congr 1
    funext j
    simp [Ploc, ceXiHat_apply]
  rw [hpi]
  have hZ : ∀ k : Fin 2, MemLp (Z k) 2 Ploc := fun k ↦ by
    have h4 := memLp_sq_norm_sub_gaussianCenterMeasure_four (0 : EuclideanSpace ℝ (Fin 1)) 1
    have h2 : MemLp (fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖z‖ ^ 2) 2 P0 :=
      (memLp_const 1).sub (by simpa using h4.mono_exponent (by norm_num))
    dsimp [Ploc, Z]
    rw [mcLocalSampleMeasure_def]
    exact h2.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 1 ↦ P0) 0)
  have hmean : ∀ k : Fin 2, ∫ x, Z k x ∂Ploc = 0 := fun k ↦ by
    dsimp [Ploc, Z]
    rw [mcLocalSampleMeasure_def, integral_eval_pi (fun _ ↦ P0) 0
      (g := fun z : EuclideanSpace ℝ (Fin 1) ↦ 1 - ‖z‖ ^ 2) (by fun_prop)]
    have hi := integrable_sq_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    simp only [zero_sub, norm_neg] at hi
    rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
    have hsq := integral_sq_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    simp only [zero_sub, norm_neg, one_pow, Nat.cast_one, mul_one] at hsq
    rw [hsq, sub_self]
  have hpi_sum := integral_norm_sq_finset_sum_pi (fun _ : Fin 2 ↦ Ploc) Z Finset.univ
    (fun k _ ↦ hZ k) (fun k _ ↦ hmean k)
  simp only [Real.norm_eq_abs, sq_abs] at hpi_sum
  have hloc_sq : ∀ k : Fin 2, ∫ x, (Z k x) ^ 2 ∂Ploc = 2 := fun k ↦ by
    dsimp [Ploc, Z]
    rw [mcLocalSampleMeasure_def, integral_eval_pi (fun _ ↦ P0) 0
      (g := fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 - ‖z‖ ^ 2) ^ 2) (by fun_prop)]
    have hi2 := integrable_sq_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    have hi4 := integrable_pow_four_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    simp only [zero_sub, norm_neg] at hi2 hi4
    have heq : (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 - ‖z‖ ^ 2) ^ 2) =
        fun z ↦ ‖z‖ ^ 4 - 2 * ‖z‖ ^ 2 + 1 := funext fun _ ↦ by ring
    have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 4 - 2 * ‖z‖ ^ 2) P0 :=
      hi4.sub (hi2.const_mul 2)
    rw [heq, integral_add h12 (integrable_const 1), integral_sub hi4 (hi2.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have h2 := integral_sq_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    have h4v := integral_pow_four_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    simp only [zero_sub, norm_neg, one_pow, one_mul, Nat.cast_one, mul_one] at h2 h4v
    rw [h2, h4v]
    norm_num
  rw [hpi_sum]
  simp_rw [hloc_sq]
  norm_num

private lemma indepFun_ceNoise {s r : ℕ} (hsr : s ≠ r) :
    IndepFun (ceNoise s) (ceNoise r) ceProb := by
  have : IsProbabilityMeasure (mcBatchMeasure (d := 1) (N := 2) 2 1 ceXiHat 1) :=
    isProbabilityMeasure_mcBatchMeasure (d := 1) (N := 2) le_rfl ceXiHat 1
  have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ mcBatchMeasure (d := 1) (N := 2) 2 1 ceXiHat 1)).indepFun hsr
  let g : CeSample → ℝ := fun p ↦ 1 - (1 / 2 : ℝ) * (‖p.2 0 0‖ ^ 2 + ‖p.2 1 0‖ ^ 2)
  have hg : Measurable g := by
    have hev : ∀ k : Fin 2, Measurable (fun p : CeSample ↦ p.2 k 0) := fun k ↦
      (measurable_pi_apply 0).comp ((measurable_pi_apply k).comp measurable_snd)
    exact measurable_const.sub (measurable_const.mul
      (((continuous_norm.pow 2).measurable.comp (hev 0)).add
        ((continuous_norm.pow 2).measurable.comp (hev 1))))
  have h1 : ceNoise s = fun ω : CeOmega ↦ g (ω s) := rfl
  have h2 : ceNoise r = fun ω : CeOmega ↦ g (ω r) := rfl
  rw [ceProb_def, sfwProcessMeasure_def, h1, h2]
  exact hind.comp hg hg

private def cewSeq : ℕ → ℕ → ℝ
  | 0, s => if s = 0 then 1 else 0
  | t + 1, s => if s = t + 1 then sfwBeta (t + 1) else (1 - sfwBeta (t + 1)) * cewSeq t s

private def ceSSeq (t : ℕ) : ℝ := ∑ s ∈ Finset.range (t + 1), (cewSeq t s) ^ 2

private lemma ceSSeq_zero : ceSSeq 0 = 1 := by
  simp [ceSSeq, cewSeq]

private lemma ceSSeq_succ (t : ℕ) :
    ceSSeq (t + 1) = (sfwBeta (t + 1)) ^ 2 + (1 - sfwBeta (t + 1)) ^ 2 * ceSSeq t := by
  rw [ceSSeq, Finset.sum_range_succ, add_comm]
  have hlast : (cewSeq (t + 1) (t + 1)) ^ 2 = (sfwBeta (t + 1)) ^ 2 := by
    simp [cewSeq]
  rw [hlast]
  congr 1
  rw [ceSSeq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hne : s ≠ t + 1 := (Finset.mem_range.mp hs).ne
  simp only [cewSeq, hne, ↓reduceIte, mul_pow]

private lemma cewSeq_poly_bound {y : ℝ} (hy : 2 ≤ y) : (y ^ 2 - 4) ^ 3 ≤ (y ^ 3 - 1) ^ 2 := by
  nlinarith [sq_nonneg (11 * y ^ 2 - 24),
    mul_nonneg (pow_nonneg (by linarith : 0 ≤ y) 3) (sub_nonneg.mpr hy)]

private lemma ceSSeq_le (t : ℕ) : ceSSeq t ≤ 4 / ((t : ℝ) + 8) ^ ((2 : ℝ) / 3) := by
  induction t with
  | zero =>
    rw [ceSSeq_zero, CharP.cast_eq_zero, zero_add]
    have hpow : (8 : ℝ) ^ ((2 : ℝ) / 3) = 4 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h8, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow, div_self (by norm_num)]
  | succ t ih =>
    rw [ceSSeq_succ]
    have hβ := sfwBeta_mem_Icc (t + 1)
    have h1β : 0 ≤ 1 - sfwBeta (t + 1) := sub_nonneg.mpr hβ.2
    have hstep : (sfwBeta (t + 1)) ^ 2 + (1 - sfwBeta (t + 1)) ^ 2 * ceSSeq t ≤
        (sfwBeta (t + 1)) ^ 2 +
          (1 - sfwBeta (t + 1)) ^ 2 * (4 / ((t : ℝ) + 8) ^ ((2 : ℝ) / 3)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (sq_nonneg _))
    refine hstep.trans ?_
    set u : ℝ := (t : ℝ) + 9
    have hu9 : 9 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hu1 : ((t : ℝ) + 8) = u - 1 := by dsimp [u]; ring
    have hu_cast : ((t + 1 : ℕ) : ℝ) + 8 = u := by dsimp [u]; push_cast; ring
    rw [hu1, sfwBeta_def, hu_cast]
    set y : ℝ := u ^ ((1 : ℝ) / 3)
    have hy0 : 0 < y := by positivity
    have hy3 : y ^ 3 = u := by
      dsimp [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hy2 : 2 ≤ y := by
      by_contra hlt
      have hlt' : y < 2 := lt_of_not_ge hlt
      have : y ^ 3 < 2 ^ 3 := pow_lt_pow_left₀ hlt' hy0.le (by norm_num)
      linarith
    have hy2_eq : y ^ 2 = u ^ ((2 : ℝ) / 3) := by
      dsimp [y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hpos_y2m4 : 0 < y ^ 2 - 4 := by nlinarith
    have hpos_y3m1 : 0 < y ^ 3 - 1 := by nlinarith
    have h_rpow_ineq : (y ^ 2 - 4) ≤ (y ^ 3 - 1) ^ ((2 : ℝ) / 3) := by
      have h1 : (y ^ 2 - 4) ^ (3 : ℝ) ≤ ((y ^ 3 - 1) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) := by
        rw [← Real.rpow_mul hpos_y3m1.le]
        have hpow2 : (y ^ 3 - 1) ^ ((2 : ℝ) / 3 * 3) = (y ^ 3 - 1) ^ (2 : ℕ) := by
          rw [show (2 : ℝ) / 3 * 3 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hpow3 : (y ^ 2 - 4) ^ (3 : ℝ) = (y ^ 2 - 4) ^ (3 : ℕ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hpow2, hpow3]
        exact cewSeq_poly_bound hy2
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_mul hpos_y2m4.le, ← Real.rpow_mul (by positivity),
        show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h2
    have hu_pos : 0 < u ^ ((2 : ℝ) / 3) := by positivity
    have hum1_pos : 0 < (u - 1) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
    have hkey : (1 - 4 / u ^ ((2 : ℝ) / 3)) * (u ^ ((2 : ℝ) / 3) / (u - 1) ^ ((2 : ℝ) / 3)) ≤
        1 := by
      rw [← hy2_eq, ← hy3]
      calc (1 - 4 / y ^ 2) * (y ^ 2 / (y ^ 3 - 1) ^ ((2 : ℝ) / 3))
          = (y ^ 2 - 4) / (y ^ 3 - 1) ^ ((2 : ℝ) / 3) := by
            have hy20 : y ^ 2 ≠ 0 := by positivity
            field_simp
        _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hpos_y3m1 _)).mpr h_rpow_ineq
    have hb_eq : 4 / u ^ ((2 : ℝ) / 3) < 1 := by
      rw [← hy2_eq, div_lt_one (by positivity)]
      nlinarith
    have h1m_pos : 0 < 1 - 4 / u ^ ((2 : ℝ) / 3) := sub_pos.mpr hb_eq
    have hsq_key : (1 - 4 / u ^ ((2 : ℝ) / 3)) ^ 2 *
        (u ^ ((2 : ℝ) / 3) / (u - 1) ^ ((2 : ℝ) / 3)) ≤ 1 - 4 / u ^ ((2 : ℝ) / 3) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq_key (by positivity : 0 ≤ 4 / u ^ ((2 : ℝ) / 3))
    calc (4 / u ^ ((2 : ℝ) / 3)) ^ 2 +
        (1 - 4 / u ^ ((2 : ℝ) / 3)) ^ 2 * (4 / (u - 1) ^ ((2 : ℝ) / 3))
        = (4 / u ^ ((2 : ℝ) / 3)) * ((4 / u ^ ((2 : ℝ) / 3)) +
            (1 - 4 / u ^ ((2 : ℝ) / 3)) ^ 2 * (u ^ ((2 : ℝ) / 3) / (u - 1) ^ ((2 : ℝ) / 3))) := by
          field_simp
      _ ≤ (4 / u ^ ((2 : ℝ) / 3)) * ((4 / u ^ ((2 : ℝ) / 3)) + (1 - 4 / u ^ ((2 : ℝ) / 3))) := by
          linarith
      _ = 4 / u ^ ((2 : ℝ) / 3) := by ring

private lemma mLam_ae_eq_sum
    {x : ℕ → CeOmega → ℝ} {lam : ℕ → CeOmega → ℝ}
    {mX : ℕ → CeOmega → ℝ} {mLam : ℕ → CeOmega → ℝ}
    {v : ℕ → CeOmega → WithLp 2 (ℝ × ℝ)}
    (htraj : IsMomentumSFWTrajectory ceX ceLoss ceCost ceXiHat 1 (3 / 2) 160 0 0
      sfwAlpha sfwBeta x lam mX mLam v) :
    ∀ᵐ ω ∂ceProb, ∀ t : ℕ,
      mLam t ω = 1 / 2 + ∑ s ∈ Finset.range (t + 1), cewSeq t s * ceNoise s ω := by
  filter_upwards [ae_eval_fst_eq_univ] with ω hω t
  induction t with
  | zero =>
    rw [htraj.init_mLam, hω 0, ceMcGradLam_univ]
    simp [cewSeq, ceNoise]
    ring
  | succ t ih =>
    have hsum_rhs :
        ∑ s ∈ Finset.range (t + 1 + 1), cewSeq (t + 1) s * ceNoise s ω =
          sfwBeta (t + 1) * ceNoise (t + 1) ω +
            (1 - sfwBeta (t + 1)) * ∑ s ∈ Finset.range (t + 1), cewSeq t s * ceNoise s ω := by
      rw [Finset.sum_range_succ, add_comm]
      have hlast : cewSeq (t + 1) (t + 1) * ceNoise (t + 1) ω =
          sfwBeta (t + 1) * ceNoise (t + 1) ω := by
        simp [cewSeq]
      rw [hlast]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hne : s ≠ t + 1 := (Finset.mem_range.mp hs).ne
      simp only [cewSeq, hne, ↓reduceIte]
      ring
    rw [htraj.step_mLam, hω (t + 1), ceMcGradLam_univ, ih, hsum_rhs]
    dsimp [ceNoise]
    ring

private lemma integral_sq_sum_ceNoise (t : ℕ) :
    ∫ ω, (∑ s ∈ Finset.range (t + 1), cewSeq t s * ceNoise s ω) ^ 2 ∂ceProb = ceSSeq t := by
  have := isProbabilityMeasure_ceProb
  have hprod_int : ∀ s r : ℕ, Integrable (fun ω ↦ cewSeq t s * cewSeq t r *
      (ceNoise s ω * ceNoise r ω)) ceProb := fun s r ↦
    ((memLp_ceNoise s).integrable_mul (memLp_ceNoise r)).const_mul _
  have hexp : ∀ ω, (∑ s ∈ Finset.range (t + 1), cewSeq t s * ceNoise s ω) ^ 2 =
      ∑ s ∈ Finset.range (t + 1), ∑ r ∈ Finset.range (t + 1),
        cewSeq t s * cewSeq t r * (ceNoise s ω * ceNoise r ω) := fun ω ↦ by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun r _ ↦ hprod_int s r, ceSSeq]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_finsetSum _ fun r _ ↦ hprod_int s r,
    Finset.sum_eq_single_of_mem s hs (fun r _ hrs ↦ by
      have hind_mul : ∫ ω, ceNoise s ω * ceNoise r ω ∂ceProb =
          (∫ ω, ceNoise s ω ∂ceProb) * ∫ ω, ceNoise r ω ∂ceProb := by
        simpa only [Pi.mul_apply] using
          (indepFun_ceNoise hrs.symm).integral_mul_eq_mul_integral
            (measurable_ceNoise s).aestronglyMeasurable
            (measurable_ceNoise r).aestronglyMeasurable
      rw [integral_const_mul, hind_mul, integral_ceNoise, zero_mul, mul_zero])]
  rw [integral_const_mul]
  have hsq : ∫ ω, ceNoise s ω * ceNoise s ω ∂ceProb = 1 := by
    simpa only [sq] using integral_ceNoise_sq s
  rw [hsq]
  ring

private lemma prob_mLam_nonpos_le
    {x : ℕ → CeOmega → ℝ} {lam : ℕ → CeOmega → ℝ}
    {mX : ℕ → CeOmega → ℝ} {mLam : ℕ → CeOmega → ℝ}
    {v : ℕ → CeOmega → WithLp 2 (ℝ × ℝ)}
    (htraj : IsMomentumSFWTrajectory ceX ceLoss ceCost ceXiHat 1 (3 / 2) 160 0 0
      sfwAlpha sfwBeta x lam mX mLam v) (t : ℕ) :
    ceProb.real {ω | ceMLamSeq t ω ≤ 0} ≤ 16 / Real.sqrt ((t : ℝ) + 7) ∧
      (∀ᵐ ω ∂ceProb, (WithLp.ofLp (v t ω)).2 ≤
        Set.indicator {ω | ceMLamSeq t ω ≤ 0} (fun _ ↦ (160 : ℝ)) ω) := by
  have := isProbabilityMeasure_ceProb
  let G : CeOmega → ℝ := fun ω ↦ ∑ s ∈ Finset.range (t + 1), cewSeq t s * ceNoise s ω
  have hG_int : Integrable (fun ω ↦ (G ω) ^ 2) ceProb :=
    (memLp_finsetSum (Finset.range (t + 1)) fun s _ ↦
      (memLp_ceNoise s).const_mul (cewSeq t s)).integrable_sq
  have hm_eq : ∀ᵐ ω ∂ceProb, ceMLamSeq t ω = 1 / 2 + G ω :=
    (mLam_ae_eq_sum ceTraj_valid).mono fun ω h ↦ h t
  have hm_eq2 : ∀ᵐ ω ∂ceProb, mLam t ω = ceMLamSeq t ω := by
    filter_upwards [mLam_ae_eq_sum htraj, hm_eq] with ω h1 h2
    rw [h1 t, h2]
  have hmarkov : (1 / 4 : ℝ) * ceProb.real {ω | ceMLamSeq t ω ≤ 0} ≤ ∫ ω, (G ω) ^ 2 ∂ceProb := by
    have hsub : ceProb.real {ω | ceMLamSeq t ω ≤ 0} ≤
        ceProb.real {ω | (1 / 4 : ℝ) ≤ (G ω) ^ 2} := by
      have hsub_meas : ceProb {ω | ceMLamSeq t ω ≤ 0} ≤
          ceProb {ω | (1 / 4 : ℝ) ≤ (G ω) ^ 2} := by
        refine measure_mono_ae ?_
        filter_upwards [hm_eq] with ω hω hnonpos
        rw [hω] at hnonpos
        have hG : G ω ≤ -(1 / 2 : ℝ) := by linarith
        nlinarith
      simpa only [Measure.real_def] using ENNReal.toReal_mono (measure_ne_top _ _) hsub_meas
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ sq_nonneg (G ω))
      hG_int (1 / 4 : ℝ)
    simp only [Measure.real_def] at hsub ⊢
    exact (mul_le_mul_of_nonneg_left hsub (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans hmk
  have hvar : ∫ ω, (G ω) ^ 2 ∂ceProb ≤ 4 / ((t : ℝ) + 8) ^ ((2 : ℝ) / 3) := by
    rw [integral_sq_sum_ceNoise]
    exact ceSSeq_le t
  have hp : ceProb.real {ω | ceMLamSeq t ω ≤ 0} ≤ 16 / ((t : ℝ) + 8) ^ ((2 : ℝ) / 3) := by
    have hcomb := hmarkov.trans hvar
    calc ceProb.real {ω | ceMLamSeq t ω ≤ 0}
        = 4 * ((1 / 4 : ℝ) * ceProb.real {ω | ceMLamSeq t ω ≤ 0}) := by ring
      _ ≤ 4 * (4 / ((t : ℝ) + 8) ^ ((2 : ℝ) / 3)) := by gcongr
      _ = 16 / ((t : ℝ) + 8) ^ ((2 : ℝ) / 3) := by ring
  have hrpow : Real.sqrt ((t : ℝ) + 7) ≤ ((t : ℝ) + 8) ^ ((2 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    calc ((t : ℝ) + 7) ^ ((1 : ℝ) / 2)
        ≤ ((t : ℝ) + 8) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
      _ ≤ ((t : ℝ) + 8) ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) t]) (by norm_num)
  have hp_sqrt : ceProb.real {ω | ceMLamSeq t ω ≤ 0} ≤ 16 / Real.sqrt ((t : ℝ) + 7) :=
    hp.trans (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hrpow)
  refine ⟨hp_sqrt, ?_⟩
  filter_upwards [hm_eq2] with ω hω
  have hlmo := htraj.lmo t ω
  have hv_mem := mem_sfwFeasibleSet_iff.mp hlmo.mem
  by_cases hc : ceMLamSeq t ω ≤ 0
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hc, ↓reduceIte]
    exact hv_mem.2.2
  · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hc, ↓reduceIte]
    have hm_pos : 0 < mLam t ω := by rw [hω]; exact lt_of_not_ge hc
    have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
    have hz0 : WithLp.toLp 2 ((WithLp.ofLp (v t ω)).1, (0 : ℝ)) ∈ sfwFeasibleSet ceX 160 :=
      mem_sfwFeasibleSet_iff.mpr ⟨hv_mem.1, by norm_num⟩
    have hineq := hlmo.inner_le hz0
    simp only [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial] at hineq
    have hvle : (WithLp.ofLp (v t ω)).2 ≤ 0 := by nlinarith
    exact le_antisymm hvle hv_mem.2.1 |>.le

private lemma integral_lam_le
    {x : ℕ → CeOmega → ℝ} {lam : ℕ → CeOmega → ℝ}
    {mX : ℕ → CeOmega → ℝ} {mLam : ℕ → CeOmega → ℝ}
    {v : ℕ → CeOmega → WithLp 2 (ℝ × ℝ)}
    (htraj : IsMomentumSFWTrajectory ceX ceLoss ceCost ceXiHat 1 (3 / 2) 160 0 0
      sfwAlpha sfwBeta x lam mX mLam v) (t : ℕ) :
    ∫ ω, lam t ω ∂ceProb ≤ 5120 / Real.sqrt ((t : ℝ) + 7) := by
  have := isProbabilityMeasure_ceProb
  have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
  have hlam_bdd : ∀ s ω, lam s ω ∈ Set.Icc (0 : ℝ) 160 := fun s ω ↦
    (htraj.mem_feasible h0x (by norm_num) sfwAlpha_mem_Icc s ω).2
  have hlam_int : ∀ s, Integrable (lam s) ceProb := fun s ↦
    Integrable.of_bound (htraj.measurable_lam s).aestronglyMeasurable 160
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (hlam_bdd s ω).1]; exact (hlam_bdd s ω).2)
  induction t with
  | zero =>
    have h0 : (fun ω ↦ lam 0 ω) = fun _ ↦ 0 := funext fun ω ↦ htraj.init_lam ω
    rw [h0, integral_zero]
    positivity
  | succ t ih =>
    have hv_int : Integrable (fun ω ↦ (WithLp.ofLp (v t ω)).2) ceProb := by
      refine Integrable.of_bound
        (measurable_snd.comp (htraj.measurable_v t)).aestronglyMeasurable 160
        (ae_of_all _ fun ω ↦ ?_)
      have hv := (mem_sfwFeasibleSet_iff.mp (htraj.lmo t ω).mem).2
      rw [Real.norm_of_nonneg hv.1]; exact hv.2
    have hind_int : Integrable (Set.indicator {ω | ceMLamSeq t ω ≤ 0} (fun _ ↦ (160 : ℝ)))
        ceProb := (integrable_const (160 : ℝ)).indicator
      (measurableSet_le (measurable_ceMLamSeq t) measurable_const)
    obtain ⟨hp_le, hae_v⟩ := prob_mLam_nonpos_le htraj t
    have hv_exp : ∫ ω, (WithLp.ofLp (v t ω)).2 ∂ceProb ≤ 2560 / Real.sqrt ((t : ℝ) + 7) := by
      calc ∫ ω, (WithLp.ofLp (v t ω)).2 ∂ceProb
          ≤ ∫ ω, Set.indicator {ω | ceMLamSeq t ω ≤ 0} (fun _ ↦ (160 : ℝ)) ω ∂ceProb :=
            integral_mono_ae hv_int hind_int hae_v
        _ = 160 * ceProb.real {ω | ceMLamSeq t ω ≤ 0} := by
            rw [integral_indicator (measurableSet_le (measurable_ceMLamSeq t) measurable_const),
              MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ 160 * (16 / Real.sqrt ((t : ℝ) + 7)) := by gcongr
        _ = 2560 / Real.sqrt ((t : ℝ) + 7) := by ring
    have hα := sfwAlpha_mem_Icc t
    have hstep_eq : (fun ω ↦ lam (t + 1) ω) =
        fun ω ↦ (1 - sfwAlpha t) * lam t ω + sfwAlpha t * (WithLp.ofLp (v t ω)).2 :=
      funext fun ω ↦ htraj.step_lam t ω
    rw [hstep_eq, integral_add ((hlam_int t).const_mul _) (hv_int.const_mul _),
      integral_const_mul, integral_const_mul]
    have hcomb : (1 - sfwAlpha t) * (∫ ω, lam t ω ∂ceProb) +
        sfwAlpha t * (∫ ω, (WithLp.ofLp (v t ω)).2 ∂ceProb) ≤
        (1 - sfwAlpha t) * (5120 / Real.sqrt ((t : ℝ) + 7)) +
          sfwAlpha t * (2560 / Real.sqrt ((t : ℝ) + 7)) :=
      add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hα.2))
        (mul_le_mul_of_nonneg_left hv_exp hα.1)
    refine hcomb.trans ?_
    set u : ℝ := (t : ℝ) + 7
    have hu7 : 7 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) t]
    have hu_cast : ((t + 1 : ℕ) : ℝ) + 7 = u + 1 := by dsimp [u]; push_cast; ring
    rw [sfwAlpha_def, hu_cast]
    have hsq : (u - 1) ^ 2 * (u + 1) ≤ u ^ 3 := by nlinarith
    have hsqrt_ineq : (u - 1) / (u * Real.sqrt u) ≤ 1 / Real.sqrt (u + 1) := by
      have hpos_l : 0 ≤ (u - 1) / (u * Real.sqrt u) := div_nonneg (by linarith) (by positivity)
      have hpos_r : 0 ≤ 1 / Real.sqrt (u + 1) := div_nonneg zero_le_one (by positivity)
      rw [← Real.sqrt_sq hpos_l, ← Real.sqrt_sq hpos_r]
      refine Real.sqrt_le_sqrt ?_
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by linarith), one_pow,
        Real.sq_sqrt (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc (1 - 2 / u) * (5120 / Real.sqrt u) + 2 / u * (2560 / Real.sqrt u)
        = 5120 * ((u - 1) / (u * Real.sqrt u)) := by
          have hu0 : u ≠ 0 := by linarith
          have hsr : Real.sqrt u ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
          field_simp; ring
      _ ≤ 5120 * (1 / Real.sqrt (u + 1)) := by gcongr
      _ = 5120 / Real.sqrt (u + 1) := by ring

end VarianceAndDualDecay

/-! ### 2. Negative dual derivative `∂_λ F(0, 0) < 0` and refutation of Theorem 1 -/

section Refutation

private lemma gaussianCenter_01_eq_map_toLp :
    gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      (gaussianReal 0 1).map (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) := by
  have heq : (fun z : Fin 1 → ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1)) + (1 : ℝ) • WithLp.toLp 2 z) =
      (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) ∘ (fun z : Fin 1 → ℝ ↦ z 0) := by
    ext z i
    simp [Subsingleton.elim i 0]
  rw [gaussianCenterMeasure_eq_map_pi, heq, ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq]

private lemma ce_integral_1d :
    ∫ ζ : EuclideanSpace ℝ (Fin 1),
        (Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) * ceCost 0 ζ -
          3 / 2 * Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ)) ∂gaussianCenterMeasure 0 1 =
      ∫ z : ℝ, (z ^ 2 - 3 / 2) * Real.exp (-40 * Real.exp (-z ^ 2)) ∂gaussianReal 0 1 := by
  have hcw_cont : Continuous (fun ζ : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ)) := by
    simp only [wdroLogTilt_apply, ceLoss_apply, ceCost_apply]
    exact Real.continuous_exp.comp (by fun_prop)
  have hc_cont : Continuous (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ ceCost 0 ζ) := by
    simp only [ceCost_apply]
    fun_prop
  have hsub_cont : Continuous (fun ζ : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) * ceCost 0 ζ -
        3 / 2 * Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ)) :=
    (hcw_cont.mul hc_cont).sub (hcw_cont.const_mul (3 / 2 : ℝ))
  have hmap_meas : Measurable (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  calc ∫ ζ, (Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) * ceCost 0 ζ -
          3 / 2 * Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ))
        ∂gaussianCenterMeasure 0 1
      = ∫ ζ, (Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) * ceCost 0 ζ -
          3 / 2 * Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ))
        ∂((gaussianReal 0 1).map (fun r : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r))) := by
          rw [gaussianCenter_01_eq_map_toLp]
    _ = ∫ z : ℝ, (Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0
            (WithLp.toLp 2 fun _ : Fin 1 ↦ z)) *
          ceCost 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ z) -
          3 / 2 * Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0
            (WithLp.toLp 2 fun _ : Fin 1 ↦ z))) ∂gaussianReal 0 1 :=
          integral_map hmap_meas.aemeasurable hsub_cont.aestronglyMeasurable
    _ = ∫ z : ℝ, (z ^ 2 - 3 / 2) * Real.exp (-40 * Real.exp (-z ^ 2)) ∂gaussianReal 0 1 := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          have hnormz : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ z)‖ ^ 2 = z ^ 2 := by
            rw [PiLp.norm_eq_of_L2]
            simp [Real.sq_sqrt (sq_nonneg z)]
          calc Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0
                  (WithLp.toLp 2 fun _ : Fin 1 ↦ z)) *
                ceCost 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ z) -
              3 / 2 * Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0
                (WithLp.toLp 2 fun _ : Fin 1 ↦ z))
            _ = Real.exp (-40 * Real.exp (-z ^ 2)) * z ^ 2 -
                  3 / 2 * Real.exp (-40 * Real.exp (-z ^ 2)) := by
              rw [wdroLogTilt_apply, ceLoss_apply, ceCost_apply, zero_sub, norm_neg, hnormz]
              congr 2
              · congr 1; ring
              · congr 2; ring
            _ = (z ^ 2 - 3 / 2) * Real.exp (-40 * Real.exp (-z ^ 2)) := by ring

private lemma deriv_ceF_zero_neg :
    smoothedWDROGradLam ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0 < 0 := by
  rw [smoothedWDROGradLam_def]
  simp only [ceXiHat_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
  rw [sub_lt_zero, tiltedSamplingMeasure_def, MeasureTheory.integral_tilted]
  obtain ⟨U, hXU, hambU⟩ := ce_ambient.exists_on
  have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
  let Z : ℝ := ∫ ζ, Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) ∂gaussianCenterMeasure 0 1
  have hZpos : 0 < Z :=
    wdroInnerExp_pos hambU one_pos 0 (hXU h0x)
      (by simp :
        (0 : ℝ) ∈ Set.Ioi (-(if (1 : ℝ) = 0 then (1 : ℝ) else 1 / (4 * 1 * (1 : ℝ) ^ 2))))
  have hcw_cont : Continuous (fun ζ : EuclideanSpace ℝ (Fin 1) ↦
      Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ)) := by
    simp only [wdroLogTilt_apply, ceLoss_apply, ceCost_apply]
    exact Real.continuous_exp.comp (by fun_prop)
  have hc_cont : Continuous (fun ζ : EuclideanSpace ℝ (Fin 1) ↦ ceCost 0 ζ) := by
    simp only [ceCost_apply]
    fun_prop
  have hint_w : Integrable (fun ζ ↦ Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ))
      (gaussianCenterMeasure 0 1) := by
    refine Integrable.of_bound hcw_cont.aestronglyMeasurable 1 (ae_of_all _ fun ζ ↦ ?_)
    rw [wdroLogTilt_apply, zero_mul, sub_zero, div_one, ceLoss_apply, zero_pow two_ne_zero,
      mul_zero, zero_sub, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  have hint_cw : Integrable (fun ζ ↦ Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) * ceCost 0 ζ)
      (gaussianCenterMeasure 0 1) := by
    have hsq := integrable_sq_norm_sub_gaussianCenterMeasure (0 : EuclideanSpace ℝ (Fin 1)) 1
    refine hsq.mono' (hcw_cont.mul hc_cont).aestronglyMeasurable (ae_of_all _ fun ζ ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ceCost_apply,
      Real.norm_of_nonneg (sq_nonneg _), wdroLogTilt_apply, ceLoss_apply, zero_pow two_ne_zero,
      mul_zero, zero_sub, zero_sub, zero_mul, sub_zero, div_one, norm_neg]
    have h1 : Real.exp (-(40 * Real.exp (-‖ζ‖ ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by norm_num) (Real.exp_pos _).le))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ζ‖)
  have hnorm : (fun ζ ↦ (Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) / Z) • ceCost 0 ζ) =
      fun ζ ↦ Z⁻¹ * (Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) * ceCost 0 ζ) :=
    funext fun ζ ↦ by
      simp only [smul_eq_mul, div_eq_inv_mul]
      ring
  change 3 / 2 < ∫ ζ, (Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ) / Z) • ceCost 0 ζ
    ∂gaussianCenterMeasure 0 1
  rw [hnorm, integral_const_mul, inv_mul_eq_div, lt_div_iff₀ hZpos, ← sub_pos]
  have hZmul : (3 / 2 : ℝ) * Z =
      ∫ ζ, (3 / 2 : ℝ) * Real.exp (wdroLogTilt ceLoss ceCost 1 0 0 0 ζ)
        ∂gaussianCenterMeasure 0 1 :=
    (integral_const_mul (3 / 2 : ℝ) _).symm
  rw [hZmul, ← integral_sub hint_cw (hint_w.const_mul (3 / 2))]
  rw [ce_integral_1d, integral_gaussianReal_eq_integral_smul one_ne_zero]
  let g : ℝ → ℝ := fun z ↦
    Real.exp (-z ^ 2 / 2) * ((z ^ 2 - 3 / 2) * Real.exp (-40 * Real.exp (-z ^ 2)))
  have hpdf : (fun z : ℝ ↦ gaussianPDFReal 0 1 z •
      ((z ^ 2 - 3 / 2) * Real.exp (-40 * Real.exp (-z ^ 2)))) =
      fun z ↦ (Real.sqrt (2 * π))⁻¹ * g z := funext fun z ↦ by
    simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, g]
    rw [neg_div]
    ring
  rw [hpdf, integral_const_mul]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) ?_
  have hg_int : Integrable g volume := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (11 / 2)).mono'
      (by dsimp [g]; fun_prop) (ae_of_all _ fun z ↦ ?_)
    dsimp [g]
    have hexp_le1 : Real.exp (-40 * Real.exp (-z ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)
    have hadd : z ^ 2 / 4 + 1 ≤ Real.exp (z ^ 2 / 4) := Real.add_one_le_exp (z ^ 2 / 4)
    have h1_le : (1 : ℝ) ≤ Real.exp (z ^ 2 / 4) := by linarith [sq_nonneg z]
    have hpoly : |z ^ 2 - 3 / 2| ≤ (11 / 2) * Real.exp (z ^ 2 / 4) := by
      have hab : |z ^ 2 - 3 / 2| ≤ z ^ 2 + 3 / 2 := by
        rw [abs_le]; constructor <;> linarith [sq_nonneg z]
      linarith
    have hsplit : Real.exp (-z ^ 2 / 2) =
        Real.exp (-(1 / 4 : ℝ) * z ^ 2) * Real.exp (-(z ^ 2 / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-z ^ 2 / 2) * (|z ^ 2 - 3 / 2| * Real.exp (-40 * Real.exp (-z ^ 2)))
        ≤ Real.exp (-z ^ 2 / 2) * ((11 / 2) * Real.exp (z ^ 2 / 4) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hpoly hexp_le1 (Real.exp_pos _).le (by positivity))
            (Real.exp_pos _).le
      _ = (11 / 2) * Real.exp (-(1 / 4 : ℝ) * z ^ 2) := by
          rw [mul_one, hsplit]
          calc Real.exp (-(1 / 4 : ℝ) * z ^ 2) * Real.exp (-(z ^ 2 / 4)) *
                ((11 / 2) * Real.exp (z ^ 2 / 4))
              = (11 / 2) * Real.exp (-(1 / 4 : ℝ) * z ^ 2) *
                  (Real.exp (-(z ^ 2 / 4)) * Real.exp (z ^ 2 / 4)) := by ring
            _ = (11 / 2) * Real.exp (-(1 / 4 : ℝ) * z ^ 2) := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  let s : Set ℝ := Set.Icc (-5 / 4 : ℝ) (5 / 4)
  have hs_meas : MeasurableSet s := measurableSet_Icc
  rw [← MeasureTheory.integral_add_compl hs_meas hg_int]
  have hs_lb : -(15 / 4 : ℝ) * Real.exp (-8) ≤ ∫ z in s, g z := by
    have he3_lt : Real.exp (3 / 2 : ℝ) < 9 / 2 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 = (Real.exp 1) ^ 3 := by
        rw [sq, ← Real.exp_add, show (3 / 2 : ℝ) + 3 / 2 = 1 + (1 + 1) by norm_num, Real.exp_add,
          Real.exp_add]
        ring
      have h3 : (Real.exp (3 / 2 : ℝ)) ^ 2 < (9 / 2 : ℝ) ^ 2 := by
        rw [hsq]
        have : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
        linarith [show (2.72 : ℝ) ^ 3 < (9 / 2 : ℝ) ^ 2 by norm_num]
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have hpt : ∀ z ∈ s, -(3 / 2 : ℝ) * Real.exp (-8) ≤ g z := fun z _ ↦ by
      dsimp [g]
      by_cases hz : 3 / 2 ≤ z ^ 2
      · have hg0 : 0 ≤ Real.exp (-z ^ 2 / 2) *
            ((z ^ 2 - 3 / 2) * Real.exp (-40 * Real.exp (-z ^ 2))) :=
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr hz) (Real.exp_pos _).le)
        have hm0 : -(3 / 2 : ℝ) * Real.exp (-8) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le
        linarith
      · have hz_lt : z ^ 2 < 3 / 2 := lt_of_not_ge hz
        have h_exp1 : Real.exp (-z ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by norm_num))
        have h_exp2 : Real.exp (-(3 / 2 : ℝ)) < Real.exp (-z ^ 2) :=
          Real.exp_lt_exp.mpr (by linarith)
        have h_low : (2 / 9 : ℝ) < Real.exp (-(3 / 2 : ℝ)) := by
          rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos _)]
          linarith
        have h40 : (8 : ℝ) ≤ 40 * Real.exp (-z ^ 2) := by linarith
        have h_exp3 : Real.exp (-40 * Real.exp (-z ^ 2)) ≤ Real.exp (-8) :=
          Real.exp_le_exp.mpr (by linarith)
        have h_diff : -(3 / 2 : ℝ) ≤ z ^ 2 - 3 / 2 := by linarith [sq_nonneg z]
        have h_neg : (3 / 2 - z ^ 2) * Real.exp (-40 * Real.exp (-z ^ 2)) ≤
            (3 / 2) * Real.exp (-8) :=
          mul_le_mul (by linarith [sq_nonneg z]) h_exp3 (Real.exp_pos _).le (by norm_num)
        have h_neg2 : Real.exp (-z ^ 2 / 2) *
            ((3 / 2 - z ^ 2) * Real.exp (-40 * Real.exp (-z ^ 2))) ≤ (3 / 2) * Real.exp (-8) := by
          calc Real.exp (-z ^ 2 / 2) * ((3 / 2 - z ^ 2) * Real.exp (-40 * Real.exp (-z ^ 2)))
              ≤ 1 * ((3 / 2) * Real.exp (-8)) :=
                mul_le_mul h_exp1 h_neg (mul_nonneg (by linarith) (Real.exp_pos _).le) zero_le_one
            _ = (3 / 2) * Real.exp (-8) := one_mul _
        linarith
    have hci : IntegrableOn (fun _ : ℝ ↦ -(3 / 2 : ℝ) * Real.exp (-8)) s :=
      (integrableOn_const_iff).mpr (Or.inr (by simp [s]))
    have hmono := MeasureTheory.setIntegral_mono_on hci hg_int.integrableOn measurableSet_Icc hpt
    have hvol : ∫ _ in s, -(3 / 2 : ℝ) * Real.exp (-8) = -(15 / 4 : ℝ) * Real.exp (-8) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      simp only [s, Real.volume_real_Icc]
      have hmax : max (5 / 4 - (-5 / 4 : ℝ)) 0 = 5 / 2 := by norm_num
      rw [hmax]
      ring
    linarith
  have hsc_lb : (5 / 4 : ℝ) * Real.exp (-5) ≤ ∫ z in sᶜ, g z := by
    let tset : Set ℝ := Set.Ioc (2 : ℝ) (5 / 2)
    have hsub : tset ⊆ sᶜ := fun z hz hmem ↦ by
      dsimp [tset] at hz
      dsimp [s] at hmem
      linarith [hz.1, hmem.2]
    have hnonneg : ∀ z ∈ sᶜ, 0 ≤ g z := fun z hz ↦ by
      dsimp [s] at hz
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hz
      have hsq_gt : 3 / 2 ≤ z ^ 2 := by
        rcases hz with hlt | hgt
        · nlinarith
        · nlinarith
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sub_nonneg.mpr hsq_gt)
        (Real.exp_pos _).le)
    have hmono1 : ∫ z in tset, g z ≤ ∫ z in sᶜ, g z :=
      MeasureTheory.setIntegral_mono_set hg_int.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Icc.compl hnonneg) hsub.eventuallySubset
    have h40_le : (40 : ℝ) * Real.exp (-4) ≤ 1 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h4 : (53 : ℝ) < Real.exp 4 := by
        have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [show (4 : ℝ) = (1 + 1) + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
          ring
        rw [he4]
        have : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
          pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
        linarith [show (53 : ℝ) < (2.7 : ℝ) ^ 4 by norm_num]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 4)]
      linarith
    have hpt_t : ∀ z ∈ tset, (5 / 2 : ℝ) * Real.exp (-5) ≤ g z := fun z hz ↦ by
      dsimp [tset] at hz
      dsimp [g]
      have hz2 : 4 ≤ z ^ 2 := by nlinarith [hz.1]
      have hz2_u : z ^ 2 ≤ 25 / 4 := by nlinarith [hz.1, hz.2]
      have h_fac1 : (5 / 2 : ℝ) ≤ z ^ 2 - 3 / 2 := by linarith
      have h_fac2 : Real.exp (-4) ≤ Real.exp (-z ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      have h_fac3 : Real.exp (-1) ≤ Real.exp (-40 * Real.exp (-z ^ 2)) := by
        refine Real.exp_le_exp.mpr ?_
        have : Real.exp (-z ^ 2) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
        linarith
      calc (5 / 2 : ℝ) * Real.exp (-5)
          = Real.exp (-4) * ((5 / 2 : ℝ) * Real.exp (-1)) := by
            rw [mul_left_comm, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (-z ^ 2 / 2) * ((z ^ 2 - 3 / 2) * Real.exp (-40 * Real.exp (-z ^ 2))) :=
            mul_le_mul h_fac2 (mul_le_mul h_fac1 h_fac3 (Real.exp_pos _).le (by linarith))
              (by positivity) (Real.exp_pos _).le
    have hci : IntegrableOn (fun _ : ℝ ↦ (5 / 2 : ℝ) * Real.exp (-5)) tset :=
      (integrableOn_const_iff).mpr (Or.inr (by simp [tset]))
    have hmono2 := MeasureTheory.setIntegral_mono_on hci hg_int.integrableOn measurableSet_Ioc hpt_t
    have hvol : ∫ _ in tset, (5 / 2 : ℝ) * Real.exp (-5) = (5 / 4 : ℝ) * Real.exp (-5) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      simp only [tset, Real.volume_real_Ioc]
      have hmax : max (5 / 2 - (2 : ℝ)) 0 = 1 / 2 := by norm_num
      rw [hmax]
      ring
    linarith
  have he3_gt : (3 : ℝ) < Real.exp 3 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [show (3 : ℝ) = 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
      ring
    rw [he3]
    have : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
    linarith [show (3 : ℝ) < (2.7 : ℝ) ^ 3 by norm_num]
  have hsum_pos : 0 < -(15 / 4 : ℝ) * Real.exp (-8) + (5 / 4 : ℝ) * Real.exp (-5) := by
    have heq : -(15 / 4 : ℝ) * Real.exp (-8) + (5 / 4 : ℝ) * Real.exp (-5) =
        (5 / 4 : ℝ) * Real.exp (-8) * (Real.exp 3 - 3) := by
      have : Real.exp (-8 : ℝ) * Real.exp 3 = Real.exp (-5) := by
        rw [← Real.exp_add]; ring_nf
      linarith
    rw [heq]
    exact mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (sub_pos.mpr he3_gt)
  linarith

private lemma ceObj_eq_zero_add (x : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) x lam =
      (1 / 2 : ℝ) * x ^ 2 + smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 lam := by
  obtain ⟨U, hXU, hambU⟩ := ce_ambient.exists_on
  have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
  have hlam_ioi :
      lam ∈ Set.Ioi (-(if (1 : ℝ) = 0 then (1 : ℝ) else 1 / (4 * 1 * (1 : ℝ) ^ 2))) := by
    simp only [one_ne_zero, ↓reduceIte, Set.mem_Ioi]
    linarith
  have hinner : ∀ k : Fin 2,
      wdroInnerSmooth ceLoss ceCost 1 1 x lam (ceXiHat k) =
        (1 / 2 : ℝ) * x ^ 2 + wdroInnerSmooth ceLoss ceCost 1 1 0 lam (ceXiHat k) := fun k ↦ by
    rw [wdroInnerSmooth_def, wdroInnerSmooth_def]
    have hexp : (fun ζ ↦ Real.exp (wdroLogTilt ceLoss ceCost 1 x lam (ceXiHat k) ζ)) =
        fun ζ ↦ Real.exp ((1 / 2 : ℝ) * x ^ 2) *
          Real.exp (wdroLogTilt ceLoss ceCost 1 0 lam (ceXiHat k) ζ) := funext fun ζ ↦ by
      rw [← Real.exp_add]
      congr 1
      simp only [wdroLogTilt_apply, ceLoss_apply]
      ring
    have hZpos := wdroInnerExp_pos hambU one_pos (ceXiHat k) (hXU h0x) hlam_ioi
    rw [hexp, integral_const_mul, Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp,
      one_mul, one_mul]
  rw [smoothedWDROObj_def, smoothedWDROObj_def]
  simp_rw [hinner]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma ceObj_zero_le (x : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 lam ≤
      smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) x lam := by
  rw [ceObj_eq_zero_add x hlam]
  linarith [sq_nonneg x]

private lemma ceF_lam_hasDerivAt_zero :
    HasDerivAt (fun lam ↦ smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 lam)
      (smoothedWDROGradLam ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0) 0 := by
  obtain ⟨U, hXU, hambU⟩ := ce_ambient.exists_on
  have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
  have hlam_ioi :
      (0 : ℝ) ∈ Set.Ioi (-(if (1 : ℝ) = 0 then (1 : ℝ) else 1 / (4 * 1 * (1 : ℝ) ^ 2))) := by
    simp
  simpa [Function.comp_def] using
    ((hasFDerivAt_smoothedWDROObj (ϱ := (3 / 2 : ℝ)) hambU ceXiHat one_pos (hXU h0x)
      hlam_ioi).comp (0 : ℝ) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) 0)).hasDerivAt

private lemma exists_ce_lam1_lt :
    ∃ lam1 ∈ Set.Icc (0 : ℝ) 160,
      smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 lam1 <
        smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0 := by
  have ht := ceF_lam_hasDerivAt_zero.tendsto_slope_zero_right
  have hev := ht.eventually (Iio_mem_nhds deriv_ceF_zero_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hmem⟩ := hev
  let lam1 : ℝ := min 160 (δ / 2)
  have hlam1_pos : 0 < lam1 := lt_min (by norm_num) (half_pos hδ)
  have hlam1_le : lam1 ≤ 160 := min_le_left _ _
  have hlam1_ball : dist lam1 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam1_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hslope : lam1⁻¹ *
      (smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 (0 + lam1) -
        smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0) < 0 :=
    hmem hlam1_ball hlam1_pos
  have hdiff : smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 lam1 -
      smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0 < 0 := by
    by_contra hle
    have hge : 0 ≤ smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 lam1 -
        smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0 := not_lt.mp hle
    have : 0 ≤ lam1⁻¹ *
        (smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 (0 + lam1) -
          smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0) := by
      rw [zero_add]
      exact mul_nonneg (inv_nonneg.mpr hlam1_pos.le) hge
    linarith
  exact ⟨lam1, ⟨hlam1_pos.le, hlam1_le⟩, sub_lt_zero.mp hdiff⟩

private lemma ce_convex_tangent {lam : ℝ} (hlam : 0 ≤ lam) :
    smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0 +
        smoothedWDROGradLam ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0 * lam ≤
      smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 lam := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  let ceF : ℝ → ℝ := fun l ↦ smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 l
  let d0 : ℝ := smoothedWDROGradLam ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0
  have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
  have hconv := convexOn_smoothedWDROObj_lam_hull ce_ambient ceXiHat one_pos h0x
    (σ := 1) (ϱ := (3 / 2 : ℝ))
  have ht := ceF_lam_hasDerivAt_zero.tendsto_slope_zero_right
  have hev_le : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (ceF (0 + t) - ceF 0) ≤ (ceF lam - ceF 0) / lam := by
    have hIio : Set.Iio lam ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds hlam_pos
    filter_upwards [nhdsWithin_le_nhds hIio, self_mem_nhdsWithin] with t ht_lt ht_pos
    rw [Set.mem_Ioi] at ht_pos
    rw [Set.mem_Iio] at ht_lt
    have hw1 : 0 ≤ t / lam := div_nonneg ht_pos.le hlam_pos.le
    have hw2 : 0 ≤ 1 - t / lam := sub_nonneg.mpr ((div_le_one hlam_pos).mpr ht_lt.le)
    have hsum : t / lam + (1 - t / lam) = 1 := by ring
    have hcomb : (t / lam) • lam + (1 - t / lam) • (0 : ℝ) = t := by
      simp only [smul_eq_mul, mul_zero, add_zero]
      field_simp
    have hineq := hconv.2 hlam (le_refl (0 : ℝ)) hw1 hw2 hsum
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    have hsub : ceF t - ceF 0 ≤ (t / lam) * (ceF lam - ceF 0) := by linarith
    have hmul : t⁻¹ * (ceF (0 + t) - ceF 0) ≤ t⁻¹ * ((t / lam) * (ceF lam - ceF 0)) := by
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht_pos.le)
    refine hmul.trans_eq ?_
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hlam0 : lam ≠ 0 := hlam_pos.ne'
    field_simp
  have hd0 : d0 ≤ (ceF lam - ceF 0) / lam :=
    le_of_tendsto ht hev_le
  have hmul : d0 * lam ≤ ceF lam - ceF 0 := (le_div_iff₀ hlam_pos).mp hd0
  dsimp [ceF, d0] at hmul
  linarith

/-- Every valid `alg: Momentum stochastic FW` (`wdro.tex:603-619`) trajectory on the
counterexample instance satisfying `MomentumSFWHypotheses` (including convex `X` via
`MomentumSFWHypotheses.convex_X` and `μ_c` denoted `μ`) violates the `O((t + 9)^{-1/3})`
convergence bound of `thm: convergence of SFW` (`wdro.tex:697-730`) for every `Q : ℝ`. -/
theorem forall_momentum_sfw_counterexample
    {LF xStar lamStar : ℝ}
    {x : ℕ → CeOmega → ℝ} {lam : ℕ → CeOmega → ℝ}
    {mX : ℕ → CeOmega → ℝ} {mLam : ℕ → CeOmega → ℝ}
    {v : ℕ → CeOmega → WithLp 2 (ℝ × ℝ)}
    (hhyp : MomentumSFWHypotheses (d := 1) (N := 2) (b := 2) (S := 1)
      ceX ceXi ceXiHat ceLoss ceCost 1 1 (3 / 2) 40 2 1 1 4 160 0 0 LF xStar lamStar
      x lam mX mLam v) :
    ∀ Q : ℝ, ∃ t : ℕ,
      Q / ((t : ℝ) + 9) ^ ((1 : ℝ) / 3) <
        (∫ ω, smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (x t ω) (lam t ω) ∂ceProb) -
          smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) xStar lamStar := by
  intro Q
  have := isProbabilityMeasure_ceProb
  let ceF0 : ℝ := smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0
  let ceOpt : ℝ := smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) xStar lamStar
  let d0 : ℝ := smoothedWDROGradLam ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0
  obtain ⟨lam1, hlam1_mem, hlam1_lt⟩ := exists_ce_lam1_lt
  have h0x : (0 : ℝ) ∈ convexHull ℝ ceX := by rw [convexHull_ceX]; constructor <;> norm_num
  have hopt_le : ceOpt ≤ smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 lam1 :=
    hhyp.opt_min 0 h0x lam1 hlam1_mem
  have hgap : 0 < ceF0 - ceOpt := by linarith
  have hd0_neg : d0 < 0 := deriv_ceF_zero_neg
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) p.1 p.2)
      (convexHull ℝ ceX ×ˢ Set.Icc (0 : ℝ) 160) :=
    (contDiffOn_smoothedWDROObj_of_finiteDimensional_hull ce_ambient ceXiHat
      one_pos).continuousOn.mono (Set.prod_mono Subset.rfl fun _ hl ↦ hl.1)
  let K : Set (ℝ × ℝ) := convexHull ℝ ceX ×ˢ Set.Icc (0 : ℝ) 160
  have hK_comp : IsCompact K := by
    dsimp [K]
    rw [convexHull_ceX]
    exact isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), h0x, le_rfl, by norm_num⟩
  obtain ⟨pmax, _, hpmax⟩ := hK_comp.exists_isMaxOn hK_ne hK_cont.norm
  have hlb_each : ∀ t : ℕ,
      ceF0 - ceOpt + d0 * (5120 / Real.sqrt ((t : ℝ) + 7)) ≤
        (∫ ω, smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (x t ω) (lam t ω) ∂ceProb) -
          ceOpt := fun t ↦ by
    have hfeas : ∀ ω, (x t ω, lam t ω) ∈ K := fun ω ↦
      hhyp.trajectory.mem_feasible h0x (by norm_num) sfwAlpha_mem_Icc t ω
    have hpair_meas : Measurable (fun ω : CeOmega ↦ (⟨(x t ω, lam t ω), hfeas ω⟩ : K)) :=
      ((hhyp.trajectory.measurable_x t).prodMk (hhyp.trajectory.measurable_lam t)).codRestrict
        hfeas
    have hobj_asm : AEStronglyMeasurable
        (fun ω ↦ smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (x t ω) (lam t ω)) ceProb :=
      (hK_cont.domRestrict.measurable.comp hpair_meas).aestronglyMeasurable
    have hobj_int : Integrable
        (fun ω ↦ smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (x t ω) (lam t ω)) ceProb :=
      Integrable.of_bound hobj_asm ‖smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) pmax.1 pmax.2‖
        (ae_of_all _ fun ω ↦ hpmax (hfeas ω))
    have hlam_int : Integrable (lam t) ceProb :=
      Integrable.of_bound (hhyp.trajectory.measurable_lam t).aestronglyMeasurable 160
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (hfeas ω).2.1]
          exact (hfeas ω).2.2)
    have hlin_int : Integrable (fun ω ↦ ceF0 + d0 * lam t ω) ceProb :=
      (integrable_const ceF0).add (hlam_int.const_mul d0)
    have hpt_le : ∀ ω, ceF0 + d0 * lam t ω ≤
        smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (x t ω) (lam t ω) := fun ω ↦
      (ce_convex_tangent (hfeas ω).2.1).trans (ceObj_zero_le (x t ω) (hfeas ω).2.1)
    have hint_le : ∫ ω, (ceF0 + d0 * lam t ω) ∂ceProb ≤
        ∫ ω, smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (x t ω) (lam t ω) ∂ceProb :=
      integral_mono hlin_int hobj_int hpt_le
    rw [integral_add (integrable_const ceF0) (hlam_int.const_mul d0), integral_const,
      probReal_univ, one_smul, integral_const_mul] at hint_le
    have hlam_bound : ∫ ω, lam t ω ∂ceProb ≤ 5120 / Real.sqrt ((t : ℝ) + 7) :=
      integral_lam_le hhyp.trajectory t
    have hd0_mul : d0 * (5120 / Real.sqrt ((t : ℝ) + 7)) ≤ d0 * ∫ ω, lam t ω ∂ceProb :=
      mul_le_mul_of_nonpos_left hlam_bound hd0_neg.le
    linarith
  have hsqrt_atTop : Filter.Tendsto (fun t : ℕ ↦ Real.sqrt ((t : ℝ) + 7)) Filter.atTop
      Filter.atTop := by
    have hadd : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) + 7) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact Real.tendsto_sqrt_atTop.comp hadd
  have hrpow_atTop : Filter.Tendsto (fun t : ℕ ↦ ((t : ℝ) + 9) ^ ((1 : ℝ) / 3)) Filter.atTop
      Filter.atTop := by
    have hadd : Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) + 9) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hadd
  have hterm1 : Filter.Tendsto (fun t : ℕ ↦ 5120 / Real.sqrt ((t : ℝ) + 7)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  have hterm2 : Filter.Tendsto (fun t : ℕ ↦ Q / ((t : ℝ) + 9) ^ ((1 : ℝ) / 3))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hrpow_atTop
  have hdiff_lim : Filter.Tendsto
      (fun t : ℕ ↦ ceF0 - ceOpt + d0 * (5120 / Real.sqrt ((t : ℝ) + 7)) -
        Q / ((t : ℝ) + 9) ^ ((1 : ℝ) / 3))
      Filter.atTop (𝓝 (ceF0 - ceOpt)) := by
    simpa only [mul_zero, add_zero, sub_zero] using
      ((tendsto_const_nhds (x := ceF0 - ceOpt)).add (hterm1.const_mul d0)).sub hterm2
  obtain ⟨t, ht⟩ := (hdiff_lim.eventually (Ioi_mem_nhds hgap)).exists
  refine ⟨t, ?_⟩
  have hlt : Q / ((t : ℝ) + 9) ^ ((1 : ℝ) / 3) <
      ceF0 - ceOpt + d0 * (5120 / Real.sqrt ((t : ℝ) + 7)) := by
    linarith
  exact hlt.trans_le (hlb_each t)

/-- **Counterexample witness**: concrete non-degenerate problem instance (`d = 1`, `N = 2`,
`b = 2`, `S = 1`, convex `X = [-1, 1]` via `MomentumSFWHypotheses.convex_X`,
`Xi = closedBall 0 1`, `μ_c = 1` denoted `μ`, `C_c = 4 > 0`) satisfying all hypotheses
`MomentumSFWHypotheses` of `thm: convergence of SFW` (`wdro.tex:697-730`) for
`alg: Momentum stochastic FW` (`wdro.tex:603-619`) while violating the claimed
`O((t + 9)^{-1/3})` convergence bound for every constant `Q : ℝ` (including `Q_corr` at
`wdro.tex:705-716` with `V_max` at `wdro.tex:720-729`). -/
theorem exists_momentum_sfw_counterexample :
    ∃ (LF xStar lamStar : ℝ)
      (x : ℕ → CeOmega → ℝ) (lam : ℕ → CeOmega → ℝ)
      (mX : ℕ → CeOmega → ℝ) (mLam : ℕ → CeOmega → ℝ)
      (v : ℕ → CeOmega → WithLp 2 (ℝ × ℝ)),
      MomentumSFWHypotheses (d := 1) (N := 2) (b := 2) (S := 1)
        ceX ceXi ceXiHat ceLoss ceCost 1 1 (3 / 2) 40 2 1 1 4 160 0 0 LF xStar lamStar
        x lam mX mLam v ∧
        ∀ Q : ℝ, ∃ t : ℕ,
          Q / ((t : ℝ) + 9) ^ ((1 : ℝ) / 3) <
            (∫ ω, smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (x t ω) (lam t ω)
              ∂ceProb) -
              smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) xStar lamStar := by
  obtain ⟨LF, xStar, lamStar, x, lam, mX, mLam, v, hhyp⟩ := momentum_sfw_hypotheses_nonvacuous
  exact ⟨LF, xStar, lamStar, x, lam, mX, mLam, v, hhyp, forall_momentum_sfw_counterexample hhyp⟩

/-- **Formal refutation of `thm: convergence of SFW` (`wdro.tex:697-730`)**: the claimed universal
`Q_corr / (t + 9)^{1/3}` expected-suboptimality bound (`Q_corr` at `wdro.tex:705-716`, `V_max` at
`wdro.tex:720-729`, with `μ_c` denoted `μ` in Lean and convex `X` via
`MomentumSFWHypotheses.convex_X`) for `alg: Momentum stochastic FW` (`wdro.tex:603-619`) under
`MomentumSFWHypotheses` is refuted under standard Lean axioms. -/
theorem thm_convergence_of_SFW_refuted :
    ¬ (∀ {d N b S : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E]
        {X : Set E} {Xi : Set (EuclideanSpace ℝ (Fin d))}
        {ξHat : Fin N → EuclideanSpace ℝ (Fin d)}
        {f : E → EuclideanSpace ℝ (Fin d) → ℝ}
        {c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {ε σ ϱ M C μ Lc Cc lamMax lam0 LF lamStar : ℝ}
        {x0 xStar : E}
        {x : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E}
        {lam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ}
        {mX : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → E}
        {mLam : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) → ℝ}
        {v : ℕ → (ℕ → Finset (Fin N) × (Fin N → Fin S → EuclideanSpace ℝ (Fin d))) →
          WithLp 2 (E × ℝ)},
      MomentumSFWHypotheses (b := b) X Xi ξHat f c ε σ ϱ M C μ Lc Cc lamMax x0 lam0 LF
        xStar lamStar x lam mX mLam v →
      ∀ t : ℕ,
        (∫ ω, smoothedWDROObj f c ξHat ε σ ϱ (x t ω) (lam t ω)
          ∂sfwProcessMeasure b S ξHat σ) -
          smoothedWDROObj f c ξHat ε σ ϱ xStar lamStar ≤
        sfwQCorr
          (smoothedWDROObj f c ξHat ε σ ϱ x0 lam0)
          (smoothedWDROObj f c ξHat ε σ ϱ xStar lamStar)
          ‖gradient (fun p : WithLp 2 (E × ℝ) ↦
            smoothedWDROObj f c ξHat ε σ ϱ (WithLp.ofLp p).1 (WithLp.ofLp p).2)
            (WithLp.toLp 2 (x0, lam0))‖
          LF (sfwDiameter X lamMax) (sfwVMax M C Cc N b S d lamMax μ Lc σ ε) /
          ((t : ℝ) + 9) ^ ((1 : ℝ) / 3)) := by
  intro hall
  obtain ⟨LF, xStar, lamStar, x, lam, mX, mLam, v, hhyp, hfail⟩ :=
    exists_momentum_sfw_counterexample
  let Q : ℝ :=
    sfwQCorr
      (smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) 0 0)
      (smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) xStar lamStar)
      ‖gradient (fun p : WithLp 2 (ℝ × ℝ) ↦
        smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (WithLp.ofLp p).1 (WithLp.ofLp p).2)
        (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ)))‖
      LF (sfwDiameter ceX 160) (sfwVMax 40 2 4 2 2 1 1 160 1 1 1 1)
  obtain ⟨t, ht⟩ := hfail Q
  have hbound :
      (∫ ω, smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) (x t ω) (lam t ω) ∂ceProb) -
        smoothedWDROObj ceLoss ceCost ceXiHat 1 1 (3 / 2) xStar lamStar ≤
      Q / ((t : ℝ) + 9) ^ ((1 : ℝ) / 3) := by
    simpa only [ceProb_def] using hall hhyp t
  linarith

end Refutation

end Papers.arxiv_2607_11460

end
