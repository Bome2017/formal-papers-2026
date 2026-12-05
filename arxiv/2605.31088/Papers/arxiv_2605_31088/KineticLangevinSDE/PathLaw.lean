module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.PathLawFamily
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2605_31088.KineticLangevinSDE.StrongSolutionAndLaw
public import Papers.arxiv_2605_31088.KineticLangevinSDE.TransitionSemigroup
public import Papers.arxiv_2605_31088.Preliminaries
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.StochasticFubini
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Markov Path Law Family, Discrete Sampling, and Gaussian Total Variation Upper Bounds

Continuous-path Markov law family `kineticLangevinPathLaw`, exact discrete-time transition kernel
`kineticLangevinStepKernel` and `markovChainLaw` sampling equivalence, almost-sure integral
coupling between position and velocity under the path law, exact Gaussian total variation formulas,
Loewner-order inverse-square-root operator norm monotonicity (`loewner_mono_opNorm_inv_sqrt`), and
continuous and discrete exponential total variation upper bounds for `arXiv:2605.31088` under
standard Lean axioms.

## Main declarations

* `kineticLangevinPath`, `kineticLangevinPathLaw`, `isMarkovPathLawFamily_kineticLangevinPathLaw`,
  `kineticLangevinPath_ae_eq_sol`, `ae_eval_zero_and_posPart_eq_kineticLangevinPathLaw`,
  `kineticLangevinStepKernel`, `hasLaw_sample_kineticLangevinPathLaw`,
  `hasLaw_eval_markovChainLaw_kineticLangevin`: continuous-path Markov family, pathwise kinematic
  identity, and exact discrete-time Markov chain sampling.
* `dTV_kineticLangevin_eq`, `dTV_kineticLangevin_eq_inner`, `loewner_mono_opNorm_inv_sqrt`,
  `kineticCovMatrix_inv_sqrt_opNorm_antitone`, `dTV_kineticLangevin_le`,
  `dTV_kineticLangevin_disc_le`: Gaussian total variation formulas and exponential decay bounds.

## Source correspondence

* `Paper_BouRabeeCoxSchieven.tex`
  (`\label{sec: non-optimality Markovian couplings}`, `\label{subsec: ub tvdist Gauss}`):
  `\eqref{eq: TV distance kinetic Langevin with Gaussian potential}`,
  `\label{lemma: Sigma_t operator norm uniform bound}`, `\eqref{eq:tv_dist_Gauss}`,
  `\eqref{eq:tv_dist_Gauss_disc}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Finset Matrix TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2605_31088

private lemma continuous_kineticTransitionMatrix_apply (d : ℕ) (α γ : ℝ)
    (i j : Fin d ⊕ Fin d) :
    Continuous (fun s : ℝ ↦ kineticTransitionMatrix d α γ s i j) :=
  continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_kineticTransitionMatrix_apply d α γ s i j).continuousAt

private lemma continuous_kineticDriftCol_sub (d : ℕ) (α γ : ℝ) (k i : Fin d ⊕ Fin d) (T : ℝ) :
    Continuous (fun s : ℝ ↦
      ((kineticTransitionMatrix d α γ (T - s) * quadDriftMatrix d α γ).mulVec
        (quadDiffCol d γ k).ofLp) i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact continuous_finsetSum Finset.univ fun a _ ↦ Continuous.mul
    (continuous_finsetSum Finset.univ fun b _ ↦
      ((continuous_kineticTransitionMatrix_apply d α γ i b).comp
        (continuous_const.sub continuous_id)).mul continuous_const)
    continuous_const

section PathLawAndDiscreteKernel

private def kineticNoiseCoord (d : ℕ) (α γ : ℝ) (k i : Fin d ⊕ Fin d) (t : ℝ≥0)
    (ω : CanonicalWienerSpace (Fin d ⊕ Fin d)) : ℝ :=
  (ω k t - ω k 0) * (quadDiffCol d γ k).ofLp i +
    ∫ s in (0 : ℝ)..t,
      ((kineticTransitionMatrix d α γ (t - s) * quadDriftMatrix d α γ).mulVec
        (quadDiffCol d γ k).ofLp) i * (ω k s.toNNReal - ω k 0)

private lemma kineticNoiseCoord_int_eq_sum (d : ℕ) (α γ : ℝ) (k i : Fin d ⊕ Fin d)
    (ω : CanonicalWienerSpace (Fin d ⊕ Fin d)) (t : ℝ≥0) :
    (∫ s in (0 : ℝ)..(t : ℝ),
      ((kineticTransitionMatrix d α γ (t - s) * quadDriftMatrix d α γ).mulVec
        (quadDiffCol d γ k).ofLp) i * (ω k s.toNNReal - ω k 0)) =
    ∑ m : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ t i m * ∫ s in (0 : ℝ)..(t : ℝ),
      (∑ c : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ (-s) m c *
        ((quadDriftMatrix d α γ).mulVec (quadDiffCol d γ k).ofLp) c) *
        (ω k s.toNNReal - ω k 0) := by
  let v : Fin d ⊕ Fin d → ℝ := (quadDriftMatrix d α γ).mulVec (quadDiffCol d γ k).ofLp
  let g : Fin d ⊕ Fin d → ℝ → ℝ := fun m s ↦
    (∑ c : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ (-s) m c * v c) *
      (ω k s.toNNReal - ω k 0)
  have hg_cont : ∀ m, Continuous (g m) := by
    intro m
    refine Continuous.mul ?_
      (((ω k).continuous.comp continuous_real_toNNReal).sub continuous_const)
    refine continuous_finsetSum Finset.univ fun c _ ↦ Continuous.mul ?_ continuous_const
    exact (continuous_kineticTransitionMatrix_apply d α γ m c).comp continuous_neg
  have hint_m : ∀ m : Fin d ⊕ Fin d,
      IntervalIntegrable (fun s : ℝ ↦ kineticTransitionMatrix d α γ t i m * g m s)
        volume 0 (t : ℝ) :=
    fun m ↦ (continuous_const.mul (hg_cont m)).intervalIntegrable 0 (t : ℝ)
  change _ = ∑ m : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ t i m *
    ∫ s in (0 : ℝ)..(t : ℝ), g m s
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_finsetSum fun m _ ↦ hint_m m]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← Matrix.mulVec_mulVec]
  change ((kineticTransitionMatrix d α γ (t - s)).mulVec v) i * (ω k s.toNNReal - ω k 0) =
    ∑ m : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ t i m * g m s
  rw [kineticTransitionMatrix_sub, ← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [g]; ring

private lemma continuous_kineticNoiseCoord (d : ℕ) (α γ : ℝ) (k i : Fin d ⊕ Fin d)
    (ω : CanonicalWienerSpace (Fin d ⊕ Fin d)) :
    Continuous (fun t : ℝ≥0 ↦ kineticNoiseCoord d α γ k i t ω) := by
  let v : Fin d ⊕ Fin d → ℝ := (quadDriftMatrix d α γ).mulVec (quadDiffCol d γ k).ofLp
  let g : Fin d ⊕ Fin d → ℝ → ℝ := fun m s ↦
    (∑ c : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ (-s) m c * v c) *
      (ω k s.toNNReal - ω k 0)
  have hg_cont : ∀ m, Continuous (g m) := by
    intro m
    refine Continuous.mul ?_
      (((ω k).continuous.comp continuous_real_toNNReal).sub continuous_const)
    refine continuous_finsetSum Finset.univ fun c _ ↦ Continuous.mul ?_ continuous_const
    exact (continuous_kineticTransitionMatrix_apply d α γ m c).comp continuous_neg
  have heq_fn : (fun t : ℝ≥0 ↦ kineticNoiseCoord d α γ k i t ω) = fun t : ℝ≥0 ↦
      (ω k t - ω k 0) * (quadDiffCol d γ k).ofLp i +
        ∑ m : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ t i m *
          ∫ s in (0 : ℝ)..(t : ℝ), g m s := by
    ext t
    simp only [kineticNoiseCoord, kineticNoiseCoord_int_eq_sum d α γ k i ω t, v, g]
  rw [heq_fn]
  refine Continuous.add
    (((ω k).continuous.sub continuous_const).mul continuous_const)
    (continuous_finsetSum Finset.univ fun m _ ↦ Continuous.mul
      ((continuous_kineticTransitionMatrix_apply d α γ i m).comp NNReal.continuous_coe) ?_)
  have hprim : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g m s) :=
    continuous_iff_continuousAt.mpr fun r ↦
      (intervalIntegral.integral_hasDerivAt_right ((hg_cont m).intervalIntegrable 0 r)
        ((hg_cont m).stronglyMeasurableAtFilter volume (𝓝 r))
        (hg_cont m).continuousAt).continuousAt
  exact hprim.comp NNReal.continuous_coe

/-- Pathwise continuous trajectory map on `CanonicalWienerSpace (Fin d ⊕ Fin d)` producing
a path-continuous modification of `kineticLangevinSol d α γ z`. -/
def kineticLangevinPath (d : ℕ) (α γ : ℝ) (z : PhaseSpace d)
    (ω : CanonicalWienerSpace (Fin d ⊕ Fin d)) : C(ℝ≥0, PhaseSpace d) where
  toFun t := (kineticTransitionMatrix d α γ t).toEuclideanLin z +
    ∑ k : Fin d ⊕ Fin d, WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i t ω
  continuous_toFun := by
    refine Continuous.add ?_
      (continuous_finsetSum Finset.univ fun k _ ↦
        (PiLp.continuous_toLp 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ)).comp (continuous_pi fun i ↦
          continuous_kineticNoiseCoord d α γ k i ω))
    refine (PiLp.continuous_toLp 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    change Continuous fun t : ℝ≥0 ↦
      ∑ j : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ t i j * z.ofLp j
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_kineticTransitionMatrix_apply d α γ i j).comp NNReal.continuous_coe).mul
        continuous_const

theorem kineticLangevinPath_apply (d : ℕ) (α γ : ℝ) (z : PhaseSpace d)
    (ω : CanonicalWienerSpace (Fin d ⊕ Fin d)) (t : ℝ≥0) :
    kineticLangevinPath d α γ z ω t =
      (kineticTransitionMatrix d α γ t).toEuclideanLin z +
        ∑ k : Fin d ⊕ Fin d, WithLp.toLp 2 fun i ↦
          ((ω k t - ω k 0) * (quadDiffCol d γ k).ofLp i +
            ∫ s in (0 : ℝ)..t,
              ((kineticTransitionMatrix d α γ (t - s) * quadDriftMatrix d α γ).mulVec
                (quadDiffCol d γ k).ofLp) i * (ω k s.toNNReal - ω k 0)) := by
  rfl

@[simp] theorem kineticLangevinPath_zero (d : ℕ) (α γ : ℝ) (z : PhaseSpace d)
    (ω : CanonicalWienerSpace (Fin d ⊕ Fin d)) :
    kineticLangevinPath d α γ z ω 0 = z := by
  ext i
  simp [kineticLangevinPath, kineticNoiseCoord]

/-- Pointwise kinematic identity on `kineticLangevinPath`: the position component equals the
initial position plus the time integral of the velocity component. -/
theorem posPart_kineticLangevinPath_eq_add_integral (d : ℕ) (α γ : ℝ) (z : PhaseSpace d)
    (ω : CanonicalWienerSpace (Fin d ⊕ Fin d)) (t : ℝ≥0) (i : Fin d) :
    (posPart (kineticLangevinPath d α γ z ω t)).ofLp i =
      (posPart (kineticLangevinPath d α γ z ω 0)).ofLp i +
        ∫ s in (0 : ℝ)..t, (velPart (kineticLangevinPath d α γ z ω s.toNNReal)).ofLp i := by
  let v : Fin d ⊕ Fin d → Fin d ⊕ Fin d → ℝ :=
    fun k ↦ (quadDriftMatrix d α γ).mulVec (quadDiffCol d γ k).ofLp
  let g : Fin d ⊕ Fin d → Fin d ⊕ Fin d → ℝ → ℝ := fun k m s ↦
    (∑ c : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ (-s) m c * v k c) *
      (ω k s.toNNReal - ω k 0)
  have hg_cont : ∀ k m, Continuous (g k m) := by
    intro k m
    refine Continuous.mul ?_
      (((ω k).continuous.comp continuous_real_toNNReal).sub continuous_const)
    refine continuous_finsetSum Finset.univ fun c _ ↦ Continuous.mul ?_ continuous_const
    exact (continuous_kineticTransitionMatrix_apply d α γ m c).comp continuous_neg
  let F : ℝ → ℝ := fun r ↦
    ((kineticTransitionMatrix d α γ r).mulVec z.ofLp) (Sum.inl i) +
      ∑ k : Fin d ⊕ Fin d, ∑ m : Fin d ⊕ Fin d,
        kineticTransitionMatrix d α γ r (Sum.inl i) m * ∫ s in (0 : ℝ)..r, g k m s
  have hF_eval : ∀ u : ℝ≥0, F (u : ℝ) = (posPart (kineticLangevinPath d α γ z ω u)).ofLp i := by
    intro u
    simp only [F, posPart_apply, kineticLangevinPath, ContinuousMap.coe_mk, WithLp.ofLp_add,
      WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply, Matrix.toLpLin_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [kineticNoiseCoord, quadDiffCol_apply_inl, mul_zero, zero_add,
      kineticNoiseCoord_int_eq_sum d α γ k (Sum.inl i) ω u, v, g]
  have hA_inl : ∀ (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (m : Fin d ⊕ Fin d),
      (quadDriftMatrix d α γ * M) (Sum.inl i) m = M (Sum.inr i) m := fun M m ↦ by
    have hmv := quadDriftMatrix_mulVec_inl d α γ (fun j ↦ M j m) i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hmv
  have hF_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) (t : ℝ),
      HasDerivAt F ((velPart (kineticLangevinPath d α γ z ω r.toNNReal)).ofLp i) r := by
    intro r hr
    rw [Set.uIcc_of_le (NNReal.coe_nonneg t)] at hr
    have hr0 : 0 ≤ r := hr.1
    have hr_coe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hr0
    have hdet_d : HasDerivAt (fun u : ℝ ↦
        ((kineticTransitionMatrix d α γ u).mulVec z.ofLp) (Sum.inl i))
        (((kineticTransitionMatrix d α γ r).mulVec z.ofLp) (Sum.inr i)) r := by
      simp only [Matrix.mulVec, dotProduct]
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
        (hasDerivAt_kineticTransitionMatrix_apply d α γ r (Sum.inl i) j).mul_const (z.ofLp j)
      convert hsum using 1
      exact (Finset.sum_congr rfl fun j _ ↦ congrArg (· * z.ofLp j) (hA_inl _ j)).symm
    have hnoise_d : ∀ k : Fin d ⊕ Fin d, HasDerivAt
        (fun u : ℝ ↦ ∑ m : Fin d ⊕ Fin d,
          kineticTransitionMatrix d α γ u (Sum.inl i) m * ∫ s in (0 : ℝ)..u, g k m s)
        (kineticNoiseCoord d α γ k (Sum.inr i) r.toNNReal ω) r := by
      intro k
      have hm_d : ∀ m : Fin d ⊕ Fin d, HasDerivAt
          (fun u : ℝ ↦ kineticTransitionMatrix d α γ u (Sum.inl i) m * ∫ s in (0 : ℝ)..u, g k m s)
          (kineticTransitionMatrix d α γ r (Sum.inr i) m * (∫ s in (0 : ℝ)..r, g k m s) +
            kineticTransitionMatrix d α γ r (Sum.inl i) m * g k m r) r := by
        intro m
        have h1 : HasDerivAt (fun u : ℝ ↦ kineticTransitionMatrix d α γ u (Sum.inl i) m)
            (kineticTransitionMatrix d α γ r (Sum.inr i) m) r := by
          rw [← hA_inl (kineticTransitionMatrix d α γ r) m]
          exact hasDerivAt_kineticTransitionMatrix_apply d α γ r (Sum.inl i) m
        have h2 : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g k m s) (g k m r) r :=
          intervalIntegral.integral_hasDerivAt_right ((hg_cont k m).intervalIntegrable 0 r)
            ((hg_cont k m).stronglyMeasurableAtFilter volume (𝓝 r)) (hg_cont k m).continuousAt
        exact h1.mul h2
      have hsum_m := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ hm_d m
      convert hsum_m using 1
      rw [Finset.sum_add_distrib]
      have hterm1 : (∑ m : Fin d ⊕ Fin d,
          kineticTransitionMatrix d α γ r (Sum.inr i) m * ∫ s in (0 : ℝ)..r, g k m s) =
          ∫ s in (0 : ℝ)..(r.toNNReal : ℝ),
            ((kineticTransitionMatrix d α γ (r.toNNReal - s) * quadDriftMatrix d α γ).mulVec
              (quadDiffCol d γ k).ofLp) (Sum.inr i) * (ω k s.toNNReal - ω k 0) := by
        have heq := kineticNoiseCoord_int_eq_sum d α γ k (Sum.inr i) ω r.toNNReal
        simpa only [hr_coe, v, g] using heq.symm
      have hterm2 : (∑ m : Fin d ⊕ Fin d,
          kineticTransitionMatrix d α γ r (Sum.inl i) m * g k m r) =
          (ω k r.toNNReal - ω k 0) * (quadDiffCol d γ k).ofLp (Sum.inr i) := by
        have hinv : kineticTransitionMatrix d α γ r * kineticTransitionMatrix d α γ (-r) = 1 := by
          rw [← kineticTransitionMatrix_add, add_neg_cancel, kineticTransitionMatrix_zero]
        have hsum_c : (∑ m : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ r (Sum.inl i) m *
            ∑ c : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ (-r) m c * v k c) =
            v k (Sum.inl i) := by
          calc ∑ m, kineticTransitionMatrix d α γ r (Sum.inl i) m *
                ∑ c, kineticTransitionMatrix d α γ (-r) m c * v k c
              = ((kineticTransitionMatrix d α γ r).mulVec
                  ((kineticTransitionMatrix d α γ (-r)).mulVec (v k))) (Sum.inl i) := by
                simp [Matrix.mulVec, dotProduct]
            _ = ((kineticTransitionMatrix d α γ r * kineticTransitionMatrix d α γ (-r)).mulVec
                  (v k)) (Sum.inl i) := by rw [Matrix.mulVec_mulVec]
            _ = v k (Sum.inl i) := by rw [hinv, Matrix.one_mulVec]
        have hv_inl : v k (Sum.inl i) = (quadDiffCol d γ k).ofLp (Sum.inr i) :=
          quadDriftMatrix_mulVec_inl d α γ (quadDiffCol d γ k).ofLp i
        calc ∑ m, kineticTransitionMatrix d α γ r (Sum.inl i) m * g k m r
            = (∑ m, kineticTransitionMatrix d α γ r (Sum.inl i) m *
                ∑ c, kineticTransitionMatrix d α γ (-r) m c * v k c) *
                (ω k r.toNNReal - ω k 0) := by
              dsimp only [g]
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
          _ = (ω k r.toNNReal - ω k 0) * (quadDiffCol d γ k).ofLp (Sum.inr i) := by
              rw [hsum_c, hv_inl, mul_comm]
      rw [hterm1, hterm2]
      simp only [kineticNoiseCoord, add_comm]
    have htot := hdet_d.add (HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hnoise_d k)
    convert htot using 1
    simp only [velPart_apply, kineticLangevinPath, ContinuousMap.coe_mk, WithLp.ofLp_add,
      WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply, Matrix.toLpLin_apply, hr_coe]
  have hvel_cont : Continuous (fun s : ℝ ↦
      (velPart (kineticLangevinPath d α γ z ω s.toNNReal)).ofLp i) := by
    change Continuous (fun s : ℝ ↦ (kineticLangevinPath d α γ z ω s.toNNReal).ofLp (Sum.inr i))
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inr i)).comp
      ((kineticLangevinPath d α γ z ω).continuous.comp continuous_real_toNNReal)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hvel_cont.intervalIntegrable 0 t)
  have h0_coe : ((0 : ℝ≥0) : ℝ) = 0 := rfl
  rw [← hF_eval t, ← hF_eval 0, h0_coe, hftc]
  ring

/-- Continuous-path law family $z \mapsto \mathbb{P} \circ \Phi(z, \cdot)^{-1}$ on
$C(\mathbb{R}_{\ge 0}, \mathrm{PhaseSpace}\ d)$ for the quadratic kinetic Langevin SDE. -/
@[expose] def kineticLangevinPathLaw (d : ℕ) (α γ : ℝ) :
    PhaseSpace d → Measure C(ℝ≥0, PhaseSpace d) :=
  fun z ↦ (canonicalProductWienerMeasure (Fin d ⊕ Fin d)).map (kineticLangevinPath d α γ z)

theorem kineticLangevinPathLaw_def (d : ℕ) (α γ : ℝ) :
    kineticLangevinPathLaw d α γ =
      fun z ↦ (canonicalProductWienerMeasure (Fin d ⊕ Fin d)).map
        (kineticLangevinPath d α γ z) :=
  rfl

theorem kineticLangevinPathLaw_apply (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    kineticLangevinPathLaw d α γ z =
      (canonicalProductWienerMeasure (Fin d ⊕ Fin d)).map (kineticLangevinPath d α γ z) :=
  rfl

private lemma measurable_uncurry_kineticLangevinPath (d : ℕ) (α γ : ℝ) :
    Measurable (Function.uncurry (kineticLangevinPath d α γ)) := by
  rw [ContinuousMap.measurable_iff_eval_of_dense dense_univ]
  intro t _
  have heval_eq : (fun p : PhaseSpace d × CanonicalWienerSpace (Fin d ⊕ Fin d) ↦
      Function.uncurry (kineticLangevinPath d α γ) p t) =
      fun p ↦ WithLp.toLp 2 fun i : Fin d ⊕ Fin d ↦
        ((kineticTransitionMatrix d α γ t).mulVec p.1.ofLp) i +
          ∑ k : Fin d ⊕ Fin d, kineticNoiseCoord d α γ k i t p.2 := by
    ext ⟨z, ω⟩ i
    simp [kineticLangevinPath, Matrix.toLpLin_apply]
  rw [heval_eq]
  let g : PhaseSpace d × CanonicalWienerSpace (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d → ℝ) :=
    fun p i ↦ ((kineticTransitionMatrix d α γ t).mulVec p.1.ofLp) i +
      ∑ k : Fin d ⊕ Fin d, kineticNoiseCoord d α γ k i t p.2
  have hg_meas : Measurable g := by
    refine measurable_pi_iff.mpr fun i ↦ Measurable.add ?_ ?_
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul
          ((measurable_pi_apply j).comp
            ((WithLp.measurable_ofLp 2 (Fin d ⊕ Fin d → ℝ)).comp measurable_fst))
    · refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hm : Measurable (fun ω : CanonicalWienerSpace (Fin d ⊕ Fin d) ↦
          kineticNoiseCoord d α γ k i t ω) := by
        simp only [kineticNoiseCoord]
        have hm1 : Measurable (fun ω : CanonicalWienerSpace (Fin d ⊕ Fin d) ↦
            (ω k t - ω k 0) * (quadDiffCol d γ k).ofLp i) :=
          (((ContinuousMap.measurable_eval t).comp (measurable_pi_apply k)).sub
            ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply k))).mul measurable_const
        let H_int : CanonicalWienerSpace (Fin d ⊕ Fin d) → ℝ → ℝ := fun ω s ↦
          ((kineticTransitionMatrix d α γ (t - s) * quadDriftMatrix d α γ).mulVec
            (quadDiffCol d γ k).ofLp) i * (ω k s.toNNReal - ω k 0)
        have hw_cont : Continuous (fun s : ℝ ↦
            ((kineticTransitionMatrix d α γ (t - s) * quadDriftMatrix d α γ).mulVec
              (quadDiffCol d γ k).ofLp) i) :=
          continuous_kineticDriftCol_sub d α γ k i t
        have hH_meas : Measurable (Function.uncurry H_int) := by
          refine Measurable.mul (hw_cont.measurable.comp measurable_snd) ?_
          have heval_s : Measurable (fun q : CanonicalWienerSpace (Fin d ⊕ Fin d) × ℝ ↦
              q.1 k q.2.toNNReal) := by
            change Measurable ((fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2) ∘
              fun q : CanonicalWienerSpace (Fin d ⊕ Fin d) × ℝ ↦ (q.1 k, q.2.toNNReal))
            exact (continuous_eval : Continuous fun p : C(ℝ≥0, ℝ) × ℝ≥0 ↦ p.1 p.2).measurable.comp
              (((measurable_pi_apply k).comp measurable_fst).prodMk
                (continuous_real_toNNReal.measurable.comp measurable_snd))
          have heval_0 : Measurable (fun q : CanonicalWienerSpace (Fin d ⊕ Fin d) × ℝ ↦
              q.1 k 0) := by
            change Measurable (((fun f : C(ℝ≥0, ℝ) ↦ f 0) ∘
              fun ω : CanonicalWienerSpace (Fin d ⊕ Fin d) ↦ ω k) ∘ Prod.fst)
            exact ((ContinuousMap.measurable_eval 0).comp (measurable_pi_apply k)).comp
              measurable_fst
          exact heval_s.sub heval_0
        have hm2 : Measurable (fun ω : CanonicalWienerSpace (Fin d ⊕ Fin d) ↦
            ∫ s in (0 : ℝ)..(t : ℝ), H_int ω s) :=
          measurable_intervalIntegral_zero measurable_const (fun _ ↦ NNReal.coe_nonneg t) hH_meas
        exact hm1.add hm2
      exact hm.comp measurable_snd
  change Measurable (WithLp.toLp 2 ∘ g)
  exact (WithLp.measurable_toLp 2 (Fin d ⊕ Fin d → ℝ)).comp hg_meas

theorem measurable_kineticLangevinPath (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    Measurable (kineticLangevinPath d α γ z) := by
  change Measurable (Function.uncurry (kineticLangevinPath d α γ) ∘ Prod.mk z)
  exact (measurable_uncurry_kineticLangevinPath d α γ).comp measurable_prodMk_left

instance instIsProbabilityMeasureKineticLangevinPathLaw (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    IsProbabilityMeasure (kineticLangevinPathLaw d α γ z) := by
  rw [kineticLangevinPathLaw_apply]
  exact ⟨by
    rw [Measure.map_apply (measurable_kineticLangevinPath d α γ z) .univ, preimage_univ,
      measure_univ]⟩

theorem measurable_kineticLangevinPathLaw (d : ℕ) (α γ : ℝ) :
    Measurable (kineticLangevinPathLaw d α γ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  let s' : Set (PhaseSpace d × CanonicalWienerSpace (Fin d ⊕ Fin d)) :=
    (Function.uncurry (kineticLangevinPath d α γ)) ⁻¹' s
  have hs' : MeasurableSet s' := hs.preimage (measurable_uncurry_kineticLangevinPath d α γ)
  have h_eq : (fun z ↦ kineticLangevinPathLaw d α γ z s) =
      fun z ↦ ∫⁻ ω, s'.indicator 1 (z, ω)
        ∂canonicalProductWienerMeasure (Fin d ⊕ Fin d) := by
    ext z
    rw [kineticLangevinPathLaw_apply,
      Measure.map_apply (measurable_kineticLangevinPath d α γ z) hs]
    exact (lintegral_indicator_one (hs'.preimage measurable_prodMk_left)).symm
  rw [h_eq]
  exact Measurable.lintegral_prod_right' (measurable_const.indicator hs')

private def gluePathVec {κ : Type*} (s : ℝ≥0) (ω₁ ω₂ : CanonicalWienerSpace κ) :
    CanonicalWienerSpace κ :=
  fun k ↦ gluePath s (ω₁ k) (ω₂ k)

private lemma measurable_gluePathVec {κ : Type*} (s : ℝ≥0) :
    Measurable (Function.uncurry (gluePathVec (κ := κ) s)) :=
  measurable_pi_iff.mpr fun k ↦ by
    change Measurable ((Function.uncurry (gluePath s)) ∘
      fun p : CanonicalWienerSpace κ × CanonicalWienerSpace κ ↦ (p.1 k, p.2 k))
    exact (measurable_uncurry_gluePath s).comp
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))

private lemma measurePreserving_gluePathVec {κ : Type*} [Fintype κ] (s : ℝ≥0) :
    MeasurePreserving (Function.uncurry (gluePathVec (κ := κ) s))
      ((canonicalProductWienerMeasure κ).prod (canonicalProductWienerMeasure κ))
      (canonicalProductWienerMeasure κ) := by
  refine ⟨measurable_gluePathVec s, ?_⟩
  rw [canonicalProductWienerMeasure_def]
  refine (Measure.pi_eq fun E hE ↦ ?_).symm
  let F : κ → Set (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) :=
    fun k ↦ (Function.uncurry (gluePath s)) ⁻¹' E k
  have hF : ∀ k, MeasurableSet (F k) :=
    fun k ↦ (hE k).preimage (measurable_uncurry_gluePath s)
  have hpre : (Function.uncurry (gluePathVec (κ := κ) s)) ⁻¹' (Set.univ.pi E) =
      {p : CanonicalWienerSpace κ × CanonicalWienerSpace κ | ∀ k, (p.1 k, p.2 k) ∈ F k} := by
    ext ⟨ω₁, ω₂⟩; simp [gluePathVec, F]
  have hset_F : MeasurableSet
      {p : CanonicalWienerSpace κ × CanonicalWienerSpace κ | ∀ k, (p.1 k, p.2 k) ∈ F k} := by
    have heq : {p : CanonicalWienerSpace κ × CanonicalWienerSpace κ | ∀ k, (p.1 k, p.2 k) ∈ F k} =
        (fun p : CanonicalWienerSpace κ × CanonicalWienerSpace κ ↦ fun k ↦ (p.1 k, p.2 k)) ⁻¹'
          (Set.univ.pi F) := by
      ext; simp
    rw [heq]
    exact (MeasurableSet.univ_pi hF).preimage
      (measurable_pi_iff.mpr fun k ↦ ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  rw [Measure.map_apply (measurable_gluePathVec s) (MeasurableSet.univ_pi hE), hpre,
    Measure.prod_apply hset_F]
  have hind_rew : (fun p : CanonicalWienerSpace κ × CanonicalWienerSpace κ ↦
      ({q : CanonicalWienerSpace κ × CanonicalWienerSpace κ |
        ∀ k, (q.1 k, q.2 k) ∈ F k}).indicator (fun _ ↦ (1 : ℝ≥0∞)) p) =
      fun p ↦ ∏ k : κ, (F k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 k, p.2 k) := by
    ext ⟨ω₁, ω₂⟩
    by_cases h : ∀ k, (ω₁ k, ω₂ k) ∈ F k
    · simp [h]
    · rw [Set.indicator_of_notMem h]
      obtain ⟨k₀, hk₀⟩ := not_forall.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])).symm
  have hrew2 : ∀ ω₁ : CanonicalWienerSpace κ,
      (Measure.pi fun _ : κ ↦ canonicalWienerMeasure)
        (Prod.mk ω₁ ⁻¹'
          {q : CanonicalWienerSpace κ × CanonicalWienerSpace κ | ∀ k, (q.1 k, q.2 k) ∈ F k}) =
      ∏ k : κ, ∫⁻ y : C(ℝ≥0, ℝ), (F k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω₁ k, y)
        ∂canonicalWienerMeasure := by
    intro ω₁
    rw [← lintegral_indicator_one (hset_F.preimage measurable_prodMk_left)]
    have hpt : ((Prod.mk ω₁ ⁻¹'
        {q : CanonicalWienerSpace κ × CanonicalWienerSpace κ |
          ∀ k, (q.1 k, q.2 k) ∈ F k}).indicator (1 : CanonicalWienerSpace κ → ℝ≥0∞)) =
        fun ω₂ ↦ ∏ k : κ, (F k).indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω₁ k, ω₂ k) := by
      ext ω₂
      exact congrFun hind_rew (ω₁, ω₂)
    rw [hpt]
    exact TauCeti.lintegral_fintype_prod_eq_prod (fun _ : κ ↦ canonicalWienerMeasure)
      fun k ↦ measurable_const.indicator ((hF k).preimage measurable_prodMk_left)
  simp_rw [hrew2]
  rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : κ ↦ canonicalWienerMeasure)
    fun k ↦ Measurable.lintegral_prod_right' (measurable_const.indicator (hF k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← lintegral_prod _ (measurable_const.indicator (hF k)).aemeasurable,
    lintegral_indicator_const (hF k) 1, one_mul]
  dsimp only [F]
  rw [Function.uncurry_def, ← Measure.map_apply (measurable_uncurry_gluePath s) (hE k)]
  exact congrArg (fun μ : Measure C(ℝ≥0, ℝ) ↦ μ (E k)) (map_gluePath_canonicalWienerMeasure s)

private lemma kineticLangevinPath_cocycle (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) (s r : ℝ≥0)
    (ω₁ ω₂ : CanonicalWienerSpace (Fin d ⊕ Fin d)) :
    kineticLangevinPath d α γ z (gluePathVec s ω₁ ω₂) (r + s) =
      kineticLangevinPath d α γ (kineticLangevinPath d α γ z ω₁ s) ω₂ r := by
  have hsum_rs : ((r + s : ℝ≥0) : ℝ) = (s : ℝ) + (r : ℝ) := by push_cast; ring
  have hglue0 : ∀ k, gluePath s (ω₁ k) (ω₂ k) 0 = ω₁ k 0 :=
    fun k ↦ gluePath_apply_of_le (zero_le : 0 ≤ s) (ω₁ k) (ω₂ k)
  have hglue_rs : ∀ k, gluePath s (ω₁ k) (ω₂ k) (r + s) - gluePath s (ω₁ k) (ω₂ k) 0 =
      (ω₁ k s - ω₁ k 0) + (ω₂ k r - ω₂ k 0) := fun k ↦ by
    rw [gluePath_apply_of_ge (le_add_self : s ≤ r + s), hglue0 k, add_tsub_cancel_right]
    ring
  have hnoise_k : ∀ k : Fin d ⊕ Fin d,
      (WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i (r + s) (gluePathVec s ω₁ ω₂)) =
        (kineticTransitionMatrix d α γ r).toEuclideanLin
          (WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i s ω₁) +
          WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i r ω₂ := by
    intro k
    ext i
    simp only [kineticNoiseCoord, gluePathVec, PiLp.add_apply, Matrix.toLpLin_apply]
    rw [hglue_rs k, hglue0 k]
    let integrand : ℝ → ℝ := fun u ↦
      ((kineticTransitionMatrix d α γ ((r + s : ℝ≥0) - u) * quadDriftMatrix d α γ).mulVec
        (quadDiffCol d γ k).ofLp) i * (gluePath s (ω₁ k) (ω₂ k) u.toNNReal - ω₁ k 0)
    have hint_cont : Continuous integrand :=
      (continuous_kineticDriftCol_sub d α γ k i (r + s : ℝ≥0)).mul
        (((gluePath s (ω₁ k) (ω₂ k)).continuous.comp continuous_real_toNNReal).sub
          continuous_const)
    have hadj : (∫ u in (0 : ℝ)..((r + s : ℝ≥0) : ℝ), integrand u) =
        (∫ u in (0 : ℝ)..(s : ℝ), integrand u) +
          ∫ u in (s : ℝ)..((r + s : ℝ≥0) : ℝ), integrand u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_cont.intervalIntegrable 0 s)
        (hint_cont.intervalIntegrable s (r + s : ℝ≥0))).symm
    have hI1 : (∫ u in (0 : ℝ)..(s : ℝ), integrand u) =
        ∑ j : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ r i j *
          ∫ u in (0 : ℝ)..(s : ℝ),
            ((kineticTransitionMatrix d α γ ((s : ℝ) - u) * quadDriftMatrix d α γ).mulVec
              (quadDiffCol d γ k).ofLp) j * (ω₁ k u.toNNReal - ω₁ k 0) := by
      have hint_j : ∀ j : Fin d ⊕ Fin d, IntervalIntegrable (fun u : ℝ ↦
          kineticTransitionMatrix d α γ r i j *
            (((kineticTransitionMatrix d α γ ((s : ℝ) - u) * quadDriftMatrix d α γ).mulVec
              (quadDiffCol d γ k).ofLp) j * (ω₁ k u.toNNReal - ω₁ k 0))) volume 0 (s : ℝ) :=
        fun j ↦ (continuous_const.mul ((continuous_kineticDriftCol_sub d α γ k j s).mul
          (((ω₁ k).continuous.comp continuous_real_toNNReal).sub
            continuous_const))).intervalIntegrable 0 (s : ℝ)
      simp_rw [← intervalIntegral.integral_const_mul]
      rw [← intervalIntegral.integral_finsetSum fun j _ ↦ hint_j j]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (NNReal.coe_nonneg s)] at hu
      have hu_nn : u.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.mpr hu.2
      have hglue_u : gluePath s (ω₁ k) (ω₂ k) u.toNNReal = ω₁ k u.toNNReal :=
        gluePath_apply_of_le hu_nn (ω₁ k) (ω₂ k)
      have hmat_u : kineticTransitionMatrix d α γ ((r + s : ℝ≥0) - u) =
          kineticTransitionMatrix d α γ r * kineticTransitionMatrix d α γ ((s : ℝ) - u) := by
        rw [show ((r + s : ℝ≥0) : ℝ) - u = (r : ℝ) + ((s : ℝ) - u) by push_cast; ring,
          kineticTransitionMatrix_add]
      let wj : Fin d ⊕ Fin d → ℝ := fun j ↦
        ((kineticTransitionMatrix d α γ ((s : ℝ) - u) * quadDriftMatrix d α γ).mulVec
          (quadDiffCol d γ k).ofLp) j
      dsimp only [integrand]
      rw [hglue_u, hmat_u, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      change ((kineticTransitionMatrix d α γ r).mulVec wj) i * (ω₁ k u.toNNReal - ω₁ k 0) =
        ∑ j : Fin d ⊕ Fin d,
          kineticTransitionMatrix d α γ r i j * (wj j * (ω₁ k u.toNNReal - ω₁ k 0))
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hI2 : (∫ u in (s : ℝ)..((r + s : ℝ≥0) : ℝ), integrand u) =
        (ω₁ k s - ω₁ k 0) * (((kineticTransitionMatrix d α γ r).mulVec
          (quadDiffCol d γ k).ofLp) i - (quadDiffCol d γ k).ofLp i) +
          ∫ v in (0 : ℝ)..(r : ℝ),
            ((kineticTransitionMatrix d α γ ((r : ℝ) - v) * quadDriftMatrix d α γ).mulVec
              (quadDiffCol d γ k).ofLp) i * (ω₂ k v.toNNReal - ω₂ k 0) := by
      have hsub : (∫ u in (s : ℝ)..((r + s : ℝ≥0) : ℝ), integrand u) =
          ∫ v in (0 : ℝ)..(r : ℝ), integrand (v + s) := by
        have hc := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := (r : ℝ))
          integrand (s : ℝ)
        rw [zero_add, add_comm (r : ℝ) (s : ℝ), ← hsum_rs] at hc
        exact hc.symm
      rw [hsub]
      have hrew_v : ∀ v ∈ Set.Icc (0 : ℝ) (r : ℝ), integrand (v + s) =
          (ω₁ k s - ω₁ k 0) * ((kineticTransitionMatrix d α γ ((r : ℝ) - v) *
            quadDriftMatrix d α γ).mulVec (quadDiffCol d γ k).ofLp) i +
          ((kineticTransitionMatrix d α γ ((r : ℝ) - v) * quadDriftMatrix d α γ).mulVec
            (quadDiffCol d γ k).ofLp) i * (ω₂ k v.toNNReal - ω₂ k 0) := by
        intro v hv
        have hv_nn : 0 ≤ v := hv.1
        have hvs_ge : s ≤ (v + s).toNNReal := by
          rw [Real.le_toNNReal_iff_coe_le (by linarith [NNReal.coe_nonneg s])]
          linarith
        have htsub : (v + s).toNNReal - s = v.toNNReal := by
          ext
          rw [NNReal.coe_sub hvs_ge, Real.coe_toNNReal _ (by linarith [NNReal.coe_nonneg s]),
            Real.coe_toNNReal _ hv_nn]
          ring
        have hglue_v : gluePath s (ω₁ k) (ω₂ k) (v + s).toNNReal =
            ω₁ k s + (ω₂ k v.toNNReal - ω₂ k 0) := by
          rw [gluePath_apply_of_ge hvs_ge, htsub]
        have hexp_v : ((r + s : ℝ≥0) : ℝ) - (v + s) = (r : ℝ) - v := by push_cast; ring
        simp only [integrand, hglue_v, hexp_v]
        ring
      let fA : ℝ → ℝ := fun v ↦
        ((kineticTransitionMatrix d α γ ((r : ℝ) - v) * quadDriftMatrix d α γ).mulVec
          (quadDiffCol d γ k).ofLp) i
      have hfA_cont : Continuous fA := continuous_kineticDriftCol_sub d α γ k i r
      have hcA : Continuous (fun v : ℝ ↦ (ω₁ k s - ω₁ k 0) * fA v) :=
        continuous_const.mul hfA_cont
      have hcB : Continuous (fun v : ℝ ↦ fA v * (ω₂ k v.toNNReal - ω₂ k 0)) :=
        hfA_cont.mul (((ω₂ k).continuous.comp continuous_real_toNNReal).sub continuous_const)
      have hcongr_v : (∫ v in (0 : ℝ)..(r : ℝ), integrand (v + s)) =
          ∫ v in (0 : ℝ)..(r : ℝ),
            ((ω₁ k s - ω₁ k 0) * fA v + fA v * (ω₂ k v.toNNReal - ω₂ k 0)) :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [Set.uIcc_of_le (NNReal.coe_nonneg r)] at hv
          exact hrew_v v hv
      rw [hcongr_v,
        intervalIntegral.integral_add (hcA.intervalIntegrable 0 r) (hcB.intervalIntegrable 0 r),
        intervalIntegral.integral_const_mul]
      congr 1; congr 1
      have hderiv : ∀ v : ℝ, HasDerivAt (fun u : ℝ ↦ -((kineticTransitionMatrix d α γ
          ((r : ℝ) - u)).mulVec (quadDiffCol d γ k).ofLp) i) (fA v) v := by
        intro v
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
        have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d ⊕ Fin d)))
          (A := fun a (u : ℝ) ↦
            -(kineticTransitionMatrix d α γ ((r : ℝ) - u) i a * (quadDiffCol d γ k).ofLp a))
          (A' := fun a ↦
            ((kineticTransitionMatrix d α γ ((r : ℝ) - v) * quadDriftMatrix d α γ) i a) *
              (quadDiffCol d γ k).ofLp a)
          (x := v) fun a _ ↦ by
            have hlin : HasDerivAt (fun u : ℝ ↦ (r : ℝ) - u) (0 - 1) v :=
              (hasDerivAt_const v (r : ℝ)).sub (hasDerivAt_id v)
            have hd_entry : HasDerivAt
                (fun u : ℝ ↦ kineticTransitionMatrix d α γ ((r : ℝ) - u) i a)
                (((kineticTransitionMatrix d α γ ((r : ℝ) - v) * quadDriftMatrix d α γ) i a) *
                  (0 - 1)) v :=
              (hasDerivAt_kineticTransitionMatrix_right_apply d α γ ((r : ℝ) - v) i a).comp v hlin
            exact (hd_entry.mul_const ((quadDiffCol d γ k).ofLp a)).neg.congr_deriv (by ring)
        exact hsum
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v _ ↦ hderiv v) (hfA_cont.intervalIntegrable 0 r)
      have hftc' : ∫ v in (0 : ℝ)..(r : ℝ), fA v =
          -(quadDiffCol d γ k).ofLp i +
            ((kineticTransitionMatrix d α γ r).mulVec (quadDiffCol d γ k).ofLp) i := by
        simpa [sub_zero, kineticTransitionMatrix_zero, Matrix.one_mulVec] using hftc
      linarith
    change (ω₁ k s - ω₁ k 0 + (ω₂ k r - ω₂ k 0)) * (quadDiffCol d γ k).ofLp i +
        ∫ u in (0 : ℝ)..((r + s : ℝ≥0) : ℝ), integrand u =
      ((kineticTransitionMatrix d α γ r).mulVec fun j ↦
        (ω₁ k s - ω₁ k 0) * (quadDiffCol d γ k).ofLp j +
          ∫ u in (0 : ℝ)..(s : ℝ),
            ((kineticTransitionMatrix d α γ ((s : ℝ) - u) * quadDriftMatrix d α γ).mulVec
              (quadDiffCol d γ k).ofLp) j * (ω₁ k u.toNNReal - ω₁ k 0)) i +
        ((ω₂ k r - ω₂ k 0) * (quadDiffCol d γ k).ofLp i +
          ∫ v in (0 : ℝ)..(r : ℝ),
            ((kineticTransitionMatrix d α γ ((r : ℝ) - v) * quadDriftMatrix d α γ).mulVec
              (quadDiffCol d γ k).ofLp) i * (ω₂ k v.toNNReal - ω₂ k 0))
    rw [hadj, hI1, hI2]
    have hmv_split : ((kineticTransitionMatrix d α γ r).mulVec fun j ↦
        (ω₁ k s - ω₁ k 0) * (quadDiffCol d γ k).ofLp j +
          ∫ u in (0 : ℝ)..(s : ℝ),
            ((kineticTransitionMatrix d α γ ((s : ℝ) - u) * quadDriftMatrix d α γ).mulVec
              (quadDiffCol d γ k).ofLp) j * (ω₁ k u.toNNReal - ω₁ k 0)) i =
        (ω₁ k s - ω₁ k 0) * ((kineticTransitionMatrix d α γ r).mulVec (quadDiffCol d γ k).ofLp) i +
          ∑ j : Fin d ⊕ Fin d, kineticTransitionMatrix d α γ r i j *
            ∫ u in (0 : ℝ)..(s : ℝ),
              ((kineticTransitionMatrix d α γ ((s : ℝ) - u) * quadDriftMatrix d α γ).mulVec
                (quadDiffCol d γ k).ofLp) j * (ω₁ k u.toNNReal - ω₁ k 0) := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmv_split]
    ring
  calc kineticLangevinPath d α γ z (gluePathVec s ω₁ ω₂) (r + s)
      = (kineticTransitionMatrix d α γ (r + s)).toEuclideanLin z +
          ∑ k : Fin d ⊕ Fin d,
            WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i (r + s) (gluePathVec s ω₁ ω₂) := rfl
    _ = (kineticTransitionMatrix d α γ r).toEuclideanLin
          ((kineticTransitionMatrix d α γ s).toEuclideanLin z) +
          ∑ k : Fin d ⊕ Fin d, ((kineticTransitionMatrix d α γ r).toEuclideanLin
            (WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i s ω₁) +
            WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i r ω₂) := by
          congr 1
          · ext i
            simp only [kineticTransitionMatrix_add, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
          · exact Finset.sum_congr rfl fun k _ ↦ hnoise_k k
    _ = (kineticTransitionMatrix d α γ r).toEuclideanLin
          (kineticLangevinPath d α γ z ω₁ s) +
          ∑ k : Fin d ⊕ Fin d, WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i r ω₂ := by
          change _ = (kineticTransitionMatrix d α γ r).toEuclideanLin
            ((kineticTransitionMatrix d α γ s).toEuclideanLin z +
              ∑ k : Fin d ⊕ Fin d, WithLp.toLp 2 fun i ↦ kineticNoiseCoord d α γ k i s ω₁) + _
          rw [Finset.sum_add_distrib, map_add, map_sum]
          abel
    _ = kineticLangevinPath d α γ (kineticLangevinPath d α γ z ω₁ s) ω₂ r := rfl

private lemma pathStop_kineticLangevinPath_gluePathVec (d : ℕ) (α γ : ℝ) (z : PhaseSpace d)
    (s : ℝ≥0) (ω₁ ω₂ : CanonicalWienerSpace (Fin d ⊕ Fin d)) :
    pathStop s (kineticLangevinPath d α γ z (gluePathVec s ω₁ ω₂)) =
      pathStop s (kineticLangevinPath d α γ z ω₁) := by
  ext r : 1
  ext i
  have hrs : min r s ≤ s := min_le_right r s
  have h0 : ∀ k, gluePath s (ω₁ k) (ω₂ k) 0 = ω₁ k 0 :=
    fun k ↦ gluePath_apply_of_le (zero_le : 0 ≤ s) (ω₁ k) (ω₂ k)
  have hmin : ∀ k, gluePath s (ω₁ k) (ω₂ k) (min r s) = ω₁ k (min r s) :=
    fun k ↦ gluePath_apply_of_le hrs (ω₁ k) (ω₂ k)
  simp only [pathStop_apply, kineticLangevinPath, ContinuousMap.coe_mk, kineticNoiseCoord,
    gluePathVec, h0, hmin, WithLp.ofLp_add, WithLp.ofLp_sum, Finset.sum_apply, Pi.add_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le (NNReal.coe_nonneg (min r s))] at hu
  have hu_le : u.toNNReal ≤ s := (Real.toNNReal_le_iff_le_coe.mpr hu.2).trans hrs
  rw [gluePath_apply_of_le hu_le]

/-- `kineticLangevinPathLaw d α γ` is a continuous-path Markov law family on `PhaseSpace d`. -/
theorem isMarkovPathLawFamily_kineticLangevinPathLaw (d : ℕ) (α γ : ℝ) :
    IsMarkovPathLawFamily (kineticLangevinPathLaw d α γ) := by
  refine IsMarkovPathLawFamily.mk (fun z ↦ inferInstance) (fun z ↦ ?_)
    (measurable_kineticLangevinPathLaw d α γ) (fun s z G H M₁ M₂ hG hH hG_bdd hH_bdd ↦ ?_)
  · have hmeas : MeasurableSet {η : C(ℝ≥0, PhaseSpace d) | η 0 = z} :=
      measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const
    rw [kineticLangevinPathLaw_apply,
      ae_map_iff (measurable_kineticLangevinPath d α γ z).aemeasurable hmeas]
    exact .of_forall fun ω ↦ kineticLangevinPath_zero d α γ z ω
  · let κ : Kernel (PhaseSpace d) C(ℝ≥0, PhaseSpace d) :=
      ⟨kineticLangevinPathLaw d α γ, measurable_kineticLangevinPathLaw d α γ⟩
    have : IsMarkovKernel κ := ⟨fun y ↦ by dsimp [κ]; infer_instance⟩
    have hL_meas : Measurable (fun η : C(ℝ≥0, PhaseSpace d) ↦
        G (pathStop s η) * H (pathShift s η)) :=
      (hG.comp (measurable_pathStop s)).mul (hH.comp (measurable_pathShift s))
    have hF_meas : Measurable (fun ω : CanonicalWienerSpace (Fin d ⊕ Fin d) ↦
        G (pathStop s (kineticLangevinPath d α γ z ω)) *
          H (pathShift s (kineticLangevinPath d α γ z ω))) :=
      hL_meas.comp (measurable_kineticLangevinPath d α γ z)
    have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hG_bdd (ContinuousMap.const ℝ≥0 0))
    have hF_int : Integrable (fun ω : CanonicalWienerSpace (Fin d ⊕ Fin d) ↦
        G (pathStop s (kineticLangevinPath d α γ z ω)) *
          H (pathShift s (kineticLangevinPath d α γ z ω)))
        (canonicalProductWienerMeasure (Fin d ⊕ Fin d)) :=
      Integrable.mono' (integrable_const (M₁ * M₂)) hF_meas.aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hG_bdd _) (hH_bdd _) (abs_nonneg _) hM₁)
    have hR_meas : Measurable (fun η : C(ℝ≥0, PhaseSpace d) ↦
        G (pathStop s η) * ∫ η', H η' ∂kineticLangevinPathLaw d α γ (η s)) :=
      (hG.comp (measurable_pathStop s)).mul
        ((hH.stronglyMeasurable.integral_kernel (κ := κ)).measurable.comp
          (ContinuousMap.measurable_eval s))
    rw [kineticLangevinPathLaw_apply,
      integral_map (measurable_kineticLangevinPath d α γ z).aemeasurable
        hL_meas.aestronglyMeasurable,
      integral_map (measurable_kineticLangevinPath d α γ z).aemeasurable
        hR_meas.aestronglyMeasurable]
    have hcomp_glue : (∫ ω, G (pathStop s (kineticLangevinPath d α γ z ω)) *
          H (pathShift s (kineticLangevinPath d α γ z ω))
          ∂canonicalProductWienerMeasure (Fin d ⊕ Fin d)) =
        ∫ ω₁, ∫ ω₂, G (pathStop s (kineticLangevinPath d α γ z (gluePathVec s ω₁ ω₂))) *
          H (pathShift s (kineticLangevinPath d α γ z (gluePathVec s ω₁ ω₂)))
          ∂canonicalProductWienerMeasure (Fin d ⊕ Fin d)
          ∂canonicalProductWienerMeasure (Fin d ⊕ Fin d) := by
      have hmp := measurePreserving_gluePathVec (κ := Fin d ⊕ Fin d) s
      let f_prod : CanonicalWienerSpace (Fin d ⊕ Fin d) → ℝ := fun ω ↦
        G (pathStop s (kineticLangevinPath d α γ z ω)) *
          H (pathShift s (kineticLangevinPath d α γ z ω))
      have hf_glue_int : Integrable (f_prod ∘ Function.uncurry (gluePathVec s))
          ((canonicalProductWienerMeasure (Fin d ⊕ Fin d)).prod
            (canonicalProductWienerMeasure (Fin d ⊕ Fin d))) := by
        rw [← integrable_map_measure hF_meas.aestronglyMeasurable hmp.measurable.aemeasurable,
          hmp.map_eq]
        exact hF_int
      calc ∫ ω, f_prod ω ∂canonicalProductWienerMeasure (Fin d ⊕ Fin d)
          = ∫ ω, f_prod ω ∂((canonicalProductWienerMeasure (Fin d ⊕ Fin d)).prod
              (canonicalProductWienerMeasure (Fin d ⊕ Fin d))).map
              (Function.uncurry (gluePathVec s)) :=
            congrArg (fun μ ↦ ∫ ω, f_prod ω ∂μ) hmp.map_eq.symm
        _ = ∫ p, f_prod (Function.uncurry (gluePathVec s) p)
              ∂((canonicalProductWienerMeasure (Fin d ⊕ Fin d)).prod
                (canonicalProductWienerMeasure (Fin d ⊕ Fin d))) :=
            integral_map hmp.measurable.aemeasurable hF_meas.aestronglyMeasurable
        _ = _ := integral_prod (f_prod ∘ Function.uncurry (gluePathVec s)) hf_glue_int
    rw [hcomp_glue]
    refine integral_congr_ae (.of_forall fun ω₁ ↦ ?_)
    dsimp only
    have hrew_ω₂ : (fun ω₂ ↦ G (pathStop s (kineticLangevinPath d α γ z (gluePathVec s ω₁ ω₂))) *
          H (pathShift s (kineticLangevinPath d α γ z (gluePathVec s ω₁ ω₂)))) =
        fun ω₂ ↦ G (pathStop s (kineticLangevinPath d α γ z ω₁)) *
          H (kineticLangevinPath d α γ (kineticLangevinPath d α γ z ω₁ s) ω₂) := by
      ext ω₂
      rw [pathStop_kineticLangevinPath_gluePathVec]
      congr 2; ext r : 1
      exact kineticLangevinPath_cocycle d α γ z s r ω₁ ω₂
    rw [hrew_ω₂, integral_const_mul, kineticLangevinPathLaw_apply,
      integral_map (measurable_kineticLangevinPath d α γ _).aemeasurable
        hH.aestronglyMeasurable]

/-- Under `kineticLangevinPathLaw d α γ z`, almost every sample path starts at `z` and satisfies
the integral relation between position and velocity at all times. -/
theorem ae_eval_zero_and_posPart_eq_kineticLangevinPathLaw (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) :
    ∀ᵐ η ∂(kineticLangevinPathLaw d α γ z),
      η 0 = z ∧ ∀ (t : ℝ≥0) (i : Fin d),
        (posPart (η t)).ofLp i =
          (posPart (η 0)).ofLp i + ∫ s in (0 : ℝ)..t, (velPart (η s.toNNReal)).ofLp i := by
  let S : Set C(ℝ≥0, PhaseSpace d) :=
    {η | η 0 = z} ∩ ⋂ (q : ℚ) (i : Fin d),
      {η | (posPart (η (q : ℝ).toNNReal)).ofLp i =
        (posPart (η 0)).ofLp i +
          ∫ s in (0 : ℝ)..((q : ℝ).toNNReal : ℝ), (velPart (η s.toNNReal)).ofLp i}
  have hS_meas : MeasurableSet S := by
    refine MeasurableSet.inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)
      (MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun i ↦ ?_)
    let r0 : ℝ≥0 := (q : ℝ).toNNReal
    have hL : Measurable (fun η : C(ℝ≥0, PhaseSpace d) ↦ (posPart (η r0)).ofLp i) := by
      change Measurable (fun η : C(ℝ≥0, PhaseSpace d) ↦ (η r0).ofLp (Sum.inl i))
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inl i)).measurable).comp
        (ContinuousMap.measurable_eval r0)
    have hR1 : Measurable (fun η : C(ℝ≥0, PhaseSpace d) ↦ (posPart (η 0)).ofLp i) := by
      change Measurable (fun η : C(ℝ≥0, PhaseSpace d) ↦ (η 0).ofLp (Sum.inl i))
      exact ((PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inl i)).measurable).comp
        (ContinuousMap.measurable_eval 0)
    let Hq : C(ℝ≥0, PhaseSpace d) → ℝ → ℝ :=
      fun η s ↦ (velPart (η s.toNNReal)).ofLp i
    have hHq_meas : Measurable (Function.uncurry Hq) := by
      have heval_i : Measurable (fun p : C(ℝ≥0, PhaseSpace d) × ℝ≥0 ↦
          (p.1 p.2).ofLp (Sum.inr i)) :=
        ((PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inr i)).comp
          (continuous_eval : Continuous fun p : C(ℝ≥0, PhaseSpace d) × ℝ≥0 ↦ p.1 p.2)).measurable
      exact heval_i.comp (measurable_fst.prodMk (continuous_real_toNNReal.measurable.comp
        measurable_snd))
    have hR2 : Measurable (fun η : C(ℝ≥0, PhaseSpace d) ↦
        ∫ s in (0 : ℝ)..(r0 : ℝ), Hq η s) :=
      measurable_intervalIntegral_zero measurable_const (fun _ ↦ NNReal.coe_nonneg r0) hHq_meas
    exact measurableSet_eq_fun hL (hR1.add hR2)
  have hae_S : ∀ᵐ η ∂(kineticLangevinPathLaw d α γ z), η ∈ S := by
    rw [kineticLangevinPathLaw_apply]
    exact (ae_map_iff (measurable_kineticLangevinPath d α γ z).aemeasurable hS_meas).mpr
      (.of_forall fun ω ↦ ⟨kineticLangevinPath_zero d α γ z ω,
        Set.mem_iInter.mpr fun q ↦ Set.mem_iInter.mpr fun i ↦
          posPart_kineticLangevinPath_eq_add_integral d α γ z ω (q : ℝ).toNNReal i⟩)
  filter_upwards [hae_S] with η ⟨h0, hq_mem⟩
  refine ⟨h0, fun t i ↦ ?_⟩
  let f₁ : ℝ → ℝ := fun r ↦ (posPart (η r.toNNReal)).ofLp i
  let f₂ : ℝ → ℝ := fun r ↦ (posPart (η 0)).ofLp i +
    ∫ s in (0 : ℝ)..(r.toNNReal : ℝ), (velPart (η s.toNNReal)).ofLp i
  have hf₁ : Continuous f₁ := by
    change Continuous (fun r : ℝ ↦ (η r.toNNReal).ofLp (Sum.inl i))
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inl i)).comp
      (η.continuous.comp continuous_real_toNNReal)
  have hvel : Continuous (fun s : ℝ ↦ (velPart (η s.toNNReal)).ofLp i) := by
    change Continuous (fun s : ℝ ↦ (η s.toNNReal).ofLp (Sum.inr i))
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ⊕ Fin d ↦ ℝ) (Sum.inr i)).comp
      (η.continuous.comp continuous_real_toNNReal)
  have hprim : Continuous (fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, (velPart (η s.toNNReal)).ofLp i) :=
    continuous_iff_continuousAt.mpr fun r ↦
      (intervalIntegral.integral_hasDerivAt_right (hvel.intervalIntegrable 0 r)
        (hvel.stronglyMeasurableAtFilter volume (𝓝 r)) hvel.continuousAt).continuousAt
  have hf₂ : Continuous f₂ :=
    continuous_const.add (hprim.comp (NNReal.continuous_coe.comp continuous_real_toNNReal))
  have heq_rat : f₁ ∘ (Rat.cast : ℚ → ℝ) = f₂ ∘ (Rat.cast : ℚ → ℝ) := by
    ext q
    exact Set.mem_iInter.mp (Set.mem_iInter.mp hq_mem q) i
  have heq_all := (Rat.denseRange_cast : DenseRange (Rat.cast : ℚ → ℝ)).equalizer hf₁ hf₂ heq_rat
  have ht := congrFun heq_all (t : ℝ)
  simpa only [f₁, f₂, Real.toNNReal_coe] using ht

/-- For every fixed $t \ge 0$, `kineticLangevinPath d α γ z · t` agrees almost surely with
`kineticLangevinSol d α γ z t`. -/
theorem kineticLangevinPath_ae_eq_sol (d : ℕ) (α γ : ℝ) (z : PhaseSpace d) (t : ℝ≥0) :
    (fun ω ↦ kineticLangevinPath d α γ z ω t) =ᵐ[canonicalProductWienerMeasure (Fin d ⊕ Fin d)]
      kineticLangevinSol d α γ z t := by
  let Ω := CanonicalWienerSpace (Fin d ⊕ Fin d)
  let ℱ := canonicalWienerFiltration (Fin d ⊕ Fin d)
  let W := canonicalWienerCoord (κ := Fin d ⊕ Fin d)
  let P := canonicalProductWienerMeasure (Fin d ⊕ Fin d)
  have hW : ∀ k, IsFilteredPreBrownianReal ℱ (W k) P :=
    fun k ↦ (isFilteredIndepPreBrownian_canonicalWienerCoord
      (Fin d ⊕ Fin d)).coord_isFilteredPreBrownianReal k
  have hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ W k s ω) :=
    fun k ↦ .of_forall fun ω ↦ continuous_canonicalWienerCoord k ω
  have hduhamel := autonomousLinearAdditiveSDE_ae_eq_duhamel hW hW_cont
    (quadDriftMatrix d α γ) (quadDiffCol d γ) z (kineticLangevinSol d α γ z)
    (isLinearItoSDESolution_kineticLangevinSol d α γ z) t
  have hae_coord : ∀ (k i : Fin d ⊕ Fin d),
      (fun ω : Ω ↦ kineticNoiseCoord d α γ k i t ω) =ᵐ[P]
        (hW k).itoIntegral
          (fun (s : ℝ≥0) (_ : Ω) ↦
            ((NormedSpace.exp (((t : ℝ) - s) • quadDriftMatrix d α γ)).mulVec
              (quadDiffCol d γ k).ofLp) i) t := by
    intro k i
    let H1 : ℝ≥0 → Ω → ℝ := 1
    have h1_bi : BrownianIntegrable ℱ P H1 :=
      brownianIntegrable_det_continuous (g := fun _ ↦ 1) continuous_const
    let w : ℝ → ℝ := fun s ↦
      ((kineticTransitionMatrix d α γ ((t : ℝ) - s) * quadDriftMatrix d α γ).mulVec
        (quadDiffCol d γ k).ofLp) i
    have hw_cont : Continuous w := continuous_kineticDriftCol_sub d α γ k i t
    have hw_meas : AEStronglyMeasurable (fun s : ℝ≥0 ↦ w s) (nnvolume.restrict (Set.Ioc 0 t)) :=
      (hw_cont.comp NNReal.continuous_coe).aestronglyMeasurable
    have hw_bdd : ∃ C, ∀ s ∈ Set.Ioc 0 t, |w s| ≤ C := by
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hw_cont.continuousOn : ContinuousOn w (Set.Icc 0 t))
      exact ⟨C, fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩⟩
    have hfub_raw := (hW k).weighted_stochastic_fubini_Ioc_ae_eq (hW_cont k) h1_bi
      (zero_le : 0 ≤ t) hw_meas hw_bdd
    have hone_ae := ((hW k).itoIntegral_one_indist (hW_cont k)).ae_eq
    have hLHS : (fun ω : Ω ↦ ∫ s in (0 : ℝ)..t, w s * (ω k s.toNNReal - ω k 0)) =ᵐ[P]
        fun ω : Ω ↦ ∫ s in Set.Ioc 0 t,
          w s * ((hW k).itoIntegral H1 s ω - (hW k).itoIntegral H1 0 ω) ∂nnvolume := by
      filter_upwards [hone_ae] with ω hω
      have hω_eq : ∀ s : ℝ≥0, (hW k).itoIntegral H1 s ω = ω k s := fun s ↦ congrFun hω s
      simp_rw [hω_eq]
      have hconv := integral_Ioc_nnvolume_eq_intervalIntegral (zero_le : 0 ≤ t)
        (fun s : ℝ ↦ w s * (ω k s.toNNReal - ω k 0))
      simpa only [Real.toNNReal_coe, NNReal.coe_zero] using hconv.symm
    let g_ker : ℝ → ℝ := fun u ↦
      ((kineticTransitionMatrix d α γ ((t : ℝ) - u)).mulVec (quadDiffCol d γ k).ofLp) i
    have hg_ker_cont : Continuous g_ker := by
      simp only [g_ker, Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun a _ ↦
        ((continuous_kineticTransitionMatrix_apply d α γ i a).comp
          (continuous_const.sub continuous_id)).mul continuous_const
    let K_base : ℝ≥0 → Ω → ℝ := fun u _ ↦ g_ker u - (quadDiffCol d γ k).ofLp i
    have hK_base_bi : BrownianIntegrable ℱ P K_base :=
      brownianIntegrable_det_continuous (hg_ker_cont.sub continuous_const)
    let K_clip : ℝ≥0 → Ω → ℝ := fun u ω ↦ if u ≤ t then K_base u ω else 0
    have hK_clip_bi : BrownianIntegrable ℱ P K_clip := hK_base_bi.ite_le_const t
    let F_fub : ℝ≥0 → Ω → ℝ := fun u ω ↦
      (if u ∈ Set.Ioc 0 t then ∫ s in Set.Ioc u t, w s ∂nnvolume else 0) * H1 u ω
    have hF_fub_eq : F_fub = fun u _ ↦
        (Set.Ioc 0 t).indicator (fun v : ℝ≥0 ↦ g_ker v - (quadDiffCol d γ k).ofLp i) u := by
      ext u ω
      by_cases hu : u ∈ Set.Ioc 0 t
      · have hint_eq : ∫ s in Set.Ioc u t, w s ∂nnvolume =
            g_ker u - (quadDiffCol d γ k).ofLp i := by
          rw [integral_Ioc_nnvolume_eq_intervalIntegral hu.2 w]
          have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -g_ker r) (w s) s := by
            intro s
            simp only [g_ker, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
            exact HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin d ⊕ Fin d)))
              (A := fun a (r : ℝ) ↦
                -(kineticTransitionMatrix d α γ ((t : ℝ) - r) i a * (quadDiffCol d γ k).ofLp a))
              (A' := fun a ↦
                ((kineticTransitionMatrix d α γ ((t : ℝ) - s) * quadDriftMatrix d α γ) i a) *
                  (quadDiffCol d γ k).ofLp a)
              (x := s) fun a _ ↦ by
                have hlin : HasDerivAt (fun r : ℝ ↦ (t : ℝ) - r) (0 - 1) s :=
                  (hasDerivAt_const s (t : ℝ)).sub (hasDerivAt_id s)
                have hd_entry : HasDerivAt
                    (fun r : ℝ ↦ kineticTransitionMatrix d α γ ((t : ℝ) - r) i a)
                    (((kineticTransitionMatrix d α γ ((t : ℝ) - s) * quadDriftMatrix d α γ) i a) *
                      (0 - 1)) s :=
                  (hasDerivAt_kineticTransitionMatrix_right_apply d α γ ((t : ℝ) - s) i
                    a).comp s hlin
                exact (hd_entry.mul_const ((quadDiffCol d γ k).ofLp a)).neg.congr_deriv (by ring)
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ hderiv s) (hw_cont.intervalIntegrable u t)
          have hg_t : g_ker t = (quadDiffCol d γ k).ofLp i := by
            simp [g_ker, sub_self, kineticTransitionMatrix_zero, Matrix.one_mulVec]
          rw [hftc, hg_t]
          ring
        simp only [F_fub, H1, Pi.one_apply, mul_one, hu, ↓reduceIte,
          Set.indicator_of_mem, hint_eq]
      · simp only [F_fub, H1, Pi.one_apply, mul_one, hu, ↓reduceIte]
        exact (Set.indicator_of_notMem hu _).symm
    have hF_fub_pred : IsStronglyPredictable ℱ F_fub := by
      rw [hF_fub_eq]
      change StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
        (Set.Ioc 0 t).indicator (fun v : ℝ≥0 ↦ g_ker v - (quadDiffCol d γ k).ofLp i) p.1)
      have hm_v : Measurable (fun v : ℝ≥0 ↦ g_ker v - (quadDiffCol d γ k).ofLp i) :=
        ((hg_ker_cont.sub continuous_const).comp NNReal.continuous_coe).measurable
      exact ((hm_v.indicator measurableSet_Ioc).comp
        ℱ.measurable_fst_predictable).stronglyMeasurable
    have hK_ae : ∀ T : ℝ≥0,
        Function.uncurry K_clip =ᵐ[(timeMeasure T).prod P] Function.uncurry F_fub := by
      intro T
      have htm : ∀ᵐ u : ℝ≥0 ∂(timeMeasure T), u ∈ Set.Ioc 0 T := by
        rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
      refine (Measure.quasiMeasurePreserving_fst.ae htm).mono fun p hp ↦ ?_
      rw [hF_fub_eq]
      change (if p.1 ≤ t then g_ker p.1 - (quadDiffCol d γ k).ofLp i else 0) =
        (Set.Ioc 0 t).indicator (fun v : ℝ≥0 ↦ g_ker v - (quadDiffCol d γ k).ofLp i) p.1
      by_cases hut : p.1 ≤ t
      · have hu_mem : p.1 ∈ Set.Ioc 0 t := ⟨hp.1, hut⟩
        simp only [hut, ↓reduceIte, Set.indicator_of_mem hu_mem]
      · have hnot : p.1 ∉ Set.Ioc 0 t := fun hmem ↦ hut hmem.2
        simp only [hut, ↓reduceIte, Set.indicator_of_notMem hnot]
    have hcongr_ito := ((hW k).itoIntegral_congr_indist (hW_cont k) hK_clip_bi
      hF_fub_pred hK_ae).symm.ae_eq_eval t
    have hstop_ito := ((hW k).itoIntegral_indicator_Iic_indist (hW_cont k) hK_base_bi
      t).ae_eq_eval t
    have hg_bi : BrownianIntegrable ℱ P (fun (u : ℝ≥0) (_ : Ω) ↦ g_ker u) :=
      brownianIntegrable_det_continuous hg_ker_cont
    have hc_bi : BrownianIntegrable ℱ P (fun (_ : ℝ≥0) (_ : Ω) ↦ (quadDiffCol d γ k).ofLp i) :=
      brownianIntegrable_det_continuous (g := fun _ ↦ (quadDiffCol d γ k).ofLp i) continuous_const
    have hK_rew : K_base =
        (fun (u : ℝ≥0) (_ : Ω) ↦ g_ker u) -
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (quadDiffCol d γ k).ofLp i) := rfl
    have hsub_ito := ((hW k).itoIntegral_sub_indist (hW_cont k) hg_bi hc_bi).ae_eq_eval t
    have hconst_eq : (fun (_ : ℝ≥0) (_ : Ω) ↦ (quadDiffCol d γ k).ofLp i) =
        fun u ω ↦ (quadDiffCol d γ k).ofLp i * H1 u ω := by
      ext; simp [H1]
    have hcm_ito := ((hW k).itoIntegral_const_mul_indist (hW_cont k) h1_bi
      ((quadDiffCol d γ k).ofLp i)).ae_eq_eval t
    have hW0_ae := (hW k).eval_zero_ae_eq_zero
    filter_upwards [hLHS, hfub_raw, hcongr_ito, hstop_ito, hsub_ito, hcm_ito, hone_ae, hW0_ae] with
      ω h1 h2 h3 h4 h5 h6 h7 h8
    have h4' : (hW k).itoIntegral K_clip t ω = (hW k).itoIntegral K_base t ω := by
      simpa [K_clip, min_self] using h4
    have h7_t : (hW k).itoIntegral H1 t ω = ω k t := congrFun h7 t
    have h8' : ω k 0 = 0 := h8
    have hconst_val : (hW k).itoIntegral (fun (_ : ℝ≥0) (_ : Ω) ↦ (quadDiffCol d γ k).ofLp i) t ω =
        (ω k t - ω k 0) * (quadDiffCol d γ k).ofLp i := by
      rw [hconst_eq, h6, h7_t, h8', sub_zero, mul_comm]
    simp only [Pi.sub_apply] at h5
    have hg_eq : (fun (s : ℝ≥0) (_ : Ω) ↦ g_ker s) =
        fun (s : ℝ≥0) (_ : Ω) ↦
          ((NormedSpace.exp (((t : ℝ) - s) • quadDriftMatrix d α γ)).mulVec
            (quadDiffCol d γ k).ofLp) i := by
      ext s _; simp only [g_ker, kineticTransitionMatrix_def]
    simp only [kineticNoiseCoord, w] at h1 ⊢
    rw [h1, h2]
    have h3' : (hW k).itoIntegral F_fub t ω = (hW k).itoIntegral K_clip t ω := h3
    rw [h3', h4', hK_rew, h5, hconst_val, ← hg_eq]
    ring
  filter_upwards [hduhamel,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr (hae_coord k)] with ω hsol hcoord
  rw [hsol, ← kineticTransitionMatrix_def]
  ext i
  simp only [kineticLangevinPath, ContinuousMap.coe_mk, WithLp.ofLp_add, WithLp.ofLp_sum,
    Finset.sum_apply, Pi.add_apply]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ hcoord k i

/-- Exact discrete-time transition kernel $z \mapsto \mathcal{N}(e^{hA} z, \Sigma_h)$ for step
size $h \ge 0$ (and $\delta_z$ if $h < 0$). -/
@[expose] def kineticLangevinStepKernel (d : ℕ) (α γ h : ℝ) :
    Kernel (PhaseSpace d) (PhaseSpace d) where
  toFun z := (kineticLangevinPathLaw d α γ z).map (fun η ↦ η h.toNNReal)
  measurable' :=
    (Measure.measurable_map (fun η : C(ℝ≥0, PhaseSpace d) ↦ η h.toNNReal)
      (ContinuousMap.measurable_eval h.toNNReal)).comp
      (measurable_kineticLangevinPathLaw d α γ)

theorem kineticLangevinStepKernel_def (d : ℕ) (α γ h : ℝ) :
    kineticLangevinStepKernel d α γ h =
      ⟨fun z ↦ (kineticLangevinPathLaw d α γ z).map (fun η ↦ η h.toNNReal),
        (Measure.measurable_map (fun η : C(ℝ≥0, PhaseSpace d) ↦ η h.toNNReal)
          (ContinuousMap.measurable_eval h.toNNReal)).comp
          (measurable_kineticLangevinPathLaw d α γ)⟩ := rfl

theorem kineticLangevinStepKernel_coe_apply (d : ℕ) (α γ h : ℝ) (z : PhaseSpace d) :
    kineticLangevinStepKernel d α γ h z =
      (kineticLangevinPathLaw d α γ z).map (fun η ↦ η h.toNNReal) := rfl

instance instIsMarkovKernelKineticLangevinStepKernel (d : ℕ) (α γ h : ℝ) :
    IsMarkovKernel (kineticLangevinStepKernel d α γ h) :=
  ⟨fun z ↦ by
    rw [kineticLangevinStepKernel_coe_apply]
    exact ⟨by
      rw [Measure.map_apply (ContinuousMap.measurable_eval h.toNNReal) .univ, preimage_univ,
        measure_univ]⟩⟩

theorem kineticLangevinStepKernel_apply (d : ℕ) (α γ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (z : PhaseSpace d) :
    kineticLangevinStepKernel d α γ h z =
      multivariateGaussian ((kineticTransitionMatrix d α γ h).toEuclideanLin z)
        (kineticCovMatrix d α γ h) := by
  have hcoe : (h.toNNReal : ℝ) = h := Real.coe_toNNReal h hh
  have hlaw : HasLaw (fun η : C(ℝ≥0, PhaseSpace d) ↦ η h.toNNReal)
      (multivariateGaussian ((kineticTransitionMatrix d α γ h).toEuclideanLin z)
        (kineticCovMatrix d α γ h)) (kineticLangevinPathLaw d α γ z) := by
    refine ⟨(ContinuousMap.measurable_eval h.toNNReal).aemeasurable, ?_⟩
    rw [kineticLangevinPathLaw_apply, Measure.map_map (ContinuousMap.measurable_eval h.toNNReal)
      (measurable_kineticLangevinPath d α γ z)]
    have hcongr := (hasLaw_kineticLangevinSol_eval d α γ z h.toNNReal).congr
      (kineticLangevinPath_ae_eq_sol d α γ z h.toNNReal)
    rw [hcoe] at hcongr; rw [Function.comp_def]; exact hcongr.map_eq
  exact hlaw.map_eq

/-- Under `kineticLangevinPathLaw d α γ z`, sampling on grid `k • h.toNNReal` has the exact law
of `markovChainLaw (Measure.dirac z) (kineticLangevinStepKernel d α γ h)`. -/
theorem hasLaw_sample_kineticLangevinPathLaw (d : ℕ) (α γ h : ℝ) (z : PhaseSpace d) :
    HasLaw (fun (η : C(ℝ≥0, PhaseSpace d)) (k : ℕ) ↦ η (k • h.toNNReal))
      (TauCeti.Probability.markovChainLaw (Measure.dirac z) (kineticLangevinStepKernel d α γ h))
      (kineticLangevinPathLaw d α γ z) := by
  let P := kineticLangevinPathLaw d α γ
  let κ := kineticLangevinStepKernel d α γ h
  let X : ℕ → C(ℝ≥0, PhaseSpace d) → PhaseSpace d := fun k η ↦ η (k • h.toNNReal)
  have hX : ∀ k, AEMeasurable (X k) (P z) :=
    fun k ↦ (ContinuousMap.measurable_eval (k • h.toNNReal)).aemeasurable
  rw [hasLaw_markovChainLaw_iff (Measure.dirac z) κ hX]
  refine ⟨?_, fun n ↦ ?_⟩
  · have h0 : (fun η : C(ℝ≥0, PhaseSpace d) ↦ X 0 η) =ᵐ[P z] fun _ ↦ z := by
      filter_upwards [(isMarkovPathLawFamily_kineticLangevinPathLaw d α γ).ae_eval_zero_eq z] with
        η hη0
      simpa [X] using hη0
    rw [Measure.map_congr h0, Measure.map_const, measure_univ, one_smul]
  · refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    let f_pre : C(ℝ≥0, PhaseSpace d) → Fin (n + 1) → PhaseSpace d := fun η i ↦ X (i : ℕ) η
    have hpre_meas : Measurable f_pre :=
      measurable_pi_iff.mpr fun i ↦ ContinuousMap.measurable_eval ((i : ℕ) • h.toNNReal)
    have hnext_meas : Measurable (X (n + 1)) :=
      ContinuousMap.measurable_eval ((n + 1) • h.toNNReal)
    have hpair_eq : ((P z).map (fun η ↦ (f_pre η, X (n + 1) η))) (A ×ˢ C) =
        ENNReal.ofReal (∫ η, (A.indicator 1 (f_pre η)) *
          (C.indicator 1 (X (n + 1) η)) ∂P z) := by
      rw [Measure.map_apply (hpre_meas.prodMk hnext_meas) (hA.prod hC)]
      have hind_eq : (fun η ↦ (A.indicator (1 : (Fin (n + 1) → PhaseSpace d) → ℝ) (f_pre η)) *
          (C.indicator (1 : PhaseSpace d → ℝ) (X (n + 1) η))) =
          ((fun η ↦ (f_pre η, X (n + 1) η)) ⁻¹' (A ×ˢ C)).indicator 1 := by
        ext η; by_cases h1 : f_pre η ∈ A <;> by_cases h2 : X (n + 1) η ∈ C <;> simp [h1, h2]
      rw [hind_eq, integral_indicator_one ((hA.prod hC).preimage (hpre_meas.prodMk hnext_meas)),
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    let s : ℝ≥0 := n • h.toNNReal
    let G : C(ℝ≥0, PhaseSpace d) → ℝ := fun η ↦ A.indicator 1 (f_pre η)
    let H : C(ℝ≥0, PhaseSpace d) → ℝ := fun η ↦ C.indicator 1 (η h.toNNReal)
    have hG_meas : Measurable G := measurable_const.indicator (hA.preimage hpre_meas)
    have hH_meas : Measurable H :=
      measurable_const.indicator (hC.preimage (ContinuousMap.measurable_eval h.toNNReal))
    have hG_bdd : ∀ η, |G η| ≤ 1 := fun η ↦ by
      by_cases hx : f_pre η ∈ A
      · rw [show G η = 1 from Set.indicator_of_mem hx 1]; norm_num
      · rw [show G η = 0 from Set.indicator_of_notMem hx 1]; norm_num
    have hH_bdd : ∀ η, |H η| ≤ 1 := fun η ↦ by
      by_cases hx : η h.toNNReal ∈ C
      · rw [show H η = 1 from Set.indicator_of_mem hx 1]; norm_num
      · rw [show H η = 0 from Set.indicator_of_notMem hx 1]; norm_num
    have hG_stop : ∀ η, G (pathStop s η) = G η := fun η ↦ by
      dsimp only [G, f_pre, X]; congr 1; ext i : 1
      have hi : (i : ℕ) • h.toNNReal ≤ s :=
        nsmul_le_nsmul_left (zero_le : 0 ≤ h.toNNReal) (Nat.lt_succ_iff.mp i.2)
      rw [pathStop_apply, min_eq_left hi]
    have hH_shift : ∀ η, H (pathShift s η) = C.indicator 1 (X (n + 1) η) := fun η ↦ by
      dsimp only [H, X, s]; rw [pathShift_apply, succ_nsmul']
    have hmarkov := (isMarkovPathLawFamily_kineticLangevinPathLaw d α γ).markov_integral
      s z hG_meas hH_meas hG_bdd hH_bdd
    simp_rw [hG_stop, hH_shift] at hmarkov
    rw [hpair_eq, hmarkov]
    have hR_comp : (prefixLaw (P z) X (n + 1) ⊗ₘ κ.comap
        (fun w : Fin (n + 1) → PhaseSpace d ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))) (A ×ˢ C) =
        ENNReal.ofReal (∫ η, G η * (∫ η', H η' ∂P (η s)) ∂P z) := by
      have h_comp := prefixLaw_compProd_apply_prod (μ := P z) (κ := κ)
        (fun k ↦ ContinuousMap.measurable_eval (k • h.toNNReal)) n hA hC
      rw [h_comp]
      have hinner : ∀ y : PhaseSpace d, κ y C = ENNReal.ofReal (∫ η', H η' ∂P y) := fun y ↦ by
        simp only [κ, kineticLangevinStepKernel_coe_apply]
        dsimp only [P]
        rw [Measure.map_apply (ContinuousMap.measurable_eval h.toNNReal) hC]
        have hH_ind : H = ((fun η : C(ℝ≥0, PhaseSpace d) ↦ η h.toNNReal) ⁻¹' C).indicator 1 := by
          ext η; by_cases hmem : η h.toNNReal ∈ C <;> simp [H, hmem]
        rw [hH_ind, integral_indicator_one (hC.preimage (ContinuousMap.measurable_eval h.toNNReal)),
          Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp_rw [hinner]
      have hint_R : Integrable (fun η ↦ G η * ∫ η', H η' ∂P (η s)) (P z) := by
        let κP : Kernel (PhaseSpace d) C(ℝ≥0, PhaseSpace d) :=
          ⟨P, measurable_kineticLangevinPathLaw d α γ⟩
        have hmeas_R : Measurable (fun η ↦ G η * ∫ η', H η' ∂P (η s)) :=
          hG_meas.mul ((hH_meas.stronglyMeasurable.integral_kernel (κ := κP)).measurable.comp
            (ContinuousMap.measurable_eval s))
        refine Integrable.mono' (integrable_const 1) hmeas_R.aestronglyMeasurable
          (.of_forall fun η ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |G η| ≤ 1 := hG_bdd η
        have h2 : |∫ η', H η' ∂P (η s)| ≤ 1 := by
          calc |∫ η', H η' ∂P (η s)|
              ≤ ∫ η', |H η'| ∂P (η s) := abs_integral_le_integral_abs
            _ ≤ ∫ _, (1 : ℝ) ∂P (η s) :=
                integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const 1)
                  (.of_forall hH_bdd)
            _ = 1 := by simp
        simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      have hH_nn : ∀ y : PhaseSpace d, 0 ≤ ∫ η', H η' ∂P y := fun y ↦
        integral_nonneg fun η' ↦ by
          by_cases hx : η' h.toNNReal ∈ C
          · rw [show H η' = 1 from Set.indicator_of_mem hx 1]; norm_num
          · rw [show H η' = 0 from Set.indicator_of_notMem hx 1]; norm_num
      rw [← lintegral_indicator (hA.preimage hpre_meas)]
      have hind_lint : (f_pre ⁻¹' A).indicator
            (fun ω : C(ℝ≥0, PhaseSpace d) ↦ ENNReal.ofReal (∫ η', H η' ∂P (ω (n • h.toNNReal)))) =
          fun η ↦ ENNReal.ofReal (G η * ∫ η', H η' ∂P (η s)) := by
        ext η
        by_cases hmem : f_pre η ∈ A
        · have hmem' : η ∈ f_pre ⁻¹' A := hmem
          have hG1 : G η = 1 := Set.indicator_of_mem hmem 1
          rw [Set.indicator_of_mem hmem', hG1, one_mul]
        · have hmem' : η ∉ f_pre ⁻¹' A := hmem
          have hG0 : G η = 0 := Set.indicator_of_notMem hmem 1
          rw [Set.indicator_of_notMem hmem', hG0, zero_mul, ENNReal.ofReal_zero]
      rw [hind_lint, ← ofReal_integral_eq_lintegral_ofReal hint_R]
      filter_upwards with η
      refine mul_nonneg ?_ (hH_nn _)
      by_cases hx : f_pre η ∈ A
      · have hG1 : G η = 1 := Set.indicator_of_mem hx 1
        rw [hG1]; exact zero_le_one
      · have hG0 : G η = 0 := Set.indicator_of_notMem hx 1
        rw [hG0]
    exact hR_comp.symm

/-- At every discrete step $k \in \mathbb{N}$ and step size $h \ge 0$, the sampled evaluation
$\eta \mapsto \eta(k h)$ under `kineticLangevinPathLaw d α γ z` has law
$\mathcal{N}(e^{kh A} z, \Sigma_{kh})$. -/
theorem hasLaw_eval_markovChainLaw_kineticLangevin (d : ℕ) (α γ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (z : PhaseSpace d) (k : ℕ) :
    HasLaw (fun η : C(ℝ≥0, PhaseSpace d) ↦ η (k • h.toNNReal))
      (multivariateGaussian ((kineticTransitionMatrix d α γ (k * h)).toEuclideanLin z)
        (kineticCovMatrix d α γ (k * h)))
      (kineticLangevinPathLaw d α γ z) := by
  have hcoe : ((k • h.toNNReal : ℝ≥0) : ℝ) = k * h := by
    simp [nsmul_eq_mul, Real.coe_toNNReal h hh]
  have hcongr := (hasLaw_kineticLangevinSol_eval d α γ z (k • h.toNNReal)).congr
    (kineticLangevinPath_ae_eq_sol d α γ z (k • h.toNNReal))
  rw [hcoe] at hcongr
  refine ⟨(ContinuousMap.measurable_eval (k • h.toNNReal)).aemeasurable, ?_⟩
  rw [kineticLangevinPathLaw_apply, Measure.map_map (ContinuousMap.measurable_eval (k • h.toNNReal))
    (measurable_kineticLangevinPath d α γ z), Function.comp_def]
  exact hcongr.map_eq

end PathLawAndDiscreteKernel

section GaussianTVBounds

open scoped Matrix.Norms.L2Operator

/-- Exact total variation distance between two quadratic kinetic Langevin laws at time $t > 0$
in inverse-square-root norm form. -/
theorem dTV_kineticLangevin_eq (d : ℕ) {α γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    (z z' : PhaseSpace d) :
    dTV (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
          (kineticCovMatrix d α γ t))
        (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z')
          (kineticCovMatrix d α γ t)) =
      2 * stdNormalCDF (‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin
        ((kineticTransitionMatrix d α γ t).toEuclideanLin (z' - z))‖ / 2) - 1 := by
  set S := kineticCovMatrix d α γ t
  have hS : S.PosDef := kineticCovMatrix_posDef d ht hγ
  have hR : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hRR : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hBB : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial, hR.isHermitian.eq] using hRR
  have hdetR : 0 < (CFC.sqrt S).det := by
    rw [show (CFC.sqrt S).det = √S.det by simpa using hS.posSemidef.det_sqrt]
    exact Real.sqrt_pos.mpr hS.det_pos
  rw [dTV_multivariateGaussian_eq _ _ hBB hdetR.ne'.isUnit, ← map_sub]

/-- Exact total variation distance between two quadratic kinetic Langevin laws at time $t > 0$
in quadratic-form inner-product form. -/
theorem dTV_kineticLangevin_eq_inner (d : ℕ) {α γ t : ℝ} (ht : 0 < t) (hγ : 0 < γ)
    (z z' : PhaseSpace d) :
    dTV (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
          (kineticCovMatrix d α γ t))
        (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z')
          (kineticCovMatrix d α γ t)) =
      2 * stdNormalCDF (√⟪(kineticTransitionMatrix d α γ t).toEuclideanLin (z' - z),
        (kineticCovMatrix d α γ t)⁻¹.toEuclideanLin
          ((kineticTransitionMatrix d α γ t).toEuclideanLin (z' - z))⟫ / 2) - 1 := by
  rw [dTV_multivariateGaussian_eq_of_posDef _ _ (kineticCovMatrix_posDef d ht hγ), ← map_sub]

/-- If $0 \prec M_s \preceq M_t$ are positive-definite real symmetric matrices in Loewner order,
then $\|M_t^{-1/2}\| \le \|M_s^{-1/2}\|$ in Euclidean operator norm. -/
theorem loewner_mono_opNorm_inv_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {Ms Mt : Matrix n n ℝ} (hMs : Ms.PosDef) (hMt : Mt.PosDef) (hle : Ms ≤ Mt) :
    ‖(CFC.sqrt Mt)⁻¹‖ ≤ ‖(CFC.sqrt Ms)⁻¹‖ := by
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  set Rs := CFC.sqrt Ms
  set Rt := CFC.sqrt Mt
  have hRs_psd : Rs.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ms)
  have hRt_psd : Rt.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Mt)
  have hRs_tr : Rsᵀ = Rs := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial] using hRs_psd.isHermitian.eq
  have hRt_tr : Rtᵀ = Rt := by
    simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial] using hRt_psd.isHermitian.eq
  have hRs_sq : Rs * Rs = Ms := CFC.sqrt_mul_sqrt_self Ms hMs.posSemidef.nonneg
  have hRt_sq : Rt * Rt = Mt := CFC.sqrt_mul_sqrt_self Mt hMt.posSemidef.nonneg
  have hdet_Rs : IsUnit Rs.det := by
    have hpos : 0 < Rs.det := by
      rw [show Rs.det = √Ms.det by simpa using hMs.posSemidef.det_sqrt]
      exact Real.sqrt_pos.mpr hMs.det_pos
    exact hpos.ne'.isUnit
  have hdet_Rt : IsUnit Rt.det := by
    have hpos : 0 < Rt.det := by
      rw [show Rt.det = √Mt.det by simpa using hMt.posSemidef.det_sqrt]
      exact Real.sqrt_pos.mpr hMt.det_pos
    exact hpos.ne'.isUnit
  set u : EuclideanSpace ℝ n := Rt⁻¹.toEuclideanLin y
  have hy_eq : y = Rt.toEuclideanLin u := by
    ext i
    change y.ofLp i = (Rt.mulVec (Rt⁻¹.mulVec y.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Rt hdet_Rt, Matrix.one_mulVec]
  have hinner_sq : ∀ (R M : Matrix n n ℝ), Rᵀ = R → R * R = M →
      ⟪R.toEuclideanLin u, R.toEuclideanLin u⟫ = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by
    intro R M hR_tr hR_sq
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
    change (R *ᵥ u.ofLp) ⬝ᵥ (R *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)
    have hvR : u.ofLp ᵥ* R = R *ᵥ u.ofLp := by
      ext i
      have htr_ij : ∀ j, R j i = R i j := fun j ↦ by
        rw [← Matrix.transpose_apply R i j, hR_tr]
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, htr_ij, mul_comm]
    calc (R *ᵥ u.ofLp) ⬝ᵥ (R *ᵥ u.ofLp)
        = (u.ofLp ᵥ* R) ⬝ᵥ (R *ᵥ u.ofLp) := by rw [hvR]
      _ = u.ofLp ⬝ᵥ (R *ᵥ (R *ᵥ u.ofLp)) := (dotProduct_mulVec u.ofLp R (R *ᵥ u.ofLp)).symm
      _ = u.ofLp ⬝ᵥ (M *ᵥ u.ofLp) := by rw [Matrix.mulVec_mulVec, hR_sq]
  have hnorm_Rs_le : ‖Rs.toEuclideanLin u‖ ≤ ‖y‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      hinner_sq Rs Ms hRs_tr hRs_sq, hy_eq, hinner_sq Rt Mt hRt_tr hRt_sq]
    have hdiff : 0 ≤ u.ofLp ⬝ᵥ (Mt - Ms).mulVec u.ofLp := by
      simpa using (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg u.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub] at hdiff
    linarith
  have hstep1 : ‖u‖ ≤ ‖(Rs⁻¹.toEuclideanLin).toContinuousLinearMap‖ * ‖Rs.toEuclideanLin u‖ := by
    have hu_eq : u = Rs⁻¹.toEuclideanLin (Rs.toEuclideanLin u) := by
      ext i
      change u.ofLp i = (Rs⁻¹.mulVec (Rs.mulVec u.ofLp)) i
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Rs hdet_Rs, Matrix.one_mulVec]
    calc ‖u‖ = ‖(Rs⁻¹.toEuclideanLin.toContinuousLinearMap) (Rs.toEuclideanLin u)‖ :=
          congrArg norm hu_eq
      _ ≤ ‖Rs⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖Rs.toEuclideanLin u‖ :=
          (Rs⁻¹.toEuclideanLin.toContinuousLinearMap).le_opNorm (Rs.toEuclideanLin u)
  exact hstep1.trans (mul_le_mul_of_nonneg_left hnorm_Rs_le (norm_nonneg _))

/-- Uniform-in-time antitone bound $\|\Sigma_t^{-1/2}\| \le \|\Sigma_s^{-1/2}\|$ for
$0 < s \le t$. -/
theorem kineticCovMatrix_inv_sqrt_opNorm_antitone (d : ℕ) {α γ s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (hγ : 0 < γ) :
    ‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹‖ ≤ ‖(CFC.sqrt (kineticCovMatrix d α γ s))⁻¹‖ :=
  loewner_mono_opNorm_inv_sqrt (kineticCovMatrix_posDef d hs hγ)
    (kineticCovMatrix_posDef d (hs.trans_le hst) hγ)
    (kineticCovMatrix_mono d α γ hst)

/-- Continuous-time exponential total variation upper bound in the overdamped regime
$4\alpha < \gamma^2$ with $\gamma > 0$ for initial differences $z' - z$ in the
$\lambda_-$-eigenspace ($\lambda_- \Delta x - \Delta v = 0$, $\Delta x \ne 0$). -/
theorem dTV_kineticLangevin_le (d : ℕ) {α γ : ℝ} (hγ : 0 < γ)
    (hdisc : 4 * α < γ ^ 2) (z z' : PhaseSpace d)
    (heig : lambdaMinus α γ • (posPart z' - posPart z) - (velPart z' - velPart z) = 0)
    (hx_ne : posPart z' - posPart z ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t →
      dTV (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
            (kineticCovMatrix d α γ t))
          (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z')
            (kineticCovMatrix d α γ t)) ≤
        C * Real.exp (lambdaMinus α γ * t) * ‖z' - z‖ := by
  set C₁ : ℝ := √(2 / π) / 2 * ‖(CFC.sqrt (kineticCovMatrix d α γ 1))⁻¹‖
  have hz_pos : 0 < ‖z' - z‖ := lt_of_lt_of_le (norm_pos_iff.mpr hx_ne) (norm_posPart_le (z' - z))
  set C : ℝ := max (max C₁ 1) (Real.exp (-lambdaMinus α γ) / ‖z' - z‖)
  refine ⟨C, lt_of_lt_of_le zero_lt_one ((le_max_right C₁ 1).trans (le_max_left _ _)),
    fun t ht ↦ ?_⟩
  rcases le_or_gt 1 t with ht1 | ht1
  · have hcov_le : ‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹‖ ≤
        ‖(CFC.sqrt (kineticCovMatrix d α γ 1))⁻¹‖ :=
      kineticCovMatrix_inv_sqrt_opNorm_antitone d zero_lt_one ht1 hγ
    have heig_flow : (kineticTransitionMatrix d α γ t).toEuclideanLin (z' - z) =
        Real.exp (lambdaMinus α γ * t) • (z' - z) := by
      have hz_eq : z' - z = mkPhase (posPart z' - posPart z) (velPart z' - velPart z) := by
        ext i; rcases i with i | i <;> simp
      rw [hz_eq]
      exact kineticTransitionMatrix_lambdaMinus_eigenvector hdisc.le t _ _ heig
    have hnorm_bound : ‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin
        ((kineticTransitionMatrix d α γ t).toEuclideanLin (z' - z))‖ ≤
        ‖(CFC.sqrt (kineticCovMatrix d α γ 1))⁻¹‖ *
          (Real.exp (lambdaMinus α γ * t) * ‖z' - z‖) := by
      rw [heig_flow, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hmv' : ‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin (z' - z)‖ ≤
          ‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹‖ * ‖z' - z‖ := by
        let A := (CFC.sqrt (kineticCovMatrix d α γ t))⁻¹
        rw [Matrix.l2_opNorm_def]
        exact A.toEuclideanLin.toContinuousLinearMap.le_opNorm (z' - z)
      calc Real.exp (lambdaMinus α γ * t) *
            ‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin (z' - z)‖
          ≤ Real.exp (lambdaMinus α γ * t) *
              (‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹‖ * ‖z' - z‖) :=
            mul_le_mul_of_nonneg_left hmv' (Real.exp_pos _).le
        _ ≤ Real.exp (lambdaMinus α γ * t) *
              (‖(CFC.sqrt (kineticCovMatrix d α γ 1))⁻¹‖ * ‖z' - z‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcov_le (norm_nonneg _))
              (Real.exp_pos _).le
        _ = ‖(CFC.sqrt (kineticCovMatrix d α γ 1))⁻¹‖ *
              (Real.exp (lambdaMinus α γ * t) * ‖z' - z‖) := by ring
    rw [dTV_kineticLangevin_eq d ht hγ]
    have hcdfs := two_mul_stdNormalCDF_sub_one_le (div_nonneg (norm_nonneg
      ((CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin
        ((kineticTransitionMatrix d α γ t).toEuclideanLin (z' - z)))) zero_le_two)
    have hsqrt_nonneg : 0 ≤ √(2 / π) := Real.sqrt_nonneg _
    have hbound1 : √(2 / π) * (‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin
        ((kineticTransitionMatrix d α γ t).toEuclideanLin (z' - z))‖ / 2) ≤
        C₁ * Real.exp (lambdaMinus α γ * t) * ‖z' - z‖ := by
      calc √(2 / π) * (‖(CFC.sqrt (kineticCovMatrix d α γ t))⁻¹.toEuclideanLin
            ((kineticTransitionMatrix d α γ t).toEuclideanLin (z' - z))‖ / 2)
          ≤ √(2 / π) * ((‖(CFC.sqrt (kineticCovMatrix d α γ 1))⁻¹‖ *
              (Real.exp (lambdaMinus α γ * t) * ‖z' - z‖)) / 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnorm_bound zero_le_two)
              hsqrt_nonneg
        _ = C₁ * Real.exp (lambdaMinus α γ * t) * ‖z' - z‖ := by simp [C₁]; ring
    have hC1_le : C₁ ≤ C := (le_max_left C₁ 1).trans (le_max_left _ _)
    exact hcdfs.trans (hbound1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1_le (Real.exp_pos _).le) (norm_nonneg _)))
  · have hdtv_one : dTV (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
          (kineticCovMatrix d α γ t))
        (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z')
          (kineticCovMatrix d α γ t)) ≤ 1 :=
      dTV_le_one _ _
    have hμ_neg : lambdaMinus α γ < 0 := lambdaMinus_neg hγ
    have hexp_ge : 1 ≤ Real.exp (-lambdaMinus α γ) * Real.exp (lambdaMinus α γ * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [ht1.le])
    have hC2_le : Real.exp (-lambdaMinus α γ) / ‖z' - z‖ ≤ C := le_max_right _ _
    calc dTV (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z)
            (kineticCovMatrix d α γ t))
          (multivariateGaussian ((kineticTransitionMatrix d α γ t).toEuclideanLin z')
            (kineticCovMatrix d α γ t))
        ≤ 1 := hdtv_one
      _ ≤ Real.exp (-lambdaMinus α γ) * Real.exp (lambdaMinus α γ * t) := hexp_ge
      _ = (Real.exp (-lambdaMinus α γ) / ‖z' - z‖) * Real.exp (lambdaMinus α γ * t) *
            ‖z' - z‖ := by
          field_simp [hz_pos.ne']
      _ ≤ C * Real.exp (lambdaMinus α γ * t) * ‖z' - z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC2_le (Real.exp_pos _).le) (norm_nonneg _)

/-- Discrete-time exponential total variation upper bound uniform in step size $h > 0$ and
step $k \in \mathbb{N}$ in the overdamped regime $4\alpha < \gamma^2$ with $\gamma > 0$. -/
theorem dTV_kineticLangevin_disc_le (d : ℕ) {α γ : ℝ} (hγ : 0 < γ)
    (hdisc : 4 * α < γ ^ 2) (z z' : PhaseSpace d)
    (heig : lambdaMinus α γ • (posPart z' - posPart z) - (velPart z' - velPart z) = 0)
    (hx_ne : posPart z' - posPart z ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ), 0 < h → ∀ (k : ℕ),
      dTV (multivariateGaussian ((kineticTransitionMatrix d α γ (k * h)).toEuclideanLin z)
            (kineticCovMatrix d α γ (k * h)))
          (multivariateGaussian ((kineticTransitionMatrix d α γ (k * h)).toEuclideanLin z')
            (kineticCovMatrix d α γ (k * h))) ≤
        C * Real.exp (lambdaMinus α γ * (k * h)) * ‖z' - z‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀_le⟩ := dTV_kineticLangevin_le d hγ hdisc z z' heig hx_ne
  have hz_pos : 0 < ‖z' - z‖ := lt_of_lt_of_le (norm_pos_iff.mpr hx_ne) (norm_posPart_le (z' - z))
  refine ⟨max C₀ (1 / ‖z' - z‖), lt_of_lt_of_le hC₀_pos (le_max_left _ _), fun h hh k ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [CharP.cast_eq_zero, zero_mul, mul_zero, Real.exp_zero, mul_one]
    calc dTV (multivariateGaussian ((kineticTransitionMatrix d α γ 0).toEuclideanLin z)
            (kineticCovMatrix d α γ 0))
          (multivariateGaussian ((kineticTransitionMatrix d α γ 0).toEuclideanLin z')
            (kineticCovMatrix d α γ 0))
        ≤ 1 := dTV_le_one _ _
      _ = (1 / ‖z' - z‖) * ‖z' - z‖ := (div_mul_cancel₀ 1 hz_pos.ne').symm
      _ ≤ max C₀ (1 / ‖z' - z‖) * ‖z' - z‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · have hkh_pos : 0 < (k : ℝ) * h := mul_pos (Nat.cast_pos.mpr hk) hh
    exact (hC₀_le ((k : ℝ) * h) hkh_pos).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (norm_nonneg _))

end GaussianTVBounds

end Papers.arxiv_2605_31088
