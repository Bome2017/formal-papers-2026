module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Guo, Ji-Feng Zhang, "Distributed
   recursive binary identification under tampering and non-persistent excitation",
   arXiv:2606.28913, https://arxiv.org/abs/2606.28913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2606_28913.LyapunovBounds

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Probability.Martingale.SublinearGrowthEstimate
import PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Almost-Sure Growth Bounds, Accumulated Regret, and Parameter Convergence

This module formalizes the main stochastic convergence results of Section 3 of
"Distributed recursive binary identification under tampering and non-persistent excitation"
under standard Lean axioms:
1. Filtration-adaptedness (`ℱ_k`-strong measurability) of the recursive covariance matrices
   `matP` and parameter estimates `thetaEst`, together with almost-sure sublinear martingale
   absorption bounds on the noise cross-terms `martThetaTerm` and `martGammaTerm`.
2. Almost-sure logarithmic growth bounds for the cumulative prediction error and Lyapunov energy
   (`\ref{thm:growth}`, `theorem_growth_bounds`), along with the one-dimensional (`p = 1`)
   specialization (`theorem_growth_bounds_dim_one`).
3. Almost-sure logarithmic bound on accumulated network prediction regret
   (`\ref{thm:regret}`, `theorem_accumulated_regret` and `theorem_accumulated_regret_dim_one`).
4. Almost-sure convergence rate of the stacked parameter estimation error in terms of the
   cooperative excitation eigenvalue `lambdaMinCooperative` (`\ref{thm:param-rate}`,
   `theorem_parameter_convergence` and `theorem_parameter_convergence_dim_one`) and strong
   consistency (`ae_tendsto_stackedThetaErr_zero`, `ae_tendsto_thetaErr_zero`).
-/

namespace Papers.arxiv_2606_28913

open Filter MeasureTheory ProbabilityTheory PaperLib
open scoped Asymptotics Matrix MatrixOrder InnerProductSpace

public section

/-! ### Private Measurability Helpers for the ATC Recursion -/

private abbrev PosDefMat (p : ℕ) := {Q : Fin p → Fin p → ℝ // (Matrix.of Q).PosDef}

private lemma continuous_weightedProj_paramSet {p : ℕ} (paramSet : ParameterSet p) :
    Continuous
      (fun q : PosDefMat p × EuclideanSpace ℝ (Fin p) ↦
        projQ paramSet.Ω (Matrix.of q.1.1) q.2) := by
  let f : PosDefMat p × EuclideanSpace ℝ (Fin p) → paramSet.Ω :=
    fun q ↦ ⟨projQ paramSet.Ω (Matrix.of q.1.1) q.2, projQ_mem paramSet q.1.2 q.2⟩
  have : CompactSpace paramSet.Ω := isCompact_iff_compactSpace.mp paramSet.hΩ_compact
  suffices hf : Continuous f from continuous_subtype_val.comp hf
  refine continuous_of_isClosed_graph ?_
  have hgraph :
      f.graph =
        ⋂ y ∈ paramSet.Ω,
          {pw : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω |
            Optimization.weightedInner (Matrix.of pw.1.1.1)
              (pw.1.2 - pw.2.1) (y - pw.2.1) ≤ 0} := by
    ext pw
    have hmem : pw ∈ f.graph ↔ projQ paramSet.Ω (Matrix.of pw.1.1.1) pw.1.2 = pw.2.1 :=
      Subtype.ext_iff
    simp only [hmem, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [eq_comm, projQ_def,
      Optimization.eq_weightedProj_iff paramSet.hΩ_ne paramSet.hΩ_compact.isClosed
        paramSet.hΩ_conv pw.1.1.2]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨pw.2.2, h⟩⟩
  rw [hgraph]
  refine isClosed_biInter fun y _ ↦ isClosed_le ?_ continuous_const
  have heq :
      (fun pw : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦
          Optimization.weightedInner (Matrix.of pw.1.1.1)
            (pw.1.2 - pw.2.1) (y - pw.2.1)) =
        fun pw ↦ ∑ r : Fin p, ∑ c : Fin p,
          pw.1.1.1 r c * (pw.1.2.ofLp r - pw.2.1.ofLp r) * (y.ofLp c - pw.2.1.ofLp c) := by
    ext pw
    exact Optimization.weightedInner_eq_sum _ _ _
  have heq_fn :
      (fun pw : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦
          ∑ r : Fin p, ∑ c : Fin p,
            pw.1.1.1 r c * (pw.1.2.ofLp r - pw.2.1.ofLp r) * (y.ofLp c - pw.2.1.ofLp c)) =
        ∑ r : Fin p, ∑ c : Fin p,
          fun pw : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦
            pw.1.1.1 r c * (pw.1.2.ofLp r - pw.2.1.ofLp r) * (y.ofLp c - pw.2.1.ofLp c) := by
    ext pw
    simp [Finset.sum_apply]
  rw [heq, heq_fn]
  refine Finset.sum_induction _ Continuous (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    (continuous_const :
      Continuous fun _ : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦ (0 : ℝ))
    fun r _ ↦ Finset.sum_induction _ Continuous (fun _ _ h₁ h₂ ↦ h₁.add h₂)
      (continuous_const :
        Continuous fun _ : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦ (0 : ℝ))
      fun c _ ↦ ?_
  have hQ : Continuous
      (fun pw : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦ pw.1.1.1 r c) :=
    ((continuous_apply c).comp ((continuous_apply r).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))))
  have hu : Continuous
      (fun pw : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦ pw.1.2.ofLp r) :=
    (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp continuous_fst))
  have hwr : Continuous
      (fun pw : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦ pw.2.1.ofLp r) :=
    (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_snd))
  have hwc : Continuous
      (fun pw : (PosDefMat p × EuclideanSpace ℝ (Fin p)) × paramSet.Ω ↦ pw.2.1.ofLp c) :=
    (continuous_apply c).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_snd))
  exact (hQ.mul (hu.sub hwr)).mul (continuous_const.sub hwc)

private lemma stronglyMeasurable_matrix_entry {Ω : Type*} {m : MeasurableSpace Ω} {p q : ℕ}
    {M : Ω → Matrix (Fin p) (Fin q) ℝ} (hM : StronglyMeasurable[m] M) (r : Fin p) (c : Fin q) :
    StronglyMeasurable[m] (fun ω ↦ M ω r c) :=
  (continuous_apply c).comp_stronglyMeasurable ((continuous_apply r).comp_stronglyMeasurable hM)

private lemma stronglyMeasurable_matrix_to_fn {Ω : Type*} {m : MeasurableSpace Ω} {p q : ℕ}
    {M : Ω → Matrix (Fin p) (Fin q) ℝ} (hM : StronglyMeasurable[m] M) :
    StronglyMeasurable[m] (fun ω (r : Fin p) (c : Fin q) ↦ M ω r c) := by
  have heq : (fun ω (r : Fin p) (c : Fin q) ↦ M ω r c) =
      fun ω ↦ ∑ r : Fin p, ∑ c : Fin q, Pi.single r (Pi.single c (M ω r c)) := by
    ext ω r' c'
    simp [Finset.sum_apply, Pi.single_apply, ite_apply]
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ ?_
  have hsingle : Continuous (fun x : ℝ ↦ (Pi.single r (Pi.single c x) : Fin p → Fin q → ℝ)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    by_cases hi : i = r <;> by_cases hj : j = c
    · subst hi hj; simpa using continuous_id'
    · simp [hi, hj, continuous_const]
    · simp [hi, continuous_const]
    · simp [hi, continuous_const]
  exact hsingle.comp_stronglyMeasurable (stronglyMeasurable_matrix_entry hM r c)

private lemma stronglyMeasurable_matrix_of_entries {Ω : Type*} {m : MeasurableSpace Ω} {p q : ℕ}
    {M : Ω → Matrix (Fin p) (Fin q) ℝ}
    (h : ∀ (r : Fin p) (c : Fin q), StronglyMeasurable[m] (fun ω ↦ M ω r c)) :
    StronglyMeasurable[m] M := by
  have heq : M = fun ω ↦ ∑ r : Fin p, ∑ c : Fin q, (M ω r c) • Matrix.single r c (1 : ℝ) := by
    ext ω r' c'
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦
    Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ ?_
  exact (h r c).smul stronglyMeasurable_const

private lemma stronglyMeasurable_eucl_coord {Ω : Type*} {m : MeasurableSpace Ω} {p : ℕ}
    {v : Ω → EuclideanSpace ℝ (Fin p)} (hv : StronglyMeasurable[m] v) (r : Fin p) :
    StronglyMeasurable[m] (fun ω ↦ (v ω).ofLp r) :=
  (continuous_apply r).comp_stronglyMeasurable
    ((PiLp.continuous_ofLp 2 _).comp_stronglyMeasurable hv)

private lemma stronglyMeasurable_toLp_of_coord {Ω : Type*} {m : MeasurableSpace Ω} {p : ℕ}
    {v : Ω → Fin p → ℝ} (hv : ∀ r : Fin p, StronglyMeasurable[m] (fun ω ↦ v ω r)) :
    StronglyMeasurable[m] (fun ω ↦ WithLp.toLp 2 (v ω)) := by
  have hpi : StronglyMeasurable[m] v := by
    have heq : v = fun ω ↦ ∑ r : Fin p, Pi.single r (v ω r) := by
      ext ω r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦ ?_
    exact (continuous_pi fun j ↦ by
      by_cases hj : j = r
      · subst hj; simpa using continuous_id'
      · simp [hj, continuous_const]).comp_stronglyMeasurable (hv r)
  exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable hpi

private lemma stronglyMeasurable_matrix_det {Ω : Type*} {m : MeasurableSpace Ω} {p : ℕ}
    {P : Ω → Matrix (Fin p) (Fin p) ℝ} (hP : StronglyMeasurable[m] P) :
    StronglyMeasurable[m] (fun ω ↦ (P ω).det) := by
  simp only [Matrix.det_apply]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun σ _ ↦ ?_
  refine StronglyMeasurable.const_smul ?_ _
  exact Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ ↦
    stronglyMeasurable_matrix_entry hP (σ i) i

private lemma stronglyMeasurable_matrix_inv {Ω : Type*} {m₀ : MeasurableSpace Ω} {p : ℕ}
    {P : Ω → Matrix (Fin p) (Fin p) ℝ} (hP : StronglyMeasurable[m₀] P) :
    StronglyMeasurable[m₀] (fun ω ↦ (P ω)⁻¹) := by
  refine stronglyMeasurable_matrix_of_entries fun r c ↦ ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv,
    Matrix.adjugate_apply]
  have hdet : StronglyMeasurable[m₀] (fun ω ↦ (P ω).det⁻¹) :=
    (stronglyMeasurable_matrix_det hP).measurable.inv.stronglyMeasurable
  have hminor : StronglyMeasurable[m₀]
      (fun ω ↦ ((P ω).updateRow c (Pi.single r 1)).det) := by
    refine stronglyMeasurable_matrix_det (stronglyMeasurable_matrix_of_entries fun i j ↦ ?_)
    by_cases hi : i = c
    · subst hi; simp [Matrix.updateRow_self, stronglyMeasurable_const]
    · simp [Matrix.updateRow_ne hi, stronglyMeasurable_matrix_entry hP i j]
  exact hdet.mul hminor

private lemma stronglyMeasurable_barPMat {Ω : Type*} {m : MeasurableSpace Ω} {p : ℕ}
    (β : ℝ) {P : Ω → Matrix (Fin p) (Fin p) ℝ} (hP : StronglyMeasurable[m] P)
    {φ : Ω → EuclideanSpace ℝ (Fin p)} (hφ : StronglyMeasurable[m] φ) :
    StronglyMeasurable[m] (fun ω ↦ barPMat β (P ω) (φ ω)) := by
  have hmulVec : ∀ r : Fin p, StronglyMeasurable[m] (fun ω ↦ ((P ω) *ᵥ (φ ω).ofLp) r) := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ ?_
    exact (stronglyMeasurable_matrix_entry hP r c).mul (stronglyMeasurable_eucl_coord hφ c)
  have hdot : StronglyMeasurable[m] (fun ω ↦ dotProduct (φ ω).ofLp ((P ω) *ᵥ (φ ω).ofLp)) := by
    simp only [dotProduct]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦ ?_
    exact (stronglyMeasurable_eucl_coord hφ r).mul (hmulVec r)
  have hgain : StronglyMeasurable[m] (fun ω ↦ aGain β (P ω) (φ ω)) := by
    have hden : Measurable[m] (fun ω ↦ 1 + β ^ 2 * dotProduct (φ ω).ofLp ((P ω) *ᵥ (φ ω).ofLp)) :=
      measurable_const.add (measurable_const.mul hdot.measurable)
    exact hden.inv.stronglyMeasurable
  have houter : StronglyMeasurable[m]
      (fun ω ↦ Matrix.vecMulVec ((P ω) *ᵥ (φ ω).ofLp) ((P ω) *ᵥ (φ ω).ofLp)) := by
    refine stronglyMeasurable_matrix_of_entries fun r c ↦ ?_
    simp only [Matrix.vecMulVec_apply]
    exact (hmulVec r).mul (hmulVec c)
  have heq : (fun ω ↦ barPMat β (P ω) (φ ω)) =
      fun ω ↦ P ω - (β ^ 2 * aGain β (P ω) (φ ω)) •
        Matrix.vecMulVec ((P ω) *ᵥ (φ ω).ofLp) ((P ω) *ᵥ (φ ω).ofLp) := rfl
  rw [heq]
  exact hP.sub ((stronglyMeasurable_const.mul hgain).smul houter)

private lemma stronglyMeasurable_nextPMat {Ω : Type*} {m : MeasurableSpace Ω} {n p : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {barPs : Fin n → Ω → Matrix (Fin p) (Fin p) ℝ}
    (hbar : ∀ j : Fin n, StronglyMeasurable[m] (barPs j)) (i : Fin n) :
    StronglyMeasurable[m] (fun ω ↦ nextPMat A (fun j ↦ barPs j ω) i) := by
  have hsum : StronglyMeasurable[m] (fun ω ↦ ∑ j : Fin n, A i j • (barPs j ω)⁻¹) := by
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact (stronglyMeasurable_matrix_inv (hbar j)).const_smul (A i j)
  have heq : (fun ω ↦ nextPMat A (fun j ↦ barPs j ω) i) =
      fun ω ↦ (∑ j : Fin n, A i j • (barPs j ω)⁻¹)⁻¹ := rfl
  rw [heq]
  exact stronglyMeasurable_matrix_inv hsum

private lemma stronglyMeasurable_F_comp {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {n p : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) {u : Ω → ℝ} (hu : StronglyMeasurable[ℱ k] u) :
    StronglyMeasurable[ℱ k] (fun ω ↦ assump.F k i ω (u ω)) := by
  have hjoint :
      StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).prod (ℱ k)]
        (Function.uncurry fun x ω ↦ assump.F k i ω x) :=
    @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Ω ℝ ℝ _ _ _ _ _ _ _
      (ℱ k) (fun x ω ↦ assump.F k i ω x)
      (fun ω ↦ continuous_iff_continuousAt.mpr fun x ↦ (assump.hF_deriv k i ω x).continuousAt)
      (fun x ↦ assump.hF_meas k i x)
  exact hjoint.comp_measurable (hu.measurable.prodMk measurable_id)

private lemma stronglyMeasurable_matP_and_thetaEst
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef) (k : ℕ) :
    (∀ i : Fin n, StronglyMeasurable[ℱ k]
        (fun ω ↦ matP comm tp paramSet plant assump.F assump.fMin st0 ω k i)) ∧
      (∀ i : Fin n, StronglyMeasurable[ℱ k]
        (fun ω ↦ thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i)) := by
  induction k with
  | zero =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have heq : (fun ω : Ω ↦ matP comm tp paramSet plant assump.F assump.fMin st0 ω 0 i) =
          fun _ ↦ st0.P i := by funext ω; exact matP_zero _ _ _ _ _ _ _ ω i
      rw [heq]; exact stronglyMeasurable_const
    · have heq : (fun ω : Ω ↦ thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω 0 i) =
          fun _ ↦ st0.theta i := by funext ω; exact thetaEst_zero _ _ _ _ _ _ _ ω i
      rw [heq]; exact stronglyMeasurable_const
  | succ k ih =>
    obtain ⟨hP_k, hθ_k⟩ := ih
    have hbar_k : ∀ j : Fin n, StronglyMeasurable[ℱ k]
        (fun ω ↦ barP comm tp paramSet plant assump.F assump.fMin st0 ω k j) :=
      fun j ↦ stronglyMeasurable_barPMat (betaNode tp assump.fMin j) (hP_k j) (assump.hφ_meas k j)
    have hP_succ : ∀ i : Fin n, StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ matP comm tp paramSet plant assump.F assump.fMin st0 ω (k + 1) i) := fun i ↦ by
      have heq : (fun ω ↦ matP comm tp paramSet plant assump.F assump.fMin st0 ω (k + 1) i) =
          fun ω ↦ nextPMat comm.A
            (fun j ↦ barP comm tp paramSet plant assump.F assump.fMin st0 ω k j) i := by
        funext ω; exact matP_succ _ _ _ _ _ _ _ ω k i
      rw [heq]
      exact (stronglyMeasurable_nextPMat comm.A hbar_k i).mono (ℱ.mono (Nat.le_succ k))
    have hpsi_k : ∀ j : Fin n, StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ psiEst comm tp paramSet plant assump.F assump.fMin st0 ω k j) := by
      intro j
      have harg_k : StronglyMeasurable[ℱ k]
          (fun ω ↦ plant.C - inner ℝ (plant.φ k j ω)
            (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k j)) :=
        stronglyMeasurable_const.sub
          ((innerSL ℝ).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
            ((assump.hφ_meas k j).prodMk (hθ_k j)))
      have hF_k : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ assump.F k j ω (plant.C - inner ℝ (plant.φ k j ω)
            (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k j))) :=
        (stronglyMeasurable_F_comp assump k j harg_k).mono (ℱ.mono (Nat.le_succ k))
      have hsTilde : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ sTildeAt comm tp paramSet plant assump.F assump.fMin st0 ω k j) := by
        have heq : (fun ω ↦ sTildeAt comm tp paramSet plant assump.F assump.fMin st0 ω k j) =
            fun ω ↦ (1 - (tp.p j + tp.q j)) *
              assump.F k j ω (plant.C - inner ℝ (plant.φ k j ω)
                (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k j)) +
              tp.q j - plant.s k j ω := by
          funext ω; simp [sTildeAt_def, sTildeVal_def, real_inner_comm]
        rw [heq]
        exact ((hF_k.const_mul _).add stronglyMeasurable_const).sub (assump.hs_meas k j)
      have hmv_k : ∀ r : Fin p, StronglyMeasurable[ℱ k]
          (fun ω ↦ ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
            (plant.φ k j ω).ofLp) r) := by
        intro r
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ ?_
        exact (stronglyMeasurable_matrix_entry (hP_k j) r c).mul
          (stronglyMeasurable_eucl_coord (assump.hφ_meas k j) c)
      have hgain_k : StronglyMeasurable[ℱ k]
          (fun ω ↦ aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k j) := by
        have hdot : StronglyMeasurable[ℱ k]
            (fun ω ↦ dotProduct (plant.φ k j ω).ofLp
              ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
                (plant.φ k j ω).ofLp)) := by
          simp only [dotProduct]
          refine Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦ ?_
          exact (stronglyMeasurable_eucl_coord (assump.hφ_meas k j) r).mul (hmv_k r)
        have hden : Measurable[ℱ k]
            (fun ω ↦ 1 + (betaNode tp assump.fMin j) ^ 2 *
              dotProduct (plant.φ k j ω).ofLp
                ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
                  (plant.φ k j ω).ofLp)) :=
          measurable_const.add (measurable_const.mul hdot.measurable)
        exact hden.inv.stronglyMeasurable
      have hvec_k : StronglyMeasurable[ℱ k]
          (fun ω ↦ WithLp.toLp 2
            ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
              (plant.φ k j ω).ofLp)) :=
        stronglyMeasurable_toLp_of_coord hmv_k
      have hu : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k j +
            (aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k j *
              betaNode tp assump.fMin j *
              sTildeAt comm tp paramSet plant assump.F assump.fMin st0 ω k j) •
              WithLp.toLp 2 ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
                (plant.φ k j ω).ofLp)) := by
        refine (hθ_k j).mono (ℱ.mono (Nat.le_succ k)) |>.add ?_
        have hsc : StronglyMeasurable[ℱ (k + 1)]
            (fun ω ↦ aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k j *
              betaNode tp assump.fMin j *
              sTildeAt comm tp paramSet plant assump.F assump.fMin st0 ω k j) :=
          (((hgain_k.mono (ℱ.mono (Nat.le_succ k))).mul stronglyMeasurable_const).mul hsTilde)
        exact hsc.smul (hvec_k.mono (ℱ.mono (Nat.le_succ k)))
      have hQ : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ (⟨fun r c ↦
              (barP comm tp paramSet plant assump.F assump.fMin st0 ω k j)⁻¹ r c,
            (barP_posDef hP0 ω k j).inv⟩ : PosDefMat p)) :=
        ((stronglyMeasurable_matrix_to_fn
          (stronglyMeasurable_matrix_inv
            ((hbar_k j).mono (ℱ.mono (Nat.le_succ k))))).measurable.subtype_mk).stronglyMeasurable
      have hpsi_eq : (fun ω ↦ psiEst comm tp paramSet plant assump.F assump.fMin st0 ω k j) =
          fun ω ↦ projQ paramSet.Ω
            (Matrix.of (⟨fun r c ↦
              (barP comm tp paramSet plant assump.F assump.fMin st0 ω k j)⁻¹ r c,
              (barP_posDef hP0 ω k j).inv⟩ : PosDefMat p).1)
            (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k j +
              (aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k j *
                betaNode tp assump.fMin j *
                sTildeAt comm tp paramSet plant assump.F assump.fMin st0 ω k j) •
                WithLp.toLp 2 ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
                  (plant.φ k j ω).ofLp)) := by
        funext ω; rw [psiEst_def, psiVec_def, aGainAt_def]; rfl
      rw [hpsi_eq]
      exact (continuous_weightedProj_paramSet paramSet).comp_stronglyMeasurable (hQ.prodMk hu)
    refine ⟨hP_succ, fun i ↦ ?_⟩
    have heq : (fun ω ↦ thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω (k + 1) i) =
        fun ω ↦ WithLp.toLp 2
          ((matP comm tp paramSet plant assump.F assump.fMin st0 ω (k + 1) i) *ᵥ
            ∑ j : Fin n, comm.A i j •
              ((barP comm tp paramSet plant assump.F assump.fMin st0 ω k j)⁻¹ *ᵥ
                (psiEst comm tp paramSet plant assump.F assump.fMin st0 ω k j).ofLp)) := by
      funext ω; rw [thetaEst_succ, nextThetaVec_def]
    rw [heq]
    refine stronglyMeasurable_toLp_of_coord fun r ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ ?_
    have hPrc : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ matP comm tp paramSet plant assump.F assump.fMin st0 ω (k + 1) i r c) :=
      stronglyMeasurable_matrix_entry (hP_succ i) r c
    have hsumc : StronglyMeasurable[ℱ (k + 1)]
        (fun ω ↦ (∑ j : Fin n, comm.A i j •
          ((barP comm tp paramSet plant assump.F assump.fMin st0 ω k j)⁻¹ *ᵥ
            (psiEst comm tp paramSet plant assump.F assump.fMin st0 ω k j).ofLp)) c) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
      have hbar_inv : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ (barP comm tp paramSet plant assump.F assump.fMin st0 ω k j)⁻¹) :=
        stronglyMeasurable_matrix_inv ((hbar_k j).mono (ℱ.mono (Nat.le_succ k)))
      have hmv : StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ ((barP comm tp paramSet plant assump.F assump.fMin st0 ω k j)⁻¹ *ᵥ
            (psiEst comm tp paramSet plant assump.F assump.fMin st0 ω k j).ofLp) c) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun d _ ↦ ?_
        exact (stronglyMeasurable_matrix_entry hbar_inv c d).mul
          (stronglyMeasurable_eucl_coord (hpsi_k j) d)
      exact hmv.const_mul (comm.A i j)
    exact hPrc.mul hsumc

/-! ### Private Martingale Absorption Bounds -/

private noncomputable def maxGainQuad {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦
    dotProduct (plant.φ k i ω).ofLp
        ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp) /
      (1 + (betaNode tp fMin i) ^ 2 *
        dotProduct (plant.φ k i ω).ofLp
          ((matP comm tp paramSet plant F fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp))

private lemma ae_exists_sum_martThetaTerm_le
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hθ_bound : ∀ (k : ℕ) (i : Fin n) (ω : Ω),
      ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ t : ℕ,
      2 * ∑ k ∈ Finset.range (t + 1),
          martThetaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
        (1 / 2) * (betaBar tp assump.fMin) ^ 2 *
          ∑ k ∈ Finset.range (t + 1),
            predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k + C := by
  let good : ℕ → Set Ω := fun k ↦
    {ω : Ω | ∀ i : Fin n, ‖plant.φ k i ω‖ ≤ assump.M}
  have hgood_meas : ∀ k : ℕ, MeasurableSet[ℱ k] (good k) := fun k ↦ by
    have heq : good k = ⋂ i : Fin n, {ω : Ω | ‖plant.φ k i ω‖ ≤ assump.M} := by
      ext ω; simp [good]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (assump.hφ_meas k i).norm.measurable measurable_const
  let Xraw : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    WithLp.toLp 2 fun i : Fin n ↦
      betaNode tp assump.fMin i *
        inner ℝ (plant.φ k i ω)
          (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i)
  have hXraw_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (Xraw k) := fun k ↦ by
    refine stronglyMeasurable_toLp_of_coord fun i ↦ ?_
    have hθ_meas := (stronglyMeasurable_matP_and_thetaEst assump hP0 k).2 i
    have herr_meas : StronglyMeasurable[ℱ k]
        (fun ω ↦ thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i) :=
      hθ_meas.sub stronglyMeasurable_const
    exact ((innerSL ℝ).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
      ((assump.hφ_meas k i).prodMk herr_meas)).const_mul (betaNode tp assump.fMin i)
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    by classical exact if ω ∈ good k then Xraw k ω else 0
  have hX_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (X k) := fun k ↦ by
    classical
    exact (hXraw_meas k).ite (hgood_meas k) stronglyMeasurable_const
  have hβ_pos : 0 < betaBar tp assump.fMin := betaBar_pos tp assump.hfMin_pos
  have hLθ_nn : 0 ≤ assump.Lθ := paramSet.hL_nonneg.trans assump.hL_le
  let B : ℝ := Real.sqrt (n : ℝ) * (betaBar tp assump.fMin * assump.M * (2 * assump.Lθ))
  have hB_nn : 0 ≤ B :=
    mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg hβ_pos.le assump.hM_pos.le) (mul_nonneg zero_le_two hLθ_nn))
  have hX_bdd : ∀ (k : ℕ) (ω : Ω), ‖X k ω‖ ≤ B := fun k ω ↦ by
    classical
    dsimp only [X]
    split_ifs with hω
    · dsimp only [B]
      have hC_nn : 0 ≤ betaBar tp assump.fMin * assump.M * (2 * assump.Lθ) :=
        mul_nonneg (mul_nonneg hβ_pos.le assump.hM_pos.le) (mul_nonneg zero_le_two hLθ_nn)
      rw [← Real.sqrt_sq hC_nn, ← Real.sqrt_mul (Nat.cast_nonneg n)]
      refine Real.le_sqrt_of_sq_le ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin n,
          ‖(Xraw k ω).ofLp i‖ ^ 2 ≤
            (betaBar tp assump.fMin * assump.M * (2 * assump.Lθ)) ^ 2 := fun i ↦ by
        rw [Real.norm_eq_abs, sq_abs]
        have hβ_eq : (betaNode tp assump.fMin i) ^ 2 = (betaBar tp assump.fMin) ^ 2 :=
          betaNode_sq tp assump.fMin i
        have herr_le :
            ‖thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ 2 * assump.Lθ := by
          rw [thetaErr_def]
          have hθ_true : ‖plant.θ‖ ≤ assump.Lθ :=
            (paramSet.hL_bound plant.θ assump.hθ_mem).trans assump.hL_le
          linarith [norm_sub_le
            (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i) plant.θ,
            hθ_bound k i ω]
        have hcs :
            |inner ℝ (plant.φ k i ω)
              (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i)| ≤
              assump.M * (2 * assump.Lθ) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hω i) herr_le (norm_nonneg _) assump.hM_pos.le)
        have hcs_sq :
            (inner ℝ (plant.φ k i ω)
              (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i)) ^ 2 ≤
              (assump.M * (2 * assump.Lθ)) ^ 2 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (inner ℝ (plant.φ k i ω)
            (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i))]
        have heq_sq : ((Xraw k ω).ofLp i) ^ 2 =
            (betaBar tp assump.fMin) ^ 2 *
              (inner ℝ (plant.φ k i ω)
                (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i)) ^ 2 := by
          simp only [Xraw, mul_pow, hβ_eq]
        rw [heq_sq]
        calc
          (betaBar tp assump.fMin) ^ 2 *
              (inner ℝ (plant.φ k i ω)
                (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω k i)) ^ 2
              ≤ (betaBar tp assump.fMin) ^ 2 * (assump.M * (2 * assump.Lθ)) ^ 2 :=
                mul_le_mul_of_nonneg_left hcs_sq (sq_nonneg _)
          _ = (betaBar tp assump.fMin * assump.M * (2 * assump.Lθ)) ^ 2 := by ring
      calc
        ∑ i : Fin n, ‖(Xraw k ω).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin n, (betaBar tp assump.fMin * assump.M * (2 * assump.Lθ)) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * (betaBar tp assump.fMin * assump.M * (2 * assump.Lθ)) ^ 2 := by simp
    · simpa only [norm_zero] using hB_nn
  have hmd := (isMartingaleDifference_stackedXi assump).ae_eventually_abs_sum_inner_le
    ⟨Real.sqrt (n : ℝ), norm_stackedXi_le assump⟩ hX_meas (fun _ ↦ ⟨B, hX_bdd _⟩)
  filter_upwards [hmd, assump.hφ_bound] with ω hω hφ_all
  obtain ⟨C₀, hC₀⟩ := hω (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨2 * C₀, fun t ↦ ?_⟩
  have hX_eq : ∀ k : ℕ, X k ω = Xraw k ω := fun k ↦ by
    classical
    have hgood : ω ∈ good k := hφ_all k
    simp [X, hgood]
  have hinner_eq : ∀ k : ℕ,
      inner ℝ (X k ω) (stackedXi tp plant assump.F ω k) =
        martThetaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k := fun k ↦ by
    rw [hX_eq k, martThetaTerm_def, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Xraw, stackedXi_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hnorm_eq : ∀ k : ℕ,
      ‖X k ω‖ ^ 2 =
        (betaBar tp assump.fMin) ^ 2 *
          predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k := fun k ↦ by
    rw [hX_eq k, EuclideanSpace.norm_sq_eq, predErrorTerm_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Xraw, Real.norm_eq_abs, sq_abs, mul_pow, betaNode_sq]
  have hbound := hC₀ (t + 1)
  simp_rw [hinner_eq, hnorm_eq, ← Finset.mul_sum] at hbound
  have habs := le_abs_self
    (∑ k ∈ Finset.range (t + 1),
      martThetaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k)
  linarith

private lemma ae_exists_sum_martGammaTerm_le
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, ∀ t : ℕ,
      2 * ∑ k ∈ Finset.range (t + 1),
          martGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
        2 * (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
          ((betaBar tp assump.fMin)⁻¹ ^ 2 *
            (Real.log
              (blockP comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1))⁻¹.det -
              Real.log
                (blockP comm tp paramSet plant assump.F assump.fMin st0 ω 0)⁻¹.det)) + C := by
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin n) := fun k ω ↦
    WithLp.toLp 2 fun i : Fin n ↦
      (betaNode tp assump.fMin i) ^ 2 *
        aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
        dotProduct (plant.φ k i ω).ofLp
          ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
            (plant.φ k i ω).ofLp) *
        gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i
  have hX_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (X k) := fun k ↦ by
    obtain ⟨hP_k, hθ_k⟩ := stronglyMeasurable_matP_and_thetaEst assump hP0 k
    refine stronglyMeasurable_toLp_of_coord fun i ↦ ?_
    have hdot : StronglyMeasurable[ℱ k]
        (fun ω ↦ dotProduct (plant.φ k i ω).ofLp
          ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
            (plant.φ k i ω).ofLp)) := by
      simp only [dotProduct]
      refine Finset.stronglyMeasurable_fun_sum Finset.univ fun r _ ↦ ?_
      have hφr := stronglyMeasurable_eucl_coord (assump.hφ_meas k i) r
      have hmv : StronglyMeasurable[ℱ k]
          (fun ω ↦ ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
            (plant.φ k i ω).ofLp) r) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦ ?_
        have hPrc := stronglyMeasurable_matrix_entry (hP_k i) r c
        have hφc := stronglyMeasurable_eucl_coord (assump.hφ_meas k i) c
        exact hPrc.mul hφc
      exact hφr.mul hmv
    have hgain : StronglyMeasurable[ℱ k]
        (fun ω ↦ aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i) :=
      (stronglyMeasurable_const.add
        (stronglyMeasurable_const.mul hdot)).measurable.inv.stronglyMeasurable
    have hγ : StronglyMeasurable[ℱ k]
        (fun ω ↦ gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i) := by
      have harg1 : StronglyMeasurable[ℱ k]
          (fun ω ↦ plant.C - inner ℝ (plant.φ k i ω)
            (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i)) :=
        stronglyMeasurable_const.sub
          ((innerSL ℝ).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
            ((assump.hφ_meas k i).prodMk (hθ_k i)))
      have harg2 : StronglyMeasurable[ℱ k]
          (fun ω ↦ plant.C - inner ℝ (plant.φ k i ω) plant.θ) :=
        stronglyMeasurable_const.sub
          ((innerSL ℝ).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
            ((assump.hφ_meas k i).prodMk stronglyMeasurable_const))
      have heq : (fun ω ↦ gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i) =
          fun ω ↦ (1 - (tp.p i + tp.q i)) *
            (assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω)
              (thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i)) -
              assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ)) := by
        ext ω; rw [gammaBias_def]
      rw [heq]
      exact ((stronglyMeasurable_F_comp assump k i harg1).sub
        (stronglyMeasurable_F_comp assump k i harg2)).const_mul _
    exact ((hgain.const_mul ((betaNode tp assump.fMin i) ^ 2)).mul hdot).mul hγ
  have hcoord_bound : ∀ (k : ℕ) (ω : Ω) (i : Fin n),
      0 ≤ (betaNode tp assump.fMin i) ^ 2 *
          aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
          dotProduct (plant.φ k i ω).ofLp
            ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
              (plant.φ k i ω).ofLp) ∧
        (betaNode tp assump.fMin i) ^ 2 *
            aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
            dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                (plant.φ k i ω).ofLp) ≤ 1 := fun k ω i ↦ by
    set q := dotProduct (plant.φ k i ω).ofLp
      ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ (plant.φ k i ω).ofLp)
    have hq_nn : 0 ≤ q := by
      simpa only [RCLike.re_to_real, star_trivial] using
        (matP_posDef hP0 ω k i).posSemidef.re_dotProduct_nonneg (plant.φ k i ω).ofLp
    have hden_pos : 0 < 1 + (betaNode tp assump.fMin i) ^ 2 * q := by
      nlinarith [sq_nonneg (betaNode tp assump.fMin i)]
    have heq : (betaNode tp assump.fMin i) ^ 2 *
        aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i * q =
        ((betaNode tp assump.fMin i) ^ 2 * q) / (1 + (betaNode tp assump.fMin i) ^ 2 * q) := by
      rw [aGainAt_def, aGain_def]; ring
    rw [heq]
    refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) hq_nn) hden_pos.le,
      (div_le_one hden_pos).mpr (by linarith)⟩
  have hX_bdd : ∀ (k : ℕ) (ω : Ω), ‖X k ω‖ ≤ Real.sqrt (n : ℝ) := fun k ω ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n, ‖(X k ω).ofLp i‖ ^ 2 ≤ (1 : ℝ) := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      obtain ⟨hc0, hc1⟩ := hcoord_bound k ω i
      have hγ := abs_gammaBias_le_one assump st0 ω k i
      have hγ_sq :
          (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i)]
      have hsq_le : ((X k ω).ofLp i) ^ 2 ≤ 1 ^ 2 := by
        have habs : |(X k ω).ofLp i| ≤ 1 := by
          simp only [X, abs_mul, abs_of_nonneg hc0]
          nlinarith [abs_nonneg (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i)]
        rw [← sq_abs]
        nlinarith [abs_nonneg ((X k ω).ofLp i)]
      linarith
    calc
      ∑ i : Fin n, ‖(X k ω).ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) := by simp
  have hmd := (isMartingaleDifference_stackedXi assump).ae_eventually_abs_sum_inner_le
    ⟨Real.sqrt (n : ℝ), norm_stackedXi_le assump⟩ hX_meas (fun _ ↦ ⟨Real.sqrt (n : ℝ), hX_bdd _⟩)
  have hlogdet := fun ω t ↦ sum_max_gain_quad_le_log_det (comm := comm) (tp := tp)
    (paramSet := paramSet) (plant := plant) (F := assump.F) assump.hfMin_pos hP0 ω t
  filter_upwards [hmd] with ω hω
  obtain ⟨C₀, hC₀⟩ := hω zero_lt_one
  refine ⟨2 * C₀, fun t ↦ ?_⟩
  have hinner_eq : ∀ k : ℕ,
      inner ℝ (X k ω) (stackedXi tp plant assump.F ω k) =
        martGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k := fun k ↦ by
    rw [martGammaTerm_def, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [X, stackedXi_apply, RCLike.inner_apply, conj_trivial]
    ring
  have hnorm_le : ∀ k : ℕ,
      ‖X k ω‖ ^ 2 ≤
        (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
          maxGainQuad comm tp paramSet plant assump.F assump.fMin st0 ω k := fun k ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n,
        ‖(X k ω).ofLp i‖ ^ 2 ≤
          (betaBar tp assump.fMin) ^ 2 *
            maxGainQuad comm tp paramSet plant assump.F assump.fMin st0 ω k := fun i ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      obtain ⟨hc0, hc1⟩ := hcoord_bound k ω i
      have hγ := abs_gammaBias_le_one assump st0 ω k i
      have hγ_sq :
          (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i)]
      have hsup :
          (betaNode tp assump.fMin i) ^ 2 *
              aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
              dotProduct (plant.φ k i ω).ofLp
                ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                  (plant.φ k i ω).ofLp) ≤
            (betaBar tp assump.fMin) ^ 2 *
              maxGainQuad comm tp paramSet plant assump.F assump.fMin st0 ω k := by
        rw [betaNode_sq, aGainAt_def, aGain_def, mul_assoc, inv_mul_eq_div]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        exact Finset.le_sup'
          (fun j : Fin n ↦
            dotProduct (plant.φ k j ω).ofLp
                ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
                  (plant.φ k j ω).ofLp) /
              (1 + (betaNode tp assump.fMin j) ^ 2 *
                dotProduct (plant.φ k j ω).ofLp
                  ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k j) *ᵥ
                    (plant.φ k j ω).ofLp)))
          (Finset.mem_univ i)
      have heq_sq : ((X k ω).ofLp i) ^ 2 =
          ((betaNode tp assump.fMin i) ^ 2 *
            aGainAt comm tp paramSet plant assump.F assump.fMin st0 ω k i *
            dotProduct (plant.φ k i ω).ofLp
              ((matP comm tp paramSet plant assump.F assump.fMin st0 ω k i) *ᵥ
                (plant.φ k i ω).ofLp)) ^ 2 *
            (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i) ^ 2 := by
        simp only [X, mul_pow]
      rw [heq_sq]
      nlinarith [sq_nonneg (gammaBias comm tp paramSet plant assump.F assump.fMin st0 ω k i)]
    calc
      ∑ i : Fin n, ‖(X k ω).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin n,
              (betaBar tp assump.fMin) ^ 2 *
                maxGainQuad comm tp paramSet plant assump.F assump.fMin st0 ω k :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
            maxGainQuad comm tp paramSet plant assump.F assump.fMin st0 ω k := by
          simp [mul_assoc]
  have hbound := hC₀ (t + 1)
  simp_rw [hinner_eq] at hbound
  have habs := le_abs_self
    (∑ k ∈ Finset.range (t + 1),
      martGammaTerm comm tp paramSet plant assump.F assump.fMin st0 ω k)
  have hsum_X : ∑ k ∈ Finset.range (t + 1), ‖X k ω‖ ^ 2 ≤
      (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
        ((betaBar tp assump.fMin)⁻¹ ^ 2 *
          (Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1))⁻¹.det -
            Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω 0)⁻¹.det)) := by
    calc
      ∑ k ∈ Finset.range (t + 1), ‖X k ω‖ ^ 2
          ≤ ∑ k ∈ Finset.range (t + 1),
              (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
                maxGainQuad comm tp paramSet plant assump.F assump.fMin st0 ω k :=
            Finset.sum_le_sum fun k _ ↦ hnorm_le k
      _ = (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
            ∑ k ∈ Finset.range (t + 1),
              maxGainQuad comm tp paramSet plant assump.F assump.fMin st0 ω k := by
          rw [← Finset.mul_sum]
      _ ≤ (n : ℝ) * (betaBar tp assump.fMin) ^ 2 *
            ((betaBar tp assump.fMin)⁻¹ ^ 2 *
              (Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1))⁻¹.det -
                Real.log (blockP comm tp paramSet plant assump.F assump.fMin st0 ω 0)⁻¹.det)) :=
          mul_le_mul_of_nonneg_left (hlogdet ω t) (by positivity)
  linarith

/-! ### Private Deterministic Positivity and Log-Excitation Comparison Helpers -/

private lemma excitLevel_mono {Ω : Type*} {n p : ℕ} [NeZero n] [NeZero p]
    (plant : LinearBinaryPlant Ω n p) (P0 : Fin n → Matrix (Fin p) (Fin p) ℝ) (ω : Ω) :
    Monotone (excitLevel plant P0 ω) := by
  intro s t hst
  simp only [excitLevel_def, add_le_add_iff_left]
  refine Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.add_le_add_right hst 1))
      (fun k _ _ ↦ sq_nonneg _)

private lemma one_lt_excitLevel {Ω : Type*} {n p : ℕ} [NeZero n] [NeZero p]
    (plant : LinearBinaryPlant Ω n p) (P0 : Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (P0 i))
    (ω : Ω) (t : ℕ) :
    1 < excitLevel plant P0 ω t ∧
      0 < Real.log (excitLevel plant P0 ω 0) ∧
      Real.log (excitLevel plant P0 ω 0) ≤ Real.log (excitLevel plant P0 ω t) := by
  have h0 : 1 < excitLevel plant P0 ω 0 := by
    rw [excitLevel_def]
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ k ∈ Finset.range 1, ‖plant.φ k i ω‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have ht : 1 < excitLevel plant P0 ω t := h0.trans_le (excitLevel_mono plant P0 ω (Nat.zero_le t))
  have hlog0 : 0 < Real.log (excitLevel plant P0 ω 0) := Real.log_pos h0
  have hlogt : Real.log (excitLevel plant P0 ω 0) ≤ Real.log (excitLevel plant P0 ω t) :=
    Real.log_le_log (zero_lt_one.trans h0) (excitLevel_mono plant P0 ω (Nat.zero_le t))
  exact ⟨ht, hlog0, hlogt⟩

private lemma log_det_sub_le_mul_log_excitLevel
    {Ω : Type*} {n p : ℕ} [NeZero n] [NeZero p]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ} (hfMin : 0 < fMin)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Ω) (t : ℕ),
      4 * (n : ℝ) * (betaBar tp fMin) ^ 2 *
          ((betaBar tp fMin)⁻¹ ^ 2 *
            (Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det -
              Real.log (blockP comm tp paramSet plant F fMin st0 ω 0)⁻¹.det)) ≤
        C * Real.log (excitLevel plant st0.P ω t) := by
  let r₀ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i)
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hP0_eig
  let c₀ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i)⁻¹
  have hc₀_pos : 0 < c₀ := by
    have h0 : (0 : Fin n) ∈ Finset.univ := Finset.mem_univ 0
    have heig0 : 0 < realMaxEig (st0.P 0)⁻¹ := by
      have hsym : (st0.P 0)⁻¹.IsSymm := by
        simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using
          (hP0 0).inv.isHermitian.eq
      rw [realMaxEig_def]
      have hH := Matrix.isHermitian_iff_isSymm.mpr hsym
      have heq : (isHermitian_symPart (st0.P 0)⁻¹).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
          hH.maxEigenvalue := by
        rw [Matrix.IsHermitian.maxEigenvalue_def]
        congr 1
        exact symPart_of_isSymm hsym
      rw [heq]
      exact lt_of_lt_of_le ((hP0 0).inv.eigenvalues_pos ⟨0, Nat.pos_of_ne_zero (NeZero.ne p)⟩)
        (hH.eigenvalues_le_maxEigenvalue _)
    exact heig0.trans_le (Finset.le_sup' (fun i : Fin n ↦ realMaxEig (st0.P i)⁻¹) h0)
  have hβ_pos : 0 < betaBar tp fMin := betaBar_pos tp hfMin
  let κ : ℝ := max (c₀ / r₀) ((betaBar tp fMin) ^ 2) + 1
  have hκ_ge_one : 1 ≤ κ := by
    have : 0 ≤ max (c₀ / r₀) ((betaBar tp fMin) ^ 2) := le_max_of_le_left (by positivity)
    linarith
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ_ge_one
  have hlogκ_nn : 0 ≤ Real.log κ := Real.log_nonneg hκ_ge_one
  have hdet0_eq : ∀ ω : Ω,
      (blockP comm tp paramSet plant F fMin st0 ω 0)⁻¹.det =
        (blockDiagSquare fun i : Fin n ↦ st0.P i)⁻¹.det := fun ω ↦ by
    have hmat0 : blockP comm tp paramSet plant F fMin st0 ω 0 =
        blockDiagSquare fun i : Fin n ↦ st0.P i := by
      ext ⟨i, r⟩ ⟨j, c⟩
      simp [blockP_apply, blockDiagSquare_apply, matP_zero]
    rw [hmat0]
  let d₀ := Real.log (blockDiagSquare fun i : Fin n ↦ st0.P i)⁻¹.det
  have hlog_r₀ : 0 < Real.log r₀ := Real.log_pos hP0_eig
  let npR : ℝ := ((n * p : ℕ) : ℝ)
  let C : ℝ := 4 * (n : ℝ) * (npR * (1 + Real.log κ / Real.log r₀) + max (-d₀) 0 / Real.log r₀)
  refine ⟨C, by positivity, fun ω t ↦ ?_⟩
  obtain ⟨_, hlog_e0, hlog_e_mono⟩ := one_lt_excitLevel plant st0.P hP0_eig ω t
  have hlog_r₀_le : Real.log r₀ ≤ Real.log (excitLevel plant st0.P ω t) := by
    refine (Real.log_le_log hr₀_pos ?_).trans hlog_e_mono
    rw [excitLevel_def]
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ k ∈ Finset.range 1, ‖plant.φ k i ω‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hlogdet := log_det_blockP_inv_le (comm := comm) (tp := tp) (paramSet := paramSet)
    (plant := plant) (F := F) (fMin := fMin) hP0 ω t
  have hmat0 : (Finset.univ.sup' Finset.univ_nonempty
      fun i : Fin n ↦ realMaxEig (matP comm tp paramSet plant F fMin st0 ω 0 i)⁻¹) = c₀ := by
    simp only [c₀, matP_zero]
  rw [hmat0] at hlogdet
  set Sφ := ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1), ‖plant.φ k j ω‖ ^ 2
  have hSφ_nn : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have harg_pos : 0 < c₀ + (betaBar tp fMin) ^ 2 * Sφ := by positivity
  have harg_le : c₀ + (betaBar tp fMin) ^ 2 * Sφ ≤ κ * excitLevel plant st0.P ω t := by
    rw [excitLevel_def]
    change c₀ + (betaBar tp fMin) ^ 2 * Sφ ≤ κ * (r₀ + Sφ)
    have hc₀_le : c₀ ≤ κ * r₀ := by
      have h1 : c₀ / r₀ ≤ κ := (le_max_left _ _).trans (by linarith)
      exact (div_le_iff₀ hr₀_pos).mp h1
    have hβ_le : (betaBar tp fMin) ^ 2 ≤ κ := (le_max_right _ _).trans (by linarith)
    nlinarith
  have hlog_arg :
      Real.log (c₀ + (betaBar tp fMin) ^ 2 * Sφ) ≤
        (1 + Real.log κ / Real.log r₀) * Real.log (excitLevel plant st0.P ω t) := by
    have h1 := (Real.log_le_log harg_pos harg_le).trans_eq
      (Real.log_mul hκ_pos.ne'
        (zero_lt_one.trans (one_lt_excitLevel plant st0.P hP0_eig ω t).1).ne')
    have h2 :
        Real.log κ ≤ (Real.log κ / Real.log r₀) * Real.log (excitLevel plant st0.P ω t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog_r₀]
      exact mul_le_mul_of_nonneg_left hlog_r₀_le hlogκ_nn
    linarith
  have hcancel : (betaBar tp fMin) ^ 2 * ((betaBar tp fMin)⁻¹ ^ 2 *
      (Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det -
        Real.log (blockP comm tp paramSet plant F fMin st0 ω 0)⁻¹.det)) =
      Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det - d₀ := by
    rw [hdet0_eq ω]
    dsimp only [d₀]
    have hβne : betaBar tp fMin ≠ 0 := hβ_pos.ne'
    field_simp [hβne]
  have hneg_d₀ : -d₀ ≤ (max (-d₀) 0 / Real.log r₀) * Real.log (excitLevel plant st0.P ω t) := by
    have h1 : -d₀ ≤ max (-d₀) 0 := le_max_left _ _
    have h2 :
        max (-d₀) 0 ≤ (max (-d₀) 0 / Real.log r₀) * Real.log (excitLevel plant st0.P ω t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog_r₀]
      exact mul_le_mul_of_nonneg_left hlog_r₀_le (le_max_right _ _)
    linarith
  calc
    4 * (n : ℝ) * (betaBar tp fMin) ^ 2 *
        ((betaBar tp fMin)⁻¹ ^ 2 *
          (Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det -
            Real.log (blockP comm tp paramSet plant F fMin st0 ω 0)⁻¹.det))
        = 4 * (n : ℝ) *
            (Real.log (blockP comm tp paramSet plant F fMin st0 ω (t + 1))⁻¹.det - d₀) := by
          linear_combination 4 * (n : ℝ) * hcancel
    _ ≤ 4 * (n : ℝ) *
          (npR * ((1 + Real.log κ / Real.log r₀) * Real.log (excitLevel plant st0.P ω t)) +
            (max (-d₀) 0 / Real.log r₀) * Real.log (excitLevel plant st0.P ω t)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hnp_nn : 0 ≤ npR := Nat.cast_nonneg _
          nlinarith
    _ = C * Real.log (excitLevel plant st0.P ω t) := by
          dsimp only [C]; ring

private lemma lyapunovEnergy_nonneg {Ω : Type*} {n p : ℕ} [NeZero n]
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    {F : ℕ → Fin n → Ω → ℝ → ℝ} {fMin : ℝ}
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (ω : Ω) (k : ℕ) :
    0 ≤ lyapunovEnergy comm tp paramSet plant F fMin st0 ω k := by
  rw [lyapunovEnergy_def]
  simpa only [RCLike.re_to_real, star_trivial] using
    (blockP_posDef hP0 ω k).inv.posSemidef.re_dotProduct_nonneg
      (stackedThetaErr comm tp paramSet plant F fMin st0 ω k).ofLp

private lemma predErrorTerm_nonneg {Ω : Type*} {n p : ℕ} [NeZero n]
    (comm : CommunicationGraph n) (tp : TamperingParams n)
    (paramSet : ParameterSet p) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (fMin : ℝ)
    (st0 : ATCState n p) (ω : Ω) (k : ℕ) :
    0 ≤ predErrorTerm comm tp paramSet plant F fMin st0 ω k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma lambdaMinCooperative_pos {Ω : Type*} {n p : ℕ} [NeZero n] [NeZero p]
    (comm : CommunicationGraph n) (plant : LinearBinaryPlant Ω n p)
    {P0 : Fin n → Matrix (Fin p) (Fin p) ℝ} (hP0 : ∀ i : Fin n, (P0 i).PosDef)
    (ω : Ω) (t : ℕ) :
    0 < lambdaMinCooperative comm plant P0 ω t := by
  let Mcoop : Matrix (Fin p) (Fin p) ℝ :=
    (∑ j : Fin n, (P0 j)⁻¹) +
      ∑ j : Fin n, ∑ k ∈ Finset.range (t + 1 - (graphDiameter comm.G - 1)),
        Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp
  have hM_pd : Mcoop.PosDef := by
    have hP0_sum : (∑ j : Fin n, (P0 j)⁻¹).PosDef :=
      Matrix.PosDef.finset_sum Finset.univ_nonempty fun j _ ↦ (hP0 j).inv
    have hphi_sum :
        (∑ j : Fin n, ∑ k ∈ Finset.range (t + 1 - (graphDiameter comm.G - 1)),
          Matrix.vecMulVec (plant.φ k j ω).ofLp (plant.φ k j ω).ofLp).PosSemidef := by
      refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun j _ ↦ ?_
      refine Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        Matrix.PosSemidef.zero fun k _ ↦ ?_
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (plant.φ k j ω).ofLp
    exact hP0_sum.add_posSemidef hphi_sum
  have hM_symm : Mcoop.IsSymm := by
    simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hM_pd.isHermitian.eq
  have heig_eq : lambdaMinCooperative comm plant P0 ω t =
      (Matrix.isHermitian_iff_isSymm.mpr hM_symm).minEigenvalue := by
    rw [lambdaMinCooperative_def, realMinEig_def,
      Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last]
    have hsym_eq : symPart Mcoop = Mcoop := symPart_of_isSymm hM_symm
    have hcongr : ∀ {A B : Matrix (Fin p) (Fin p) ℝ} (h : A = B)
        (hA : A.IsHermitian) (hB : B.IsHermitian),
        hA.eigenvalues₀ ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
          hB.eigenvalues₀ ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
      intro A B h; subst h; intro _ _; rfl
    rw [← hcongr hsym_eq (isHermitian_symPart Mcoop)
      (Matrix.isHermitian_iff_isSymm.mpr hM_symm)]
    exact congrArg (isHermitian_symPart Mcoop).eigenvalues₀ (Fin.ext (by simp))
  rw [heig_eq]
  exact hM_pd.minEigenvalue_pos

/-! ### Main Convergence Theorems (Section 3) -/

/-- **Theorem 3.1 (`thm:growth`, Almost-sure logarithmic growth bounds)**: under the standing
stochastic model assumptions, local identifiability `p_i + q_i ≠ 1`, initial excitation scale
`1 < max_{i ∈ [n]} λ_max(P_{0,i})`, and uniform iterate norm bound `‖θ_{k,i}‖ ≤ L_θ`, both the
cumulative prediction error `∑_{k=0}^t E_k` and the Lyapunov energy `V_{t+1}` grow at most
logarithmically in `r_t = max_i λ_max(P_{0,i}) + ∑_{i=1}^n ∑_{k=0}^t ‖φ_{k,i}‖^2` almost surely. -/
theorem theorem_growth_bounds
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n] [NeZero p]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i))
    (hθ_bound : ∀ (k : ℕ) (i : Fin n) (ω : Ω),
      ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ) :
    (∀ᵐ ω ∂μ,
      (fun t ↦ ∑ k ∈ Finset.range (t + 1),
          predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k) =O[atTop]
        fun t ↦ Real.log (excitLevel plant st0.P ω t)) ∧
    (∀ᵐ ω ∂μ,
      (fun t ↦ lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)) =O[atTop]
        fun t ↦ Real.log (excitLevel plant st0.P ω t)) := by
  obtain ⟨C_log, hC_log_nn, hlog_bound⟩ :=
    log_det_sub_le_mul_log_excitLevel (comm := comm) (tp := tp) (paramSet := paramSet)
      (plant := plant) (F := assump.F) assump.hfMin_pos hP0 hP0_eig
  have hβ_pos : 0 < betaBar tp assump.fMin := betaBar_pos tp assump.hfMin_pos
  have hhalf_pos : 0 < (1 / 2 : ℝ) * (betaBar tp assump.fMin) ^ 2 := by positivity
  have hmaster : ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℕ,
      lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) +
        (1 / 2 : ℝ) * (betaBar tp assump.fMin) ^ 2 *
          ∑ k ∈ Finset.range (t + 1),
            predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
        K * Real.log (excitLevel plant st0.P ω t) := by
    filter_upwards [assump.hφ_bound, ae_exists_sum_martThetaTerm_le assump hP0 hθ_bound,
      ae_exists_sum_martGammaTerm_le assump hP0] with ω hφ_all ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    obtain ⟨_, hlog_e0, hlog_e_mono⟩ := one_lt_excitLevel plant st0.P hP0_eig ω 0
    let V0 := lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω 0
    let C_rem := max (C₁ + C₂ + V0) 0
    have hC_rem_nn : 0 ≤ C_rem := le_max_right _ _
    let K := C_log + C_rem / Real.log (excitLevel plant st0.P ω 0)
    refine ⟨K, by positivity, fun t ↦ ?_⟩
    have htele := lyapunov_telescoping_bound assump hP0 ω t
      (fun k _ i ↦ hθ_bound k i ω) (fun k _ i ↦ hφ_all k i)
    have hlog_t := hlog_bound ω t
    obtain ⟨_, _, hlog_mono_t⟩ := one_lt_excitLevel plant st0.P hP0_eig ω t
    have hrem_le : C₁ + C₂ + V0 ≤
        (C_rem / Real.log (excitLevel plant st0.P ω 0)) *
          Real.log (excitLevel plant st0.P ω t) := by
      have h1 : C₁ + C₂ + V0 ≤ C_rem := le_max_left _ _
      have h2 : C_rem ≤ (C_rem / Real.log (excitLevel plant st0.P ω 0)) *
          Real.log (excitLevel plant st0.P ω t) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog_e0]
        exact mul_le_mul_of_nonneg_left hlog_mono_t hC_rem_nn
      linarith
    have hC₁_t := hC₁ t
    have hC₂_t := hC₂ t
    have hsum_ineq :
        lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) +
          (1 / 2 : ℝ) * (betaBar tp assump.fMin) ^ 2 *
            ∑ k ∈ Finset.range (t + 1),
              predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k ≤
          C_log * Real.log (excitLevel plant st0.P ω t) +
            (C_rem / Real.log (excitLevel plant st0.P ω 0)) *
              Real.log (excitLevel plant st0.P ω t) := by
      linarith
    calc
      lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) +
          (1 / 2 : ℝ) * (betaBar tp assump.fMin) ^ 2 *
            ∑ k ∈ Finset.range (t + 1),
              predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k
          ≤ C_log * Real.log (excitLevel plant st0.P ω t) +
              (C_rem / Real.log (excitLevel plant st0.P ω 0)) *
                Real.log (excitLevel plant st0.P ω t) := hsum_ineq
      _ = K * Real.log (excitLevel plant st0.P ω t) := by dsimp only [K]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hmaster] with ω ⟨K, hK0, hK⟩
    refine Asymptotics.IsBigO.of_bound (K / ((1 / 2 : ℝ) * (betaBar tp assump.fMin) ^ 2))
      (Eventually.of_forall fun t ↦ ?_)
    obtain ⟨_, hlog0, hlog_mono⟩ := one_lt_excitLevel plant st0.P hP0_eig ω t
    have hlog_pos : 0 < Real.log (excitLevel plant st0.P ω t) := hlog0.trans_le hlog_mono
    have hV_nn := lyapunovEnergy_nonneg (comm := comm) (tp := tp) (paramSet := paramSet)
      (plant := plant) (F := assump.F) (fMin := assump.fMin) hP0 ω (t + 1)
    have hE_nn : 0 ≤ ∑ k ∈ Finset.range (t + 1),
        predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k :=
      Finset.sum_nonneg fun k _ ↦ predErrorTerm_nonneg _ _ _ _ _ _ _ ω k
    rw [Real.norm_of_nonneg hE_nn, Real.norm_of_nonneg hlog_pos.le, div_mul_eq_mul_div,
      le_div_iff₀ hhalf_pos]
    have hKt := hK t
    linarith
  · filter_upwards [hmaster] with ω ⟨K, hK0, hK⟩
    refine Asymptotics.IsBigO.of_bound K (Eventually.of_forall fun t ↦ ?_)
    obtain ⟨_, hlog0, hlog_mono⟩ := one_lt_excitLevel plant st0.P hP0_eig ω t
    have hlog_pos : 0 < Real.log (excitLevel plant st0.P ω t) := hlog0.trans_le hlog_mono
    have hV_nn := lyapunovEnergy_nonneg (comm := comm) (tp := tp) (paramSet := paramSet)
      (plant := plant) (F := assump.F) (fMin := assump.fMin) hP0 ω (t + 1)
    have hE_nn : 0 ≤ ∑ k ∈ Finset.range (t + 1),
        predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k :=
      Finset.sum_nonneg fun k _ ↦ predErrorTerm_nonneg _ _ _ _ _ _ _ ω k
    rw [Real.norm_of_nonneg hV_nn, Real.norm_of_nonneg hlog_pos.le]
    have hKt := hK t
    nlinarith

/-- **Theorem 3.1 (`thm:growth`) for scalar parameters (`p = 1`)**: when `p = 1` and
`θ_{0,i} ∈ Ω` for all `i`, the uniform norm bound `‖θ_{k,i}‖ ≤ L ≤ L_θ` holds unconditionally
by `norm_thetaEst_le_of_dim_one`, so literal Assumption 3 (`L_θ = L`) suffices without an
additional iterate-boundedness hypothesis. -/
theorem theorem_growth_bounds_dim_one
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n] [NeZero p]
    (hp : p = 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i))
    (hθ0 : ∀ i : Fin n, st0.theta i ∈ paramSet.Ω) :
    (∀ᵐ ω ∂μ,
      (fun t ↦ ∑ k ∈ Finset.range (t + 1),
          predErrorTerm comm tp paramSet plant assump.F assump.fMin st0 ω k) =O[atTop]
        fun t ↦ Real.log (excitLevel plant st0.P ω t)) ∧
    (∀ᵐ ω ∂μ,
      (fun t ↦ lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)) =O[atTop]
        fun t ↦ Real.log (excitLevel plant st0.P ω t)) :=
  theorem_growth_bounds assump hP0 hP0_eig fun k i ω ↦
    (norm_thetaEst_le_of_dim_one hp hP0 hθ0 ω k i).trans assump.hL_le

/-- **Theorem 3.2 (`thm:regret`, Accumulated network regret bound)**: under the hypotheses of
Theorem 3.1, the cumulative network prediction regret `∑_{i=1}^n ∑_{k=0}^t R_{k,i}` is
`O(log r_t)` almost surely. -/
theorem theorem_accumulated_regret
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n] [NeZero p]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i))
    (hθ_bound : ∀ (k : ℕ) (i : Fin n) (ω : Ω),
      ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ) :
    ∀ᵐ ω ∂μ,
      (fun t ↦ regretCumul comm tp paramSet plant assump.F assump.fMin st0 ω t) =O[atTop]
        fun t ↦ Real.log (excitLevel plant st0.P ω t) := by
  filter_upwards [(theorem_growth_bounds assump hP0 hP0_eig hθ_bound).1] with ω hO
  simpa only [regretCumul_eq_sum_predErrorTerm] using hO

/-- **Theorem 3.2 (`thm:regret`) for scalar parameters (`p = 1`)**: when `p = 1` and
`θ_{0,i} ∈ Ω`, cumulative network prediction regret is `O(log r_t)` almost surely under
literal Assumption 3. -/
theorem theorem_accumulated_regret_dim_one
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n] [NeZero p]
    (hp : p = 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i))
    (hθ0 : ∀ i : Fin n, st0.theta i ∈ paramSet.Ω) :
    ∀ᵐ ω ∂μ,
      (fun t ↦ regretCumul comm tp paramSet plant assump.F assump.fMin st0 ω t) =O[atTop]
        fun t ↦ Real.log (excitLevel plant st0.P ω t) :=
  theorem_accumulated_regret assump hP0 hP0_eig fun k i ω ↦
    (norm_thetaEst_le_of_dim_one hp hP0 hθ0 ω k i).trans assump.hL_le

/-- **Theorem 3.3 (`thm:param-rate`, Almost-sure parameter estimation error rate)**: under the
hypotheses of Theorem 3.1, the squared stacked estimation error satisfies
`‖Θ̃_{t+1}‖^2 = O((log r_t) / λ_min^{n,t})` almost surely as `t → ∞`. -/
theorem theorem_parameter_convergence
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n] [NeZero p]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i))
    (hθ_bound : ∀ (k : ℕ) (i : Fin n) (ω : Ω),
      ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ) :
    ∀ᵐ ω ∂μ,
      (fun t ↦ ‖stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)‖ ^ 2)
        =O[atTop]
        fun t ↦ Real.log (excitLevel plant st0.P ω t) /
          lambdaMinCooperative comm plant st0.P ω t := by
  obtain ⟨_, aUnder, ha_pos, ha_bound⟩ := exists_pos_lower_bound_mat_pow comm
  have hβ_pos : 0 < betaBar tp assump.fMin := betaBar_pos tp assump.hfMin_pos
  let c₀ : ℝ := aUnder * min 1 ((betaBar tp assump.fMin) ^ 2)
  have hc₀_pos : 0 < c₀ := mul_pos ha_pos (lt_min zero_lt_one (sq_pos_of_pos hβ_pos))
  filter_upwards [(theorem_growth_bounds assump hP0 hP0_eig hθ_bound).2] with ω hV
  rw [Asymptotics.isBigO_iff] at hV
  obtain ⟨C, hC⟩ := hV
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N₀, hN₀⟩ := hC
  let C₀ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right C 0
  refine Asymptotics.IsBigO.of_bound (C₀ / c₀)
    (Filter.eventually_atTop.mpr ⟨max N₀ (max (graphDiameter comm.G) 1), fun t ht ↦ ?_⟩)
  have ht_N₀ : N₀ ≤ t := le_of_max_le_left ht
  have ht_diam : max (graphDiameter comm.G) 1 ≤ t + 1 :=
    (le_of_max_le_right ht).trans (Nat.le_succ t)
  obtain ⟨_, hlog0, hlog_mono⟩ := one_lt_excitLevel plant st0.P hP0_eig ω t
  have hlog_pos : 0 < Real.log (excitLevel plant st0.P ω t) := hlog0.trans_le hlog_mono
  have hlmin_pos : 0 < lambdaMinCooperative comm plant st0.P ω t :=
    lambdaMinCooperative_pos comm plant hP0 ω t
  have hV_nn := lyapunovEnergy_nonneg (comm := comm) (tp := tp) (paramSet := paramSet)
    (plant := plant) (F := assump.F) (fMin := assump.fMin) hP0 ω (t + 1)
  have hVt := hN₀ t ht_N₀
  rw [Real.norm_of_nonneg hV_nn, Real.norm_of_nonneg hlog_pos.le] at hVt
  have hVt' : lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) ≤
      C₀ * Real.log (excitLevel plant st0.P ω t) :=
    hVt.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) hlog_pos.le)
  have hθ_sq := norm_sq_stackedThetaErr_le_div_lambdaMin (comm := comm) (tp := tp)
    (paramSet := paramSet) (plant := plant) (F := assump.F) assump.hfMin_pos hP0 ω t
    ht_diam ha_pos ha_bound
  have hden_pos : 0 < c₀ * lambdaMinCooperative comm plant st0.P ω t := mul_pos hc₀_pos hlmin_pos
  have hdiv_le :
      lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) /
          (c₀ * lambdaMinCooperative comm plant st0.P ω t) ≤
        (C₀ / c₀) *
          (Real.log (excitLevel plant st0.P ω t) / lambdaMinCooperative comm plant st0.P ω t) := by
    rw [div_le_iff₀ hden_pos]
    calc
      lyapunovEnergy comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)
          ≤ C₀ * Real.log (excitLevel plant st0.P ω t) := hVt'
      _ = (C₀ / c₀) * (Real.log (excitLevel plant st0.P ω t) /
            lambdaMinCooperative comm plant st0.P ω t) *
            (c₀ * lambdaMinCooperative comm plant st0.P ω t) := by
          field_simp [hc₀_pos.ne', hlmin_pos.ne']
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (div_nonneg hlog_pos.le hlmin_pos.le)]
  exact hθ_sq.trans hdiv_le

/-- **Theorem 3.3 (`thm:param-rate`) for scalar parameters (`p = 1`)**: when `p = 1` and
`θ_{0,i} ∈ Ω`, `‖Θ̃_{t+1}‖^2 = O((log r_t) / λ_min^{n,t})` almost surely under literal
Assumption 3. -/
theorem theorem_parameter_convergence_dim_one
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n] [NeZero p]
    (hp : p = 1)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i))
    (hθ0 : ∀ i : Fin n, st0.theta i ∈ paramSet.Ω) :
    ∀ᵐ ω ∂μ,
      (fun t ↦ ‖stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)‖ ^ 2)
        =O[atTop]
        fun t ↦ Real.log (excitLevel plant st0.P ω t) /
          lambdaMinCooperative comm plant st0.P ω t :=
  theorem_parameter_convergence assump hP0 hP0_eig fun k i ω ↦
    (norm_thetaEst_le_of_dim_one hp hP0 hθ0 ω k i).trans assump.hL_le

/-- **Strong consistency of the stacked parameter estimator**: if the cooperative excitation
ratio `(log r_t) / λ_min^{n,t}` converges to `0` almost surely, then `Θ̃_{t+1} → 0` almost
surely as `t → ∞`. -/
theorem ae_tendsto_stackedThetaErr_zero
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n] [NeZero p]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i))
    (hθ_bound : ∀ (k : ℕ) (i : Fin n) (ω : Ω),
      ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ)
    (hexcit : ∀ᵐ ω ∂μ,
      Tendsto
        (fun t ↦ Real.log (excitLevel plant st0.P ω t) /
          lambdaMinCooperative comm plant st0.P ω t)
        atTop (nhds 0)) :
    ∀ᵐ ω ∂μ,
      Tendsto
        (fun t ↦ stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1))
        atTop (nhds 0) := by
  filter_upwards [theorem_parameter_convergence assump hP0 hP0_eig hθ_bound, hexcit] with ω hO h0
  have hsq_tendsto :
      Tendsto
        (fun t ↦ ‖stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)‖ ^ 2)
        atTop (nhds 0) :=
    hO.trans_tendsto h0
  have hnorm_tendsto :
      Tendsto
        (fun t ↦ ‖stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)‖)
        atTop (nhds 0) := by
    have hsqrt := hsq_tendsto.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto

/-- **Nodewise strong consistency**: under the hypotheses of `ae_tendsto_stackedThetaErr_zero`,
every node's estimation error `θ_{t+1,i} - θ` converges to `0` almost surely as `t → ∞`. -/
theorem ae_tendsto_thetaErr_zero
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ} [NeZero n] [NeZero p]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    {st0 : ATCState n p} (hP0 : ∀ i : Fin n, (st0.P i).PosDef)
    (hP0_eig : 1 < Finset.univ.sup' Finset.univ_nonempty fun i : Fin n ↦ realMaxEig (st0.P i))
    (hθ_bound : ∀ (k : ℕ) (i : Fin n) (ω : Ω),
      ‖thetaEst comm tp paramSet plant assump.F assump.fMin st0 ω k i‖ ≤ assump.Lθ)
    (hexcit : ∀ᵐ ω ∂μ,
      Tendsto
        (fun t ↦ Real.log (excitLevel plant st0.P ω t) /
          lambdaMinCooperative comm plant st0.P ω t)
        atTop (nhds 0)) :
    ∀ᵐ ω ∂μ, ∀ i : Fin n,
      Tendsto
        (fun t ↦ thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) i)
        atTop (nhds 0) := by
  filter_upwards
    [ae_tendsto_stackedThetaErr_zero assump hP0 hP0_eig hθ_bound hexcit] with ω hstack i
  have hnorm_le : ∀ t : ℕ,
      ‖thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) i‖ ≤
        ‖stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)‖ := fun t ↦ by
    have hsq :
        ‖thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) i‖ ^ 2 ≤
          ‖stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1)‖ ^ 2 := by
      have hst : stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) =
          stackedVec fun j : Fin n ↦
            thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) j := by
        ext ⟨j, r⟩; rfl
      rw [hst, norm_sq_stackedVec]
      exact Finset.single_le_sum (f := fun j : Fin n ↦
        ‖thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    nlinarith
      [norm_nonneg (thetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1) i),
      norm_nonneg (stackedThetaErr comm tp paramSet plant assump.F assump.fMin st0 ω (t + 1))]
  exact squeeze_zero_norm hnorm_le (tendsto_zero_iff_norm_tendsto_zero.mp hstack)

end

end Papers.arxiv_2606_28913
