/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Papers.arxiv_2605_24479.Defs
public import Papers.arxiv_2605_24479.RankOneSpectral
public import Papers.arxiv_2605_24479.ResistanceKirchhoff

import PaperLib.Analysis.Matrix.ContinuousLyapunov
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.MarkovProcess.MatrixUniformization
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Noisy First-Order Consensus SDE, Disagreement Covariance ODE, and Network Coherence

Formalization of `Manuscript_0521.tex` Sections 2.2–2.4: disagreement projector
`P = I - (1 / n) 1 1ᵀ`, consensus and disagreement SDEs (`\eqref{eq:consensus_sde}`,
`\eqref{eq:disag_dyn}`), spectral pseudoinverse and exponential contraction on `1⊥`,
Proposition `\label{prop:consensus_covariance}` (`\eqref{eq:sigma_infty}`), first-order
network coherence and pairwise variances (`\eqref{eq:coherence_def}`, `\eqref{eq:coherence_trace}`,
`\eqref{eq:Kf_trace}`, `\eqref{eq:var_resistance}`), §2.4 signs (`\eqref{eq:delta_pq_def}`,
`\eqref{eq:I_pq_def}`), and constructive non-vacuity witnesses on `MultiWienerSpace (Fin n)`
under standard Lean axioms.
-/

public section

open ElectricalNetwork Filter MeasureTheory ProbabilityTheory Topology TauCeti TauCeti.Probability
open scoped Matrix NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2605_24479

/-! ### 1. Disagreement Projector Identities and Consensus / Disagreement SDEs -/

section ProjectorAndSDE
variable {n : ℕ}
/-- `Matrix.centeringProj (Fin n)` coincides with `Matrix.consensusProjMatrix (Fin n)`. -/
theorem centeringProj_eq_consensusProjMatrix :
    Matrix.centeringProj (Fin n) = Matrix.consensusProjMatrix (Fin n) := by
  ext i j; rw [Matrix.centeringProj_apply, Matrix.consensusProjMatrix_apply]
/-- For any symmetric matrix `L` with `L *ᵥ 1 = 0`, `P * L = L`. -/
theorem centeringProj_mul_laplacianMatrix {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hone : L *ᵥ 1 = 0) : Matrix.centeringProj (Fin n) * L = L := by
  ext i j; have hT : Lᵀ = L := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.eq
  have hcol : ∑ k : Fin n, L k j = 0 := by
    have h := congrFun hone j; rw [← hT] at h; simpa [Matrix.mulVec, dotProduct] using h
  rw [Matrix.mul_apply]; simp only [Matrix.centeringProj_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, hcol,
    mul_zero, sub_zero]
/-- For any matrix `L` with `L *ᵥ 1 = 0`, `L * P = L`. -/
theorem laplacianMatrix_mul_centeringProj {L : Matrix (Fin n) (Fin n) ℝ} (hone : L *ᵥ 1 = 0) :
    L * Matrix.centeringProj (Fin n) = L := by
  ext i j; have hrow : ∑ k : Fin n, L i k = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hone i
  rw [Matrix.mul_apply]; simp only [Matrix.centeringProj_apply, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, hrow,
    zero_mul, sub_zero]
/-- Instantaneous network average `\bar{\xi}(t) = n⁻¹ ∑_i ξ_i(t)`. -/
noncomputable def instAvg {Ω : Type*} (ξ : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i t ω
/-- Function-level unfolding of `instAvg`. -/
theorem instAvg_def {Ω : Type*} (ξ : Fin n → ℝ≥0 → Ω → ℝ) :
    instAvg ξ = fun t ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i t ω := by rfl
/-- Pointwise evaluation of `instAvg`. -/
@[simp, grind =] theorem instAvg_apply {Ω : Type*} (ξ : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    instAvg ξ t ω = (n : ℝ)⁻¹ * ∑ i : Fin n, ξ i t ω := by rfl
/-- Projected disagreement process `\tilde{\xi}(t) = P \xi(t)`. -/
noncomputable def disagProcess {Ω : Type*} (ξ : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n) (t : ℝ≥0) (ω : Ω) :
    ℝ := (Matrix.centeringProj (Fin n) *ᵥ (fun k ↦ ξ k t ω)) i
/-- Function-level unfolding of `disagProcess`. -/
theorem disagProcess_def {Ω : Type*} (ξ : Fin n → ℝ≥0 → Ω → ℝ) :
    disagProcess ξ = fun i t ω ↦ (Matrix.centeringProj (Fin n) *ᵥ (fun k ↦ ξ k t ω)) i := by rfl
/-- Pointwise evaluation of `disagProcess` as deviation from the instantaneous average. -/
@[simp, grind =] theorem disagProcess_apply {Ω : Type*} (ξ : Fin n → ℝ≥0 → Ω → ℝ) (i : Fin n)
    (t : ℝ≥0) (ω : Ω) : disagProcess ξ i t ω = ξ i t ω - instAvg ξ t ω := by
  simp [disagProcess_def, Matrix.centeringProj_mulVec_apply, instAvg_apply]
/-- The projected disagreement process sums to zero across vertices at every `(t, ω)`. -/
theorem sum_disagProcess {Ω : Type*} (ξ : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ∑ i : Fin n, disagProcess ξ i t ω = 0 :=
  Matrix.sum_centeringProj_mulVec (Fin n) (fun k ↦ ξ k t ω)
section SDEDefs
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- Noisy first-order consensus SDE `dξ(t) = -L ξ(t) dt + σ dW(t)` (`\eqref{eq:consensus_sde}`). -/
def IsConsensusSDE (ℱ : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P) (L : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (ξ : Fin n → ℝ≥0 → Ω → ℝ) (ξ₀ : Fin n → Ω → ℝ) : Prop :=
  ∀ i : Fin n, IsMultiItoProcess ℱ W P hW (ξ i) (ξ₀ i)
    (fun s ω ↦ -(L *ᵥ (fun k ↦ ξ k s ω)) i) (fun j _ _ ↦ if i = j then σ else 0)
/-- Function-level unfolding of `IsConsensusSDE`. -/
theorem isConsensusSDE_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P) (L : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (ξ : Fin n → ℝ≥0 → Ω → ℝ) (ξ₀ : Fin n → Ω → ℝ) :
    IsConsensusSDE ℱ W P hW L σ ξ ξ₀ = ∀ i : Fin n, IsMultiItoProcess ℱ W P hW (ξ i) (ξ₀ i)
      (fun s ω ↦ -(L *ᵥ (fun k ↦ ξ k s ω)) i) (fun j _ _ ↦ if i = j then σ else 0) := by rfl
/-- Definitional `↔` characterization of `IsConsensusSDE`. -/
@[simp, grind =] theorem isConsensusSDE_iff {ℱ : Filtration ℝ≥0 mΩ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P}
    {L : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {ξ : Fin n → ℝ≥0 → Ω → ℝ} {ξ₀ : Fin n → Ω → ℝ} :
    IsConsensusSDE ℱ W P hW L σ ξ ξ₀ ↔ ∀ i : Fin n, IsMultiItoProcess ℱ W P hW (ξ i) (ξ₀ i)
      (fun s ω ↦ -(L *ᵥ (fun k ↦ ξ k s ω)) i) (fun j _ _ ↦ if i = j then σ else 0) := by rfl
/-- Projected disagreement SDE `dξ̃(t) = -L ξ̃(t) dt + σ P dW(t)` (`\eqref{eq:disag_dyn}`). -/
def IsDisagreementSDE (ℱ : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P) (L : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (ξd : Fin n → ℝ≥0 → Ω → ℝ) (ξd₀ : Fin n → Ω → ℝ) : Prop :=
  (∀ ω : Ω, ∑ i : Fin n, ξd₀ i ω = 0) ∧ ∀ i : Fin n, IsMultiItoProcess ℱ W P hW (ξd i) (ξd₀ i)
    (fun s ω ↦ -(L *ᵥ (fun k ↦ ξd k s ω)) i) (fun j _ _ ↦ σ * Matrix.centeringProj (Fin n) i j)
/-- Function-level unfolding of `IsDisagreementSDE`. -/
theorem isDisagreementSDE_def (ℱ : Filtration ℝ≥0 mΩ) (W : Fin n → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P) (L : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (ξd : Fin n → ℝ≥0 → Ω → ℝ) (ξd₀ : Fin n → Ω → ℝ) :
    IsDisagreementSDE ℱ W P hW L σ ξd ξd₀ = ((∀ ω : Ω, ∑ i : Fin n, ξd₀ i ω = 0) ∧
      ∀ i : Fin n, IsMultiItoProcess ℱ W P hW (ξd i) (ξd₀ i)
        (fun s ω ↦ -(L *ᵥ (fun k ↦ ξd k s ω)) i)
        (fun j _ _ ↦ σ * Matrix.centeringProj (Fin n) i j)) := by rfl
/-- Definitional `↔` characterization of `IsDisagreementSDE`. -/
@[simp, grind =] theorem isDisagreementSDE_iff {ℱ : Filtration ℝ≥0 mΩ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P}
    {L : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ} :
    IsDisagreementSDE ℱ W P hW L σ ξd ξd₀ ↔ (∀ ω : Ω, ∑ i : Fin n, ξd₀ i ω = 0) ∧
      ∀ i : Fin n, IsMultiItoProcess ℱ W P hW (ξd i) (ξd₀ i)
        (fun s ω ↦ -(L *ᵥ (fun k ↦ ξd k s ω)) i)
        (fun j _ _ ↦ σ * Matrix.centeringProj (Fin n) i j) := by rfl
private lemma brownianIntegrable_finsetSum {κ : Type*} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Finset κ) {H : κ → ℝ≥0 → Ω → ℝ}
    (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (brownianIntegrable_const_iff (ℱ := ℱ) (P := P)
      (ξ := fun _ ↦ (0 : ℝ))).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk))
private lemma itoIntegral_const_real_indist {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (c : ℝ) :
    hW.itoIntegral (fun _ _ ↦ c) ≡ᵐ[P] fun t ω ↦ c * W t ω := by
  have h1 : BrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 1⟩
  filter_upwards [hW.itoIntegral_const_mul_indist hc h1 c, hW.itoIntegral_one_indist hc]
    with ω hω1 hω2 t
  simpa only [Pi.one_apply, mul_one] using (hω1 t).trans (congrArg (c * ·) (hω2 t))
private lemma ae_integrableOn_Ioc_of_brownianIntegrable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ H s ω) (Set.Ioc 0 t) nnvolume := by
  filter_upwards [((hH.memLp_timeMeasure t).integrable one_le_two).prod_left_ae] with ω hω
  simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict, Function.uncurry_apply_pair]
    using hω
/-- Projecting any solution `ξ` of `IsConsensusSDE` by `Matrix.centeringProj (Fin n)` yields a
solution `disagProcess ξ` of `IsDisagreementSDE` whenever `L` is Hermitian with `L *ᵥ 1 = 0`. -/
theorem isDisagreementSDE_of_isConsensusSDE {ℱ : Filtration ℝ≥0 mΩ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hone : L *ᵥ 1 = 0) {σ : ℝ} {ξ : Fin n → ℝ≥0 → Ω → ℝ}
    {ξ₀ : Fin n → Ω → ℝ} (hξ : IsConsensusSDE ℱ W P hW L σ ξ ξ₀) :
    IsDisagreementSDE ℱ W P hW L σ (disagProcess ξ)
      (fun i ω ↦ (Matrix.centeringProj (Fin n) *ᵥ (fun k ↦ ξ₀ k ω)) i) := by
  set Pm := Matrix.centeringProj (Fin n)
  have hPL := centeringProj_mul_laplacianMatrix hL hone
  have hLP := laplacianMatrix_mul_centeringProj hone
  have hsum_fn (i : Fin n) : disagProcess ξ i = fun t ω ↦ ∑ k : Fin n, Pm i k * ξ k t ω := rfl
  rw [isConsensusSDE_iff] at hξ
  refine isDisagreementSDE_iff.mpr ⟨fun ω ↦ Matrix.sum_centeringProj_mulVec (Fin n) _, fun i ↦
    isMultiItoProcess_iff.mpr ⟨Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        stronglyMeasurable_const.mul (hξ k).stronglyMeasurable_init,
      memLp_finsetSum Finset.univ fun k _ ↦ (hξ k).memLp_init.const_mul (Pm i k),
      by let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable; rw [hsum_fn i]
         exact Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
           (hξ k).isStronglyPredictable_X.const_mul (Pm i k),
      by filter_upwards [ae_all_iff.mpr fun k ↦ (hξ k).ae_continuous_X] with ω hω
         exact continuous_finsetSum Finset.univ fun k _ ↦ continuous_const.mul (hω k),
      fun t ↦ memLp_finsetSum Finset.univ fun k _ ↦ ((hξ k).memLp_X t).const_mul (Pm i k),
      by rw [show (fun s ω ↦ -(L *ᵥ (fun k ↦ disagProcess ξ k s ω)) i) =
             fun s ω ↦ ∑ k : Fin n, (-L i k) * ξ k s ω by
           ext s ω; change -(L *ᵥ (Pm *ᵥ fun k ↦ ξ k s ω)) i = _; rw [Matrix.mulVec_mulVec, hLP]
           simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]]
         exact brownianIntegrable_finsetSum Finset.univ fun k _ ↦
           ((hξ k).brownianIntegrable hW_cont).const_mul (-L i k),
      fun _ ↦ (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
      fun t ↦ ?_⟩⟩
  filter_upwards [ae_all_iff.mpr fun k ↦ (hξ k).ae_eq t, ae_all_iff.mpr fun k ↦
      ae_integrableOn_Ioc_of_brownianIntegrable (hξ k).brownianIntegrable_drift t,
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦
      (itoIntegral_const_real_indist (hW j) (hW_cont j) (if k = j then σ else 0)).ae_eq_eval t,
    ae_all_iff.mpr fun j ↦
      (itoIntegral_const_real_indist (hW j) (hW_cont j) (σ * Pm i j)).ae_eq_eval t]
    with ω hω_eq hω_int hω_ito1 hω_ito2
  rw [show disagProcess ξ i t ω = ∑ k : Fin n, Pm i k * (ξ₀ k ω +
      (∫ s in Set.Ioc 0 t, -(L *ᵥ (fun m ↦ ξ m s ω)) k ∂nnvolume) + σ * W k t ω) by
    rw [congrFun (congrFun (hsum_fn i) t) ω]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hω_eq k]; congr 2; simp only [hω_ito1 k, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]]; simp_rw [mul_add, Finset.sum_add_distrib]
  rw [show ∑ k : Fin n, Pm i k * (∫ s in Set.Ioc 0 t, -(L *ᵥ (fun m ↦ ξ m s ω)) k ∂nnvolume) =
      ∫ s in Set.Ioc 0 t, -(L *ᵥ (fun m ↦ disagProcess ξ m s ω)) i ∂nnvolume by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ (hω_int k).const_mul (Pm i k)]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    have hrow : (Pm *ᵥ (L *ᵥ (fun m ↦ ξ m s ω))) i = (L *ᵥ (Pm *ᵥ (fun m ↦ ξ m s ω))) i :=
      congrFun (by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hPL, hLP]) i
    change (∑ k : Fin n, Pm i k * -(L *ᵥ (fun m ↦ ξ m s ω)) k) =
      -(L *ᵥ (Pm *ᵥ (fun m ↦ ξ m s ω))) i
    rw [← hrow]; simp only [Matrix.mulVec, dotProduct, mul_neg, Finset.sum_neg_distrib],
    show ∑ k : Fin n, Pm i k * (σ * W k t ω) =
      ∑ j : Fin n, (hW j).itoIntegral (fun _ _ ↦ σ * Pm i j) t ω by
    simp_rw [hω_ito2]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; rfl
end SDEDefs
end ProjectorAndSDE
/-! ### 2. Spectral Pseudoinverse Expansion and Exponential Contraction on `1⊥` -/
section SpectralAndExponential
variable {n : ℕ}
private lemma matrix_eq_of_mulVec_eq {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ x : Fin n → ℝ, A *ᵥ x = B *ᵥ x) : A = B := by
  ext i j; simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (h (Pi.single j 1)) i
private lemma vecMulVec_mulVec_real (u v w : Fin n → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma ascEigenvectorBasis_zero_const {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (hn : 0 < n) : ∃ c : ℝ, (∀ i : Fin n,
      (ascEigenvectorBasis N.isHermitian_laplacianMatrix ⟨0, hn⟩).ofLp i = c) ∧
      (n : ℝ) * c ^ 2 = 1 := by
  have hL := N.isHermitian_laplacianMatrix; have h0 := eigInc_zero_of_mulVec_one hn
    N.posSemidef_laplacianMatrix (N.laplacianMatrix_mulVec_const 1)
  obtain ⟨c, hc⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn
    (ascEigenvectorBasis hL ⟨0, hn⟩).ofLp).mp
      (by rw [mulVec_ascEigenvectorBasis hL ⟨0, hn⟩]; simp [h0])
  have hnorm := dotProduct_ascEigenvectorBasis hL ⟨0, hn⟩ ⟨0, hn⟩
  simp only [↓reduceIte, dotProduct] at hnorm
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hc i, ← sq], Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hnorm; exact ⟨c, hc, hnorm⟩
private lemma sum_ascEigenvectorBasis_of_pos {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {k : Fin n} (hk : 1 ≤ k.val) :
    ∑ i : Fin n, (ascEigenvectorBasis N.isHermitian_laplacianMatrix k).ofLp i = 0 := by
  obtain ⟨c, hc, hc2⟩ := ascEigenvectorBasis_zero_const hconn (by omega)
  have horth := dotProduct_ascEigenvectorBasis N.isHermitian_laplacianMatrix ⟨0, by omega⟩ k
  simp only [show (⟨0, by omega⟩ : Fin n) ≠ k by simp [Fin.ext_iff]; omega, ↓reduceIte, dotProduct,
    hc, ← Finset.mul_sum] at horth
  exact (mul_eq_zero.mp horth).resolve_left fun h ↦ by simp [h] at hc2
/-- Spectral expansion `L† = ∑_{k=1}^{n-1} λ_k⁻¹ u_k u_kᵀ` (`\eqref{eq:sigma_infty}`). -/
theorem hermitianPseudoInverse_eq_sum_eigenbasis (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) : N.laplacianMatrix.hermitianPseudoInverse =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val), (eigInc N.laplacianMatrix k.val)⁻¹ •
        Matrix.vecMulVec (ascEigenvectorBasis N.isHermitian_laplacianMatrix k).ofLp
          (ascEigenvectorBasis N.isHermitian_laplacianMatrix k).ofLp := by
  have hL := N.isHermitian_laplacianMatrix; let b := ascEigenvectorBasis hL
  let S : Matrix (Fin n) (Fin n) ℝ := ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val),
    (eigInc N.laplacianMatrix k.val)⁻¹ • Matrix.vecMulVec (b k).ofLp (b k).ofLp
  have hrep (x : Fin n → ℝ) : ∑ k : Fin n, ⟪b k, WithLp.toLp 2 x⟫_ℝ • (b k).ofLp = x := by
    have h := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 x))
    rw [WithLp.ofLp_sum] at h; simpa only [WithLp.ofLp_smul] using h
  have hLS : N.laplacianMatrix * S = Matrix.centeringProj (Fin n) := by
    have hsum1 : ∑ k : Fin n, Matrix.vecMulVec (b k).ofLp (b k).ofLp = 1 :=
      matrix_eq_of_mulVec_eq fun x ↦ by
        rw [Matrix.one_mulVec, Matrix.sum_mulVec]
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hrep x)
        rw [vecMulVec_mulVec_real, PiLp.inner_apply]; congr 1
        simp only [dotProduct, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hP_sum : Matrix.centeringProj (Fin n) = ∑ k ∈ Finset.univ.filter
        (fun k : Fin n ↦ 1 ≤ k.val), Matrix.vecMulVec (b k).ofLp (b k).ofLp := by
      obtain ⟨c, hc, hc2⟩ := ascEigenvectorBasis_zero_const hconn (by omega)
      have hc2_eq : c ^ 2 = (n : ℝ)⁻¹ := by
        have := congrArg ((n : ℝ)⁻¹ * ·) hc2
        rwa [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          one_mul, mul_one] at this
      rw [show (Finset.univ : Finset (Fin n)) =
          insert ⟨0, by omega⟩ (Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val) by
        ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff]; exact iff_of_true trivial (Nat.eq_zero_or_pos k.val),
        Finset.sum_insert (by simp), show Matrix.vecMulVec (b ⟨0, by omega⟩).ofLp
          (b ⟨0, by omega⟩).ofLp = (n : ℝ)⁻¹ • allOnesMatrix (Fin n) by
          ext i j; simp [Matrix.vecMulVec_apply, allOnesMatrix_apply, b, hc, ← sq, hc2_eq]]
        at hsum1
      rw [show Matrix.centeringProj (Fin n) = 1 - (n : ℝ)⁻¹ • allOnesMatrix (Fin n) by
        ext i j; simp [Matrix.centeringProj_apply, allOnesMatrix_apply, Matrix.one_apply],
        ← hsum1, add_sub_cancel_left]
    refine matrix_eq_of_mulVec_eq fun x ↦ ?_
    rw [← hrep x, Matrix.mulVec_sum, Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hbv (k : Fin n) : Matrix.vecMulVec (b k).ofLp (b k).ofLp *ᵥ (b m).ofLp =
        (if k = m then (1 : ℝ) else 0) • (b k).ofLp := by
      rw [vecMulVec_mulVec_real, dotProduct_ascEigenvectorBasis hL]
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]; congr 1
    rw [← Matrix.mulVec_mulVec, Matrix.sum_mulVec, hP_sum, Matrix.sum_mulVec,
      Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.smul_mulVec, hbv k, smul_smul],
      Finset.sum_congr rfl fun k _ ↦ hbv k]
    by_cases hm : 1 ≤ m.val
    · have hm' : m ∈ Finset.univ.filter fun k : Fin n ↦ 1 ≤ k.val :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩
      rw [Finset.sum_eq_single m (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hm' h),
        Finset.sum_eq_single m (fun _ _ h ↦ by simp [h]) (fun h ↦ absurd hm' h)]
      simp [Matrix.mulVec_smul, mulVec_ascEigenvectorBasis hL m, smul_smul,
        inv_mul_cancel₀ (eigInc_pos_of_connected hconn hm m.isLt).ne', b]
    · have hkm : ∀ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val), k ≠ m := fun k hk h ↦
        hm (h ▸ (Finset.mem_filter.mp hk).2)
      rw [Finset.sum_eq_zero (fun k hk ↦ by simp [hkm k hk]),
        Finset.sum_eq_zero (fun k hk ↦ by simp [hkm k hk]), Matrix.mulVec_zero]
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_vecMulVec]
  have hSL : S * N.laplacianMatrix = Matrix.centeringProj (Fin n) := by
    rw [← (Matrix.isHermitian_centeringProj (Fin n)).eq, ← hLS, Matrix.conjTranspose_mul, hL.eq,
      hS_herm.eq]
  have hP_S : Matrix.centeringProj (Fin n) * S = S := by
    rw [Matrix.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Matrix.mul_smul]; congr 1; ext i j; rw [Matrix.mul_apply]
    have hcol := sum_ascEigenvectorBasis_of_pos hconn (Finset.mem_filter.mp hk).2
    simp only [Matrix.centeringProj_apply, Matrix.vecMulVec_apply, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [show ∑ x : Fin n, (Fintype.card (Fin n) : ℝ)⁻¹ * ((b k).ofLp x * (b k).ofLp j) = 0 by
      rw [← Finset.mul_sum, ← Finset.sum_mul, hcol, zero_mul, mul_zero], sub_zero]
  exact (Matrix.eq_hermitianPseudoInverse_of_penrose hL
    (by rw [hLS, centeringProj_mul_laplacianMatrix hL (N.laplacianMatrix_mulVec_const 1)])
    (by rw [hSL, hP_S]) (hLS ▸ Matrix.isHermitian_centeringProj (Fin n))
    (hSL ▸ Matrix.isHermitian_centeringProj (Fin n))).symm
/-- Action `exp (t • (-L)) *ᵥ u_k = Real.exp (-t * λ_k) • u_k` on an ascending eigenvector. -/
theorem exp_neg_smul_mulVec_ascEigenvectorBasis {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (t : ℝ) (k : Fin n) :
    NormedSpace.exp (t • (-L)) *ᵥ (ascEigenvectorBasis hL k).ofLp =
      Real.exp (-(t * eigInc L k.val)) • (ascEigenvectorBasis hL k).ofLp := by
  open scoped Matrix.Norms.Operator in
  set u := (ascEigenvectorBasis hL k).ofLp; set lam := eigInc L k.val
  have hpow : ∀ m : ℕ, (t • (-L)) ^ m *ᵥ u = (-(t * lam)) ^ m • u := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.smul_mulVec,
        Matrix.neg_mulVec, mulVec_ascEigenvectorBasis hL k, smul_smul, smul_neg, smul_smul,
        ← neg_smul, pow_succ']; congr 1; ring
  let evVec : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun M ↦ M *ᵥ u, map_add' := fun A B ↦ Matrix.add_mulVec A B u,
      map_smul' := fun c A ↦ Matrix.smul_mulVec c A u }
  have hsum1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • (-L))).map evVec.toAddMonoidHom
    (LinearMap.continuous_of_finiteDimensional evVec)
  have hsum_real : HasSum (fun m : ℕ ↦ ((m.factorial : ℝ)⁻¹) * (-(t * lam)) ^ m)
      (Real.exp (-(t * lam))) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-(t * lam))
  exact (hsum1.congr_fun fun m ↦ by dsimp [evVec]; rw [Matrix.smul_mulVec, hpow m, smul_smul]
    ).unique (hsum_real.map (LinearMap.smulRight (LinearMap.id (R := ℝ) (M := ℝ)) u
      ).toAddMonoidHom (continuous_id.smul continuous_const))
/-- Spectral contraction on `1⊥`: `‖exp (t • (-L)) *ᵥ x‖₂ ≤ Real.exp (-algConn L * t) * ‖x‖₂`. -/
theorem norm_exp_neg_smul_mulVec_le (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) {t : ℝ} (ht : 0 ≤ t) {x : Fin n → ℝ} (hx : ∑ i : Fin n, x i = 0) :
    ‖WithLp.toLp 2 (NormedSpace.exp (t • (-N.laplacianMatrix)) *ᵥ x)‖ ≤
      Real.exp (-algConn N.laplacianMatrix * t) * ‖WithLp.toLp 2 x‖ := by
  have hL := N.isHermitian_laplacianMatrix; let b := ascEigenvectorBasis hL
  have hx0 : ⟪b ⟨0, by omega⟩, WithLp.toLp 2 x⟫_ℝ = 0 := by
    obtain ⟨c, hc, _⟩ := ascEigenvectorBasis_zero_const hconn (by omega)
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hc i], ← Finset.sum_mul, hx, zero_mul]
  have hexp_vec : WithLp.toLp 2 (NormedSpace.exp (t • (-N.laplacianMatrix)) *ᵥ x) =
      ∑ k : Fin n, (Real.exp (-(t * eigInc N.laplacianMatrix k.val)) * ⟪b k, WithLp.toLp 2 x⟫_ℝ) •
        b k := by
    apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_toLp, WithLp.ofLp_sum]; conv_lhs =>
      rw [show x = ∑ k : Fin n, ⟪b k, WithLp.toLp 2 x⟫_ℝ • (b k).ofLp by
            have h := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 x))
            rw [WithLp.ofLp_sum] at h; simpa only [WithLp.ofLp_smul] using h.symm,
        Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul, exp_neg_smul_mulVec_ascEigenvectorBasis hL t k,
      smul_smul, mul_comm]
  have hsq : ‖WithLp.toLp 2 (NormedSpace.exp (t • (-N.laplacianMatrix)) *ᵥ x)‖ ^ 2 ≤
      (Real.exp (-algConn N.laplacianMatrix * t) * ‖WithLp.toLp 2 x‖) ^ 2 := by
    rw [hexp_vec, TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero
        (fun i _ j _ hij ↦ by
          dsimp only
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j,
            ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero, mul_zero]),
      mul_pow, ← b.sum_sq_inner_right (WithLp.toLp 2 x)]
    simp only [norm_smul, Real.norm_eq_abs, b.orthonormal.1, mul_one, sq_abs, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk0 : k.val = 0
    · rw [show k = ⟨0, by omega⟩ from Fin.ext hk0, hx0]; simp
    · have hlam_ge : algConn N.laplacianMatrix ≤ eigInc N.laplacianMatrix k.val := by
        rw [algConn_def]; exact eigInc_mono hL (by omega) k.isLt
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by nlinarith)) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (NormedSpace.exp (t • (-N.laplacianMatrix)) *ᵥ x)),
    mul_nonneg (Real.exp_pos (-algConn N.laplacianMatrix * t)).le (norm_nonneg (WithLp.toLp 2 x))]
/-- Exponential decay of `exp (t • (-L)) * P` to `0` as `t → ∞` on a connected network. -/
theorem tendsto_exp_neg_smul_mul_proj (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) : Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • (-N.laplacianMatrix)) *
      Matrix.centeringProj (Fin n)) atTop (𝓝 0) := by
  have hlam := algConn_pos_of_connected hn hconn
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hcol_sum : ∑ k : Fin n, Matrix.centeringProj (Fin n) k j = 0 := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      Matrix.sum_centeringProj_mulVec (Fin n) (Pi.single j (1 : ℝ))
  exact squeeze_zero_norm' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
    (PiLp.norm_apply_le _ i).trans (norm_exp_neg_smul_mulVec_le hn hconn ht hcol_sum))
    (by simpa only [Function.comp_def, id_eq, zero_mul] using ((Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id)).mul_const
        ‖WithLp.toLp 2 (fun k : Fin n ↦ Matrix.centeringProj (Fin n) k j)‖))
end SpectralAndExponential

/-! ### 3. Mean Decay, Covariance Lyapunov ODE, and Steady-State Characterization -/

section ConsensusCovariance
variable {n : ℕ}
/-- Mean disagreement vector `m(t) = 𝔼[ξ̃(t)]`. -/
noncomputable def meanDisag {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξd : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (i : Fin n) : ℝ := ∫ ω, ξd i t ω ∂P
/-- Function-level unfolding of `meanDisag`. -/
theorem meanDisag_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξd : Fin n → ℝ≥0 → Ω → ℝ) :
    meanDisag P ξd = fun t i ↦ ∫ ω, ξd i t ω ∂P := by rfl
/-- Pointwise evaluation of `meanDisag`. -/
@[simp, grind =] theorem meanDisag_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξd : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (i : Fin n) : meanDisag P ξd t i = ∫ ω, ξd i t ω ∂P :=
  by rfl
/-- Disagreement second-moment matrix `Σ(t)_{ij} = 𝔼[ξ̃_i(t) ξ̃_j(t)]`. -/
noncomputable def disagSecondMoment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξd : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, ξd i t ω * ξd j t ω ∂P
/-- Function-level unfolding of `disagSecondMoment`. -/
theorem disagSecondMoment_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξd : Fin n → ℝ≥0 → Ω → ℝ) :
    disagSecondMoment P ξd = fun t ↦ Matrix.of fun i j ↦ ∫ ω, ξd i t ω * ξd j t ω ∂P := by rfl
/-- Entrywise evaluation of `disagSecondMoment`. -/
@[simp, grind =] theorem disagSecondMoment_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξd : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (i j : Fin n) :
    disagSecondMoment P ξd t i j = ∫ ω, ξd i t ω * ξd j t ω ∂P := by rfl
/-- The second-moment matrix `disagSecondMoment P ξd t` is symmetric. -/
theorem disagSecondMoment_isSymm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξd : Fin n → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : (disagSecondMoment P ξd t).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, disagSecondMoment_apply]
  exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), f r.toNNReal := by
  rw [← timeMeasure_eq_nnvolume_restrict, intervalIntegral.integral_of_le t.coe_nonneg,
    ← map_coe_timeMeasure t, NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]
private lemma eq_zero_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g 0 (Set.Ici 0) r) (t : ℝ≥0) :
    g (t : ℝ) = g 0 :=
  Convex.is_const_of_fderivWithin_eq_zero (convex_Ici 0) (fun r h ↦ (hg r h).differentiableWithinAt)
    (fun r h ↦ by rw [(hg r h).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 r h)]; ext; simp)
    t.coe_nonneg (Set.mem_Ici.mpr le_rfl)
private lemma hasDerivWithinAt_exp_smul_entry (L : Matrix (Fin n) (Fin n) ℝ) (s : Set ℝ) (t : ℝ)
    (i j : Fin n) : HasDerivWithinAt (fun r : ℝ ↦ NormedSpace.exp (r • L) i j)
      ((NormedSpace.exp (t • L) * L) i j) s t := by
  open scoped Matrix.Norms.Operator in
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap : (Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _)
      { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (ev.hasFDerivAt.comp_hasDerivAt t (Matrix.hasDerivAt_exp_smul L t)).hasDerivWithinAt
private lemma hasDerivWithinAt_exp_mulVec (L : Matrix (Fin n) (Fin n) ℝ) {v : ℝ → Fin n → ℝ}
    {v' : Fin n → ℝ} {s : Set ℝ} {t : ℝ} (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt (fun r ↦ NormedSpace.exp (r • L) *ᵥ v r)
      ((NormedSpace.exp (t • L) * L) *ᵥ v t + NormedSpace.exp (t • L) *ᵥ v') s t := by
  rw [hasDerivWithinAt_pi] at hv ⊢; intro i; simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  simpa only [Finset.sum_add_distrib] using HasDerivWithinAt.fun_sum (u := Finset.univ)
    (A := fun k r ↦ NormedSpace.exp (r • L) i k * v r k)
    (A' := fun k ↦ (NormedSpace.exp (t • L) * L) i k * v t k + NormedSpace.exp (t • L) i k * v' k)
    fun k _ ↦ (hasDerivWithinAt_exp_smul_entry L s t i k).mul (hv k)
private lemma hasDerivWithinAt_exp_mul_exp (L : Matrix (Fin n) (Fin n) ℝ)
    {Δ : ℝ → Matrix (Fin n) (Fin n) ℝ} {Δ' : Matrix (Fin n) (Fin n) ℝ} {s : Set ℝ} {t : ℝ}
    (hΔ : ∀ i j, HasDerivWithinAt (fun r ↦ Δ r i j) (Δ' i j) s t) (i j : Fin n) :
    HasDerivWithinAt (fun r ↦ (NormedSpace.exp (r • L) * Δ r * NormedSpace.exp (r • L)) i j)
      (((NormedSpace.exp (t • L) * L) * Δ t * NormedSpace.exp (t • L) +
        NormedSpace.exp (t • L) * Δ' * NormedSpace.exp (t • L) +
        NormedSpace.exp (t • L) * Δ t * (L * NormedSpace.exp (t • L))) i j) s t := by
  have hleft (a b : Fin n) : HasDerivWithinAt (fun r ↦ (NormedSpace.exp (r • L) * Δ r) a b)
      (((NormedSpace.exp (t • L) * L) * Δ t + NormedSpace.exp (t • L) * Δ') a b) s t := by
    simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
      HasDerivWithinAt.fun_sum (u := Finset.univ)
        (A := fun k r ↦ NormedSpace.exp (r • L) a k * Δ r k b)
        (A' := fun k ↦ (NormedSpace.exp (t • L) * L) a k * Δ t k b +
          NormedSpace.exp (t • L) a k * Δ' k b)
        fun k _ ↦ (hasDerivWithinAt_exp_smul_entry L s t a k).mul (hΔ k b)
  refine (HasDerivWithinAt.fun_sum (u := Finset.univ)
    (A := fun k r ↦ (NormedSpace.exp (r • L) * Δ r) i k * NormedSpace.exp (r • L) k j)
    (A' := fun k ↦ ((NormedSpace.exp (t • L) * L) * Δ t + NormedSpace.exp (t • L) * Δ') i k *
        NormedSpace.exp (t • L) k j +
      (NormedSpace.exp (t • L) * Δ t) i k * (L * NormedSpace.exp (t • L)) k j)
    fun k _ ↦ (hleft i k).mul
      (Matrix.exp_smul_mul_self L t ▸ hasDerivWithinAt_exp_smul_entry L s t k j)).congr_deriv ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
private lemma exp_neg_mul_exp (L : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    NormedSpace.exp (t • (-L)) * NormedSpace.exp (t • L) = 1 := by
  open scoped Matrix.Norms.Operator in
  rw [smul_neg, ← neg_smul, ← Matrix.exp_add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
private lemma centeringProj_mul_hermitianPseudoInverse {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) :
    Matrix.centeringProj (Fin n) * N.laplacianMatrix.hermitianPseudoInverse =
      N.laplacianMatrix.hermitianPseudoInverse ∧
    N.laplacianMatrix.hermitianPseudoInverse * Matrix.centeringProj (Fin n) =
      N.laplacianMatrix.hermitianPseudoInverse ∧
    N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse = Matrix.centeringProj (Fin n) ∧
    N.laplacianMatrix.hermitianPseudoInverse * N.laplacianMatrix =
      Matrix.centeringProj (Fin n) := by
  have hLP : N.laplacianMatrix * N.laplacianMatrix.hermitianPseudoInverse =
      Matrix.centeringProj (Fin n) := by
    have h1 := N.hermitianRangeProj_laplacianMatrix_add_allOnes hconn
    rw [Matrix.hermitianRangeProj_def] at h1
    rw [show Matrix.centeringProj (Fin n) = 1 - (Fintype.card (Fin n) : ℝ)⁻¹ • allOnesMatrix (Fin n)
      by ext i j; simp [Matrix.centeringProj_apply, allOnesMatrix_apply, Matrix.one_apply],
      ← h1, add_sub_cancel_right]
  have hPL := (Matrix.commute_hermitianPseudoInverse N.laplacianMatrix).eq.symm.trans hLP
  have hPLpinv : Matrix.centeringProj (Fin n) * N.laplacianMatrix.hermitianPseudoInverse =
      N.laplacianMatrix.hermitianPseudoInverse := by
    rw [← hPL, Matrix.hermitianPseudoInverse_mul_self_mul]
  exact ⟨hPLpinv, by
    have h := congrArg Matrix.conjTranspose hPLpinv
    rwa [Matrix.conjTranspose_mul, (Matrix.isHermitian_centeringProj (Fin n)).eq,
      (Matrix.isHermitian_hermitianPseudoInverse _).eq] at h, hLP, hPL⟩
section WithProbSpace
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  {hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P}
private lemma continuous_integral_toNNReal {X : Fin n → ℝ≥0 → Ω → ℝ}
    (hX_cont : ∀ i, ∀ᵐ ω ∂P, Continuous (fun s ↦ X i s ω)) (hX_lp : ∀ i t, MemLp (X i t) 2 P)
    (hX_sup : ∀ i (T : ℝ≥0), MemLp (fun ω ↦ sSup ((fun s ↦ |X i s ω|) '' Set.Icc 0 T)) 2 P)
    (i j : Fin n) : Continuous (fun r : ℝ ↦ meanDisag P X r.toNNReal i) ∧
    Continuous (fun r : ℝ ↦ disagSecondMoment P X r.toNNReal i j) := by
  have hpt (r₀ : ℝ) : ∃ T : ℝ≥0, r₀ < (T : ℝ) := ⟨(max r₀ 0 + 1).toNNReal, by
    rw [Real.coe_toNNReal _ (by positivity)]; linarith [le_max_left r₀ (0 : ℝ)]⟩
  refine ⟨continuous_iff_continuousAt.mpr fun r₀ ↦ ?_, continuous_iff_continuousAt.mpr fun r₀ ↦ ?_⟩
  · obtain ⟨T, hT⟩ := hpt r₀
    exact (continuousOn_of_dominated (s := Set.Iic (T : ℝ))
      (fun r _ ↦ ((hX_lp i r.toNNReal).integrable one_le_two).aestronglyMeasurable)
      (fun r hr ↦ (hX_cont i).mono fun ω hω ↦ by
        rw [Real.norm_eq_abs]; exact le_csSup (isCompact_Icc.image hω.abs).bddAbove
          ⟨r.toNNReal, ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr⟩, rfl⟩)
      ((hX_sup i T).integrable one_le_two) ((hX_cont i).mono fun ω hω ↦
        (hω.comp continuous_real_toNNReal).continuousOn)).continuousAt (Iic_mem_nhds hT)
  · obtain ⟨T, hT⟩ := hpt r₀
    exact (continuousOn_of_dominated (s := Set.Iic (T : ℝ))
      (fun r _ ↦ ((hX_lp i r.toNNReal).integrable_mul (hX_lp j r.toNNReal)).aestronglyMeasurable)
      (fun r hr ↦ by
        filter_upwards [hX_cont i, hX_cont j] with ω hωi hωj
        have hr' : r.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr
        rw [Real.norm_eq_abs]; change |X i r.toNNReal ω * X j r.toNNReal ω| ≤
          sSup ((fun s ↦ |X i s ω|) '' Set.Icc 0 T) * sSup ((fun s ↦ |X j s ω|) '' Set.Icc 0 T)
        rw [abs_mul]; exact mul_le_mul
          (le_csSup (isCompact_Icc.image hωi.abs).bddAbove ⟨r.toNNReal, ⟨zero_le, hr'⟩, rfl⟩)
          (le_csSup (isCompact_Icc.image hωj.abs).bddAbove ⟨r.toNNReal, ⟨zero_le, hr'⟩, rfl⟩)
          (abs_nonneg _) ((abs_nonneg _).trans
            (le_csSup (isCompact_Icc.image hωi.abs).bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)))
      ((hX_sup i T).integrable_mul (hX_sup j T)) ((hX_cont i).mp ((hX_cont j).mono fun ω hωj hωi ↦
        ((hωi.comp continuous_real_toNNReal).mul
          (hωj.comp continuous_real_toNNReal)).continuousOn))).continuousAt (Iic_mem_nhds hT)
/-- Mean disagreement satisfies `d/dt m(t) = -L m(t)` (`\label{prop:consensus_covariance}`). -/
theorem hasDerivWithinAt_meanDisag (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {L : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW L σ ξd ξd₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r : ℝ ↦ meanDisag P ξd r.toNNReal)
      (-(L *ᵥ meanDisag P ξd t.toNNReal)) (Set.Ici 0) t := by
  have hξd' := isDisagreementSDE_iff.mp hξd
  have hcont : Continuous (fun r : ℝ ↦ meanDisag P ξd r.toNNReal) := continuous_pi fun i ↦
    (continuous_integral_toNNReal (fun a ↦ (hξd'.2 a).ae_continuous_X)
      (fun a s ↦ (hξd'.2 a).memLp_X s)
      (fun a T ↦ IsMultiItoProcess.memLp_sSup_abs_Icc hW_cont (hξd'.2 a) T) i i).1
  have hint_eq (s : ℝ≥0) (i : Fin n) : meanDisag P ξd s i = meanDisag P ξd 0 i +
      ∫ r in (0 : ℝ)..(s : ℝ), -(L *ᵥ meanDisag P ξd r.toNNReal) i := by
    rw [meanDisag_apply, IsMultiItoProcess.integral_eq hW_cont (hξd'.2 i) s,
      ← integral_congr_ae (IsMultiItoProcess.zero_ae_eq hW_cont (hξd'.2 i)),
      setIntegral_Ioc_nnvolume_eq_intervalIntegral, ← meanDisag_apply]
    congr 1; refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [integral_neg]; congr 1; simp only [Matrix.mulVec, dotProduct, meanDisag_apply]
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (((hξd'.2 k).memLp_X r.toNNReal).integrable one_le_two).const_mul (L i k)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  rw [hasDerivWithinAt_pi]; intro i
  have hf_cont : Continuous (fun r : ℝ ↦ -(L *ᵥ meanDisag P ξd r.toNNReal) i) :=
    (continuous_finsetSum Finset.univ fun k _ ↦
      continuous_const.mul ((continuous_apply k).comp hcont)).neg
  refine ((intervalIntegral.integral_hasStrictDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume _) hf_cont.continuousAt).hasDerivAt.const_add
      (meanDisag P ξd 0 i)).hasDerivWithinAt.congr
    (fun r hr ↦ by have h := hint_eq r.toNNReal i; rwa [Real.coe_toNNReal r hr] at h)
    (by have h := hint_eq t.toNNReal i; rwa [Real.coe_toNNReal t ht] at h)
/-- Exact mean disagreement formula `𝔼[ξ̃(t)] = e^{-t L} 𝔼[ξ̃(0)]`. -/
theorem meanDisag_eq_exp_mulVec (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {L : Matrix (Fin n) (Fin n) ℝ} {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW L σ ξd ξd₀) (t : ℝ≥0) :
    meanDisag P ξd t = NormedSpace.exp ((t : ℝ) • (-L)) *ᵥ meanDisag P ξd 0 := by
  have hg_eq := eq_zero_of_hasDerivWithinAt_zero
    (g := fun r ↦ NormedSpace.exp (r • L) *ᵥ meanDisag P ξd r.toNNReal) (fun r hr ↦ by
      refine (hasDerivWithinAt_exp_mulVec L (hasDerivWithinAt_meanDisag hW_cont hξd hr)
        ).congr_deriv ?_; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, add_neg_cancel]) t
  have hgt : NormedSpace.exp ((t : ℝ) • L) *ᵥ meanDisag P ξd t = meanDisag P ξd 0 := by
    open scoped Matrix.Norms.Operator in simpa [Real.toNNReal_coe] using hg_eq
  rw [← hgt, Matrix.mulVec_mulVec, exp_neg_mul_exp, Matrix.one_mulVec]
/-- Exponential decay `‖𝔼[ξ̃(t)]‖₂ ≤ e^{-λ₁ t} ‖𝔼[ξ̃(0)]‖₂`
(`\label{prop:consensus_covariance}`). -/
theorem norm_meanDisag_le (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW N.laplacianMatrix σ ξd ξd₀) (t : ℝ≥0) :
    ‖WithLp.toLp 2 (meanDisag P ξd t)‖ ≤
      Real.exp (-algConn N.laplacianMatrix * (t : ℝ)) * ‖WithLp.toLp 2 (meanDisag P ξd 0)‖ := by
  rw [meanDisag_eq_exp_mulVec hW_cont hξd t]; rw [isDisagreementSDE_iff] at hξd
  refine norm_exp_neg_smul_mulVec_le hn hconn t.coe_nonneg ?_; simp only [meanDisag_apply]
  rw [Finset.sum_congr rfl fun i _ ↦
      integral_congr_ae (IsMultiItoProcess.zero_ae_eq hW_cont (hξd.2 i)),
    ← integral_finsetSum Finset.univ fun i _ ↦ (hξd.2 i).memLp_init.integrable one_le_two]
  exact (integral_congr_ae (.of_forall hξd.1)).trans (integral_zero _ _)
/-- `disagSecondMoment P ξd t` is left-invariant under `Matrix.centeringProj (Fin n)`. -/
theorem centeringProj_mul_disagSecondMoment (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian) (hone : L *ᵥ 1 = 0)
    {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW L σ ξd ξd₀) (t : ℝ≥0) :
    Matrix.centeringProj (Fin n) * disagSecondMoment P ξd t = disagSecondMoment P ξd t := by
  have hξd' := isDisagreementSDE_iff.mp hξd
  have hT : Lᵀ = L := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.eq
  have hLcol (k : Fin n) : ∑ i : Fin n, L i k = 0 := by
    have h := congrFun hone k; rw [← hT] at h; simpa [Matrix.mulVec, dotProduct] using h
  have hsum_ae : ∀ᵐ ω ∂P, ∑ i : Fin n, ξd i t ω = 0 := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hξd'.2 i).ae_eq t,
      ae_all_iff.mpr fun i ↦ ae_integrableOn_Ioc_of_brownianIntegrable
        (hξd'.2 i).brownianIntegrable_drift t,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ (itoIntegral_const_real_indist (hW j)
        (hW_cont j) (σ * Matrix.centeringProj (Fin n) i j)).ae_eq_eval t]
      with ω hω_eq hω_int hω_ito
    rw [show ∑ i : Fin n, ξd i t ω = (∑ i : Fin n, ξd₀ i ω) +
        (∑ i : Fin n, ∫ s in Set.Ioc 0 t, -(L *ᵥ (fun k ↦ ξd k s ω)) i ∂nnvolume) +
        ∑ i : Fin n, ∑ j : Fin n, (σ * Matrix.centeringProj (Fin n) i j) * W j t ω by
      simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hω_eq i]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ hω_ito i j, hξd'.1 ω,
      show ∑ i : Fin n, ∫ s in Set.Ioc 0 t, -(L *ᵥ (fun k ↦ ξd k s ω)) i ∂nnvolume = 0 by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hω_int i]
        refine (integral_congr_ae (.of_forall fun s ↦ ?_)).trans (integral_zero _ _)
        simp only [Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hLcol, zero_mul, Finset.sum_const_zero, neg_zero],
      show ∑ i : Fin n, ∑ j : Fin n, (σ * Matrix.centeringProj (Fin n) i j) * W j t ω = 0 by
        rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hPcol : ∑ i : Fin n, Matrix.centeringProj (Fin n) i j = 0 := by
          simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
            Matrix.sum_centeringProj_mulVec (Fin n) (Pi.single j (1 : ℝ))
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hPcol, zero_mul, mul_zero],
      add_zero, add_zero]
  ext i j; rw [Matrix.mul_apply]
  have hcol : ∑ k : Fin n, disagSecondMoment P ξd t k j = 0 := by
    have hsum := (integral_finsetSum (μ := P) Finset.univ fun k _ ↦
      ((hξd'.2 k).memLp_X t).integrable_mul ((hξd'.2 j).memLp_X t)).symm
    simpa only [disagSecondMoment_apply, Pi.mul_apply] using hsum.trans
      ((integral_congr_ae (hsum_ae.mono fun ω hω ↦ by
        change (∑ k : Fin n, ξd k t ω * ξd j t ω) = 0; rw [← Finset.sum_mul, hω, zero_mul])).trans
        (integral_zero _ _))
  simp only [Matrix.centeringProj_apply, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hcol, mul_zero, sub_zero]
/-- `disagSecondMoment P ξd t` is right-invariant under `Matrix.centeringProj (Fin n)`. -/
theorem disagSecondMoment_mul_centeringProj (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsHermitian) (hone : L *ᵥ 1 = 0)
    {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW L σ ξd ξd₀) (t : ℝ≥0) :
    disagSecondMoment P ξd t * Matrix.centeringProj (Fin n) = disagSecondMoment P ξd t := by
  have h1 := congrArg Matrix.transpose (centeringProj_mul_disagSecondMoment hW_cont hL hone hξd t)
  rwa [Matrix.transpose_mul, (Matrix.isSymm_centeringProj (Fin n)).eq,
    (disagSecondMoment_isSymm P ξd t).eq] at h1
omit [IsProbabilityMeasure P] in
private lemma integral_mul_neg_mulVec_eq {X : Fin n → ℝ≥0 → Ω → ℝ}
    (hX_lp : ∀ i t, MemLp (X i t) 2 P) {L : Matrix (Fin n) (Fin n) ℝ} (r : ℝ) (a b : Fin n) :
    Integrable (fun ω ↦ X a r.toNNReal ω * -(L *ᵥ (fun k ↦ X k r.toNNReal ω)) b) P ∧
    ∫ ω, X a r.toNNReal ω * -(L *ᵥ (fun k ↦ X k r.toNNReal ω)) b ∂P =
      -(disagSecondMoment P X r.toNNReal * Lᵀ) a b := by
  have hint (k : Fin n) := ((hX_lp a r.toNNReal).integrable_mul (hX_lp k r.toNNReal)).const_mul
    (L b k) |>.congr (.of_forall fun ω ↦ show L b k * (X a r.toNNReal ω * X k r.toNNReal ω) =
      X a r.toNNReal ω * (L b k * X k r.toNNReal ω) by ring)
  refine ⟨by simp_rw [mul_neg, Matrix.mulVec, dotProduct, Finset.mul_sum]
             exact (integrable_finsetSum Finset.univ fun k _ ↦ hint k).neg, ?_⟩
  simp_rw [mul_neg, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [integral_neg, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, disagSecondMoment_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦
    (integral_congr_ae (.of_forall fun ω ↦ show X a r.toNNReal ω * (L b k * X k r.toNNReal ω) =
      (X a r.toNNReal ω * X k r.toNNReal ω) * L b k by ring)).trans (integral_mul_const _ _)
/-- Differential Lyapunov equation `d/dt Σ(t)_{ij} = (-L Σ(t) - Σ(t) L + σ² P)_{ij}`
(`\label{prop:consensus_covariance}`, part (ii)). -/
theorem hasDerivWithinAt_disagSecondMoment (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW L σ ξd ξd₀) {t : ℝ} (ht : 0 ≤ t) (i j : Fin n) :
    HasDerivWithinAt (fun r : ℝ ↦ disagSecondMoment P ξd r.toNNReal i j)
      ((-(L * disagSecondMoment P ξd t.toNNReal) - disagSecondMoment P ξd t.toNNReal * L +
        σ ^ 2 • Matrix.centeringProj (Fin n)) i j) (Set.Ici 0) t := by
  have hξd' := isDisagreementSDE_iff.mp hξd
  have hL_symm : Lᵀ = L := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hL.eq
  have hcont : Continuous (fun r : ℝ ↦ disagSecondMoment P ξd r.toNNReal) := continuous_matrix
    fun a b ↦ (continuous_integral_toNNReal (fun k ↦ (hξd'.2 k).ae_continuous_X)
      (fun k s ↦ (hξd'.2 k).memLp_X s)
      (fun k T ↦ IsMultiItoProcess.memLp_sSup_abs_Icc hW_cont (hξd'.2 k) T) a b).2
  have hint_eq (s : ℝ≥0) : disagSecondMoment P ξd s i j = disagSecondMoment P ξd 0 i j +
      ∫ r in (0 : ℝ)..(s : ℝ), (-(L * disagSecondMoment P ξd r.toNNReal) -
        disagSecondMoment P ξd r.toNNReal * L + σ ^ 2 • Matrix.centeringProj (Fin n)) i j := by
    rw [disagSecondMoment_apply, show disagSecondMoment P ξd 0 i j = ∫ ω, ξd₀ i ω * ξd₀ j ω ∂P from
        integral_congr_ae (by filter_upwards [IsMultiItoProcess.zero_ae_eq hW_cont (hξd'.2 i),
          IsMultiItoProcess.zero_ae_eq hW_cont (hξd'.2 j)] with ω hi hj; rw [hi, hj]),
      ← sub_eq_iff_eq_add',
      IsMultiItoProcess.integral_mul_sub_eq_time_omega hW_cont hW_orth (hξd'.2 i) (hξd'.2 j) s,
      setIntegral_Ioc_nnvolume_eq_intervalIntegral]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    obtain ⟨hInt1, hI1⟩ :=
      integral_mul_neg_mulVec_eq (fun a u ↦ (hξd'.2 a).memLp_X u) (L := L) r i j
    obtain ⟨hInt2, hI2⟩ :=
      integral_mul_neg_mulVec_eq (fun a u ↦ (hξd'.2 a).memLp_X u) (L := L) r j i
    have hadd1 := integral_add (hInt1.add hInt2)
      (integrable_const (∑ k : Fin n, (σ * Matrix.centeringProj (Fin n) i k) *
        (σ * Matrix.centeringProj (Fin n) j k)) : Integrable _ P)
    have hadd2 := integral_add hInt1 hInt2
    dsimp only [Pi.add_apply] at hadd1 hadd2; rw [hadd1, hadd2]
    rw [show ∫ ω, ξd i r.toNNReal ω * -(L *ᵥ (fun k ↦ ξd k r.toNNReal ω)) j ∂P =
          -(disagSecondMoment P ξd r.toNNReal * L) i j by simpa [hL_symm] using hI1,
      show ∫ ω, ξd j r.toNNReal ω * -(L *ᵥ (fun k ↦ ξd k r.toNNReal ω)) i ∂P =
          -(L * disagSecondMoment P ξd r.toNNReal) i j by
        rw [hI2, hL_symm, ← show (L * disagSecondMoment P ξd r.toNNReal)ᵀ =
          disagSecondMoment P ξd r.toNNReal * L by
            rw [Matrix.transpose_mul, hL_symm, (disagSecondMoment_isSymm P ξd r.toNNReal).eq],
          Matrix.transpose_apply],
      integral_const, probReal_univ, one_smul, show ∑ k : Fin n,
        (σ * Matrix.centeringProj (Fin n) i k) * (σ * Matrix.centeringProj (Fin n) j k) =
        (σ ^ 2 • Matrix.centeringProj (Fin n)) i j by
      rw [Matrix.smul_apply, smul_eq_mul,
        ← show (Matrix.centeringProj (Fin n) * Matrix.centeringProj (Fin n)) i j =
          Matrix.centeringProj (Fin n) i j by rw [Matrix.centeringProj_mul_centeringProj],
        Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Matrix.centeringProj (Fin n) j k = Matrix.centeringProj (Fin n) k j by
        simpa using congrFun (congrFun (Matrix.isSymm_centeringProj (Fin n)).eq k) j]; ring]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]; ring
  have hf_cont : Continuous (fun r : ℝ ↦
      (-(L * disagSecondMoment P ξd r.toNNReal) - disagSecondMoment P ξd r.toNNReal * L +
        σ ^ 2 • Matrix.centeringProj (Fin n)) i j) :=
    (((continuous_const.matrix_mul hcont).neg.sub
      (hcont.matrix_mul continuous_const)).add continuous_const).matrix_elem i j
  refine ((intervalIntegral.integral_hasStrictDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume _) hf_cont.continuousAt).hasDerivAt.const_add
      (disagSecondMoment P ξd 0 i j)).hasDerivWithinAt.congr
    (fun r hr ↦ by have h := hint_eq r.toNNReal; rwa [Real.coe_toNNReal r hr] at h)
    (by have h := hint_eq t.toNNReal; rwa [Real.coe_toNNReal t ht] at h)
/-- Closed-form covariance formula
`Σ(t) = e^{-t L} Σ(0) e^{-t L} + (σ² / 2) • (L† - e^{-t L} L† e^{-t L})`. -/
theorem disagSecondMoment_eq_explicit {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW N.laplacianMatrix σ ξd ξd₀) (t : ℝ≥0) :
    disagSecondMoment P ξd t =
      NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) * disagSecondMoment P ξd 0 *
        NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) +
      (σ ^ 2 / 2 : ℝ) • (N.laplacianMatrix.hermitianPseudoInverse -
        NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) *
          N.laplacianMatrix.hermitianPseudoInverse *
          NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix))) := by
  let SInf : Matrix (Fin n) (Fin n) ℝ := (σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse
  obtain ⟨_, _, hLP_eq, hPL_eq⟩ := centeringProj_mul_hermitianPseudoInverse hconn
  have hstat : N.laplacianMatrix * SInf + SInf * N.laplacianMatrix =
      σ ^ 2 • Matrix.centeringProj (Fin n) := by
    dsimp only [SInf]; rw [Matrix.mul_smul, Matrix.smul_mul, hLP_eq, hPL_eq, ← add_smul]
    congr 1; ring
  let Δ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ disagSecondMoment P ξd r.toNNReal - SInf
  have hΔ_deriv : ∀ r ∈ Set.Ici (0 : ℝ), ∀ i j : Fin n,
      HasDerivWithinAt (fun u ↦ Δ u i j)
        ((-(N.laplacianMatrix * Δ r) - Δ r * N.laplacianMatrix) i j) (Set.Ici 0) r :=
    fun r hr i j ↦ ((hasDerivWithinAt_disagSecondMoment hW_cont hW_orth
      N.isHermitian_laplacianMatrix hξd hr i j).sub
      (hasDerivWithinAt_const r (Set.Ici 0) (SInf i j))).congr_deriv <| by
        rw [sub_zero]; exact congrFun (congrFun (by
          simp only [Δ, Matrix.mul_sub, Matrix.sub_mul]; rw [← hstat]; abel) i) j
  have hG_eq : NormedSpace.exp ((t : ℝ) • N.laplacianMatrix) * Δ (t : ℝ) *
      NormedSpace.exp ((t : ℝ) • N.laplacianMatrix) = Δ 0 := by
    ext i j; have h0 := eq_zero_of_hasDerivWithinAt_zero
      (g := fun r ↦ (NormedSpace.exp (r • N.laplacianMatrix) * Δ r *
        NormedSpace.exp (r • N.laplacianMatrix)) i j)
      (fun r hr ↦ by
        refine (hasDerivWithinAt_exp_mul_exp N.laplacianMatrix (hΔ_deriv r hr) i j).congr_deriv ?_
        have hzero : (NormedSpace.exp (r • N.laplacianMatrix) * N.laplacianMatrix) * Δ r *
              NormedSpace.exp (r • N.laplacianMatrix) +
            NormedSpace.exp (r • N.laplacianMatrix) *
              (-(N.laplacianMatrix * Δ r) - Δ r * N.laplacianMatrix) *
              NormedSpace.exp (r • N.laplacianMatrix) +
            NormedSpace.exp (r • N.laplacianMatrix) * Δ r *
              (N.laplacianMatrix * NormedSpace.exp (r • N.laplacianMatrix)) = 0 := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
            Matrix.mul_assoc]; abel
        exact congrFun (congrFun hzero i) j) t
    open scoped Matrix.Norms.Operator in simpa using h0
  have hΔt : disagSecondMoment P ξd t - SInf =
      NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) * (disagSecondMoment P ξd 0 - SInf) *
        NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) := by
    have hmul_pos : NormedSpace.exp ((t : ℝ) • N.laplacianMatrix) *
        NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) = 1 := by
      simpa only [neg_neg] using exp_neg_mul_exp (-N.laplacianMatrix) (t : ℝ)
    simpa only [Δ, Real.toNNReal_coe, Real.toNNReal_zero] using (show Δ (t : ℝ) =
        NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) * Δ 0 *
          NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) by
      rw [← hG_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, exp_neg_mul_exp, Matrix.one_mul,
        Matrix.mul_assoc, hmul_pos, Matrix.mul_one])
  rw [eq_add_of_sub_eq hΔt]
  simp only [SInf, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]; abel
private lemma exp_neg_smul_comm_centeringProj {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (hone : L *ᵥ 1 = 0) (r : ℝ) :
    NormedSpace.exp (r • (-L)) * Matrix.centeringProj (Fin n) =
      Matrix.centeringProj (Fin n) * NormedSpace.exp (r • (-L)) := by
  open scoped Matrix.Norms.Operator in
  exact (Commute.exp_left (((Commute.symm ((centeringProj_mul_laplacianMatrix hL hone).trans
    (laplacianMatrix_mul_centeringProj hone).symm)).neg_left).smul_left r)).eq
/-- Steady-state convergence `Σ(t) → (σ² / 2) • L†` (`\label{prop:consensus_covariance}`). -/
theorem tendsto_disagSecondMoment (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW N.laplacianMatrix σ ξd ξd₀) :
    Tendsto (fun t : ℝ≥0 ↦ disagSecondMoment P ξd t) atTop
      (𝓝 ((σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse)) := by
  have hL := N.isHermitian_laplacianMatrix; have hone := N.laplacianMatrix_mulVec_const 1
  obtain ⟨hPLpinv, hLpinvP, _, _⟩ := centeringProj_mul_hermitianPseudoInverse hconn
  have hEP : Tendsto (fun t : ℝ≥0 ↦ NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) *
      Matrix.centeringProj (Fin n)) atTop (𝓝 0) :=
    (tendsto_exp_neg_smul_mul_proj hn hconn).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hPE := hEP.congr fun t : ℝ≥0 ↦ exp_neg_smul_comm_centeringProj hL hone (t : ℝ)
  have hconj (M : Matrix (Fin n) (Fin n) ℝ)
      (hPM : Matrix.centeringProj (Fin n) * M = M) (hMP : M * Matrix.centeringProj (Fin n) = M) :
      Tendsto (fun t : ℝ≥0 ↦ NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) * M *
        NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix))) atTop (𝓝 0) := by
    have ht0 := (hEP.mul (tendsto_const_nhds (x := M))).mul hPE; rw [zero_mul, mul_zero] at ht0
    exact ht0.congr fun t ↦ by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc _ M, hPM,
      ← Matrix.mul_assoc M, hMP]
  have htot := (hconj (disagSecondMoment P ξd 0)
      (centeringProj_mul_disagSecondMoment hW_cont hL hone hξd 0)
      (disagSecondMoment_mul_centeringProj hW_cont hL hone hξd 0)).add
    ((tendsto_const_nhds (x := N.laplacianMatrix.hermitianPseudoInverse).sub
      (hconj N.laplacianMatrix.hermitianPseudoInverse hPLpinv hLpinvP)).const_smul (σ ^ 2 / 2 : ℝ))
  rw [zero_add, sub_zero] at htot
  exact htot.congr fun t ↦ (disagSecondMoment_eq_explicit hconn hW_cont hW_orth hξd t).symm
end WithProbSpace
/-- Direct uniqueness theorem for the Lyapunov equation on `1⊥` via
`Matrix.PosDef.existsUnique_lyapunov` on a disagreement basis `R`. -/
theorem eq_steadyState_of_lyapunov_on_disag (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (σ : ℝ) {X : Matrix (Fin n) (Fin n) ℝ}
    (hPX : Matrix.centeringProj (Fin n) * X = X) (hXP : X * Matrix.centeringProj (Fin n) = X)
    (hlyap : -(N.laplacianMatrix * X) - X * N.laplacianMatrix +
      σ ^ 2 • Matrix.centeringProj (Fin n) = 0) :
    X = (σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse := by
  have _ : NeZero n := ⟨by omega⟩; obtain ⟨R, hR⟩ := Matrix.exists_isDisagreementBasis_fin n
  let SInf : Matrix (Fin n) (Fin n) ℝ := (σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse
  let S : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Rᵀ * N.laplacianMatrix * R
  have hS_pos : S.PosDef := Matrix.posDef_reducedMatrix N.posSemidef_laplacianMatrix
    (N.laplacianMatrix_mulVec_const 1) (fun x hx i j ↦ by
      obtain ⟨c, hc⟩ := (N.laplacianMatrix_mulVec_eq_zero_iff_const_of_connected hconn x).mp hx
      rw [hc i, hc j]) hR
  have hRR : R * Rᵀ = Matrix.centeringProj (Fin n) := by
    rw [hR.mul_transpose, centeringProj_eq_consensusProjMatrix]
  obtain ⟨hPLpinv, hLpinvP, hLP, hPL⟩ := centeringProj_mul_hermitianPseudoInverse hconn
  have hPS : Matrix.centeringProj (Fin n) * SInf = SInf := by
    dsimp [SInf]; rw [Matrix.mul_smul, hPLpinv]
  have hSP : SInf * Matrix.centeringProj (Fin n) = SInf := by
    dsimp [SInf]; rw [Matrix.smul_mul, hLpinvP]
  have hSeq : -(N.laplacianMatrix * SInf) - SInf * N.laplacianMatrix +
      σ ^ 2 • Matrix.centeringProj (Fin n) = 0 := by
    dsimp [SInf]; rw [Matrix.mul_smul, Matrix.smul_mul, hLP, hPL, ← neg_smul, ← sub_smul,
      ← add_smul, show -(σ ^ 2 / 2) - σ ^ 2 / 2 + σ ^ 2 = 0 by ring, zero_smul]
  have hPL' := centeringProj_mul_laplacianMatrix N.isHermitian_laplacianMatrix
    (N.laplacianMatrix_mulVec_const 1)
  have hreduce (Y : Matrix (Fin n) (Fin n) ℝ) (hPY : Matrix.centeringProj (Fin n) * Y = Y)
      (hYeq : -(N.laplacianMatrix * Y) - Y * N.laplacianMatrix +
        σ ^ 2 • Matrix.centeringProj (Fin n) = 0) : S * (Rᵀ * Y * R) + (Rᵀ * Y * R) * S =
        σ ^ 2 • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ) := by
    have hsum : N.laplacianMatrix * Y + Y * N.laplacianMatrix =
        σ ^ 2 • Matrix.centeringProj (Fin n) := by
      have h := congrArg (fun M ↦ M + (N.laplacianMatrix * Y + Y * N.laplacianMatrix)) hYeq
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h.symm
    rw [show S * (Rᵀ * Y * R) = Rᵀ * (N.laplacianMatrix * Y) * R by
        dsimp [S]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc R Rᵀ, hRR, ← Matrix.mul_assoc _ Y, hPY],
      show (Rᵀ * Y * R) * S = Rᵀ * (Y * N.laplacianMatrix) * R by
        dsimp [S]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc R Rᵀ, hRR, ← Matrix.mul_assoc _ N.laplacianMatrix, hPL'],
      ← Matrix.add_mul, ← Matrix.mul_add, hsum, Matrix.mul_smul, Matrix.smul_mul]
    congr 1; rw [← hRR]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Rᵀ R, hR.transpose_mul_self, Matrix.one_mul]
  have huniq := (hS_pos.existsUnique_lyapunov
      (σ ^ 2 • (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ))).unique
    (hreduce X hPX hlyap) (hreduce SInf hPS hSeq)
  have hconj (Y : Matrix (Fin n) (Fin n) ℝ) (hPY : Matrix.centeringProj (Fin n) * Y = Y)
      (hYP : Y * Matrix.centeringProj (Fin n) = Y) : R * (Rᵀ * Y * R) * Rᵀ = Y := by
    calc R * (Rᵀ * Y * R) * Rᵀ = (R * Rᵀ) * (Y * (R * Rᵀ)) := by simp only [Matrix.mul_assoc]
      _ = Y := by rw [hRR, hYP, hPY]
  rw [← hconj X hPX hXP, huniq, hconj SInf hPS hSP]
/-- Existence and uniqueness of the steady-state Lyapunov solution on `1⊥`. -/
theorem lyapunov_unique_on_disag (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (σ : ℝ) : ∃! X : Matrix (Fin n) (Fin n) ℝ,
      Matrix.centeringProj (Fin n) * X = X ∧ X * Matrix.centeringProj (Fin n) = X ∧
      -(N.laplacianMatrix * X) - X * N.laplacianMatrix +
        σ ^ 2 • Matrix.centeringProj (Fin n) = 0 := by
  obtain ⟨hPLpinv, hLpinvP, hLP, hPL⟩ := centeringProj_mul_hermitianPseudoInverse hconn
  refine ⟨(σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse,
    ⟨by simp [hPLpinv], by simp [hLpinvP], ?_⟩,
    fun X ⟨h1, h2, h3⟩ ↦ eq_steadyState_of_lyapunov_on_disag hn hconn σ h1 h2 h3⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, hLP, hPL, ← neg_smul, ← sub_smul, ← add_smul,
    show -(σ ^ 2 / 2) - σ ^ 2 / 2 + σ ^ 2 = 0 by ring, zero_smul]
/-- Proposition `\label{prop:consensus_covariance}`: mean decay, covariance Lyapunov ODE,
steady-state convergence, and uniqueness on `1⊥`. -/
theorem prop_consensus_covariance (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin n → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {σ : ℝ} {ξd : Fin n → ℝ≥0 → Ω → ℝ} {ξd₀ : Fin n → Ω → ℝ}
    (hξd : IsDisagreementSDE ℱ W P hW N.laplacianMatrix σ ξd ξd₀) :
    (∀ t : ℝ≥0, meanDisag P ξd t = NormedSpace.exp ((t : ℝ) • (-N.laplacianMatrix)) *ᵥ
        meanDisag P ξd 0 ∧ ‖WithLp.toLp 2 (meanDisag P ξd t)‖ ≤
        Real.exp (-algConn N.laplacianMatrix * (t : ℝ)) * ‖WithLp.toLp 2 (meanDisag P ξd 0)‖) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ i j : Fin n, HasDerivWithinAt
      (fun r : ℝ ↦ disagSecondMoment P ξd r.toNNReal i j)
      ((-(N.laplacianMatrix * disagSecondMoment P ξd t.toNNReal) - disagSecondMoment P ξd
        t.toNNReal * N.laplacianMatrix + σ ^ 2 • Matrix.centeringProj (Fin n)) i j) (Set.Ici 0) t) ∧
    Tendsto (fun t : ℝ≥0 ↦ disagSecondMoment P ξd t) atTop
      (𝓝 ((σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse)) ∧
    (∀ X : Matrix (Fin n) (Fin n) ℝ, Matrix.centeringProj (Fin n) * X = X →
      X * Matrix.centeringProj (Fin n) = X → -(N.laplacianMatrix * X) - X * N.laplacianMatrix +
        σ ^ 2 • Matrix.centeringProj (Fin n) = 0 →
      X = (σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse) :=
  ⟨fun t ↦ ⟨meanDisag_eq_exp_mulVec hW_cont hξd t, norm_meanDisag_le hn hconn hW_cont hξd t⟩,
    fun _ ht i j ↦ hasDerivWithinAt_disagSecondMoment hW_cont hW_orth
      N.isHermitian_laplacianMatrix hξd ht i j,
    tendsto_disagSecondMoment hn hconn hW_cont hW_orth hξd,
    fun _ h1 h2 h3 ↦ eq_steadyState_of_lyapunov_on_disag hn hconn σ h1 h2 h3⟩
end ConsensusCovariance

/-! ### 4. First-Order Network Coherence, Kirchhoff Index, Pairwise Variances, and §2.4 Signs -/
section CoherenceAndVariance
variable {n : ℕ}
/-- Spectral trace formula `K_f(L) = n ∑_{k=1}^{n-1} λ_k⁻¹` (`\eqref{eq:Kf_trace}`). -/
theorem kirchhoffIndex_eq_card_mul_eigInc_sum (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) : kirchhoffIndex N.laplacianMatrix =
      (n : ℝ) * ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val),
        (eigInc N.laplacianMatrix k.val)⁻¹ := by
  rw [kirchhoffIndex_eq_card_mul_trace N.isHermitian_laplacianMatrix
    (N.laplacianMatrix_mulVec_const 1), hermitianPseudoInverse_eq_sum_eigenbasis hn hconn]
  congr 1; simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (Matrix.vecMulVec (ascEigenvectorBasis N.isHermitian_laplacianMatrix k).ofLp
      (ascEigenvectorBasis N.isHermitian_laplacianMatrix k).ofLp).trace = 1 by
    simpa [Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using
      dotProduct_ascEigenvectorBasis N.isHermitian_laplacianMatrix k k, mul_one]
/-- Spectral formula `H = (σ² / (2 n)) ∑_{k=1}^{n-1} λ_k⁻¹` (`\eqref{eq:coherence_trace}`). -/
theorem networkCoherence_eq_eigInc_sum (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) (σ : ℝ) : networkCoherence σ N.laplacianMatrix = σ ^ 2 / (2 * (n : ℝ)) *
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val), (eigInc N.laplacianMatrix k.val)⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [networkCoherence_def, kirchhoffIndex_eq_card_mul_eigInc_sum hn hconn]; field_simp [hn_ne]
/-- Steady-state average disagreement variance equals `networkCoherence σ L`
(`\eqref{eq:coherence_def}`, `\eqref{eq:coherence_trace}`). -/
theorem tendsto_avg_disag_var_eq_networkCoherence (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {σ : ℝ} {ξ : Fin n → ℝ≥0 → Ω → ℝ} {ξ₀ : Fin n → Ω → ℝ}
    (hξ : IsConsensusSDE ℱ W P hW N.laplacianMatrix σ ξ ξ₀) :
    Tendsto (fun t : ℝ≥0 ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (ξ i t ω - instAvg ξ t ω) ^ 2 ∂P)
      atTop (𝓝 (networkCoherence σ N.laplacianMatrix)) := by
  have hξd := isDisagreementSDE_of_isConsensusSDE hW_cont N.isHermitian_laplacianMatrix
    (N.laplacianMatrix_mulVec_const 1) hξ
  have hcont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ (n : ℝ)⁻¹ * M.trace :=
    continuous_const.mul continuous_id.matrix_trace
  refine ((hcont.continuousAt.tendsto.comp (tendsto_disagSecondMoment hn hconn hW_cont hW_orth
    hξd)).congr fun t ↦ ?_).trans (by
      rw [show (n : ℝ)⁻¹ * ((σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse).trace =
            networkCoherence σ N.laplacianMatrix by
          rw [Matrix.trace_smul, smul_eq_mul, networkCoherence_eq_trace (by omega) σ
            N.isHermitian_laplacianMatrix (N.laplacianMatrix_mulVec_const 1)]; ring])
  simp only [Function.comp_apply, Matrix.trace, Matrix.diag_apply, disagSecondMoment_apply,
    disagProcess_apply, sq]
/-- Pairwise steady-state variance `(σ² / 2) * effRes L i j` (`\eqref{eq:var_resistance}`). -/
theorem tendsto_pairwise_diff_sq_eq_effRes (hn : 2 ≤ n) {N : ResistorNetwork (Fin n)}
    (hconn : N.Connected) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin n → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j : Fin n, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {σ : ℝ} {ξ : Fin n → ℝ≥0 → Ω → ℝ} {ξ₀ : Fin n → Ω → ℝ}
    (hξ : IsConsensusSDE ℱ W P hW N.laplacianMatrix σ ξ ξ₀) (i j : Fin n) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, (ξ i t ω - ξ j t ω) ^ 2 ∂P) atTop
      (𝓝 ((σ ^ 2 / 2 : ℝ) * effRes N.laplacianMatrix i j)) := by
  have hξd := isDisagreementSDE_of_isConsensusSDE hW_cont N.isHermitian_laplacianMatrix
    (N.laplacianMatrix_mulVec_const 1) hξ
  have hcont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i i + M j j - 2 * M i j :=
    ((continuous_id.matrix_elem i i).add (continuous_id.matrix_elem j j)).sub
      (continuous_const.mul (continuous_id.matrix_elem i j))
  refine ((hcont.continuousAt.tendsto.comp (tendsto_disagSecondMoment hn hconn hW_cont hW_orth
    hξd)).congr fun t ↦ ?_).trans (by
      rw [show ((σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse) i i +
            ((σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse) j j -
            2 * ((σ ^ 2 / 2 : ℝ) • N.laplacianMatrix.hermitianPseudoInverse) i j =
            (σ ^ 2 / 2 : ℝ) * effRes N.laplacianMatrix i j by
          rw [effRes_eq_entry]; simp only [Matrix.smul_apply, smul_eq_mul]; ring])
  have hξd' := isDisagreementSDE_iff.mp hξd
  have h1 := ((hξd'.2 i).memLp_X t).integrable_mul ((hξd'.2 i).memLp_X t)
  have h2 := ((hξd'.2 j).memLp_X t).integrable_mul ((hξd'.2 j).memLp_X t)
  have h3 := ((hξd'.2 i).memLp_X t).integrable_mul ((hξd'.2 j).memLp_X t)
  simp only [Function.comp_apply, disagSecondMoment_apply]
  have hsub := integral_sub (h1.add h2) (h3.const_mul 2); have hadd := integral_add h1 h2
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at hsub hadd
  rw [← integral_const_mul, ← hadd, ← hsub]
  exact integral_congr_ae (.of_forall fun ω ↦ by simp only [disagProcess_apply]; ring)
/-- Nonnegativity `0 ≤ deltaGain L p q w` (`\eqref{eq:delta_pq_def}`). -/
theorem deltaGain_nonneg_of_isHermitian (hn : 3 ≤ n) {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsHermitian) (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ deltaGain L p q w :=
  (deltaGain_bounds hn hL p q hw).1
/-- Nonnegativity `0 ≤ kirchhoffGain L p q w` (`\eqref{eq:I_pq_def}`). -/
theorem kirchhoffGain_nonneg_of_connected {N : ResistorNetwork (Fin n)} (hconn : N.Connected)
    (p q : Fin n) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ kirchhoffGain N.laplacianMatrix p q w := by
  simpa only [kirchhoffGain_zero] using kirchhoffGain_mono_weight hconn p q le_rfl hw
end CoherenceAndVariance

/-! ### 5. Constructive Non-Vacuity Witnesses on Canonical `MultiWienerSpace (Fin n)` -/
section InhabitationWitness
variable {n : ℕ}
private noncomputable def ouCoord (L : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ)
    (i : Fin n) (t : ℝ≥0) (ω : MultiWienerSpace (Fin n)) : ℝ :=
  σ * multiWienerCoord (κ := Fin n) i t ω - σ * ∑ b : Fin n, NormedSpace.exp ((t : ℝ) • (-L)) i b *
    ∫ s in Set.Ioc 0 t, ((NormedSpace.exp ((s : ℝ) • L) * L) *ᵥ
      (fun j ↦ multiWienerCoord (κ := Fin n) j s ω)) b ∂nnvolume
private lemma ouCoord_cont_and_integral (L : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (i : Fin n)
    (ω : MultiWienerSpace (Fin n)) :
    Continuous (fun t : ℝ≥0 ↦ ouCoord L σ i t ω) ∧ ∀ t : ℝ≥0, ouCoord L σ i t ω =
      (∫ s in Set.Ioc 0 t, -(L *ᵥ (fun k ↦ ouCoord L σ k s ω)) i ∂nnvolume) +
        σ * multiWienerCoord (κ := Fin n) i t ω := by
  let w : ℝ≥0 → Fin n → ℝ := fun s j ↦ multiWienerCoord (κ := Fin n) j s ω
  have hw_cont : Continuous w := continuous_pi fun j ↦ continuous_multiWienerCoord j ω
  let f : ℝ → Fin n → ℝ := fun r ↦ (NormedSpace.exp (r • L) * L) *ᵥ w r.toNNReal
  have hf_cont : Continuous f := ((Matrix.continuous_exp_smul L).matrix_mul
    continuous_const).matrix_mulVec (hw_cont.comp continuous_real_toNNReal)
  let F : ℝ → Fin n → ℝ := fun r a ↦ ∫ u in (0 : ℝ)..r, f u a
  have hF_deriv (r : ℝ) : HasDerivAt F (f r) r := hasDerivAt_pi.mpr fun a ↦
    have hfa := (continuous_apply a).comp hf_cont
    (intervalIntegral.integral_hasStrictDerivAt_right (hfa.intervalIntegrable 0 r)
      (hfa.stronglyMeasurableAtFilter volume _) hfa.continuousAt).hasDerivAt
  let G : ℝ → Fin n → ℝ := fun r ↦ NormedSpace.exp (r • (-L)) *ᵥ F r
  have hG_deriv (r : ℝ) : HasDerivAt G (-(L *ᵥ G r) + L *ᵥ w r.toNNReal) r :=
    ((hasDerivWithinAt_exp_mulVec (-L) (hF_deriv r).hasDerivWithinAt).hasDerivAt
      Filter.univ_mem).congr_deriv <| by
      rw [show NormedSpace.exp (r • (-L)) * (-L) = -(L * NormedSpace.exp (r • (-L))) by
        simpa only [Matrix.neg_mul] using Matrix.exp_smul_mul_self (-L) r,
        Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]; dsimp only [G, f]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, exp_neg_mul_exp,
        Matrix.one_mul]
  have hG_eq_ou (s : ℝ≥0) (a : Fin n) : ouCoord L σ a s ω = σ * w s a - σ * G (s : ℝ) a := by
    simp only [ouCoord, G, F, Matrix.mulVec, dotProduct]; congr 2
    refine Finset.sum_congr rfl fun b _ ↦ congrArg (NormedSpace.exp ((s : ℝ) • (-L)) a b * ·) ?_
    rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral, intervalIntegral.integral_of_le s.coe_nonneg,
      intervalIntegral.integral_of_le s.coe_nonneg]
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp only [f, w, Matrix.mulVec, dotProduct, Real.coe_toNNReal r hr.1.le]
  have hG_cont : Continuous G := (Matrix.continuous_exp_smul (-L)).matrix_mulVec
    (continuous_pi fun b ↦ intervalIntegral.continuous_primitive
      (fun x y ↦ ((continuous_apply b).comp hf_cont).intervalIntegrable x y) 0)
  refine ⟨(continuous_const.mul (continuous_multiWienerCoord i ω)).sub
      (continuous_const.mul (((continuous_apply i).comp hG_cont).comp NNReal.continuous_coe))
        |>.congr fun s ↦ (hG_eq_ou s i).symm, fun t ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ G r i) (f' := fun r ↦ (-(L *ᵥ G r) + L *ᵥ w r.toNNReal) i)
    (fun r _ ↦ (hasDerivAt_pi.mp (hG_deriv r)) i)
    ((((continuous_apply i).comp (continuous_const.matrix_mulVec hG_cont)).neg.add
      ((continuous_apply i).comp (continuous_const.matrix_mulVec
        (hw_cont.comp continuous_real_toNNReal)))).intervalIntegrable 0 (t : ℝ))
  rw [show G 0 i = 0 by simp [G, F, Matrix.mulVec, dotProduct], sub_zero] at hftc
  rw [hG_eq_ou t i, setIntegral_Ioc_nnvolume_eq_intervalIntegral,
    show ∫ r in (0 : ℝ)..(t : ℝ), -(L *ᵥ (fun k ↦ ouCoord L σ k r.toNNReal ω)) i =
      -(σ * ∫ r in (0 : ℝ)..(t : ℝ), (-(L *ᵥ G r) + L *ᵥ w r.toNNReal) i) by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg,
      intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    rw [show (fun k ↦ ouCoord L σ k r.toNNReal ω) = σ • (w r.toNNReal - G r) by
      ext k; rw [hG_eq_ou r.toNNReal k, Real.coe_toNNReal r hr.1.le]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring, Matrix.mulVec_smul,
      Matrix.mulVec_sub]
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring, hftc]
  ring
private lemma brownianIntegrable_det_mul {g : ℝ≥0 → ℝ} (hg : Continuous g)
    {Y : ℝ≥0 → MultiWienerSpace (Fin n) → ℝ}
    (hY : BrownianIntegrable (multiWienerFiltration (Fin n)) (multiWienerMeasure (Fin n)) Y) :
    BrownianIntegrable (multiWienerFiltration (Fin n)) (multiWienerMeasure (Fin n))
      (fun t ω ↦ g t * Y t ω) := by
  let P := multiWienerMeasure (Fin n); let ℱ := multiWienerFiltration (Fin n)
  have hdet : IsStronglyPredictable ℱ (fun s (_ : MultiWienerSpace (Fin n)) ↦ g s) := by
    let _ : MeasurableSpace (ℝ≥0 × MultiWienerSpace (Fin n)) := ℱ.predictable
    exact (hg.measurable.comp ℱ.measurable_fst_predictable).stronglyMeasurable
  have hsm := (hdet.mul hY.isStronglyPredictable).mono (Filtration.predictable_le_prod ℱ)
  refine ⟨hdet.mul hY.isStronglyPredictable, fun T ↦ ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ≥0) T)
    hg.continuousOn
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine (hY.memLp_timeMeasure T).of_le_mul (c := max M 0) hsm.aestronglyMeasurable ?_
  rw [Measure.ae_prod_iff_ae_ae (μ := timeMeasure T) (ν := P)]
  · rw [timeMeasure_eq_nnvolume_restrict]; filter_upwards [ae_restrict_mem measurableSet_Ioc]
      with s hs; exact .of_forall fun ω ↦ by
        simpa [norm_mul] using mul_le_mul_of_nonneg_right
          ((hM s ⟨zero_le, hs.2⟩).trans (le_max_left M 0)) (norm_nonneg (Y s ω))
  · exact measurableSet_le hsm.measurable.norm (measurable_const.mul
      ((hY.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.norm))
private lemma brownianIntegrable_ouCoord (L : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (i : Fin n) :
    BrownianIntegrable (multiWienerFiltration (Fin n)) (multiWienerMeasure (Fin n))
      (ouCoord L σ i) ∧ ∀ t : ℝ≥0, MemLp (ouCoord L σ i t) 2 (multiWienerMeasure (Fin n)) := by
  let P := multiWienerMeasure (Fin n); let ℱ := multiWienerFiltration (Fin n)
  let W := multiWienerCoord (κ := Fin n)
  have hW_lp (j : Fin n) (s : ℝ≥0) : MemLp (W j s) 2 P := by
    simpa only [ENNReal.coe_ofNat, multiWienerCoord_zero, sub_zero] using
      memLp_sub_multiWienerCoord (κ := Fin n) j (zero_le : (0 : ℝ≥0) ≤ s) 2
  have hW_sq (j : Fin n) (s : ℝ≥0) : ∫ ω, (W j s ω) ^ 2 ∂P = (s : ℝ) := by
    simpa only [mul_one, multiWienerCoord_zero, sub_zero, NNReal.coe_zero, pow_one,
      show (2 - 1 : ℕ).doubleFactorial = 1 by decide, Nat.cast_one] using
      integral_pow_two_mul_sub_multiWienerCoord (κ := Fin n) j (zero_le : (0 : ℝ≥0) ≤ s) 1
  have hW_bi (j : Fin n) : BrownianIntegrable ℱ P (W j) :=
    brownianIntegrable_of_uniform_L2_bound (StronglyAdapted.isStronglyPredictable_of_continuous
      (fun s ↦ (adapted_multiWienerCoord j s).stronglyMeasurable) (continuous_multiWienerCoord j))
      fun T ↦ ⟨T, fun s hs ↦ ⟨hW_lp j s, (hW_sq j s).symm ▸ NNReal.coe_le_coe.mpr hs⟩⟩
  have hH (b : Fin n) : BrownianIntegrable ℱ P (fun s ω ↦
      ((NormedSpace.exp ((s : ℝ) • L) * L) *ᵥ (fun j ↦ W j s ω)) b) :=
    brownianIntegrable_finsetSum Finset.univ fun c _ ↦ brownianIntegrable_det_mul
      (((Matrix.continuous_exp_smul L).matrix_mul continuous_const).matrix_elem b c |>.comp
        NNReal.continuous_coe) (hW_bi c)
  have hI (b : Fin n) : BrownianIntegrable ℱ P (fun t ω ↦ ∫ s in Set.Ioc 0 t,
      ((NormedSpace.exp ((s : ℝ) • L) * L) *ᵥ (fun j ↦ W j s ω)) b ∂nnvolume) :=
    brownianIntegrable_of_uniform_L2_bound
      (isStronglyPredictable_integral_Ioc (hH b).isStronglyPredictable) fun T ↦
      ⟨(T : ℝ) * ∫ p, (((NormedSpace.exp ((p.1 : ℝ) • L) * L) *ᵥ (fun j ↦ W j p.1 p.2)) b) ^ 2
        ∂((timeMeasure T).prod P), fun t ht ↦
        have ⟨hlp, hle⟩ := memLp_and_integral_sq_integral_Ioc_le (hH b) t
        have hm : (timeMeasure t).prod P ≤ (timeMeasure T).prod P := Measure.prod_mono
          (by rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
              exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl) le_rfl
        ⟨hlp, hle.trans (mul_le_mul (NNReal.coe_le_coe.mpr ht)
          (integral_mono_measure hm (.of_forall fun _ ↦ sq_nonneg _)
            ((hH b).memLp_timeMeasure T).integrable_sq)
          (integral_nonneg fun _ ↦ sq_nonneg _) T.coe_nonneg)⟩⟩
  have hsum := brownianIntegrable_finsetSum Finset.univ fun b _ ↦ brownianIntegrable_det_mul
    (((Matrix.continuous_exp_smul (-L)).matrix_elem i b).comp NNReal.continuous_coe) (hI b)
  refine ⟨?_, fun t ↦ ((hW_lp i t).const_mul σ).sub ((memLp_finsetSum Finset.univ fun b _ ↦
      (memLp_and_integral_sq_integral_Ioc_le (hH b) t).1.const_mul _).const_mul σ)⟩
  rw [show ouCoord L σ i = fun t ω ↦ σ * W i t ω + (-1 : ℝ) * (σ * ∑ b : Fin n,
      NormedSpace.exp ((t : ℝ) • (-L)) i b * ∫ s in Set.Ioc 0 t,
        ((NormedSpace.exp ((s : ℝ) • L) * L) *ᵥ (fun j ↦ W j s ω)) b ∂nnvolume) by
    ext t ω; dsimp [ouCoord, W]; ring]
  exact ((hW_bi i).const_mul σ).add ((hsum.const_mul σ).const_mul (-1))
/-- **General inhabitation witness**: on canonical `MultiWienerSpace (Fin n)`, for any resistor
network `N` and `σ : ℝ`, there exists a strong solution `ξ` of `IsConsensusSDE` whose projected
disagreement process satisfies `IsDisagreementSDE` under standard Lean axioms. -/
theorem exists_consensusSDE_solution_of_connected {N : ResistorNetwork (Fin n)} (σ : ℝ) :
    ∃ ξ : Fin n → ℝ≥0 → MultiWienerSpace (Fin n) → ℝ,
      IsConsensusSDE (multiWienerFiltration (Fin n)) (multiWienerCoord (κ := Fin n))
        (multiWienerMeasure (Fin n))
        (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin n) j)
        N.laplacianMatrix σ ξ (fun _ _ ↦ 0) ∧
      IsDisagreementSDE (multiWienerFiltration (Fin n)) (multiWienerCoord (κ := Fin n))
        (multiWienerMeasure (Fin n))
        (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin n) j)
        N.laplacianMatrix σ (disagProcess ξ) (fun _ _ ↦ 0) := by
  let L := N.laplacianMatrix; let ξ := ouCoord L σ
  have hW_cont : ∀ j : Fin n, ∀ᵐ ω ∂(multiWienerMeasure (Fin n)),
      Continuous (fun t ↦ multiWienerCoord (κ := Fin n) j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  have hξ : IsConsensusSDE (multiWienerFiltration (Fin n)) (multiWienerCoord (κ := Fin n))
      (multiWienerMeasure (Fin n))
      (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin n) j) L σ ξ
      (fun _ _ ↦ 0) := isConsensusSDE_iff.mpr fun i ↦ by
    refine isMultiItoProcess_iff.mpr ⟨stronglyMeasurable_const, memLp_const 0,
      (brownianIntegrable_ouCoord L σ i).1.isStronglyPredictable,
      .of_forall fun ω ↦ (ouCoord_cont_and_integral L σ i ω).1,
      (brownianIntegrable_ouCoord L σ i).2,
      by rw [show (fun s ω ↦ -(L *ᵥ (fun k ↦ ξ k s ω)) i) =
             fun s ω ↦ ∑ k : Fin n, (-L i k) * ξ k s ω by
           ext s ω; simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]]
         exact brownianIntegrable_finsetSum Finset.univ fun k _ ↦
           (brownianIntegrable_ouCoord L σ k).1.const_mul (-L i k),
      fun _ ↦ (brownianIntegrable_const_iff (P := multiWienerMeasure (Fin n))).mpr
        ⟨stronglyMeasurable_const, memLp_const _⟩, fun t ↦ ?_⟩
    filter_upwards [ae_all_iff.mpr fun j ↦ (itoIntegral_const_real_indist
      (isFilteredPreBrownianReal_multiWienerCoord j) (hW_cont j) (if i = j then σ else 0)
      ).ae_eq_eval t] with ω hω
    rw [zero_add, show ∑ j : Fin n,
        (isFilteredPreBrownianReal_multiWienerCoord (κ := Fin n) j).itoIntegral
          (fun _ _ ↦ if i = j then σ else 0) t ω =
        σ * multiWienerCoord (κ := Fin n) i t ω by simp_rw [hω]; simp]
    exact (ouCoord_cont_and_integral L σ i ω).2 t
  have hξd := isDisagreementSDE_of_isConsensusSDE hW_cont N.isHermitian_laplacianMatrix
    (N.laplacianMatrix_mulVec_const 1) hξ
  rw [show (fun (i : Fin n) (_ : MultiWienerSpace (Fin n)) ↦
      (Matrix.centeringProj (Fin n) *ᵥ (fun _ ↦ (0 : ℝ))) i) = fun _ _ ↦ 0 by
    ext i ω; simp [Matrix.mulVec, dotProduct]] at hξd
  exact ⟨ξ, hξ, hξd⟩
/-- **Concrete `Fin 3` weighted-cycle inhabitation witness** on `MultiWienerSpace (Fin 3)`
jointly verifying `IsConsensusSDE`, `IsDisagreementSDE`, `networkCoherence`, and `effRes`. -/
theorem exists_consensusSDE_fin3_cycle_witness :
    let N := weightedCycleNetwork (by omega : 3 ≤ 3) (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    ∃ ξ : Fin 3 → ℝ≥0 → MultiWienerSpace (Fin 3) → ℝ, N.Connected ∧
      IsConsensusSDE (multiWienerFiltration (Fin 3)) (multiWienerCoord (κ := Fin 3))
        (multiWienerMeasure (Fin 3))
        (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) j)
        N.laplacianMatrix 1 ξ (fun _ _ ↦ 0) ∧
      IsDisagreementSDE (multiWienerFiltration (Fin 3)) (multiWienerCoord (κ := Fin 3))
        (multiWienerMeasure (Fin 3))
        (fun j ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 3) j)
        N.laplacianMatrix 1 (disagProcess ξ) (fun _ _ ↦ 0) ∧
      Tendsto (fun t : ℝ≥0 ↦ (3 : ℝ)⁻¹ * ∑ i : Fin 3,
          ∫ ω, (ξ i t ω - instAvg ξ t ω) ^ 2 ∂(multiWienerMeasure (Fin 3))) atTop
        (𝓝 (networkCoherence 1 N.laplacianMatrix)) ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, (ξ 0 t ω - ξ 1 t ω) ^ 2 ∂(multiWienerMeasure (Fin 3))) atTop
        (𝓝 ((1 / 2 : ℝ) * effRes N.laplacianMatrix 0 1)) := by
  intro N; have hconn : N.Connected := weightedCycleNetwork_connected (by omega) _ _
  obtain ⟨ξ, hξ, hξd⟩ := exists_consensusSDE_solution_of_connected (N := N) 1
  have hW_cont : ∀ j : Fin 3, ∀ᵐ ω ∂(multiWienerMeasure (Fin 3)),
      Continuous (fun t ↦ multiWienerCoord (κ := Fin 3) j t ω) :=
    fun j ↦ .of_forall (continuous_multiWienerCoord j)
  exact ⟨ξ, hconn, hξ, hξd,
    by simpa using tendsto_avg_disag_var_eq_networkCoherence (by omega) hconn hW_cont
        isCrossOrthogonalBrownian_multiWienerCoord hξ,
    by simpa using tendsto_pairwise_diff_sq_eq_effRes (by omega) hconn hW_cont
        isCrossOrthogonalBrownian_multiWienerCoord hξ 0 1⟩
end InhabitationWitness
end Papers.arxiv_2605_24479
