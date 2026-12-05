module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2609_28336.Causal
public import Papers.arxiv_2609_28336.CausalModel
public import Papers.arxiv_2609_28336.NonparametricClasses

import Mathlib.LinearAlgebra.Matrix.PosDef
import Papers.arxiv_2609_28336.Basic
import Papers.arxiv_2609_28336.ConfidenceIntervals
import Papers.arxiv_2609_28336.GaussianGeneralLower
import Papers.arxiv_2609_28336.GaussianWarmup
import Papers.arxiv_2609_28336.NonparametricTailLower
import Papers.arxiv_2609_28336.NonparametricTailUpper

/-!
# Causal Inference Examples and Minimax Bounds

This module formalizes the three causal inference examples of Section 4 (`main.tex:779–817`) of
Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`):

- Bivariate Gaussian carrier `bivariateGaussian`, marginal/covariance identities,
  `minimaxLengthATE_le_of_ci`, and `ciDiff_prob_length_le_add`.
- Finite-variance lower bound on `epsPrimeSet n` (`prop_finite_variance_lb_epsPrimeSet_rand`) via
  the product event-ratio bound `le_minimaxLengthNonparamRand_of_event_ratio` and the sharp
  Bernoulli lower bound `9 / 16 ≤ (1 - 1 / (2 * n)) ^ n` for `n ≥ 2`.
- Example 1 (`causalFvClass`, `main.tex:779–787`): finite-covariance minimax lower bounds
  (`causal_fv_lb`, `causal_fv_lb_liminf`, `causal_fv_lb_liminf_unconfounded`) and matching
  Minkowski-difference upper bound (`causal_fv_ub`).
- Example 2 (`causalGaussianClass`, `main.tex:788–798`): unknown-covariance Gaussian lower bounds
  (`causal_gaussian_lb`, `causal_gaussian_lb_liminf`, `causal_gaussian_lb_liminf_unconfounded`)
  and matching upper bound (`causal_gaussian_ub`).
- Example 3 (`causalDiagGaussianClass`, `main.tex:799–808`): known-diagonal-covariance Gaussian
  lower bounds (`causal_diag_gaussian_lb`, `causal_diag_gaussian_lb_unconfounded`) and logarithmic
  adaptive upper bound (`causal_diag_gaussian_ub`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_28336

/-! ### 1. Bivariate Gaussian Helpers and Causal Upper-Bound Bridge -/

section BivariateGaussianHelpers

/-- Canonical bivariate Gaussian distribution $N_2(\theta, \Sigma)$ on `ℝ × ℝ`, constructed as the
pushforward of `multivariateGaussian (WithLp.toLp 2 ![θ.1, θ.2]) S` under `x ↦ (x 0, x 1)`. -/
def bivariateGaussian (θ : ℝ × ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) : Measure (ℝ × ℝ) :=
  (multivariateGaussian (WithLp.toLp 2 ![θ.1, θ.2]) S).map (fun x ↦ (x 0, x 1))

lemma bivariateGaussian_def (θ : ℝ × ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    bivariateGaussian θ S =
      (multivariateGaussian (WithLp.toLp 2 ![θ.1, θ.2]) S).map (fun x ↦ (x 0, x 1)) := by
  rfl

private lemma continuous_euclidPair :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

private lemma measurable_euclidPair :
    Measurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) :=
  continuous_euclidPair.measurable

instance isProbabilityMeasure_bivariateGaussian (θ : ℝ × ℝ)
    (S : Matrix (Fin 2) (Fin 2) ℝ) : IsProbabilityMeasure (bivariateGaussian θ S) := by
  rw [bivariateGaussian_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_euclidPair.aemeasurable).mpr inferInstance

lemma bivariateGaussian_map_fst (θ : ℝ × ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) :
    (bivariateGaussian θ S).map Prod.fst = normalDist θ.1 (Real.sqrt (S 0 0)) := by
  rw [bivariateGaussian_def, Measure.map_map measurable_fst measurable_euclidPair]
  have hmp := measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 ![θ.1, θ.2]) hS
    (i := 0)
  change (multivariateGaussian (WithLp.toLp 2 ![θ.1, θ.2]) S).map (fun x ↦ x 0) = _
  rw [hmp.map_eq, normalDist_def]
  have hnn : (S 0 0).toNNReal = ⟨(Real.sqrt (S 0 0)) ^ 2, sq_nonneg _⟩ := by
    ext
    exact (Real.coe_toNNReal (S 0 0) hS.diag_nonneg).trans (Real.sq_sqrt hS.diag_nonneg).symm
  rw [hnn]
  simp

lemma bivariateGaussian_map_snd (θ : ℝ × ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) :
    (bivariateGaussian θ S).map Prod.snd = normalDist θ.2 (Real.sqrt (S 1 1)) := by
  rw [bivariateGaussian_def, Measure.map_map measurable_snd measurable_euclidPair]
  have hmp := measurePreserving_eval_multivariateGaussian (μ := WithLp.toLp 2 ![θ.1, θ.2]) hS
    (i := 1)
  change (multivariateGaussian (WithLp.toLp 2 ![θ.1, θ.2]) S).map (fun x ↦ x 1) = _
  rw [hmp.map_eq, normalDist_def]
  have hnn : (S 1 1).toNNReal = ⟨(Real.sqrt (S 1 1)) ^ 2, sq_nonneg _⟩ := by
    ext
    exact (Real.coe_toNNReal (S 1 1) hS.diag_nonneg).trans (Real.sq_sqrt hS.diag_nonneg).symm
  rw [hnn]
  simp

lemma bivariateGaussian_memLp (θ : ℝ × ℝ) (S : Matrix (Fin 2) (Fin 2) ℝ) :
    MemLp Prod.fst 2 (bivariateGaussian θ S) ∧
      MemLp Prod.snd 2 (bivariateGaussian θ S) := by
  let μ := multivariateGaussian (WithLp.toLp 2 ![θ.1, θ.2]) S
  have : IsGaussian μ := isGaussian_multivariateGaussian
  have hcomp : ∀ i : Fin 2, MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2 μ := fun i ↦ by
    change MemLp (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 2 μ
    exact IsGaussian.memLp_dual μ (EuclideanSpace.proj i) 2 ENNReal.ofNat_ne_top
  rw [bivariateGaussian_def]
  refine ⟨?_, ?_⟩
  · exact (memLp_map_measure_iff measurable_fst.aestronglyMeasurable
      measurable_euclidPair.aemeasurable).mpr (hcomp 0)
  · exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
      measurable_euclidPair.aemeasurable).mpr (hcomp 1)

lemma bivariateGaussian_variance_fst (θ : ℝ × ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) : Var[Prod.fst; bivariateGaussian θ S] = S 0 0 := by
  rw [bivariateGaussian_def,
    variance_map measurable_fst.aemeasurable measurable_euclidPair.aemeasurable]
  exact variance_eval_multivariateGaussian hS 0

lemma bivariateGaussian_variance_snd (θ : ℝ × ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) : Var[Prod.snd; bivariateGaussian θ S] = S 1 1 := by
  rw [bivariateGaussian_def,
    variance_map measurable_snd.aemeasurable measurable_euclidPair.aemeasurable]
  exact variance_eval_multivariateGaussian hS 1

lemma bivariateGaussian_covariance (θ : ℝ × ℝ) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) : cov[Prod.fst, Prod.snd; bivariateGaussian θ S] = S 0 1 := by
  rw [bivariateGaussian_def,
    covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable
      measurable_euclidPair.aemeasurable]
  exact covariance_eval_multivariateGaussian hS 0 1

private def pairToEuclid : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.basisFun (Fin 2) ℝ 1)

private lemma pairToEuclid_apply (p : ℝ × ℝ) :
    pairToEuclid p = WithLp.toLp 2 ![p.1, p.2] := by
  ext i
  fin_cases i <;> simp [pairToEuclid, EuclideanSpace.basisFun_apply]

private lemma euclidPair_pairToEuclid (p : ℝ × ℝ) :
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) (pairToEuclid p) = p := by
  ext <;> simp [pairToEuclid_apply]

lemma bivariateGaussian_diagonal_eq_prod (θ : ℝ × ℝ) {v₀ v₁ : ℝ}
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁) :
    (normalDist θ.1 (Real.sqrt v₀)).prod (normalDist θ.2 (Real.sqrt v₁)) =
      bivariateGaussian θ (Matrix.diagonal ![v₀, v₁]) := by
  rw [normalDist_def, normalDist_def]
  let μ₀ := gaussianReal θ.1 (⟨(Real.sqrt v₀) ^ 2, sq_nonneg _⟩ : ℝ≥0)
  let μ₁ := gaussianReal θ.2 (⟨(Real.sqrt v₁) ^ 2, sq_nonneg _⟩ : ℝ≥0)
  let P : Measure (ℝ × ℝ) := μ₀.prod μ₁
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![v₀, v₁]
  have hD : D.PosSemidef := Matrix.PosSemidef.diagonal (fun i ↦ by fin_cases i <;> simpa)
  let Q := multivariateGaussian (WithLp.toLp 2 ![θ.1, θ.2]) D
  have : IsProbabilityMeasure μ₀ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure μ₁ :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure P := inferInstance
  have : IsGaussian μ₀ := ProbabilityTheory.isGaussian_gaussianReal _ _
  have : IsGaussian μ₁ := ProbabilityTheory.isGaussian_gaussianReal _ _
  have : IsGaussian P := inferInstance
  have : IsGaussian (P.map pairToEuclid) := isGaussian_map pairToEuclid
  have hmem0 : MemLp (fun x : ℝ ↦ x) 2 μ₀ := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hmem1 : MemLp (fun y : ℝ ↦ y) 2 μ₁ := memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hmemP0 : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 P := hmem0.comp_fst μ₁
  have hmemP1 : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 P := hmem1.comp_snd μ₀
  let X : Fin 2 → (ℝ × ℝ) → ℝ := fun i p ↦ if i = 0 then p.1 else p.2
  have hX : ∀ i : Fin 2, MemLp (X i) 2 P := fun i ↦ by
    fin_cases i <;> simpa [X] using (by first | exact hmemP0 | exact hmemP1)
  have hmean_eq : (P.map pairToEuclid)[id] = Q[id] := by
    rw [integral_id_multivariateGaussian',
      integral_map pairToEuclid.continuous.aemeasurable aestronglyMeasurable_id]
    have hfn : (fun p : ℝ × ℝ ↦ pairToEuclid p) = fun p ↦
        p.1 • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
          p.2 • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
      ext p; simp [pairToEuclid]
    simp_rw [id_eq, hfn]
    rw [integral_add ((hmemP0.integrable one_le_two).smul_const _)
        ((hmemP1.integrable one_le_two).smul_const _),
      integral_smul_const, integral_smul_const]
    have hi0 : ∫ p : ℝ × ℝ, p.1 ∂P = θ.1 := by
      change ∫ p : ℝ × ℝ, id (Prod.fst p) ∂P = θ.1
      rw [← integral_map measurable_fst.aemeasurable aestronglyMeasurable_id,
        Measure.map_fst_prod, measure_univ, one_smul]
      exact integral_id_gaussianReal
    have hi1 : ∫ p : ℝ × ℝ, p.2 ∂P = θ.2 := by
      change ∫ p : ℝ × ℝ, id (Prod.snd p) ∂P = θ.2
      rw [← integral_map measurable_snd.aemeasurable aestronglyMeasurable_id,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact integral_id_gaussianReal
    rw [hi0, hi1]
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hmap_X : P.map pairToEuclid = P.map (fun ω ↦ WithLp.toLp 2 (X · ω)) := by
    congr 1; ext ω i; fin_cases i <;> simp [pairToEuclid_apply, X]
  have hcov_eq : covarianceBilin (P.map pairToEuclid) = covarianceBilin Q := by
    ext x y
    rw [covarianceBilin_multivariateGaussian hD x y, hmap_X, covarianceBilin_apply_pi hX x y]
    have h01 : cov[X 0, X 1; P] = 0 := covariance_fst_snd_prod hmem0 hmem1
    have h10 : cov[X 1, X 0; P] = 0 := by rw [covariance_comm]; exact h01
    have h00 : cov[X 0, X 0; P] = v₀ := by
      change cov[Prod.fst, Prod.fst; P] = v₀
      rw [covariance_self hmemP0.aemeasurable]
      change Var[id ∘ Prod.fst; P] = v₀
      rw [← variance_map measurable_id.aemeasurable measurable_fst.aemeasurable,
        Measure.map_fst_prod, measure_univ, one_smul]
      exact (variance_id_gaussianReal).trans (Real.sq_sqrt hv₀)
    have h11 : cov[X 1, X 1; P] = v₁ := by
      change cov[Prod.snd, Prod.snd; P] = v₁
      rw [covariance_self hmemP1.aemeasurable]
      change Var[id ∘ Prod.snd; P] = v₁
      rw [← variance_map measurable_id.aemeasurable measurable_snd.aemeasurable,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact (variance_id_gaussianReal).trans (Real.sq_sqrt hv₁)
    simp only [Fin.sum_univ_two, h00, h01, h10, h11]
    simp [D, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]; ring
  have hPQ : P.map pairToEuclid = Q := IsGaussian.ext hmean_eq hcov_eq
  rw [bivariateGaussian_def]
  change P = Q.map (fun x ↦ (x 0, x 1))
  rw [← hPQ, Measure.map_map measurable_euclidPair pairToEuclid.continuous.measurable,
    show ((fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0, x 1)) ∘ pairToEuclid) = id from
      funext euclidPair_pairToEuclid, Measure.map_id]

/-- Generic bridge from an explicit causal confidence interval `ci ∈ C` achieving length `≤ R`
with probability at least `1 - α` across all `P ∈ PSet` and `M ∈ causalRealisableModel P q η`
to `minimaxLengthATE n α PSet C q η ≤ ENNReal.ofReal R`. -/
lemma minimaxLengthATE_le_of_ci {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))}
    {C : Set (CausalConfidenceInterval n)} {q η R : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R)
    {ci : CausalConfidenceInterval n} (hci : ci ∈ C)
    (hlen : ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ M ∈ causalRealisableModel P q η,
      ENNReal.ofReal (1 - α) ≤
        (Measure.pi fun _ : Fin n ↦ M) {z | ci.length z ≤ ENNReal.ofReal R}) :
    minimaxLengthATE n α PSet C q η ≤ ENNReal.ofReal R := by
  rw [minimaxLengthATE_def]
  have hr_mem : ∀ r : ℝ, R < r →
      (⨅ ci' ∈ C, ⨆ P ∈ PSet, ⨆ (_ : IsProbabilityMeasure P),
        ⨆ M ∈ causalRealisableModel P q η,
          (Measure.pi fun _ : Fin n ↦ M) {z | ENNReal.ofReal r ≤ ci'.length z}) ≤
      ENNReal.ofReal α := fun r hr ↦ by
    refine iInf₂_le_of_le ci hci (iSup₂_le fun P hP ↦ iSup_le fun hPprob ↦ iSup₂_le fun M hM ↦ ?_)
    have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
    let μ : Measure (Fin n → RStar × RStar) := Measure.pi fun _ : Fin n ↦ M
    have hsub : {z | ENNReal.ofReal r ≤ ci.length z} ⊆ {z | ci.length z ≤ ENNReal.ofReal R}ᶜ :=
      fun z hz hle ↦ not_lt_of_ge (hle.trans' hz)
        ((ENNReal.ofReal_lt_ofReal_iff (hR.trans_lt hr)).mpr hr)
    have hcompl : μ {z | ci.length z ≤ ENNReal.ofReal R}ᶜ ≤ ENNReal.ofReal α := by
      have htot : μ {z | ci.length z ≤ ENNReal.ofReal R} +
          μ {z | ci.length z ≤ ENNReal.ofReal R}ᶜ = 1 :=
        (measure_add_measure_compl (ci.measurable_length measurableSet_Iic)).trans measure_univ
      have hadd : ENNReal.ofReal (1 - α) + ENNReal.ofReal α = 1 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0, sub_add_cancel, ENNReal.ofReal_one]
      exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
        ((add_le_add (hlen P hP hPprob M hM) le_rfl).trans_eq (htot.trans hadd.symm))
    exact (measure_mono hsub).trans hcompl
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hrpos : 0 < R + (ε : ℝ) := add_pos_of_nonneg_of_pos hR (NNReal.coe_pos.mpr hε)
  refine (iInf₂_le (R + (ε : ℝ)) ⟨hrpos, hr_mem _ (by linarith [NNReal.coe_pos.mpr hε])⟩).trans ?_
  rw [ENNReal.ofReal_add hR (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]

private lemma pi_map_fst' {n : ℕ} (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] :
    (Measure.pi fun _ : Fin n ↦ M).map (fun z : Fin n → RStar × RStar ↦ fun i ↦ (z i).1) =
      Measure.pi fun _ : Fin n ↦ M.map Prod.fst := by
  have : IsProbabilityMeasure (M.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)

private lemma pi_map_snd' {n : ℕ} (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] :
    (Measure.pi fun _ : Fin n ↦ M).map (fun z : Fin n → RStar × RStar ↦ fun i ↦ (z i).2) =
      Measure.pi fun _ : Fin n ↦ M.map Prod.snd := by
  have : IsProbabilityMeasure (M.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  exact Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)

private lemma measurable_coord_pi0' {n : ℕ} :
    Measurable (fun z : Fin n → RStar × RStar ↦ fun i ↦ (z i).1) :=
  measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_coord_pi1' {n : ℕ} :
    Measurable (fun z : Fin n → RStar × RStar ↦ fun i ↦ (z i).2) :=
  measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)

/-- High-probability length transfer for `ciDiff ci₀ ci₁` from `(1 - α / 4)` marginal length
guarantees on `M.map Prod.fst` and `M.map Prod.snd`. -/
lemma ciDiff_prob_length_le_add {n : ℕ} {α R₀ R₁ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 2)
    (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁) {ci₀ ci₁ : ConfidenceInterval n}
    {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {q η : ℝ}
    {M : Measure (RStar × RStar)} (hM : M ∈ causalRealisableModel P q η)
    (hlen₀ : ENNReal.ofReal (1 - α / 4) ≤
      (Measure.pi fun _ : Fin n ↦ M.map Prod.fst)
        {z | ci₀.length z ≤ ENNReal.ofReal R₀})
    (hlen₁ : ENNReal.ofReal (1 - α / 4) ≤
      (Measure.pi fun _ : Fin n ↦ M.map Prod.snd)
        {z | ci₁.length z ≤ ENNReal.ofReal R₁}) :
    ENNReal.ofReal (1 - α / 2) ≤
      (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciDiff ci₀ ci₁).length z ≤ ENNReal.ofReal (R₀ + R₁)} := by
  have : IsProbabilityMeasure M := causalRealisableModel.isProbabilityMeasure hM
  let μ : Measure (Fin n → RStar × RStar) := Measure.pi fun _ : Fin n ↦ M
  let A₀ : Set (Fin n → RStar × RStar) :=
    {z | ci₀.length (fun i ↦ (z i).1) ≤ ENNReal.ofReal R₀}
  let A₁ : Set (Fin n → RStar × RStar) :=
    {z | ci₁.length (fun i ↦ (z i).2) ≤ ENNReal.ofReal R₁}
  have hm0 : MeasurableSet A₀ := measurable_coord_pi0' (ci₀.measurable_length measurableSet_Iic)
  have hm1 : MeasurableSet A₁ := measurable_coord_pi1' (ci₁.measurable_length measurableSet_Iic)
  have hA₀ : ENNReal.ofReal (1 - α / 4) ≤ μ A₀ := by
    change ENNReal.ofReal (1 - α / 4) ≤
      (Measure.pi fun _ : Fin n ↦ M.map Prod.fst) (ci₀.length ⁻¹' Set.Iic (ENNReal.ofReal R₀))
        at hlen₀
    rwa [← pi_map_fst' M, Measure.map_apply measurable_coord_pi0'
      (ci₀.measurable_length measurableSet_Iic)] at hlen₀
  have hA₁ : ENNReal.ofReal (1 - α / 4) ≤ μ A₁ := by
    change ENNReal.ofReal (1 - α / 4) ≤
      (Measure.pi fun _ : Fin n ↦ M.map Prod.snd) (ci₁.length ⁻¹' Set.Iic (ENNReal.ofReal R₁))
        at hlen₁
    rwa [← pi_map_snd' M, Measure.map_apply measurable_coord_pi1'
      (ci₁.measurable_length measurableSet_Iic)] at hlen₁
  have hcompl : ∀ {A : Set (Fin n → RStar × RStar)}, MeasurableSet A →
      ENNReal.ofReal (1 - α / 4) ≤ μ A → μ Aᶜ ≤ ENNReal.ofReal (α / 4) := fun {A} hA hle ↦ by
    rw [prob_compl_eq_one_sub hA, tsub_le_iff_right]
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (α / 4) + ENNReal.ofReal (1 - α / 4) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            show α / 4 + (1 - α / 4) = 1 by ring, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (α / 4) + μ A := by gcongr
  have hunion : μ (A₀ ∩ A₁)ᶜ ≤ ENNReal.ofReal (α / 2) := by
    rw [Set.compl_inter]
    calc μ (A₀ᶜ ∪ A₁ᶜ) ≤ μ A₀ᶜ + μ A₁ᶜ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (α / 4) + ENNReal.ofReal (α / 4) :=
          add_le_add (hcompl hm0 hA₀) (hcompl hm1 hA₁)
      _ = ENNReal.ofReal (α / 2) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), show α / 4 + α / 4 = α / 2 by ring]
  have hsum : ENNReal.ofReal (1 - α / 2) + μ (A₀ ∩ A₁)ᶜ ≤ μ (A₀ ∩ A₁) + μ (A₀ ∩ A₁)ᶜ := by
    rw [measure_add_measure_compl (hm0.inter hm1), measure_univ]
    calc ENNReal.ofReal (1 - α / 2) + μ (A₀ ∩ A₁)ᶜ
        ≤ ENNReal.ofReal (1 - α / 2) + ENNReal.ofReal (α / 2) := by gcongr
      _ = 1 := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            show 1 - α / 2 + α / 2 = 1 by ring, ENNReal.ofReal_one]
  refine ((ENNReal.add_le_add_iff_right (measure_ne_top μ _)).mp hsum).trans (measure_mono ?_)
  rintro z ⟨hz0, hz1⟩
  exact (ciDiff_length_le ci₀ ci₁ z).trans
    ((add_le_add hz0 hz1).trans_eq (ENNReal.ofReal_add hR₀ hR₁).symm)

end BivariateGaussianHelpers

/-! ### 2. Lower Bound on `epsPrimeSet n` for Finite Variance -/

section EpsPrimeFiniteVarianceLower

lemma one_sub_one_div_two_mul_pow_ge_half {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hH : (-2 : ℝ) ≤ -1 / (2 * (n : ℝ)) := by
    have hge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [neg_div, le_neg, neg_neg, div_le_iff₀ (by positivity)]
    linarith
  have hbern := one_add_mul_le_pow hH n
  rw [show 1 + (-1 / (2 * (n : ℝ))) = 1 - 1 / (2 * (n : ℝ)) by ring] at hbern
  have hval : 1 + (n : ℝ) * (-1 / (2 * (n : ℝ))) = 1 / 2 := by
    field_simp [hn_pos.ne']; ring
  linarith

lemma one_sub_one_div_two_mul_pow_ge {n : ℕ} (hn : 2 ≤ n) :
    (9 / 16 : ℝ) ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (1 - 1 / (2 * (k : ℝ))) ^ k ≤ (1 - 1 / (2 * ((k + 1 : ℕ) : ℝ))) ^ (k + 1) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < k := by positivity
    let a : ℝ := 1 - 1 / (2 * (k : ℝ))
    let b : ℝ := 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ))
    have ha_pos : 0 < a := by
      dsimp [a]
      have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      linarith
    have hb_pos : 0 < b := by
      dsimp [b]; push_cast
      have : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 4 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      linarith
    have hratio : 1 + (k : ℝ) * (b / a - 1) ≤ (b / a) ^ k :=
      one_add_mul_le_pow (by linarith [div_pos hb_pos ha_pos] : (-2 : ℝ) ≤ b / a - 1) k
        |>.trans_eq (by rw [add_sub_cancel])
    have ha_mul : a * (2 * (k : ℝ)) = 2 * (k : ℝ) - 1 := by
      dsimp [a]; field_simp [hk_pos.ne']
    have hb_mul : b * (2 * (k : ℝ) + 2) = 2 * (k : ℝ) + 1 := by
      dsimp [b]; push_cast
      rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
      have hden : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [show 2 * ((k : ℝ) + 1) = 2 * (k : ℝ) + 2 by ring, div_self (by positivity)]
      ring
    have hden_pos : 0 < a * (2 * (k : ℝ)) * (2 * (k : ℝ) + 2) ^ 2 := by positivity
    have halg : 1 ≤ (1 + (k : ℝ) * (b / a - 1)) * b := by
      refine le_of_mul_le_mul_right ?_ hden_pos
      have h1 : (1 + (k : ℝ) * (b / a - 1)) * a = (1 - (k : ℝ)) * a + (k : ℝ) * b := by
        rw [add_mul, one_mul, mul_assoc, sub_mul, div_mul_cancel₀ _ ha_pos.ne', one_mul]
        ring
      have h2 : (1 + (k : ℝ) * (b / a - 1)) * b * (a * (2 * (k : ℝ)) * (2 * (k : ℝ) + 2) ^ 2) =
          ((1 - (k : ℝ)) * (a * (2 * (k : ℝ))) * (2 * (k : ℝ) + 2) +
            (k : ℝ) * (b * (2 * (k : ℝ) + 2)) * (2 * (k : ℝ))) * (b * (2 * (k : ℝ) + 2)) := by
        calc (1 + (k : ℝ) * (b / a - 1)) * b * (a * (2 * (k : ℝ)) * (2 * (k : ℝ) + 2) ^ 2)
            = ((1 + (k : ℝ) * (b / a - 1)) * a * (2 * (k : ℝ)) * (2 * (k : ℝ) + 2)) *
                (b * (2 * (k : ℝ) + 2)) := by ring
          _ = (((1 - (k : ℝ)) * a + (k : ℝ) * b) * (2 * (k : ℝ)) * (2 * (k : ℝ) + 2)) *
                (b * (2 * (k : ℝ) + 2)) := by rw [h1]
          _ = ((1 - (k : ℝ)) * (a * (2 * (k : ℝ))) * (2 * (k : ℝ) + 2) +
                (k : ℝ) * (b * (2 * (k : ℝ) + 2)) * (2 * (k : ℝ))) *
                (b * (2 * (k : ℝ) + 2)) := by ring
      rw [one_mul, h2, ha_mul, hb_mul]
      nlinarith [sq_nonneg (k : ℝ)]
    have hmul : a ^ k ≤ b ^ (k + 1) := by
      have h1 : 1 ≤ (b / a) ^ k * b :=
        halg.trans (mul_le_mul_of_nonneg_right hratio hb_pos.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ha_pos.le k)
      rw [mul_one, ← mul_assoc, div_pow, mul_div_cancel₀ _ (pow_ne_zero k ha_pos.ne'),
        ← pow_succ] at h2
      exact h2
    exact hmul
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => exact ih.trans (hstep m (by omega))

private lemma smul_prod_le_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {A B : Measure X} {μ ν : Measure Y}
    [SigmaFinite μ] [SigmaFinite ν] {c₁ c₂ : ℝ≥0∞}
    (h1 : c₁ • B ≤ A) (h2 : c₂ • ν ≤ μ) :
    (c₁ * c₂) • (B.prod ν) ≤ A.prod μ := by
  refine Measure.le_iff.mpr fun T hT ↦ ?_
  simp only [smul_apply, smul_eq_mul, Measure.prod_apply hT, mul_assoc]
  calc c₁ * (c₂ * ∫⁻ x, ν (Prod.mk x ⁻¹' T) ∂B)
      = c₁ * ∫⁻ x, c₂ * ν (Prod.mk x ⁻¹' T) ∂B := by
        rw [lintegral_const_mul _ (measurable_measure_prodMk_left hT)]
    _ ≤ c₁ * ∫⁻ x, μ (Prod.mk x ⁻¹' T) ∂B := by
        gcongr with x
        exact h2 (Prod.mk x ⁻¹' T)
    _ = ∫⁻ x, μ (Prod.mk x ⁻¹' T) ∂(c₁ • B) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ x, μ (Prod.mk x ⁻¹' T) ∂A := lintegral_mono' h1 le_rfl

private lemma smul_pi_le_pi {n : ℕ} {M₁ M₂ : Measure RStar}
    [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂] {c : ℝ≥0∞}
    (hc : c • M₂ ≤ M₁) :
    c ^ n • (Measure.pi fun _ : Fin n ↦ M₂) ≤ Measure.pi fun _ : Fin n ↦ M₁ := by
  induction n with
  | zero =>
    refine Measure.le_iff.mpr fun S _ ↦ ?_
    rcases Set.eq_empty_or_nonempty S with rfl | hne
    · simp
    · have huniv : S = Set.univ := by
        ext z; simp only [Set.mem_univ, iff_true]
        rcases hne with ⟨z₀, hz₀⟩
        rwa [Subsingleton.elim z z₀]
      subst huniv
      simp [measure_univ]
  | succ k ih =>
    refine Measure.le_iff.mpr fun S hS ↦ ?_
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ RStar) 0
    have hmp₁ := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ M₁) 0
    have hmp₂ := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ M₂) 0
    have h1eq : (Measure.pi fun _ : Fin (k + 1) ↦ M₁) S =
        (M₁.prod (Measure.pi fun _ : Fin k ↦ M₁)) (e.symm ⁻¹' S) := by
      rw [← hmp₁.symm.map_eq, Measure.map_apply e.symm.measurable hS]
    have h2eq : (Measure.pi fun _ : Fin (k + 1) ↦ M₂) S =
        (M₂.prod (Measure.pi fun _ : Fin k ↦ M₂)) (e.symm ⁻¹' S) := by
      rw [← hmp₂.symm.map_eq, Measure.map_apply e.symm.measurable hS]
    simp only [smul_apply, smul_eq_mul, pow_succ', h1eq, h2eq]
    have hprod := smul_prod_le_prod hc ih (e.symm ⁻¹' S)
    simpa [smul_apply, smul_eq_mul] using hprod

/-- Event-ratio testing lower bound on `minimaxLengthNonparamRand`: if
`ENNReal.ofReal c_step • M₂ ≤ M₁` and `c_n ≤ c_step ^ n`, then the miscoverage under `M₂` for
`P₁` is inflated by at most `1 / c_n`. -/
lemma le_minimaxLengthNonparamRand_of_event_ratio {n : ℕ} {α r₀ c_step c_n : ℝ}
    (hr₀ : 0 < r₀) (hα0 : 0 < α) (hc_step : 0 ≤ c_step) (hc_n_pos : 0 < c_n)
    (hc_pow : c_n ≤ c_step ^ n)
    {PSetCov PSetLen : Set (Measure ℝ)} {E : Set (ℝ × ℝ)}
    {ε₁' ε₂' ε₁ ε₂ : ℝ} (hε' : (ε₁', ε₂') ∈ E) (hε : (ε₁, ε₂) ∈ E)
    {P₁ P₂ : Measure ℝ} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (hP₁_cov : P₁ ∈ PSetCov) (hP₂_cov : P₂ ∈ PSetCov) (hP₂_len : P₂ ∈ PSetLen)
    (hsep : r₀ ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)|)
    {M₁ M₂ : Measure RStar}
    (hM₁ : M₁ ∈ realisableModel P₁ ε₁' ε₂')
    (hM₂ : M₂ ∈ realisableModel P₂ ε₁ ε₂)
    (hratio : ENNReal.ofReal c_step • M₂ ≤ M₁)
    (hgap : α / c_n + 2 * α < 1) :
    ENNReal.ofReal r₀ ≤
      minimaxLengthNonparamRand n α PSetLen (ciClassNonparamRand n α PSetCov E) ε₁ ε₂ := by
  have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
  have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
  have hα1 : α ≤ 1 := by
    have : 0 ≤ α / c_n := div_nonneg hα0.le hc_n_pos.le
    linarith
  have hpi_ratio : ENNReal.ofReal c_n • (Measure.pi fun _ : Fin n ↦ M₂) ≤
      Measure.pi fun _ : Fin n ↦ M₁ := by
    have hc_le : ENNReal.ofReal c_n ≤ (ENNReal.ofReal c_step) ^ n := by
      rw [← ENNReal.ofReal_pow hc_step]
      exact ENNReal.ofReal_le_ofReal hc_pow
    refine le_trans (Measure.le_iff.mpr fun s _ ↦ ?_) (smul_pi_le_pi hratio)
    simp only [smul_apply, smul_eq_mul]
    gcongr
  rw [minimaxLengthNonparamRand_def]
  refine le_iInf₂ fun r ⟨_, hinf⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  have hrr₀ : r ≤ r₀ := (ENNReal.ofReal_lt_ofReal_iff hr₀).mp hlt |>.le
  have hci_lb : ENNReal.ofReal (1 - α / c_n - α) ≤
      ⨅ ci ∈ ciClassNonparamRand n α PSetCov E, ⨆ P ∈ PSetLen, ⨆ (_ : IsProbabilityMeasure P),
        ⨆ M ∈ realisableModel P ε₁ ε₂,
          ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
    refine le_iInf₂ fun ci hci ↦ ?_
    have : IsProbabilityMeasure (ci.jointMeasure M₂) := by
      rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
    rw [mem_ciClassNonparamRand_iff] at hci
    have hmiscov : ∀ {P' : Measure ℝ} [IsProbabilityMeasure P'] {εa εb : ℝ} {M' : Measure RStar},
        [IsProbabilityMeasure M'] → P' ∈ PSetCov → (εa, εb) ∈ E →
        M' ∈ realisableModel P' εa εb →
        ci.jointMeasure M' {p | (∫ x, x ∂P') ∉ ci.set p.1 p.2} ≤ ENNReal.ofReal α := by
      intro P' hP' εa εb M' _ hP'mem hεab hM'
      have : IsProbabilityMeasure (ci.jointMeasure M') := by
        rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
      have hcov := hci P' hP'mem hP' εa εb hεab M' hM'
      have hcompl : {p : ci.Aux × (Fin n → RStar) | (∫ x, x ∂P') ∉ ci.set p.1 p.2} =
          {p | (∫ x, x ∂P') ∈ ci.set p.1 p.2}ᶜ := rfl
      rw [hcompl, prob_compl_eq_one_sub (ci.measurableSet_mem_prod _)]
      exact (tsub_le_tsub_left hcov 1).trans_eq
        (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hα1), sub_sub_cancel])
    have hcov₁ : ci.jointMeasure M₂ {p | (∫ x, x ∂P₁) ∉ ci.set p.1 p.2} ≤
        ENNReal.ofReal (α / c_n) := by
      have hmul : ENNReal.ofReal c_n * ci.jointMeasure M₂ {p | (∫ x, x ∂P₁) ∉ ci.set p.1 p.2} ≤
          ci.jointMeasure M₁ {p | (∫ x, x ∂P₁) ∉ ci.set p.1 p.2} := by
        rw [ci.miscovProb_eq_lintegral M₂ _, ci.miscovProb_eq_lintegral M₁ _,
          ← lintegral_const_mul]
        · refine lintegral_mono fun ω ↦ ?_
          simpa [smul_apply, smul_eq_mul] using
            hpi_ratio {z | (∫ x, x ∂P₁) ∉ (ci.slice ω).set z}
        · exact measurable_measure_prodMk_left (ci.measurableSet_mem_prod _).compl
      have hle_α := hmul.trans (hmiscov hP₁_cov hε' hM₁)
      have hc_ne0 : ENNReal.ofReal c_n ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc_n_pos
      have hc_top : ENNReal.ofReal c_n ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [ENNReal.ofReal_div_of_pos hc_n_pos]
      exact (ENNReal.le_div_iff_mul_le (Or.inl hc_ne0) (Or.inl hc_top)).mpr
        (by simpa [mul_comm] using hle_α)
    have hlen := randCI_lenGe_of_two_hypotheses ci (hrr₀.trans hsep)
      (div_nonneg hα0.le hc_n_pos.le) hα0.le (δ := 0) hcov₁ (hmiscov hP₂_cov hε hM₂)
      (fun _ _ ↦ by simp)
    have hlen_enn : ENNReal.ofReal (1 - α / c_n - α) ≤
        ci.jointMeasure M₂ {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hlen_enn.trans
      (le_iSup_of_le P₂ (le_iSup_of_le hP₂_len
        (le_iSup_of_le inferInstance (le_iSup₂_of_le M₂ hM₂ le_rfl))))
  have hcontra := hci_lb.trans hinf
  have hstrict : ENNReal.ofReal α < ENNReal.ofReal (1 - α / c_n - α) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact (hcontra.trans_lt hstrict).false

/-- When the contamination level exceeds `1 - 1 / (2 * n)` and `PSetCov` contains distributions of
every real mean while `PSetLen` is nonempty, `minimaxLengthNonparamRand` over `epsPrimeSet n` is
infinite (`⊤`). -/
lemma minimaxLengthNonparamRand_eq_top_of_ge {n : ℕ} (hn : 1 ≤ n) {α c_n ε₁ ε₂ : ℝ}
    (hα0 : 0 < α) (hc_n : c_n ≤ (1 - 1 / (2 * (n : ℝ))) ^ n) (hgap : 2 * α < c_n)
    (hε : (ε₁, ε₂) ∈ epsFull) (hge : 1 - 1 / (2 * (n : ℝ)) ≤ ε₁ + ε₂)
    {PSetCov PSetLen : Set (Measure ℝ)}
    (hcov_all : ∀ θ : ℝ, ∃ P ∈ PSetCov, IsProbabilityMeasure P ∧ (∫ x, x ∂P) = θ)
    (hlen_ne : ∃ P₀ ∈ PSetLen, IsProbabilityMeasure P₀) :
    minimaxLengthNonparamRand n α PSetLen (ciClassNonparamRand n α PSetCov (epsPrimeSet n))
      ε₁ ε₂ = ⊤ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε' := mem_epsFull_iff.mp hε
  let c : ℝ := 1 - 1 / (2 * (n : ℝ))
  have hc0 : 0 ≤ c := by
    have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
    dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [show (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) by positivity]
  have hc_eps : (0, c) ∈ epsPrimeSet n :=
    mem_epsPrimeSet_iff.mpr ⟨le_rfl, hc0, by dsimp [c]; linarith⟩
  have hcn_pos : 0 < c_n := by linarith
  have hα1 : α ≤ 1 := by linarith [hc_n.trans (pow_le_one₀ hc0 hc1)]
  rcases hlen_ne with ⟨P₀, hP₀_len, hP₀_prob⟩
  let zStar : Fin n → RStar := fun _ ↦ RStar.star
  have hzStar_set : ({zStar} : Set (Fin n → RStar)) =
      Set.univ.pi (fun _ : Fin n ↦ {RStar.star}) := by ext z; simp [zStar, funext_iff]
  let M₀ : Measure RStar :=
    ENNReal.ofReal (1 - ε₁ - ε₂) • P₀.map RStar.ofReal +
      ENNReal.ofReal (ε₁ + ε₂) • Measure.dirac RStar.star
  have hM₀ : M₀ ∈ realisableModel P₀ ε₁ ε₂ :=
    mcar_subset_realisableModel hε'.1 hε'.2.1 hε'.2.2
      ⟨add_nonneg hε'.1 hε'.2.1, le_rfl, by simpa using hε'.2.2,
        Measure.dirac RStar.star, dirac_star_mem_mnar P₀, by simp [M₀, sub_sub]⟩
  have hM₀_prob : IsProbabilityMeasure M₀ := realisableModel.isProbabilityMeasure hM₀
  have hM₀_star : ENNReal.ofReal c_n ≤ (Measure.pi fun _ : Fin n ↦ M₀) {zStar} := by
    have h1 : M₀ {RStar.star} = ENNReal.ofReal (ε₁ + ε₂) := by
      have hpre : RStar.ofReal ⁻¹' ({RStar.star} : Set RStar) = ∅ := by ext x; simp
      simp [M₀, Measure.map_apply RStar.measurable_ofReal RStar.measurableSet_singleton_star, hpre]
    rw [hzStar_set, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1,
      ← ENNReal.ofReal_pow (add_nonneg hε'.1 hε'.2.1)]
    exact ENNReal.ofReal_le_ofReal (hc_n.trans (pow_le_pow_left₀ hc0 hge n))
  rw [eq_top_iff, minimaxLengthNonparamRand_def]
  refine le_iInf₂ fun r ⟨hr_pos, hr_inf⟩ ↦ ?_
  exfalso
  have hci_lb : ENNReal.ofReal (c_n - α) ≤
      ⨅ ci ∈ ciClassNonparamRand n α PSetCov (epsPrimeSet n),
        ⨆ P ∈ PSetLen, ⨆ (_ : IsProbabilityMeasure P), ⨆ M ∈ realisableModel P ε₁ ε₂,
          ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
    refine le_iInf₂ fun ci hci ↦ ?_
    have : IsProbabilityMeasure (ci.jointMeasure M₀) := by
      rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
    rw [mem_ciClassNonparamRand_iff] at hci
    let G : Set ci.Aux := {ω | ci.length ω zStar < ENNReal.ofReal r}
    have hG_compl_eq : Gᶜ = {ω : ci.Aux | ENNReal.ofReal r ≤ ci.length ω zStar} := by
      ext ω; simp [G]
    have hG_meas : MeasurableSet G := by
      have hm : MeasurableSet {ω : ci.Aux | ENNReal.ofReal r ≤ ci.length ω zStar} :=
        (ci.measurableSet_length_ge_prod r).preimage (measurable_id.prodMk measurable_const)
      rw [show G = {ω : ci.Aux | ENNReal.ofReal r ≤ ci.length ω zStar}ᶜ from by ext ω; simp [G]]
      exact hm.compl
    have hmiscov_aux : ∀ θ : ℝ,
        ENNReal.ofReal c_n * ci.auxMeasure {ω | θ ∉ ci.set ω zStar} ≤ ENNReal.ofReal α := by
      intro θ
      rcases hcov_all θ with ⟨Pθ, hPθ_cov, hPθ_prob, hPθ_mean⟩
      let Mθ : Measure RStar :=
        ENNReal.ofReal (1 - c) • Pθ.map RStar.ofReal +
          ENNReal.ofReal c • Measure.dirac RStar.star
      have hMθ : Mθ ∈ realisableModel Pθ 0 c :=
        ⟨le_rfl, hc0, by simpa using hc1, Measure.dirac RStar.star, dirac_star_mem_mnar Pθ,
          by simp [Mθ]⟩
      have hMθ_prob : IsProbabilityMeasure Mθ := realisableModel.isProbabilityMeasure hMθ
      have : IsProbabilityMeasure (ci.jointMeasure Mθ) := by
        rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
      have hcov_θ := hci Pθ hPθ_cov hPθ_prob 0 c hc_eps Mθ hMθ
      rw [hPθ_mean] at hcov_θ
      have hmiscov_θ : ci.jointMeasure Mθ {p | θ ∉ ci.set p.1 p.2} ≤ ENNReal.ofReal α := by
        change ci.jointMeasure Mθ {p | θ ∈ ci.set p.1 p.2}ᶜ ≤ _
        rw [prob_compl_eq_one_sub (ci.measurableSet_mem_prod θ)]
        exact (tsub_le_tsub_left hcov_θ 1).trans_eq
          (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hα1),
            sub_sub_cancel])
      have hMθ_star : ENNReal.ofReal c_n ≤ (Measure.pi fun _ : Fin n ↦ Mθ) {zStar} := by
        have h1 : Mθ {RStar.star} = ENNReal.ofReal c := by
          have hpre : RStar.ofReal ⁻¹' ({RStar.star} : Set RStar) = ∅ := by ext x; simp
          simp [Mθ, Measure.map_apply RStar.measurable_ofReal RStar.measurableSet_singleton_star,
            hpre]
        rw [hzStar_set, Measure.pi_pi]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1,
          ← ENNReal.ofReal_pow hc0]
        exact ENNReal.ofReal_le_ofReal hc_n
      have hm_not : MeasurableSet {ω : ci.Aux | θ ∉ ci.set ω zStar} :=
        ((ci.measurableSet_mem_prod θ).compl).preimage (measurable_id.prodMk measurable_const)
      refine le_trans ?_ hmiscov_θ
      rw [ci.miscovProb_eq_lintegral Mθ θ]
      calc ENNReal.ofReal c_n * ci.auxMeasure {ω | θ ∉ ci.set ω zStar}
          = ∫⁻ _ in {ω | θ ∉ ci.set ω zStar}, ENNReal.ofReal c_n ∂ci.auxMeasure :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω, (Measure.pi fun _ : Fin n ↦ Mθ) {z | θ ∉ (ci.slice ω).set z} ∂ci.auxMeasure :=
            (setLIntegral_mono' hm_not fun ω _ ↦
              hMθ_star.trans (measure_mono fun z hz ↦ by
                rwa [Set.mem_singleton_iff.mp hz])).trans (setLIntegral_le_lintegral _ _)
    have hG_real_le : (ci.auxMeasure).real G ≤ α / c_n := by
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      obtain ⟨K, hK_lt⟩ := exists_nat_one_div_lt hδ
      let K' : ℕ := K + 1
      have hK'_pos : (0 : ℝ) < K' := by positivity
      have hinv_lt : (1 : ℝ) / K' < δ := by simpa [K', Nat.cast_add, Nat.cast_one] using hK_lt
      let θ : ℕ → ℝ := fun k ↦ (k : ℝ) * r
      let S : ℕ → Set ci.Aux := fun k ↦ G ∩ {ω | θ k ∈ ci.set ω zStar}
      have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ hG_meas.inter
        ((ci.measurableSet_mem_prod (θ k)).preimage (measurable_id.prodMk measurable_const))
      have hdisj : (Finset.range K' : Set ℕ).PairwiseDisjoint S := by
        intro j _ k _ hjk
        rw [Function.onFun, Set.disjoint_iff]
        rintro ω ⟨⟨hωG, hj⟩, ⟨_, hk⟩⟩
        have hsep : r ≤ |θ k - θ j| := by
          have h1 : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
            rcases lt_or_gt_of_ne hjk with h | h
            · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
              rw [abs_of_nonneg (by linarith)]; linarith
            · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          calc r = 1 * r := (one_mul r).symm
            _ ≤ |(k : ℝ) - (j : ℝ)| * |r| := mul_le_mul h1 (le_abs_self r) hr_pos.le (by positivity)
            _ = |θ k - θ j| := by rw [← abs_mul]; dsimp [θ]; ring_nf
        exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal hsep).trans (le_intervalLength_of_mem hk hj))
          hωG
      have hsum_le :
          ∑ k ∈ Finset.range K', (ci.auxMeasure).real (S k) ≤ (ci.auxMeasure).real G := by
        rw [← measureReal_biUnion_finset hdisj fun k _ ↦ hS_meas k]
        exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
      have hex_k : ∃ k ∈ Finset.range K', (ci.auxMeasure).real (S k) ≤ 1 / (K' : ℝ) := by
        by_contra hnot; push Not at hnot
        have hsum1 : ∑ _k ∈ Finset.range K', (1 : ℝ) / K' = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div_cancel hK'_pos.ne']
        have hgt1 := Finset.sum_lt_sum (fun k hk ↦ (hnot k hk).le)
          ⟨0, Finset.mem_range.mpr (by omega), hnot 0 (Finset.mem_range.mpr (by omega))⟩
        linarith [hsum_le, measureReal_le_one (μ := ci.auxMeasure) (s := G), hsum1]
      rcases hex_k with ⟨k, -, hk_le⟩
      have hdiff_le : c_n * (ci.auxMeasure).real (G \ S k) ≤ α := by
        have hm_sub : ci.auxMeasure (G \ S k) ≤ ci.auxMeasure {ω | θ k ∉ ci.set ω zStar} :=
          measure_mono fun _ ⟨hωG, hωn⟩ hmem ↦ hωn ⟨hωG, hmem⟩
        have h1 : ENNReal.ofReal c_n * ci.auxMeasure (G \ S k) ≤
            ENNReal.ofReal c_n * ci.auxMeasure {ω | θ k ∉ ci.set ω zStar} :=
          mul_le_mul_right hm_sub _
        have h2 := h1.trans (hmiscov_aux (θ k))
        rw [← ofReal_measureReal (μ := ci.auxMeasure), ← ENNReal.ofReal_mul hcn_pos.le] at h2
        exact (ENNReal.ofReal_le_ofReal_iff hα0.le).mp h2
      have hreal_diff :=
        measureReal_sdiff (Set.inter_subset_left : S k ⊆ G) (hS_meas k)
          (measure_ne_top ci.auxMeasure G)
      have hG_mul : c_n * (ci.auxMeasure).real G ≤ α + c_n * (1 / (K' : ℝ)) := by
        rw [show (ci.auxMeasure).real G = (ci.auxMeasure).real (G \ S k) +
          (ci.auxMeasure).real (S k) from by rw [hreal_diff, sub_add_cancel], mul_add]
        exact add_le_add hdiff_le (mul_le_mul_of_nonneg_left hk_le hcn_pos.le)
      have hG_div : (ci.auxMeasure).real G ≤ α / c_n + 1 / (K' : ℝ) := by
        rw [← mul_div_cancel_left₀ ((ci.auxMeasure).real G) hcn_pos.ne']
        exact (div_le_div_of_nonneg_right hG_mul hcn_pos.le).trans_eq (by field_simp [hcn_pos.ne'])
      linarith
    have hGc_ge : ENNReal.ofReal (1 - α / c_n) ≤ ci.auxMeasure Gᶜ := by
      rw [← ofReal_measureReal (μ := ci.auxMeasure), measureReal_compl hG_meas, probReal_univ]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hlen_M₀ : ENNReal.ofReal (c_n - α) ≤
        ci.jointMeasure M₀ {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
      rw [ci.lenGeProb_eq_lintegral M₀ r]
      have h1 : ENNReal.ofReal (c_n - α) ≤ ENNReal.ofReal c_n * ci.auxMeasure Gᶜ := by
        rw [show c_n - α = c_n * (1 - α / c_n) by field_simp [hcn_pos.ne'],
          ENNReal.ofReal_mul hcn_pos.le]
        gcongr
      refine h1.trans ((le_of_eq (by rw [setLIntegral_const, mul_comm])).trans
        ((setLIntegral_mono' hG_meas.compl fun ω hω ↦
            hM₀_star.trans (measure_mono fun z hz ↦ ?_)).trans
          (setLIntegral_le_lintegral _ _)))
      rw [hG_compl_eq] at hω; rwa [Set.mem_singleton_iff.mp hz]
    exact hlen_M₀.trans
      (le_iSup_of_le P₀ (le_iSup_of_le hP₀_len
        (le_iSup_of_le hP₀_prob (le_iSup₂_of_le M₀ hM₀ le_rfl))))
  have hcontra := hci_lb.trans hr_inf
  have hstrict : ENNReal.ofReal α < ENNReal.ofReal (c_n - α) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  exact (hcontra.trans_lt hstrict).false

private def twoPoint' (p a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - p) • Measure.dirac a + ENNReal.ofReal p • Measure.dirac b

private def obsOrStar' (p a : ℝ) : Measure RStar :=
  ENNReal.ofReal (1 - p) • Measure.dirac (RStar.ofReal a) +
    ENNReal.ofReal p • Measure.dirac RStar.star

private lemma isProb_twoPoint' {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    IsProbabilityMeasure (twoPoint' p a b) := ⟨by
  simp only [twoPoint', FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩

private lemma integral_twoPoint' (f : ℝ → ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    ∫ x, f x ∂twoPoint' p a b = (1 - p) * f a + p * f b := by
  have h1 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac a) :=
    (integrable_dirac (a := a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal p • Measure.dirac b) :=
    (integrable_dirac (a := b) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPoint', integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    ENNReal.toReal_ofReal hp0, smul_eq_mul, smul_eq_mul]

private lemma twoPoint'_mem_pFv {p a b σ_max : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmean : (1 - p) * a + p * b = 0) (hvar : (1 - p) * a ^ 2 + p * b ^ 2 ≤ σ_max ^ 2) :
    twoPoint' p a b ∈ pFv 0 σ_max := by
  have : IsProbabilityMeasure (twoPoint' p a b) := isProb_twoPoint' hp0 hp1 a b
  have hmemLp : MemLp id 2 (twoPoint' p a b) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
    have h1 : Integrable (fun x : ℝ ↦ (id x) ^ 2) (ENNReal.ofReal (1 - p) • Measure.dirac a) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x : ℝ ↦ (id x) ^ 2) (ENNReal.ofReal p • Measure.dirac b) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    exact h1.add_measure h2
  refine ⟨this, hmemLp, ?_, ?_⟩
  · simpa using (integral_twoPoint' id hp0 hp1 a b).trans hmean
  · simp only [sub_zero]
    exact (integral_twoPoint' (fun x ↦ x ^ 2) hp0 hp1 a b).trans_le hvar

private lemma dirac_mem_pSg (a : ℝ) {σ : ℝ} (_hσ : 0 < σ) :
    Measure.dirac a ∈ pSg a σ := by
  rw [mem_pSg_iff]
  refine ⟨inferInstance, integrable_dirac (by simp), by simp, integrable_dirac (by simp), ?_⟩
  simp

private lemma obsOrStar'_mem_realisableModel_dirac {ε₁ ε₂ : ℝ} (hε : (ε₁, ε₂) ∈ epsFull)
    (a : ℝ) : obsOrStar' (ε₁ + ε₂) a ∈ realisableModel (Measure.dirac a) ε₁ ε₂ := by
  rw [mem_epsFull_iff] at hε
  rw [realisableModel_def]
  refine ⟨hε.1, hε.2.1, hε.2.2, Measure.dirac RStar.star, dirac_star_mem_mnar (Measure.dirac a), ?_⟩
  rw [Measure.map_dirac' RStar.measurable_ofReal a, add_assoc, ← add_smul,
    ← ENNReal.ofReal_add hε.1 hε.2.1, obsOrStar', sub_sub]

private lemma obsOrStar'_mix_mem_realisableModel_twoPoint {n : ℕ} (hn : 1 ≤ n)
    {p a b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let c : ℝ := 1 - 1 / (2 * (n : ℝ))
    ENNReal.ofReal (1 / (2 * (n : ℝ))) • (twoPoint' p a b).map RStar.ofReal +
        ENNReal.ofReal c • obsOrStar' p a ∈
      realisableModel (twoPoint' p a b) 0 c := by
  intro c
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h12n_nn : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  have h12n_le : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have : IsProbabilityMeasure (twoPoint' p a b) := isProb_twoPoint' hp0 hp1 a b
  have : IsProbabilityMeasure ((twoPoint' p a b).map RStar.ofReal) :=
    (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (obsOrStar' p a) := ⟨by
    simp only [obsOrStar', FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]⟩
  let M₁ : Measure RStar :=
    ENNReal.ofReal (1 / (2 * (n : ℝ))) • (twoPoint' p a b).map RStar.ofReal +
      ENNReal.ofReal c • obsOrStar' p a
  change M₁ ∈ realisableModel (twoPoint' p a b) 0 c
  rw [mem_realisableModel_iff_measure (twoPoint' p a b) le_rfl hc0 (by simpa)]
  refine ⟨⟨?_⟩, fun B hB ↦ ?_⟩
  · simp only [M₁, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h12n_nn hc0]
    simp [c]
  · have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
    have hpre : RStar.ofReal ⁻¹' (RStar.ofReal '' B) = B :=
      Set.preimage_image_eq B RStar.ofReal_injective
    have hstar : RStar.star ∉ RStar.ofReal '' B := by
      rintro ⟨x, -, hx⟩; exact RStar.ofReal_ne_star x hx
    have hobs_le : obsOrStar' p a (RStar.ofReal '' B) ≤ twoPoint' p a b B := by
      simp only [obsOrStar', twoPoint', FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas, Measure.dirac_apply' _ hB,
        Set.indicator_of_notMem hstar, mul_zero, add_zero]
      by_cases haB : a ∈ B
      · have haB' : RStar.ofReal a ∈ RStar.ofReal '' B := ⟨a, haB, rfl⟩
        simp only [Set.indicator_of_mem haB', Set.indicator_of_mem haB]
        exact le_self_add
      · have haB' : RStar.ofReal a ∉ RStar.ofReal '' B := by
          rintro ⟨x, hx, hax⟩; exact haB (RStar.ofReal_injective hax ▸ hx)
        simp [Set.indicator_of_notMem haB']
    have hM1_eq : M₁ (RStar.ofReal '' B) =
        ENNReal.ofReal (1 / (2 * (n : ℝ))) * twoPoint' p a b B +
          ENNReal.ofReal c * obsOrStar' p a (RStar.ofReal '' B) := by
      simp [M₁, Measure.map_apply RStar.measurable_ofReal hmeas, hpre]
    rw [hM1_eq]
    constructor
    · have h1c : 1 - 0 - c = 1 / (2 * (n : ℝ)) := by dsimp [c]; ring
      rw [h1c]
      exact le_self_add
    · calc ENNReal.ofReal (1 / (2 * (n : ℝ))) * twoPoint' p a b B +
            ENNReal.ofReal c * obsOrStar' p a (RStar.ofReal '' B)
          ≤ ENNReal.ofReal (1 / (2 * (n : ℝ))) * twoPoint' p a b B +
              ENNReal.ofReal c * twoPoint' p a b B := by gcongr
        _ = (ENNReal.ofReal (1 / (2 * (n : ℝ))) + ENNReal.ofReal c) * twoPoint' p a b B := by ring
        _ = ENNReal.ofReal (1 - 0) * twoPoint' p a b B := by
            rw [← ENNReal.ofReal_add h12n_nn hc0, sub_zero]
            congr 2; dsimp [c]; ring

private lemma prop_finite_variance_lb_epsPrimeSet_rand_aux {n : ℕ} (hn : 1 ≤ n)
    {σ σ_max ε₁ ε₂ α c_n : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ σ_max)
    (hε : (ε₁, ε₂) ∈ epsPrimeSet n) (hα0 : 0 < α)
    (hc_n_pos : 0 < c_n) (hc_n : c_n ≤ (1 - 1 / (2 * (n : ℝ))) ^ n)
    (hgap : α / c_n + 2 * α < 1) :
    ENNReal.ofReal (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂))) ≤
      minimaxLengthNonparamRand n α (pSgAll σ)
        (ciClassNonparamRand n α (pFvAll σ_max) (epsPrimeSet n)) ε₁ ε₂ := by
  have hσ_max : 0 < σ_max := hσ.trans_le hσ_le
  have hε_mem := hε
  rw [mem_epsPrimeSet_iff] at hε_mem
  rcases hε_mem with ⟨hε₁, hε₂, hε12⟩
  let p : ℝ := ε₁ + ε₂
  by_cases hp0 : p = 0
  · have hzero : σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂)) = 0 := by
      change σ_max * Real.sqrt (p / (1 - ε₁ - ε₂)) = 0
      rw [hp0, zero_div, Real.sqrt_zero, mul_zero]
    rw [hzero, ENNReal.ofReal_zero]
    exact bot_le
  · have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hp_pos : 0 < p := lt_of_le_of_ne (add_nonneg hε₁ hε₂) (Ne.symm hp0)
    have hp_lt1 : p < 1 := by
      have : 0 < 1 / (2 * (n : ℝ)) := by positivity
      dsimp [p]; linarith
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt1
    have h1p_eq : 1 - ε₁ - ε₂ = 1 - p := by dsimp [p]; ring
    let a : ℝ := σ_max * Real.sqrt (p / (1 - p))
    let b : ℝ := -((1 - p) / p) * a
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hmean1 : (1 - p) * a + p * b = 0 := by
      dsimp [b]; field_simp [hp_pos.ne']; ring
    have hvar1 : (1 - p) * a ^ 2 + p * b ^ 2 ≤ σ_max ^ 2 := by
      have hsq : a ^ 2 = σ_max ^ 2 * (p / (1 - p)) := by
        dsimp [a]; rw [mul_pow, Real.sq_sqrt (div_nonneg hp_pos.le h1p_pos.le)]
      have heq : (1 - p) * a ^ 2 + p * b ^ 2 = σ_max ^ 2 := by
        have hb_sq : b ^ 2 = (1 - p) ^ 2 / p ^ 2 * a ^ 2 := by
          dsimp [b]; rw [mul_pow, neg_sq, div_pow]
        rw [hb_sq, hsq]
        field_simp [hp_pos.ne', h1p_pos.ne']; ring
      exact heq.le
    let P₁ : Measure ℝ := twoPoint' p a b
    let P₂ : Measure ℝ := Measure.dirac a
    have : IsProbabilityMeasure P₁ := isProb_twoPoint' hp_pos.le hp_lt1.le a b
    have hP₁_cov : P₁ ∈ pFvAll σ_max :=
      mem_pFvAll_iff.mpr ⟨0, twoPoint'_mem_pFv hp_pos.le hp_lt1.le hmean1 hvar1⟩
    have hP₂_len : P₂ ∈ pSgAll σ :=
      mem_pSgAll_iff.mpr ⟨a, dirac_mem_pSg a hσ⟩
    have hP₂_cov : P₂ ∈ pFvAll σ_max :=
      pSgAll_subset_pFvAll hσ_max (mem_pSgAll_iff.mpr ⟨a, dirac_mem_pSg a hσ_max⟩)
    have hmean_P1 : ∫ x, x ∂P₁ = 0 := (integral_twoPoint' id hp_pos.le hp_lt1.le a b).trans hmean1
    have hmean_P2 : ∫ x, x ∂P₂ = a := by simp [P₂]
    have hsep : a ≤ |(∫ x, x ∂P₂) - (∫ x, x ∂P₁)| := by
      rw [hmean_P1, hmean_P2, sub_zero, abs_of_pos ha_pos]
    let c : ℝ := 1 - 1 / (2 * (n : ℝ))
    have hc0 : 0 ≤ c := by
      have : 1 / (2 * (n : ℝ)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
      dsimp [c]; linarith
    have hc_eps : (0, c) ∈ epsPrimeSet n := by
      rw [mem_epsPrimeSet_iff]; exact ⟨le_rfl, hc0, by dsimp [c]; linarith⟩
    let M₁ : Measure RStar :=
      ENNReal.ofReal (1 / (2 * (n : ℝ))) • P₁.map RStar.ofReal +
        ENNReal.ofReal c • obsOrStar' p a
    let M₂ : Measure RStar := obsOrStar' p a
    have hM₁ : M₁ ∈ realisableModel P₁ 0 c :=
      obsOrStar'_mix_mem_realisableModel_twoPoint hn hp_pos.le hp_lt1.le
    have hM₂ : M₂ ∈ realisableModel P₂ ε₁ ε₂ :=
      obsOrStar'_mem_realisableModel_dirac (epsPrimeSet_subset_epsFull hε) a
    have hratio : ENNReal.ofReal c • M₂ ≤ M₁ :=
      Measure.le_iff.mpr fun s _ ↦ by
        simp only [M₁, FunLike.coe_add, Pi.add_apply]
        exact le_add_self
    rw [h1p_eq]
    exact le_minimaxLengthNonparamRand_of_event_ratio (r₀ := a) ha_pos hα0 hc0 hc_n_pos hc_n
      hc_eps hε hP₁_cov hP₂_cov hP₂_len hsep hM₁ hM₂ hratio hgap

/-- Finite-variance lower bound over `epsPrimeSet n` for `2 ≤ n` and `0 < α ≤ 1 / 4`. -/
theorem prop_finite_variance_lb_epsPrimeSet_rand {n : ℕ} (hn : 2 ≤ n)
    {σ σ_max ε₁ ε₂ α : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ σ_max)
    (hε : (ε₁, ε₂) ∈ epsPrimeSet n) (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂))) ≤
      minimaxLengthNonparamRand n α (pSgAll σ)
        (ciClassNonparamRand n α (pFvAll σ_max) (epsPrimeSet n)) ε₁ ε₂ :=
  prop_finite_variance_lb_epsPrimeSet_rand_aux (by omega) hσ hσ_le hε hα0
    (by norm_num) (one_sub_one_div_two_mul_pow_ge hn) (by linarith)

/-- Finite-variance lower bound over `epsPrimeSet n` for all `1 ≤ n` and `0 < α < 1 / 4`. -/
lemma prop_finite_variance_lb_epsPrimeSet_rand_of_lt {n : ℕ} (hn : 1 ≤ n)
    {σ σ_max ε₁ ε₂ α : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ σ_max)
    (hε : (ε₁, ε₂) ∈ epsPrimeSet n) (hα0 : 0 < α) (hα14 : α < 1 / 4) :
    ENNReal.ofReal (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂))) ≤
      minimaxLengthNonparamRand n α (pSgAll σ)
        (ciClassNonparamRand n α (pFvAll σ_max) (epsPrimeSet n)) ε₁ ε₂ :=
  prop_finite_variance_lb_epsPrimeSet_rand_aux hn hσ hσ_le hε hα0
    (by norm_num) (one_sub_one_div_two_mul_pow_ge_half hn) (by linarith)

/-- Finite-variance lower bound evaluated on `pFvAll σ_max` over `epsPrimeSet n` (`2 ≤ n`,
`0 < α ≤ 1 / 4`). -/
lemma prop_finite_variance_lb_pFv_epsPrimeSet_rand {n : ℕ} (hn : 2 ≤ n)
    {σ_max ε₁ ε₂ α : ℝ} (hσ_max : 0 < σ_max) (hε : (ε₁, ε₂) ∈ epsPrimeSet n)
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) :
    ENNReal.ofReal (σ_max * Real.sqrt ((ε₁ + ε₂) / (1 - ε₁ - ε₂))) ≤
      minimaxLengthNonparamRand n α (pFvAll σ_max)
        (ciClassNonparamRand n α (pFvAll σ_max) (epsPrimeSet n)) ε₁ ε₂ :=
  (prop_finite_variance_lb_epsPrimeSet_rand hn hσ_max le_rfl hε hα0 hα14).trans
    (minimaxLengthNonparamRand_mono_model (pSgAll_subset_pFvAll hσ_max) _ ε₁ ε₂)

end EpsPrimeFiniteVarianceLower

section SharedCausalHelpers

/-- Causal adaptive contamination parameter set ensuring both marginal contamination pairs belong
to `epsSet n α`. -/
@[expose] def causalEpsSet (n : ℕ) (α : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    ((1 - p.2) * p.1, p.2) ∈ epsSet n α ∧ ((1 - p.2) * (1 - p.1), p.2) ∈ epsSet n α}

lemma causalEpsSet_def (n : ℕ) (α : ℝ) :
    causalEpsSet n α = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
      ((1 - p.2) * p.1, p.2) ∈ epsSet n α ∧ ((1 - p.2) * (1 - p.1), p.2) ∈ epsSet n α} :=
  rfl

@[simp] lemma mem_causalEpsSet_iff {n : ℕ} {α q η : ℝ} :
    (q, η) ∈ causalEpsSet n α ↔ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
      ((1 - η) * q, η) ∈ epsSet n α ∧ ((1 - η) * (1 - q), η) ∈ epsSet n α := Iff.rfl

private lemma causal_eps_mem_epsFull {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : ((1 - η) * q, η) ∈ epsFull := by
  rw [mem_epsFull_iff]
  exact ⟨mul_nonneg (sub_nonneg.mpr hη1) hq0, hη0, by nlinarith⟩

private lemma epsSet_half_le_logb8 {n : ℕ} {α ε₁ ε₂ : ℝ} (hα0 : 0 < α)
    (hε : (ε₁, ε₂) ∈ epsSet n (α / 2)) :
    ε₁ + ε₂ ≤ 1 - 4 * Real.logb 2 (8 / (α / 2)) / n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : Real.logb 2 (8 / (α / 2)) ≤ Real.logb 2 (24 / (α / 2)) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by gcongr; norm_num)
  exact (mem_epsSet_iff.mp hε).2.2.trans (by gcongr)

private lemma integral_id_normalDist (θ σ : ℝ) : ∫ x, x ∂(normalDist θ σ) = θ := by
  change ∫ x, x ∂gaussianReal θ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = θ
  exact integral_id_gaussianReal

private lemma liminf_ofReal_le {f : ℕ → ℝ} {a : ℝ} {g : ℕ → ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 a)) (hle : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (f n) ≤ g n) :
    ENNReal.ofReal a ≤ liminf g atTop := by
  have h1 : Tendsto (fun n ↦ ENNReal.ofReal (f n)) atTop (𝓝 (ENNReal.ofReal a)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf
  rw [← h1.liminf_eq]
  exact liminf_le_liminf hle

private lemma ciClassNonparamRand_subset_gaussian {n : ℕ} {α : ℝ} {PSet : Set (Measure ℝ)}
    {S : Set ℝ} {E : Set (ℝ × ℝ)} (hsub : ∀ θ : ℝ, ∀ σ ∈ S, normalDist θ σ ∈ PSet) :
    ciClassNonparamRand n α PSet E ⊆ ciClassGaussianRand n α S E := by
  intro ci hci θ σ hσ ε₁ ε₂ hε M hM
  have hcov := hci (normalDist θ σ) (hsub θ σ hσ) inferInstance ε₁ ε₂ hε M hM
  rwa [integral_id_normalDist] at hcov

private lemma minimaxLengthGaussianRand_le_nonparamRand {n : ℕ} {α σ ε₁ ε₂ : ℝ}
    {PSetCov PSetLen : Set (Measure ℝ)} {S : Set ℝ} {E : Set (ℝ × ℝ)}
    (hcov : ∀ θ : ℝ, ∀ s ∈ S, normalDist θ s ∈ PSetCov)
    (hlen : ∀ θ : ℝ, normalDist θ σ ∈ PSetLen) :
    minimaxLengthGaussianRand n α (ciClassGaussianRand n α S E) σ ε₁ ε₂ ≤
      minimaxLengthNonparamRand n α PSetLen (ciClassNonparamRand n α PSetCov E) ε₁ ε₂ := by
  rw [minimaxLengthGaussianRand_def, minimaxLengthNonparamRand_def]
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, le_trans ?_ hinf⟩
  refine le_iInf₂ fun ci hci ↦
    (iInf₂_le ci (ciClassNonparamRand_subset_gaussian hcov hci)).trans ?_
  exact iSup_le fun θ ↦
    le_iSup_of_le (normalDist θ σ) (le_iSup_of_le (hlen θ) (le_iSup_of_le inferInstance le_rfl))

private lemma causal_minimax_le_of_marginal_lengths {n : ℕ} {α q η R₀ R₁ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hR₀ : 0 ≤ R₀) (hR₁ : 0 ≤ R₁)
    {PSet : Set (Measure (ℝ × ℝ))} {I : Set (ℝ × ℝ)} {ci₀ ci₁ : ConfidenceInterval n}
    (hci : ciDiff ci₀ ci₁ ∈ ciClassATE n α PSet I)
    (hlen₀ : ∀ P ∈ PSet, IsProbabilityMeasure P →
      ∀ M₀ ∈ realisableModel (P.map Prod.fst) ((1 - η) * q) η,
        ENNReal.ofReal (1 - α / 4) ≤
          (Measure.pi fun _ : Fin n ↦ M₀) {z | ci₀.length z ≤ ENNReal.ofReal R₀})
    (hlen₁ : ∀ P ∈ PSet, IsProbabilityMeasure P →
      ∀ M₁ ∈ realisableModel (P.map Prod.snd) ((1 - η) * (1 - q)) η,
        ENNReal.ofReal (1 - α / 4) ≤
          (Measure.pi fun _ : Fin n ↦ M₁) {z | ci₁.length z ≤ ENNReal.ofReal R₁}) :
    (∀ P ∈ PSet, IsProbabilityMeasure P → ∀ M ∈ causalRealisableModel P q η,
      ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciDiff ci₀ ci₁).length z ≤ ENNReal.ofReal (R₀ + R₁)}) ∧
    minimaxLengthATE n α PSet (ciClassATE n α PSet I) q η ≤ ENNReal.ofReal (R₀ + R₁) := by
  have hcov : ∀ P ∈ PSet, IsProbabilityMeasure P → ∀ M ∈ causalRealisableModel P q η,
      ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
        {z | (ciDiff ci₀ ci₁).length z ≤ ENNReal.ofReal (R₀ + R₁)} := fun P hP hPp M hM ↦
    ciDiff_prob_length_le_add hα0 (by linarith) hR₀ hR₁ hM
      (hlen₀ P hP hPp _ (causalRealisableModel_map_fst hM))
      (hlen₁ P hP hPp _ (causalRealisableModel_map_snd hM))
  refine ⟨hcov, minimaxLengthATE_le_of_ci hα0 hα1 (add_nonneg hR₀ hR₁) hci
    fun P hP hPp M hM ↦ (ENNReal.ofReal_le_ofReal (by linarith)).trans (hcov P hP hPp M hM)⟩

end SharedCausalHelpers

/-! ### 3. Example 1: Finite Covariance (`causalFvClass`, `main.tex:779–787`) -/

section Example1FiniteCovariance

/-- Bivariate finite-covariance class $\mathcal{P}_{2,\mathrm{FV}}$ (`main.tex:779`):
probability measures on `ℝ × ℝ` with $L^2$ coordinates and entrywise covariance matrix norm
bounded by `σ_max ^ 2`. -/
@[expose] def causalFvClass (σ_max : ℝ) : Set (Measure (ℝ × ℝ)) :=
  {P | IsProbabilityMeasure P ∧ MemLp Prod.fst 2 P ∧ MemLp Prod.snd 2 P ∧
    Var[Prod.fst; P] ≤ σ_max ^ 2 ∧ Var[Prod.snd; P] ≤ σ_max ^ 2 ∧
    |cov[Prod.fst, Prod.snd; P]| ≤ σ_max ^ 2}

lemma causalFvClass_def (σ_max : ℝ) :
    causalFvClass σ_max =
      {P | IsProbabilityMeasure P ∧ MemLp Prod.fst 2 P ∧ MemLp Prod.snd 2 P ∧
        Var[Prod.fst; P] ≤ σ_max ^ 2 ∧ Var[Prod.snd; P] ≤ σ_max ^ 2 ∧
        |cov[Prod.fst, Prod.snd; P]| ≤ σ_max ^ 2} := rfl

@[simp] lemma mem_causalFvClass_iff {σ_max : ℝ} {P : Measure (ℝ × ℝ)} :
    P ∈ causalFvClass σ_max ↔ IsProbabilityMeasure P ∧ MemLp Prod.fst 2 P ∧
      MemLp Prod.snd 2 P ∧ Var[Prod.fst; P] ≤ σ_max ^ 2 ∧ Var[Prod.snd; P] ≤ σ_max ^ 2 ∧
      |cov[Prod.fst, Prod.snd; P]| ≤ σ_max ^ 2 := Iff.rfl

private lemma mem_pFvAll_of_map {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hmem : MemLp f 2 P) {σ_max : ℝ}
    (hvar : Var[f; P] ≤ σ_max ^ 2) : P.map f ∈ pFvAll σ_max := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine mem_pFvAll_iff.mpr ⟨∫ x, x ∂(P.map f), this,
    (memLp_map_measure_iff aestronglyMeasurable_id hf.aemeasurable).mpr hmem, rfl, ?_⟩
  have hv : ∫ x, (x - ∫ y, y ∂(P.map f)) ^ 2 ∂(P.map f) = Var[id; P.map f] :=
    (variance_eq_integral measurable_id.aemeasurable).symm
  rw [hv, variance_map measurable_id.aemeasurable hf.aemeasurable]
  exact hvar

private lemma dirac_zero_mem_pFvAll (σ_max : ℝ) : Measure.dirac (0 : ℝ) ∈ pFvAll σ_max := by
  refine mem_pFvAll_iff.mpr ⟨0, inferInstance, ?_, by simp, by simp [sq_nonneg]⟩
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  exact integrable_dirac (by simp)

private lemma prod_mem_causalFvClass {P₀ P₁ : Measure ℝ} {σ_max : ℝ}
    (h₀ : P₀ ∈ pFvAll σ_max) (h₁ : P₁ ∈ pFvAll σ_max) :
    P₀.prod P₁ ∈ causalFvClass σ_max := by
  rcases mem_pFvAll_iff.mp h₀ with ⟨θ₀, hprob0, hmem0, rfl, hvar0⟩
  rcases mem_pFvAll_iff.mp h₁ with ⟨θ₁, hprob1, hmem1, rfl, hvar1⟩
  refine ⟨inferInstance, hmem0.comp_fst P₁, hmem1.comp_snd P₀, ?_, ?_, ?_⟩
  · change Var[id ∘ Prod.fst; P₀.prod P₁] ≤ σ_max ^ 2
    rw [← variance_map measurable_id.aemeasurable measurable_fst.aemeasurable,
      Measure.map_fst_prod, measure_univ, one_smul,
      variance_eq_integral measurable_id.aemeasurable]
    exact hvar0
  · change Var[id ∘ Prod.snd; P₀.prod P₁] ≤ σ_max ^ 2
    rw [← variance_map measurable_id.aemeasurable measurable_snd.aemeasurable,
      Measure.map_snd_prod, measure_univ, one_smul,
      variance_eq_integral measurable_id.aemeasurable]
    exact hvar1
  · rw [show (Prod.fst : ℝ × ℝ → ℝ) = fun p ↦ id p.1 from rfl,
      show (Prod.snd : ℝ × ℝ → ℝ) = fun p ↦ id p.2 from rfl,
      covariance_fst_snd_prod hmem0 hmem1, abs_zero]
    exact sq_nonneg σ_max

lemma causalFvClass_map_fst_eq (σ_max : ℝ) :
    (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' causalFvClass σ_max = pFvAll σ_max := by
  ext μ
  refine ⟨?_, fun hμ ↦ ⟨μ.prod (Measure.dirac 0),
    prod_mem_causalFvClass hμ (dirac_zero_mem_pFvAll σ_max), ?_⟩⟩
  · rintro ⟨P, hP, rfl⟩
    have := hP.1
    exact mem_pFvAll_of_map measurable_fst hP.2.1 hP.2.2.2.1
  · have := (mem_pFvAll_iff.mp hμ).choose_spec.1
    dsimp only; rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma causalFvClass_map_snd_eq (σ_max : ℝ) :
    (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' causalFvClass σ_max = pFvAll σ_max := by
  ext μ
  refine ⟨?_, fun hμ ↦ ⟨(Measure.dirac 0).prod μ,
    prod_mem_causalFvClass (dirac_zero_mem_pFvAll σ_max) hμ, ?_⟩⟩
  · rintro ⟨P, hP, rfl⟩
    have := hP.1
    exact mem_pFvAll_of_map measurable_snd hP.2.2.1 hP.2.2.2.2.1
  · have := (mem_pFvAll_iff.mp hμ).choose_spec.1
    dsimp only; rw [Measure.map_snd_prod, measure_univ, one_smul]

lemma causalFvClass_hprod (σ_max : ℝ) :
    ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' causalFvClass σ_max,
      ∀ P₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' causalFvClass σ_max,
        P₀.prod P₁ ∈ causalFvClass σ_max := by
  rw [causalFvClass_map_fst_eq, causalFvClass_map_snd_eq]
  exact fun _ h₀ _ h₁ ↦ prod_mem_causalFvClass h₀ h₁

/-- Non-vacuity witness showing `causalFvClass σ_max` contains genuinely correlated bivariate
Gaussian distributions. -/
lemma causalFvClass_nonempty_correlated {σ_max : ℝ} (hσ : 0 < σ_max) :
    let S : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of ![![σ_max ^ 2, σ_max ^ 2 / 2], ![σ_max ^ 2 / 2, σ_max ^ 2]]
    bivariateGaussian (1, 3) S ∈ causalFvClass σ_max ∧
      cov[Prod.fst, Prod.snd; bivariateGaussian (1, 3) S] = σ_max ^ 2 / 2 := by
  intro S
  have hS_herm : S.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S]
  have hS_pos : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hS_herm fun x hx ↦ ?_
    have hquad : star x ⬝ᵥ Matrix.mulVec S x =
        σ_max ^ 2 * ((x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2) := by
      simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    have hpos : 0 < (x 0 + x 1 / 2) ^ 2 + (3 / 4 : ℝ) * x 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 + x 1 / 2)]
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    positivity
  have hS := hS_pos.posSemidef
  have hmem := bivariateGaussian_memLp (1, 3) S
  have hcov : cov[Prod.fst, Prod.snd; bivariateGaussian (1, 3) S] = σ_max ^ 2 / 2 := by
    rw [bivariateGaussian_covariance (1, 3) hS]; simp [S]
  refine ⟨⟨inferInstance, hmem.1, hmem.2, ?_, ?_, ?_⟩, hcov⟩
  · rw [bivariateGaussian_variance_fst (1, 3) hS]; simp [S]
  · rw [bivariateGaussian_variance_snd (1, 3) hS]; simp [S]
  · rw [hcov, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg σ_max]

/-- Finite-sample minimax lower bound for the finite-covariance causal class (`main.tex:780–782`,
`n ≥ 2`, `0 < α ≤ 1/4`). -/
theorem causal_fv_lb {n : ℕ} (hn : 2 ≤ n) {α σ_max q η : ℝ}
    (hα0 : 0 < α) (hα14 : α ≤ 1 / 4) (hσ : 0 < σ_max)
    (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ENNReal.ofReal (σ_max * max
      (Real.sqrt ((η + (1 - η) * q) / (1 - η - (1 - η) * q)))
      (Real.sqrt ((η + (1 - η) * (1 - q)) / (1 - η - (1 - η) * (1 - q))))) ≤
      minimaxLengthATE n α (causalFvClass σ_max)
        (ciClassATE n α (causalFvClass σ_max) (causalParamSet n)) q η := by
  have hmarg : ∀ {q' : ℝ}, 0 < q' → q' < 1 →
      ENNReal.ofReal (σ_max * Real.sqrt ((η + (1 - η) * q') / (1 - η - (1 - η) * q'))) ≤
        minimaxLengthNonparamRand n α (pFvAll σ_max)
          (ciClassNonparamRand n α (pFvAll σ_max) (epsPrimeSet n)) ((1 - η) * q') η := by
    intro q' hq0' hq1'
    by_cases hmem : ((1 - η) * q', η) ∈ epsPrimeSet n
    · have heq : ((η + (1 - η) * q') / (1 - η - (1 - η) * q')) =
          (((1 - η) * q' + η) / (1 - (1 - η) * q' - η)) := by ring
      rw [heq]
      exact prop_finite_variance_lb_pFv_epsPrimeSet_rand hn hσ hmem hα0 hα14
    · rw [mem_epsPrimeSet_iff] at hmem
      have hge : 1 - 1 / (2 * (n : ℝ)) ≤ (1 - η) * q' + η := by
        by_contra hlt
        exact hmem ⟨mul_nonneg (sub_nonneg.mpr hη1.le) hq0'.le, hη0, (not_le.mp hlt).le⟩
      have htop := minimaxLengthNonparamRand_eq_top_of_ge (by omega) hα0
        (one_sub_one_div_two_mul_pow_ge hn) (by linarith)
        (causal_eps_mem_epsFull hq0'.le hq1'.le hη0 hη1.le) hge
        (fun θ ↦ ⟨normalDist θ σ_max, mem_pFvAll_iff.mpr ⟨θ, normalDist_mem_pFv θ σ_max⟩,
          inferInstance, integral_id_normalDist θ σ_max⟩)
        ⟨normalDist 0 σ_max, mem_pFvAll_iff.mpr ⟨0, normalDist_mem_pFv 0 σ_max⟩, inferInstance⟩
      rw [htop]
      exact le_top
  have h1 := prop_ATE_lower_bound (n := n) (α := α) (causalFvClass_hprod σ_max)
    hq0.le hq1.le hη0 hη1.le
  rw [causalFvClass_map_fst_eq, causalFvClass_map_snd_eq] at h1
  rw [mul_max_of_nonneg _ _ hσ.le, ENNReal.ofReal_max]
  exact (max_le_max (hmarg hq0 hq1) (hmarg (sub_pos.mpr hq1) (sub_lt_self 1 hq0))).trans h1

/-- Asymptotic `liminf` minimax lower bound for the finite-covariance causal class
(`main.tex:780–782`). -/
theorem causal_fv_lb_liminf {α σ_max q η : ℝ} (hα0 : 0 < α) (hα14 : α ≤ 1 / 4)
    (hσ : 0 < σ_max) (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ENNReal.ofReal (σ_max * max
      (Real.sqrt ((η + (1 - η) * q) / (1 - η - (1 - η) * q)))
      (Real.sqrt ((η + (1 - η) * (1 - q)) / (1 - η - (1 - η) * (1 - q))))) ≤
      liminf (fun n : ℕ ↦ minimaxLengthATE n α (causalFvClass σ_max)
        (ciClassATE n α (causalFvClass σ_max) (causalParamSet n)) q η) atTop :=
  liminf_ofReal_le tendsto_const_nhds
    ((eventually_ge_atTop 2).mono fun _ hn ↦ causal_fv_lb hn hα0 hα14 hσ hq0 hq1 hη0 hη1)

/-- Unconfounded specialization (`η = 0`) of `causal_fv_lb_liminf` (`main.tex:785`). -/
theorem causal_fv_lb_liminf_unconfounded {α σ_max q : ℝ} (hα0 : 0 < α) (hα14 : α ≤ 1 / 4)
    (hσ : 0 < σ_max) (hq0 : 0 < q) (hq1 : q < 1) :
    ENNReal.ofReal σ_max ≤
      ENNReal.ofReal (σ_max * max (Real.sqrt (q / (1 - q))) (Real.sqrt ((1 - q) / q))) ∧
    ENNReal.ofReal (σ_max * max (Real.sqrt (q / (1 - q))) (Real.sqrt ((1 - q) / q))) ≤
      liminf (fun n : ℕ ↦ minimaxLengthATE n α (causalFvClass σ_max)
        (ciClassATE n α (causalFvClass σ_max) (causalParamSet n)) q 0) atTop := by
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ?_⟩
  · have hmax1 : 1 ≤ max (Real.sqrt (q / (1 - q))) (Real.sqrt ((1 - q) / q)) := by
      rcases le_total q (1 - q) with h | h
      · exact le_trans (Real.one_le_sqrt.mpr ((one_le_div hq0).mpr h)) (le_max_right _ _)
      · exact le_trans (Real.one_le_sqrt.mpr ((one_le_div (sub_pos.mpr hq1)).mpr h))
          (le_max_left _ _)
    nlinarith
  · simpa using causal_fv_lb_liminf hα0 hα14 hσ hq0 hq1 le_rfl zero_lt_one

/-- Matching Minkowski-difference adaptive upper bound for `causalFvClass` (`main.tex:816`). -/
theorem causal_fv_ub {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ C > (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n → ∀ {σ_max : ℝ}, 0 < σ_max →
      ∃ ci ∈ ciClassATE n α (causalFvClass σ_max) (causalParamSet n),
        ∀ {q η : ℝ}, 0 ≤ q → q ≤ 1 → 0 ≤ η → η ≤ 1 →
          (1 - η) * q + η ≤ 1 - 27 * Real.log (24 / α) / n →
          (1 - η) * (1 - q) + η ≤ 1 - 27 * Real.log (24 / α) / n →
          (∀ P ∈ causalFvClass σ_max, ∀ M ∈ causalRealisableModel P q η,
            ENNReal.ofReal (1 - α / 2) ≤ (Measure.pi fun _ : Fin n ↦ M)
              {z | ci.length z ≤ ENNReal.ofReal (C * σ_max * (2 / Real.sqrt n +
                Real.sqrt ((η + (1 - η) * q) / (1 - η - (1 - η) * q)) +
                Real.sqrt ((η + (1 - η) * (1 - q)) / (1 - η - (1 - η) * (1 - q)))))}) ∧
          minimaxLengthATE n α (causalFvClass σ_max)
            (ciClassATE n α (causalFvClass σ_max) (causalParamSet n)) q η ≤
            ENNReal.ofReal (C * σ_max * (2 / Real.sqrt n +
              Real.sqrt ((η + (1 - η) * q) / (1 - η - (1 - η) * q)) +
              Real.sqrt ((η + (1 - η) * (1 - q)) / (1 - η - (1 - η) * (1 - q))))) := by
  obtain ⟨C, hC, hlen⟩ := prop_finite_variance_CI_length (half_pos hα0) (by linarith)
  refine ⟨C, hC, fun {n} hn {σ_max} hσ ↦ ?_⟩
  have hci_fv := ciFV_mem_ciClassNonparam hn hσ (half_pos hα0) (by linarith)
  have hci : ciDiff (ciFV n σ_max (α / 2)) (ciFV n σ_max (α / 2)) ∈
      ciClassATE n α (causalFvClass σ_max) (causalParamSet n) := by
    refine ciDiff_mem_ciClassATE_of_marginals (E₀ := epsFull) (E₁ := epsFull) ?_ ?_ ?_ ?_
    · exact fun q η h ↦ causal_eps_mem_epsFull (mem_causalParamSet_iff.mp h).1
        (mem_causalParamSet_iff.mp h).2.1 (mem_causalParamSet_iff.mp h).2.2.1
        (mem_causalParamSet_iff.mp h).2.2.2.1
    · exact fun q η h ↦ causal_eps_mem_epsFull (sub_nonneg.mpr (mem_causalParamSet_iff.mp h).2.1)
        (sub_le_self 1 (mem_causalParamSet_iff.mp h).1) (mem_causalParamSet_iff.mp h).2.2.1
        (mem_causalParamSet_iff.mp h).2.2.2.1
    · rwa [causalFvClass_map_fst_eq]
    · rwa [causalFvClass_map_snd_eq]
  refine ⟨_, hci, fun {q η} hq0 hq1 hη0 hη1 hq_le h1q_le ↦ ?_⟩
  let R₀ : ℝ := C * σ_max *
    (1 / Real.sqrt n + Real.sqrt ((η + (1 - η) * q) / (1 - η - (1 - η) * q)))
  let R₁ : ℝ := C * σ_max *
    (1 / Real.sqrt n + Real.sqrt ((η + (1 - η) * (1 - q)) / (1 - η - (1 - η) * (1 - q))))
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hR₁ : 0 ≤ R₁ := by dsimp [R₁]; positivity
  have hRsum : R₀ + R₁ = C * σ_max * (2 / Real.sqrt n +
      Real.sqrt ((η + (1 - η) * q) / (1 - η - (1 - η) * q)) +
      Real.sqrt ((η + (1 - η) * (1 - q)) / (1 - η - (1 - η) * (1 - q)))) := by
    dsimp [R₀, R₁]; ring
  have hbridge := causal_minimax_le_of_marginal_lengths hα0.le hα1 hR₀ hR₁ hci
    (fun P hP _ M₀ hM₀ ↦ by
      have hPfst : P.map Prod.fst ∈ pFvAll σ_max :=
        causalFvClass_map_fst_eq σ_max ▸ ⟨P, hP, rfl⟩
      rcases mem_pFvAll_iff.mp hPfst with ⟨θ, hPθ⟩
      have hres := hlen hn (causal_eps_mem_epsFull hq0 hq1 hη0 hη1)
        (by rwa [show (12 : ℝ) / (α / 2) = 24 / α by ring]) hσ.le le_rfl hσ hPθ hM₀
      have hrate : C * σ_max * (1 / Real.sqrt n +
          Real.sqrt (((1 - η) * q + η) / (1 - ((1 - η) * q + η)))) = R₀ := by
        dsimp [R₀]; ring_nf
      rwa [show 1 - α / 2 / 2 = 1 - α / 4 by ring, hrate] at hres)
    (fun P hP _ M₁ hM₁ ↦ by
      have hPsnd : P.map Prod.snd ∈ pFvAll σ_max :=
        causalFvClass_map_snd_eq σ_max ▸ ⟨P, hP, rfl⟩
      rcases mem_pFvAll_iff.mp hPsnd with ⟨θ, hPθ⟩
      have hres := hlen hn (causal_eps_mem_epsFull (sub_nonneg.mpr hq1) (sub_le_self 1 hq0) hη0 hη1)
        (by rwa [show (12 : ℝ) / (α / 2) = 24 / α by ring]) hσ.le le_rfl hσ hPθ hM₁
      have hrate : C * σ_max * (1 / Real.sqrt n +
          Real.sqrt (((1 - η) * (1 - q) + η) / (1 - ((1 - η) * (1 - q) + η)))) = R₁ := by
        dsimp [R₁]; ring_nf
      rwa [show 1 - α / 2 / 2 = 1 - α / 4 by ring, hrate] at hres)
  rw [← hRsum]
  exact ⟨fun P hP M hM ↦ hbridge.1 P hP hP.1 M hM, hbridge.2⟩

end Example1FiniteCovariance

end Papers.arxiv_2609_28336
