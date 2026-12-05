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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2606_08218.ScalarChain

import PaperLib.MeasureTheory.Group.TranslationOverlap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Simulation

/-!
# Vector GP Composition Bridge, Coordinate Structure, and Signed 1D Chain

Bridges between the vector GP step dynamics (`eq:base_chain_equation`), `gpStepLaw`,
`IsGPCompositionChain`, and the signed 1D chain (`prop:sync_v_convergence`,
`eq:kernel_corr_converegnce`) from Mark Kozdoba and Shie Mannor, *How Deep Are Deep GPs, Really?
A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs* (`arXiv:2606.08218v1`).

## Main declarations

* Coordinate structure: `gpStepLaw_integral_eval`, `gpStepLaw_covariance`,
  `gpStepLaw_map_splitCoords`.
* Vector GP prior bridge: `vectorGPLaw_map_eval_single`, `vectorGPLaw_map_evalVectorGP`,
  `gpPositionKernel_eq_map_vectorGPLaw`, `exists_isGPCompositionChain_of_vectorGP`.
* Chain reductions: `gpStepLaw_map_eval`, `isGPCompositionChain_hasLaw_eval`,
  `isGPCompositionChain_map_pair_sqDist`, `isGPCompositionChain_supercritical`,
  `distinctStepMap`, `gpDistinctKernel`, `isGPCompositionChain_ae_injective`,
  `isGPCompositionChain_map_realizableSqDist`.
* Signed 1D chain: `signedScalarKernel`, `signedScalarKernel_map_sq`,
  `markovChainLaw_signedScalarKernel_map_sq`, `signedScalarChain_supercritical`,
  `signedScalarChain_subcritical`.

## Source correspondence

* `main.tex`:
  - Section 1: `eq:base_chain_equation`, `\label{fig:composition}`.
  - Section 3: Kronecker covariance and i.i.d. coordinate structure.
  - Section 4: marginal `𝒩(0, I_d)` law along the chain,
    `thm:sync_v_convergence_d` (i) along `IsGPCompositionChain`.
  - Section 7: `eq:kernel_corr_converegnce`, `prop:sync_v_convergence`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator
open scoped Kronecker RealInnerProductSpace Topology

namespace Papers.arxiv_2606_08218

/-! ### 1. Kronecker and Coordinate Structure of `gpStepLaw` -/

/-- Every coordinate projection `w ↦ w s k` under `gpStepLaw r u` has mean `0`. -/
theorem gpStepLaw_integral_eval (r : ℝ) {n d : ℕ} (u : PairIdx n → ℝ)
    (s : Fin n) (k : Fin d) :
    ∫ w, w s k ∂(gpStepLaw r (n := n) (d := d) u) = 0 := by
  have hm : Measurable fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ (w s).ofLp k :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp (measurable_pi_apply s)
  rw [gpStepLaw_def, integral_map (gpConfigEquiv n d).measurable.aemeasurable
    hm.aestronglyMeasurable]
  simp [TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Cross-covariance of block projections under `gpStepLaw r u`. -/
theorem gpStepLaw_covariance {r : ℝ} {n d : ℕ} {u : PairIdx n → ℝ}
    (hu : (corrMatrix r u).PosSemidef) (s t : Fin n) (x y : EuclideanSpace ℝ (Fin d)) :
    cov[fun w ↦ ⟪w s, x⟫, fun w ↦ ⟪w t, y⟫; gpStepLaw r (n := n) (d := d) u] =
      corrMatrix r u s t * ⟪x, y⟫ := by
  have hjoint : (jointCovMatrix r d u).PosSemidef := hu.kronecker Matrix.PosSemidef.one
  rw [gpStepLaw_def, ProbabilityTheory.covariance_map_equiv _ _ (gpConfigEquiv n d)]
  have hmem (p : Fin n × Fin d) : MemLp (fun v : EuclideanSpace ℝ (Fin n × Fin d) ↦ v p) 2
      (multivariateGaussian 0 (jointCovMatrix r d u)) :=
    ((IsGaussian.hasGaussianLaw_id).map_fun (EuclideanSpace.proj (𝕜 := ℝ) p)).memLp_two
  change cov[fun v ↦ ⟪(gpConfigEquiv n d v) s, x⟫, fun v ↦ ⟪(gpConfigEquiv n d v) t, y⟫;
      multivariateGaussian 0 (jointCovMatrix r d u)] = _
  rw [show (fun v : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪(gpConfigEquiv n d v) s, x⟫) =
        fun v ↦ ∑ k : Fin d, x.ofLp k * v (s, k) from
      funext fun v ↦ by simp [PiLp.inner_apply, RCLike.inner_apply],
    show (fun v : EuclideanSpace ℝ (Fin n × Fin d) ↦ ⟪(gpConfigEquiv n d v) t, y⟫) =
        fun v ↦ ∑ l : Fin d, y.ofLp l * v (t, l) from
      funext fun v ↦ by simp [PiLp.inner_apply, RCLike.inner_apply],
    ProbabilityTheory.covariance_fun_sum_fun_sum
      (fun k ↦ (hmem (s, k)).const_mul _) (fun l ↦ (hmem (t, l)).const_mul _)]
  simp only [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right,
    ProbabilityTheory.covariance_eval_multivariateGaussian hjoint, jointCovMatrix_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private def splitCoordsHomeomorph (n d : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) ≃ₜ (Fin d → EuclideanSpace ℝ (Fin n)) where
  toFun w k := WithLp.toLp 2 fun s ↦ w s k
  invFun g s := WithLp.toLp 2 fun k ↦ g k s
  left_inv w := by ext s k; rfl
  right_inv g := by ext k s; rfl
  continuous_toFun := continuous_pi fun k ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun s ↦ (PiLp.continuous_apply 2 _ k).comp (continuous_apply s))
  continuous_invFun := continuous_pi fun s ↦ (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun k ↦ (PiLp.continuous_apply 2 _ s).comp (continuous_apply k))

private def splitCoordsEquiv (n d : ℕ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) ≃ᵐ (Fin d → EuclideanSpace ℝ (Fin n)) :=
  (splitCoordsHomeomorph n d).toMeasurableEquiv

/-- Coordinate splitting of `gpStepLaw r u` yields independent `𝒩(0, R(u))` marginals. -/
theorem gpStepLaw_map_splitCoords {r : ℝ} {n d : ℕ} {u : PairIdx n → ℝ}
    (hu : (corrMatrix r u).PosSemidef) :
    (gpStepLaw r (n := n) (d := d) u).map
        (fun w (k : Fin d) ↦ WithLp.toLp 2 (fun s : Fin n ↦ w s k)) =
      Measure.pi fun _ : Fin d ↦ multivariateGaussian 0 (corrMatrix r u) := by
  change (gpStepLaw r (n := n) (d := d) u).map (splitCoordsEquiv n d) = _
  have hm_split : Measurable (splitCoordsEquiv n d) := (splitCoordsEquiv n d).measurable
  have _ : IsProbabilityMeasure ((gpStepLaw r (n := n) (d := d) u).map
      (splitCoordsEquiv n d)) :=
    (Measure.isProbabilityMeasure_map_iff hm_split.aemeasurable).mpr inferInstance
  refine MeasureTheory.charFun_eq_pi_iff.mp fun t ↦ ?_
  have hjoint : (jointCovMatrix r d u).PosSemidef := hu.kronecker Matrix.PosSemidef.one
  let η : EuclideanSpace ℝ (Fin n × Fin d) := WithLp.toLp 2 fun sk ↦ t sk.2 sk.1
  have hm_tot : Measurable ((WithLp.toLp 2 ∘ ⇑(splitCoordsEquiv n d)) ∘ ⇑(gpConfigEquiv n d)) :=
    ((PiLp.continuous_toLp 2 _).measurable.comp hm_split).comp (gpConfigEquiv n d).measurable
  have hquad : η.ofLp ⬝ᵥ (jointCovMatrix r d u) *ᵥ η.ofLp =
      ∑ k : Fin d, (t k).ofLp ⬝ᵥ (corrMatrix r u) *ᵥ (t k).ofLp := by
    simp only [dotProduct, Matrix.mulVec, jointCovMatrix_apply, η, Fintype.sum_prod_type]
    have hrow (a : Fin n) (k : Fin d) : (∑ b : Fin n, ∑ l : Fin d, corrMatrix r u a b *
        (1 : Matrix (Fin d) (Fin d) ℝ) k l * t l b) =
        ∑ b : Fin n, corrMatrix r u a b * t k b :=
      Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.one_apply]
    simp_rw [hrow]; exact Finset.sum_comm
  rw [Measure.map_map (PiLp.continuous_toLp 2 _).measurable hm_split, gpStepLaw_def,
    Measure.map_map ((PiLp.continuous_toLp 2 _).measurable.comp hm_split)
      (gpConfigEquiv n d).measurable, MeasureTheory.charFun_apply,
    integral_map hm_tot.aemeasurable (by fun_prop)]
  have hinner (x : EuclideanSpace ℝ (Fin n × Fin d)) :
      ⟪((WithLp.toLp 2 ∘ ⇑(splitCoordsEquiv n d)) ∘ ⇑(gpConfigEquiv n d)) x, t⟫ = ⟪x, η⟫ := by
    dsimp only [Function.comp_apply, splitCoordsEquiv, splitCoordsHomeomorph]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, η, Fintype.sum_prod_type]
    exact Finset.sum_comm
  simp_rw [hinner]
  rw [← MeasureTheory.charFun_apply, ProbabilityTheory.charFun_multivariateGaussian hjoint,
    inner_zero_right]
  simp_rw [ProbabilityTheory.charFun_multivariateGaussian hu, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, hquad]
  push_cast; rfl

/-! ### 2. Vector GP Prior Bridge (`eq:base_chain_equation`) -/

/-- Evaluating `vectorGPLaw hr d` at any single point `x` gives `stdGaussian (ℝ^d)`. -/
theorem vectorGPLaw_map_eval_single {r : ℝ} (hr : 0 < r) {d : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) :
    (vectorGPLaw hr d).map (fun G ↦ WithLp.toLp 2 fun k ↦ G k x) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [vectorGPLaw_def]
  have hm_eval : Measurable (fun G : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ) ↦ fun k ↦ G k x) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply x).comp (measurable_pi_apply k)
  have hpi := Measure.pi_map_pi
    (μ := fun _ : Fin d ↦ gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) (rbfKernel r)
      (isCovarianceKernel_rbfKernel hr d))
    (f := fun (_ : Fin d) (g : EuclideanSpace ℝ (Fin d) → ℝ) ↦ g x)
    (fun _ ↦ (measurable_pi_apply x).aemeasurable)
  rw [show (fun G : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ) ↦ WithLp.toLp 2 fun k ↦ G k x) =
      (WithLp.toLp 2) ∘ (fun G k ↦ G k x) from rfl,
    ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable hm_eval, hpi]
  have hmarg : (gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) (rbfKernel r)
      (isCovarianceKernel_rbfKernel hr d)).map (fun g ↦ g x) = gaussianReal 0 1 := by
    rw [ProbabilityTheory.map_eval_gaussianProcessLaw, rbfKernel_self, Real.toNNReal_one]; rfl
  simp_rw [hmarg, ProbabilityTheory.map_pi_eq_stdGaussian]

private theorem gaussianProcessLaw_rbf_map_evalFin {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    (gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) (rbfKernel r)
        (isCovarianceKernel_rbfKernel hr d)).map (fun f ↦ WithLp.toLp 2 fun s : Fin n ↦ f (z s)) =
      multivariateGaussian 0 (corrMatrix r (pairwiseSqDist z)) := by
  let μ := gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) (rbfKernel r)
    (isCovarianceKernel_rbfKernel hr d)
  let ψ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun f ↦ WithLp.toLp 2 fun s ↦ f (z s)
  have hψ : Measurable ψ := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (z s))
  have hpsd : (corrMatrix r (pairwiseSqDist z)).PosSemidef := by
    rw [corrMatrix_pairwiseSqDist_eq_gramMatrix]
    exact (isStrictPdKernel_rbfKernel hr d).isPsdKernel.posSemidef_gramMatrix z
  have _ : IsProbabilityMeasure (μ.map ψ) :=
    (Measure.isProbabilityMeasure_map_iff hψ.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [ProbabilityTheory.charFun_multivariateGaussian hpsd ξ, inner_zero_right]
  let X : Fin n → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ := fun s f ↦ ξ.ofLp s • f (z s)
  have hGP_X : IsGaussianProcess X μ :=
    ((isGaussianProcess_eval_gaussianProcessLaw _ _ _).comp_right z).smul (fun s ↦ ξ.ofLp s)
  have hcf_eq : charFun (μ.map ψ) ξ = charFun (μ.map (fun f ↦ ∑ s : Fin n, X s f)) 1 := by
    have hX_meas : Measurable (fun f ↦ ∑ s : Fin n, X s f) :=
      Finset.measurable_sum _ fun s _ ↦ measurable_const.mul (measurable_pi_apply (z s))
    rw [MeasureTheory.charFun_apply, integral_map hψ.aemeasurable (by fun_prop),
      MeasureTheory.charFun_apply, integral_map hX_meas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun f ↦ ?_)
    have hdot : ⟪ψ f, ξ⟫ = ∑ s : Fin n, X s f := by
      simp [ψ, X, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
    simp [hdot, RCLike.inner_apply]
  have hmean : μ[fun f ↦ ⟪(1 : ℝ), ∑ s : Fin n, X s f⟫] = 0 := by
    simp only [RCLike.inner_apply, conj_trivial, mul_one]
    rw [integral_finsetSum _ fun s _ ↦ (hGP_X.hasGaussianLaw_eval s).integrable]
    exact Finset.sum_eq_zero fun s _ ↦ by
      simp [X, μ, smul_eq_mul, integral_const_mul,
        ProbabilityTheory.integral_eval_gaussianProcessLaw]
  have hvar : Var[fun f ↦ ⟪(1 : ℝ), ∑ s : Fin n, X s f⟫; μ] =
      ξ.ofLp ⬝ᵥ (corrMatrix r (pairwiseSqDist z)) *ᵥ ξ.ofLp := by
    rw [show (fun f ↦ ⟪(1 : ℝ), ∑ s : Fin n, X s f⟫) = fun f ↦ ∑ s : Fin n, X s f from
        funext fun f ↦ by simp [RCLike.inner_apply],
      ProbabilityTheory.variance_fun_sum fun s ↦ (hGP_X.hasGaussianLaw_eval s).memLp_two]
    have hcov (s t : Fin n) : cov[X s, X t; μ] =
        ξ.ofLp s * (corrMatrix r (pairwiseSqDist z) s t * ξ.ofLp t) := by
      dsimp only [X, μ]; simp only [smul_eq_mul]
      rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
        ProbabilityTheory.covariance_eval_gaussianProcessLaw,
        corrMatrix_pairwiseSqDist_eq_gramMatrix, RKHS.gramMatrix_apply]
      ring
    simp_rw [hcov]; simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hcf_eq, hGP_X.hasGaussianLaw_fun_sum.charFun_map_eq 1, hmean, hvar]

/-- Finite-point evaluation of `vectorGPLaw hr d` at any `z` (without injectivity) has law
`gpStepLaw r (pairwiseSqDist z)`. -/
theorem vectorGPLaw_map_evalVectorGP {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    (vectorGPLaw hr d).map (fun G ↦ evalVectorGP G z) = gpStepLaw r (pairwiseSqDist z) := by
  have hpsd : (corrMatrix r (pairwiseSqDist z)).PosSemidef := by
    rw [corrMatrix_pairwiseSqDist_eq_gramMatrix]
    exact (isStrictPdKernel_rbfKernel hr d).isPsdKernel.posSemidef_gramMatrix z
  let ψ : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin n) :=
    fun f ↦ WithLp.toLp 2 fun s ↦ f (z s)
  have hψ : Measurable ψ := (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (z s))
  let splitG : (Fin d → (EuclideanSpace ℝ (Fin d) → ℝ)) → (Fin d → EuclideanSpace ℝ (Fin n)) :=
    fun G k ↦ ψ (G k)
  have hm_splitG : Measurable splitG :=
    measurable_pi_iff.mpr fun k ↦ hψ.comp (measurable_pi_apply k)
  have hpi : (vectorGPLaw hr d).map splitG =
      (gpStepLaw r (pairwiseSqDist z)).map (splitCoordsEquiv n d) := by
    change (vectorGPLaw hr d).map splitG =
      (gpStepLaw r (pairwiseSqDist z)).map (fun w k ↦ WithLp.toLp 2 fun s ↦ w s k)
    rw [vectorGPLaw_def, gpStepLaw_map_splitCoords hpsd]
    have hmap := Measure.pi_map_pi
      (μ := fun _ : Fin d ↦ gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin d) → ℝ) (rbfKernel r)
        (isCovarianceKernel_rbfKernel hr d)) (f := fun _ ↦ ψ) (fun _ ↦ hψ.aemeasurable)
    change (Measure.pi _).map splitG = _
    rw [hmap]; dsimp only [ψ]
    simp_rw [gaussianProcessLaw_rbf_map_evalFin hr z]
  have hpush := congrArg (Measure.map (splitCoordsEquiv n d).symm) hpi
  rw [Measure.map_map (splitCoordsEquiv n d).symm.measurable hm_splitG,
    Measure.map_map (splitCoordsEquiv n d).symm.measurable (splitCoordsEquiv n d).measurable,
    show (⇑(splitCoordsEquiv n d).symm ∘ ⇑(splitCoordsEquiv n d)) = id from
      funext fun w ↦ by ext s k; rfl,
    Measure.map_id] at hpush
  exact hpush

/-- Equivalence between `gpPositionKernel r n d z` and evaluating `vectorGPLaw hr d` at `z`. -/
theorem gpPositionKernel_eq_map_vectorGPLaw {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    gpPositionKernel r n d z = (vectorGPLaw hr d).map (fun G ↦ evalVectorGP G z) := by
  rw [gpPositionKernel_apply, vectorGPLaw_map_evalVectorGP hr z]

private lemma measurable_matrixSqrtMul (n d : ℕ) :
    Measurable (fun q : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ ×
        EuclideanSpace ℝ (Fin n × Fin d) ↦
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt q.1) q.2) := by
  fun_prop

private def gpStepMap (r : ℝ) (n d : ℕ) (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (jointCovMatrix r d (pairwiseSqDist z)))

private def gpSimStep (r : ℝ) (n d : ℕ)
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin n × Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  gpConfigEquiv n d (gpStepMap r n d z w)

private lemma measurable_gpSimStep (r : ℝ) (n d : ℕ) :
    Measurable (Function.uncurry (gpSimStep r n d)) := by
  have hm0 : Measurable (fun q : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ ×
      EuclideanSpace ℝ (Fin n × Fin d) ↦
      gpConfigEquiv n d (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt q.1) q.2)) :=
    (gpConfigEquiv n d).measurable.comp (measurable_matrixSqrtMul n d)
  have hm1 : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin n × Fin d) ↦
      (jointCovMatrix r d (pairwiseSqDist p.1), p.2)) :=
    (((continuous_jointCovMatrix r n d).comp (continuous_pairwiseSqDist n d)).measurable.comp
      measurable_fst).prodMk measurable_snd
  have hm2 := hm0.comp hm1
  dsimp only [Function.comp_def] at hm2
  change Measurable fun p : (Fin n → EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin n × Fin d) ↦ gpSimStep r n d p.1 p.2
  exact hm2

/-- Explicit realization of `IsGPCompositionChain r n d ν P Z` on `(ℕ → ξ, P)` via
`randomizedChain` and `CFC.sqrt (jointCovMatrix r d (pairwiseSqDist z))`. -/
theorem exists_isGPCompositionChain_of_vectorGP {r : ℝ} (hr : 0 < r) (n d : ℕ)
    (ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))),
      (∀ i, Measurable (Z i)) ∧ HasLaw (Z 0) ν P ∧ IsGPCompositionChain r n d ν P Z ∧
      (∀ z, gpPositionKernel r n d z = (vectorGPLaw hr d).map (fun G ↦ evalVectorGP G z)) := by
  let ξ := (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin n × Fin d)
  let ρ : Measure ξ := ν.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n × Fin d)))
  let P : Measure (ℕ → ξ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let g : ξ → (Fin n → EuclideanSpace ℝ (Fin d)) := Prod.fst
  let f : (Fin n → EuclideanSpace ℝ (Fin d)) → ξ → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun z u ↦ gpSimStep r n d z u.2
  let Z : ℕ → (ℕ → ξ) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun i ω ↦ TauCeti.Probability.randomizedChain g f ω i
  have hf_meas : Measurable (Function.uncurry f) := by
    have hm_arg : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × ξ ↦ (p.1, p.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    have hm := (measurable_gpSimStep r n d).comp hm_arg
    dsimp only [Function.comp_def, Function.uncurry] at hm
    exact hm
  have hlawU (i : ℕ) : HasLaw (fun ω : ℕ → ξ ↦ ω i) ρ P :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) i).map_eq⟩
  have hindU : iIndepFun (fun i (ω : ℕ → ξ) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (u : ξ) ↦ u) fun _ ↦ measurable_id
  have hg_map : ρ.map g = ν := Measure.fst_prod
  have hf_map (z : Fin n → EuclideanSpace ℝ (Fin d)) :
      ρ.map (f z) = gpPositionKernel r n d z := by
    have hT : Measurable (gpStepMap r n d z) := (gpStepMap r n d z).continuous.measurable
    rw [show f z = (gpConfigEquiv n d ∘ gpStepMap r n d z) ∘ Prod.snd from rfl,
      ← Measure.map_map ((gpConfigEquiv n d).measurable.comp hT) measurable_snd,
      show ρ.map Prod.snd = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n × Fin d)) from
        Measure.snd_prod,
      ← Measure.map_map (gpConfigEquiv n d).measurable hT,
      gpStepMap,
      ← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt,
      ← gpStepLaw_def, gpPositionKernel_apply]
  have hchain : IsGPCompositionChain r n d ν P Z := by
    rw [isGPCompositionChain_iff]
    exact TauCeti.Probability.hasLaw_randomizedChain measurable_fst hf_meas
      (fun i ↦ measurable_pi_apply i) hindU hlawU ν (gpPositionKernel r n d) hg_map hf_map
  have hZ0 : HasLaw (Z 0) ν P := by
    have h0 : HasLaw (g ∘ fun ω : ℕ → ξ ↦ ω 0) ν P :=
      (⟨measurable_fst.aemeasurable, hg_map⟩ : HasLaw g ν ρ).comp (hlawU 0)
    simpa only [Function.comp_def, Z, TauCeti.Probability.randomizedChain_zero] using h0
  exact ⟨ℕ → ξ, inferInstance, P, inferInstance, Z,
    fun i ↦ (measurable_pi_apply i).comp
      (TauCeti.Probability.measurable_randomizedChain measurable_fst hf_meas),
    hZ0, hchain, fun z ↦ gpPositionKernel_eq_map_vectorGPLaw hr z⟩

/-! ### 3. Coordinate Marginals and Chain Reductions along `IsGPCompositionChain` -/

/-- Every coordinate marginal `w ↦ w t` of `gpStepLaw r (pairwiseSqDist z)` is standard Gaussian. -/
theorem gpStepLaw_map_eval {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (z : Fin n → EuclideanSpace ℝ (Fin d)) (t : Fin n) :
    (gpStepLaw r (n := n) (d := d) (pairwiseSqDist z)).map (fun w ↦ w t) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have hm_eval : Measurable (fun G : Fin d → (EuclideanSpace ℝ (Fin d) → ℝ) ↦
      evalVectorGP G z) :=
    measurable_pi_iff.mpr fun s ↦ (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (z s)).comp (measurable_pi_apply k))
  rw [← vectorGPLaw_map_evalVectorGP hr z, Measure.map_map (measurable_pi_apply t) hm_eval]
  exact vectorGPLaw_map_eval_single hr (z t)

/-- At every depth `i ≥ 1` along `IsGPCompositionChain r n d ν P Z`, `Z i · t ~ stdGaussian`. -/
theorem isGPCompositionChain_hasLaw_eval {r : ℝ} (hr : 0 < r) {n d : ℕ}
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))}
    (hZ : IsGPCompositionChain r n d ν P Z) {i : ℕ} (hi : 1 ≤ i) (t : Fin n) :
    HasLaw (fun ω ↦ Z i ω t) (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hstep_law : HasLaw (Z (k + 1))
      ((gpPositionKernel r n d) ∘ₘ
        ((TauCeti.Probability.markovChainLaw ν (gpPositionKernel r n d)).map fun x ↦ x k)) P := by
    have h1 := (hasLaw_map (measurable_pi_apply (k + 1)).aemeasurable).fun_comp
      ((isGPCompositionChain_iff _ _ _ _ _ _).mp hZ)
    rwa [TauCeti.Probability.markovChainLaw_map_eval_succ] at h1
  let μ := (TauCeti.Probability.markovChainLaw ν (gpPositionKernel r n d)).map fun x ↦ x k
  have _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply k).aemeasurable).mpr inferInstance
  have hstep_map : ((gpPositionKernel r n d ∘ₘ μ).map fun w ↦ w t) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [Measure.map_bind (gpPositionKernel r n d).measurable.aemeasurable
      (measurable_pi_apply t).aemeasurable]
    simp_rw [gpPositionKernel_apply, gpStepLaw_map_eval hr _ t, Measure.bind_const, measure_univ,
      one_smul]
  have hcoord := (hasLaw_map (measurable_pi_apply t).aemeasurable).fun_comp hstep_law
  rwa [hstep_map] at hcoord

/-- Reduction of any distinct pair `(s, t)` along `IsGPCompositionChain` to `scalarNonnegKernel`. -/
theorem isGPCompositionChain_map_pair_sqDist {r : ℝ} (hr : 0 < r) {n d : ℕ}
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))}
    (hZ : IsGPCompositionChain r n d ν P Z) {s t : Fin n} (hst : s ≠ t) :
    P.map (fun ω i ↦ (⟨‖Z i ω s - Z i ω t‖ ^ 2, sq_nonneg _⟩ : NonnegReal)) =
      TauCeti.Probability.markovChainLaw
        (ν.map (fun z ↦ (⟨‖z s - z t‖ ^ 2, sq_nonneg _⟩ : NonnegReal)))
        (scalarNonnegKernel r d) := by
  let φ : (Fin n → EuclideanSpace ℝ (Fin d)) → NonnegReal :=
    fun z ↦ ⟨‖z s - z t‖ ^ 2, sq_nonneg _⟩
  have hφ : Measurable φ :=
    ((((continuous_apply s).sub (continuous_apply t)).norm.pow 2).subtype_mk _).measurable
  have hemb : MeasurableEmbedding (Subtype.val : NonnegReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hker (z : Fin n → EuclideanSpace ℝ (Fin d)) :
      (gpPositionKernel r n d z).map φ = scalarNonnegKernel r d (φ z) := by
    have hval : ((gpPositionKernel r n d z).map φ).map Subtype.val =
        (scalarNonnegKernel r d (φ z)).map Subtype.val := by
      rw [Measure.map_map measurable_subtype_coe hφ, gpPositionKernel_apply]
      exact gpStepLaw_pairwiseSqDist_map_norm_sq hr z hst
    rw [← hemb.comap_map ((gpPositionKernel r n d z).map φ), hval, hemb.comap_map]
  have hm_path : Measurable (fun (η : ℕ → (Fin n → EuclideanSpace ℝ (Fin d))) (i : ℕ) ↦
      φ (η i)) := measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)
  rw [show (fun ω i ↦ φ (Z i ω)) = (fun η i ↦ φ (η i)) ∘ (fun ω i ↦ Z i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hm_path.aemeasurable hZ.aemeasurable, hZ.map_eq]
  exact Measure.markovChainLaw_map_comp ν (gpPositionKernel r n d) (scalarNonnegKernel r d) hφ hker

/-- Supercritical synchronization along `IsGPCompositionChain` for `criticalRadius d < r`. -/
theorem isGPCompositionChain_supercritical {r : ℝ} {n d : ℕ} (hd : 1 ≤ d)
    (hrc : criticalRadius d < r)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))}
    (hZ : IsGPCompositionChain r n d ν P Z) {s t : Fin n} (hst : s ≠ t) :
    ∀ᵐ ω ∂P,
      Tendsto (fun i ↦ ‖Z i ω s - Z i ω t‖ ^ 2) atTop (nhds 0) ∧
      Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (‖Z i ω s - Z i ω t‖ ^ 2)))
        atTop ≤ (criticalRate r d : EReal) := by
  have hr : 0 < r := lt_trans (criticalRadius_pos d) hrc
  let S : Set (ℕ → NonnegReal) :=
    {η | Tendsto (fun i ↦ (η i).1) atTop (nhds 0)} ∩
    {η | Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (η i).1)) atTop ≤ (criticalRate r d : EReal)}
  have hS_meas : MeasurableSet S :=
    (MeasureTheory.measurableSet_tendsto_fun
      (fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const).inter
    (measurableSet_le (Measurable.limsup fun i : ℕ ↦ measurable_const.mul
      (ENNReal.measurable_log.comp (ENNReal.measurable_ofReal.comp
        (measurable_subtype_coe.comp (measurable_pi_apply i))))) measurable_const)
  let φ : (Fin n → EuclideanSpace ℝ (Fin d)) → NonnegReal :=
    fun z ↦ ⟨‖z s - z t‖ ^ 2, sq_nonneg _⟩
  have hφ : Measurable φ :=
    ((((continuous_apply s).sub (continuous_apply t)).norm.pow 2).subtype_mk _).measurable
  have hdirac_null (u : NonnegReal) :
      TauCeti.Probability.markovChainLaw (Measure.dirac u) (scalarNonnegKernel r d) Sᶜ = 0 := by
    let v₁ : EuclideanSpace ℝ (Fin d) := Real.sqrt u.1 • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have hv₁_sq : ‖v₁‖ ^ 2 = u.1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg u.1), PiLp.norm_single, norm_one,
        mul_one, Real.sq_sqrt u.2]
    have hae := scalarNonnegChain_supercritical hd hrc v₁
    rw [show (⟨‖v₁‖ ^ 2, sq_nonneg _⟩ : NonnegReal) = u from Subtype.ext hv₁_sq] at hae
    exact ae_iff.mp (hae.mono fun η hη ↦ ⟨hη.1, hη.2.1⟩)
  have hmc_ae : ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (ν.map φ) (scalarNonnegKernel r d)),
      η ∈ S := by
    rw [ae_iff, Measure.markovChainLaw_eq_comp]
    change ((ν.map φ).bind (scalarNonnegKernel r d).markovChainKernel) Sᶜ = 0
    rw [Measure.bind_apply hS_meas.compl (Kernel.aemeasurable _)]
    simp_rw [Kernel.markovChainKernel_apply, hdirac_null, lintegral_zero]
  have hm_Z : AEMeasurable (fun ω i ↦ φ (Z i ω)) P :=
    (measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)).comp_aemeasurable
      hZ.aemeasurable
  rw [← isGPCompositionChain_map_pair_sqDist hr hZ hst] at hmc_ae
  exact ((ae_map_iff hm_Z hS_meas).mp hmc_ae).mono fun ω hω ↦ hω

private lemma measurableSet_injective (n d : ℕ) :
    MeasurableSet {w : Fin n → EuclideanSpace ℝ (Fin d) | Function.Injective w} := by
  rw [show {w : Fin n → EuclideanSpace ℝ (Fin d) | Function.Injective w} =
      ⋂ (s : Fin n) (t : Fin n) (_ : s ≠ t),
        {w : Fin n → EuclideanSpace ℝ (Fin d) | w s = w t}ᶜ from by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff]
    exact ⟨fun h s t hst hw ↦ hst (h hw), fun h s t hw ↦ by_contra fun hst ↦ h s t hst hw⟩]
  exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_eq_fun (measurable_pi_apply s) (measurable_pi_apply t)).compl

/-- Map sending injective `w` to `⟨w, h⟩ : DistinctConfig n d`, falling back to `z₀`. -/
def distinctStepMap {n d : ℕ} (z₀ : DistinctConfig n d)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) : DistinctConfig n d :=
  let _ := Classical.propDecidable
  if h : Function.Injective w then ⟨w, h⟩ else z₀

theorem distinctStepMap_of_injective {n d : ℕ} (z₀ : DistinctConfig n d)
    {w : Fin n → EuclideanSpace ℝ (Fin d)} (hw : Function.Injective w) :
    distinctStepMap z₀ w = ⟨w, hw⟩ := by
  let _ := Classical.propDecidable; dsimp only [distinctStepMap]; split_ifs; rfl

private lemma measurable_distinctStepPair (n d : ℕ) :
    Measurable (fun zw : DistinctConfig n d × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      distinctStepMap zw.1 zw.2) := by
  let _ := Classical.propDecidable
  have hfun : (fun zw : DistinctConfig n d × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        (distinctStepMap zw.1 zw.2).1) =
      fun zw ↦ if Function.Injective zw.2 then zw.2 else zw.1.1 := by
    funext zw; dsimp only [distinctStepMap]; split_ifs <;> rfl
  have hval : Measurable (fun zw : DistinctConfig n d × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      (distinctStepMap zw.1 zw.2).1) := by
    rw [hfun]
    exact Measurable.piecewise ((measurableSet_injective n d).preimage measurable_snd)
      measurable_snd (measurable_subtype_coe.comp measurable_fst)
  exact hval.subtype_mk

private lemma measurable_distinctStepMap (n d : ℕ) (z₀ : DistinctConfig n d) :
    Measurable (distinctStepMap z₀) :=
  (measurable_distinctStepPair n d).comp measurable_prodMk_left

/-- Markov transition kernel on pairwise-distinct configurations `DistinctConfig n d`. -/
def gpDistinctKernel (r : ℝ) (n d : ℕ) :
    Kernel (DistinctConfig n d) (DistinctConfig n d) :=
  Kernel.mk
    (fun z ↦ (gpStepLaw r (pairwiseSqDist z.1)).map (distinctStepMap z))
    (by
      rw [Measure.measurable_measure]; intro s hs
      have hm := measurable_distinctStepPair n d
      let hker : Kernel (DistinctConfig n d) (Fin n → EuclideanSpace ℝ (Fin d)) :=
        Kernel.mk (fun z ↦ gpStepLaw r (n := n) (d := d) (pairwiseSqDist z.1))
          ((measurable_gpStepLaw r n d).comp
            ((measurable_pairwiseSqDist n d).comp measurable_subtype_coe))
      have _ : IsMarkovKernel hker := ⟨fun z ↦ instIsProbabilityMeasure_gpStepLaw r n d _⟩
      let hdet : Kernel (DistinctConfig n d × (Fin n → EuclideanSpace ℝ (Fin d)))
          (DistinctConfig n d) :=
        Kernel.deterministic (fun zw ↦ distinctStepMap zw.1 zw.2) hm
      have hcomp : (fun z ↦ (hdet ∘ₖ (Kernel.id ×ₖ hker)) z s) =
          fun z ↦ ((gpStepLaw r (n := n) (d := d) (pairwiseSqDist z.1)).map
            (distinctStepMap z)) s := funext fun z ↦ by
        rw [Kernel.comp_apply' _ _ z hs, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
          lintegral_map (Kernel.measurable_coe hdet hs) measurable_prodMk_left]
        have heq : (fun w ↦ hdet (z, w) s) = (distinctStepMap z ⁻¹' s).indicator 1 :=
          funext fun w ↦ by dsimp only [hdet]; rw [Kernel.deterministic_apply' hm _ hs]; rfl
        rw [heq, lintegral_indicator_one (hs.preimage (measurable_distinctStepMap n d z)),
          ← Measure.map_apply (measurable_distinctStepMap n d z) hs]; rfl
      exact hcomp ▸ Kernel.measurable_coe (hdet ∘ₖ (Kernel.id ×ₖ hker)) hs)

theorem gpDistinctKernel_apply (r : ℝ) (n d : ℕ) (z : DistinctConfig n d) :
    gpDistinctKernel r n d z = (gpStepLaw r (pairwiseSqDist z.1)).map (distinctStepMap z) :=
  (rfl)

instance instIsMarkovKernel_gpDistinctKernel (r : ℝ) (n d : ℕ) :
    IsMarkovKernel (gpDistinctKernel r n d) := ⟨fun z ↦ by
  rw [gpDistinctKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_distinctStepMap n d z).aemeasurable).mpr inferInstance⟩

theorem gpDistinctKernel_map_val {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (z : DistinctConfig n d) :
    (gpDistinctKernel r n d z).map Subtype.val = gpPositionKernel r n d z.1 := by
  rw [gpDistinctKernel_apply, Measure.map_map measurable_subtype_coe
    (measurable_distinctStepMap n d z), gpPositionKernel_apply]
  trans (gpStepLaw r (n := n) (d := d) (pairwiseSqDist z.1)).map id
  · refine Measure.map_congr ?_
    filter_upwards [gpStepLaw_ae_injective hr hd (toRealizableSqDist z)] with w hw
    simp [distinctStepMap_of_injective z hw]
  · exact Measure.map_id

theorem gpDistinctKernel_map_toRealizableSqDist {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (z : DistinctConfig n d) :
    (gpDistinctKernel r n d z).map toRealizableSqDist =
      jointDistKernel r n d (toRealizableSqDist z) := by
  rw [gpDistinctKernel_apply, jointDistKernel_apply,
    Measure.map_map (measurable_toRealizableSqDist n d) (measurable_distinctStepMap n d z)]
  refine Measure.map_congr ?_
  filter_upwards [gpStepLaw_ae_injective hr hd (toRealizableSqDist z)] with w hw
  simp [distinctStepMap_of_injective z hw, stepDistMap_of_injective _ hw]

private lemma markovChainLaw_distinct_map_val {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ∀ᵐ z ∂ν, Function.Injective z) :
    let νd : Measure (DistinctConfig n d) := ν.comap Subtype.val
    IsFiniteMeasure νd ∧ νd.map Subtype.val = ν ∧
    (TauCeti.Probability.markovChainLaw νd (gpDistinctKernel r n d)).map
        (fun ω i ↦ (ω i).1) =
      TauCeti.Probability.markovChainLaw ν (gpPositionKernel r n d) := by
  have hemb : MeasurableEmbedding
      (Subtype.val : DistinctConfig n d → (Fin n → EuclideanSpace ℝ (Fin d))) :=
    MeasurableEmbedding.subtype_coe (measurableSet_injective n d)
  intro νd
  have hνd_fin : IsFiniteMeasure νd := ⟨by
    dsimp only [νd]
    rw [hemb.comap_apply]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top ν Set.univ)⟩
  have hνd_map : νd.map Subtype.val = ν := by
    dsimp only [νd]
    rw [hemb.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem (by simpa [Subtype.range_coe] using hν)
  refine ⟨hνd_fin, hνd_map, ?_⟩
  rw [Measure.markovChainLaw_map_comp νd (gpDistinctKernel r n d) (gpPositionKernel r n d)
    measurable_subtype_coe (gpDistinctKernel_map_val hr hd), hνd_map]

/-- If `0 < r`, `1 ≤ d`, and `ν` gives full measure to `Function.Injective`, then a.s. every
state `Z i ω` along `IsGPCompositionChain` is pairwise distinct. -/
theorem isGPCompositionChain_ae_injective {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ∀ᵐ z ∂ν, Function.Injective z)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))}
    (hZ : IsGPCompositionChain r n d ν P Z) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, Function.Injective (Z i ω) := by
  let S : Set (ℕ → (Fin n → EuclideanSpace ℝ (Fin d))) :=
    ⋂ i : ℕ, (fun η : ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) ↦ η i) ⁻¹'
      {w : Fin n → EuclideanSpace ℝ (Fin d) | Function.Injective w}
  have hS_meas : MeasurableSet S :=
    MeasurableSet.iInter fun i ↦ (measurableSet_injective n d).preimage (measurable_pi_apply i)
  have ⟨_, _, hmap⟩ := markovChainLaw_distinct_map_val hr hd hν
  have hm_val : Measurable (fun (ω : ℕ → DistinctConfig n d) (i : ℕ) ↦ (ω i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)
  have hmc_ae : ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw ν (gpPositionKernel r n d)), η ∈ S := by
    rw [← hmap]
    exact (ae_map_iff hm_val.aemeasurable hS_meas).mpr
      (Eventually.of_forall fun ω ↦ Set.mem_iInter.mpr fun i ↦ (ω i).2)
  rw [← hZ.map_eq] at hmc_ae
  exact ((ae_map_iff hZ.aemeasurable hS_meas).mp hmc_ae).mono fun ω hω i ↦ Set.mem_iInter.mp hω i

/-- **Joint pairwise-distance reduction along `IsGPCompositionChain`** onto `RealizableSqDist`. -/
theorem isGPCompositionChain_map_realizableSqDist {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    {ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ∀ᵐ z ∂ν, Function.Injective z) (u₀ : RealizableSqDist n d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → (Fin n → EuclideanSpace ℝ (Fin d))}
    (hZ : IsGPCompositionChain r n d ν P Z) :
    P.map (fun ω i ↦ stepDistMap n d u₀ (Z i ω)) =
      TauCeti.Probability.markovChainLaw
        (ν.map (stepDistMap n d u₀)) (jointDistKernel r n d) := by
  have hstep_meas : Measurable (stepDistMap n d u₀) := measurable_stepDistMap n d u₀
  have hm_path : Measurable (fun (η : ℕ → (Fin n → EuclideanSpace ℝ (Fin d))) (i : ℕ) ↦
      stepDistMap n d u₀ (η i)) :=
    measurable_pi_iff.mpr fun i ↦ hstep_meas.comp (measurable_pi_apply i)
  let νd : Measure (DistinctConfig n d) := ν.comap Subtype.val
  have ⟨_, hνd_map_val, hmap⟩ := markovChainLaw_distinct_map_val hr hd hν
  have hm_val : Measurable (fun (ω : ℕ → DistinctConfig n d) (i : ℕ) ↦ (ω i).1) :=
    measurable_pi_iff.mpr fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)
  have hν_eq : νd.map toRealizableSqDist = ν.map (stepDistMap n d u₀) := by
    rw [show toRealizableSqDist = stepDistMap n d u₀ ∘
          (Subtype.val : DistinctConfig n d → (Fin n → EuclideanSpace ℝ (Fin d))) from
        funext fun z ↦ (stepDistMap_of_injective u₀ z.2).symm,
      ← Measure.map_map hstep_meas measurable_subtype_coe, hνd_map_val]
  have hcomp_path : (fun (η : ℕ → (Fin n → EuclideanSpace ℝ (Fin d))) (i : ℕ) ↦
        stepDistMap n d u₀ (η i)) ∘ (fun (ω : ℕ → DistinctConfig n d) (i : ℕ) ↦ (ω i).1) =
      fun ω i ↦ toRealizableSqDist (ω i) :=
    funext fun ω ↦ funext fun i ↦ stepDistMap_of_injective u₀ (ω i).2
  rw [show (fun ω i ↦ stepDistMap n d u₀ (Z i ω)) =
        (fun η i ↦ stepDistMap n d u₀ (η i)) ∘ (fun ω i ↦ Z i ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hm_path.aemeasurable hZ.aemeasurable, hZ.map_eq, ← hmap,
    Measure.map_map hm_path hm_val, hcomp_path,
    Measure.markovChainLaw_map_comp νd (gpDistinctKernel r n d) (jointDistKernel r n d)
      (measurable_toRealizableSqDist n d) (gpDistinctKernel_map_toRealizableSqDist hr hd), hν_eq]

/-! ### 4. Signed 1D Chain (`prop:sync_v_convergence`, `eq:kernel_corr_converegnce`) -/

private lemma measurable_signedScalarStep (r : ℝ) :
    Measurable (fun vg : ℝ × ℝ ↦ Real.sqrt (2 * (1 - rbfCorrelation r vg.1)) * vg.2) := by
  have hrbf : Continuous (fun t : ℝ ↦ rbfCorrelation r t) := by
    simp only [rbfCorrelation_def]; fun_prop
  exact ((Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub
    (hrbf.comp continuous_fst)))).mul continuous_snd).measurable

/-- One-dimensional signed Markov kernel `v_{i+1} = √(2 * (1 - φ(v_i))) * g_i`. -/
def signedScalarKernel (r : ℝ) : Kernel ℝ ℝ :=
  Kernel.mk
    (fun v ↦ (ProbabilityTheory.gaussianReal 0 1).map
      (fun g : ℝ ↦ Real.sqrt (2 * (1 - rbfCorrelation r v)) * g))
    (by
      rw [Measure.measurable_measure]; intro s hs
      have hm := measurable_signedScalarStep r
      have heq : (fun v : ℝ ↦ ((ProbabilityTheory.gaussianReal 0 1).map
            (fun g : ℝ ↦ Real.sqrt (2 * (1 - rbfCorrelation r v)) * g)) s) =
          fun v : ℝ ↦ (ProbabilityTheory.gaussianReal 0 1) (Prod.mk v ⁻¹'
            ((fun vg : ℝ × ℝ ↦ Real.sqrt (2 * (1 - rbfCorrelation r vg.1)) * vg.2) ⁻¹' s)) :=
        funext fun v ↦ Measure.map_apply (hm.comp measurable_prodMk_left) hs
      exact heq ▸ measurable_measure_prodMk_left (ν := ProbabilityTheory.gaussianReal 0 1)
        (hs.preimage hm))

theorem signedScalarKernel_apply (r v : ℝ) :
    signedScalarKernel r v =
      (ProbabilityTheory.gaussianReal 0 1).map
        (fun g : ℝ ↦ Real.sqrt (2 * (1 - rbfCorrelation r v)) * g) :=
  (rfl)

instance instIsMarkovKernel_signedScalarKernel (r : ℝ) :
    IsMarkovKernel (signedScalarKernel r) := ⟨fun v ↦ by
  rw [signedScalarKernel_apply]
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_signedScalarStep r).comp measurable_prodMk_left).aemeasurable).mpr inferInstance⟩

/-- Pushing forward `signedScalarKernel r v` along `x ↦ x ^ 2` gives `scalarNonnegKernel r 1`. -/
theorem signedScalarKernel_map_sq {r : ℝ} (hr : 0 < r) (v : ℝ) :
    (signedScalarKernel r v).map (fun x : ℝ ↦ (⟨x ^ 2, sq_nonneg x⟩ : NonnegReal)) =
      scalarNonnegKernel r 1 ⟨v ^ 2, sq_nonneg v⟩ := by
  have hemb : MeasurableEmbedding (Subtype.val : NonnegReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hm_sq : Measurable (fun x : ℝ ↦ (⟨x ^ 2, sq_nonneg x⟩ : NonnegReal)) :=
    ((continuous_pow 2).subtype_mk _).measurable
  have hval : ((signedScalarKernel r v).map
      (fun x : ℝ ↦ (⟨x ^ 2, sq_nonneg x⟩ : NonnegReal))).map Subtype.val =
      (scalarNonnegKernel r 1 ⟨v ^ 2, sq_nonneg v⟩).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe hm_sq,
      show Subtype.val ∘ (fun x : ℝ ↦ (⟨x ^ 2, sq_nonneg x⟩ : NonnegReal)) =
        fun x : ℝ ↦ x ^ 2 from rfl,
      signedScalarKernel_apply,
      Measure.map_map (continuous_pow 2).measurable (measurable_const_mul _)]
    exact gaussianReal_map_step_sq_eq_scalarNonnegKernel hr v
  rw [← hemb.comap_map ((signedScalarKernel r v).map _), hval, hemb.comap_map]

/-- Path-law reduction of the signed 1D chain to `scalarNonnegKernel r 1`. -/
theorem markovChainLaw_signedScalarKernel_map_sq {r : ℝ} (hr : 0 < r) (v₁ : ℝ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac v₁) (signedScalarKernel r)).map
        (fun ω i ↦ (⟨(ω i) ^ 2, sq_nonneg (ω i)⟩ : NonnegReal)) =
      TauCeti.Probability.markovChainLaw
        (Measure.dirac ⟨v₁ ^ 2, sq_nonneg v₁⟩) (scalarNonnegKernel r 1) := by
  have hm_sq : Measurable (fun x : ℝ ↦ (⟨x ^ 2, sq_nonneg x⟩ : NonnegReal)) :=
    ((continuous_pow 2).subtype_mk _).measurable
  rw [Measure.markovChainLaw_map_comp (Measure.dirac v₁) (signedScalarKernel r)
    (scalarNonnegKernel r 1) hm_sq (signedScalarKernel_map_sq hr), Measure.map_dirac' hm_sq]

private lemma measurable_sqPath :
    Measurable (fun (ω : ℕ → ℝ) (i : ℕ) ↦ (⟨ω i ^ 2, sq_nonneg _⟩ : NonnegReal)) :=
  measurable_pi_iff.mpr fun i ↦
    (((continuous_pow 2).subtype_mk _).measurable).comp (measurable_pi_apply i)

/-- **One-dimensional supercritical dichotomy (`prop:sync_v_convergence` (i))**. -/
theorem signedScalarChain_supercritical {r : ℝ} (hrc : criticalRadiusOne < r) (v₁ : ℝ) :
    (∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac v₁) (signedScalarKernel r)),
      Tendsto ω atTop (nhds 0) ∧
      Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (ω i ^ 2))) atTop ≤ (criticalRate r 1 : EReal) ∧
      (v₁ ≠ 0 →
        Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (ω i ^ 2)) atTop ≤
          criticalRate r 1)) ∧
    criticalRate r 1 < 0 := by
  have hr : 0 < r := lt_trans criticalRadiusOne_pos hrc
  refine ⟨?_, (criticalRate_lt_zero_iff hr 1).mpr (by rwa [criticalRadius_one_eq])⟩
  let w₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ v₁
  have hw₁_sq : ‖w₁‖ ^ 2 = v₁ ^ 2 := by simp [w₁, EuclideanSpace.real_norm_sq_eq]
  have hw₁_ne : w₁ ≠ 0 ↔ v₁ ≠ 0 :=
    ⟨fun h hv ↦ h (by ext; simp [w₁, hv]),
     fun h hw ↦ h (by simpa [w₁] using congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hw)⟩
  let S : Set (ℕ → NonnegReal) :=
    {η | Tendsto (fun i ↦ (η i).1) atTop (nhds 0)} ∩
    ({η | Filter.limsup (fun i : ℕ ↦ (((i : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (η i).1)) atTop ≤ (criticalRate r 1 : EReal)} ∩
     {η | v₁ ≠ 0 →
        Filter.limsup (fun i : ℕ ↦ (1 / (i : ℝ)) * Real.log (η i).1) atTop ≤ criticalRate r 1})
  have hS_meas : MeasurableSet S :=
    (MeasureTheory.measurableSet_tendsto_fun
      (fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const).inter
    ((measurableSet_le (Measurable.limsup fun i : ℕ ↦ measurable_const.mul
      (ENNReal.measurable_log.comp (ENNReal.measurable_ofReal.comp
        (measurable_subtype_coe.comp (measurable_pi_apply i))))) measurable_const).inter
      (by by_cases hv : v₁ = 0
          · simp [hv]
          · simp only [hv, ne_eq, not_false_eq_true, forall_true_left]
            exact measurableSet_le (Measurable.limsup fun i : ℕ ↦ measurable_const.mul
              (Real.measurable_log.comp (measurable_subtype_coe.comp (measurable_pi_apply i))))
              measurable_const))
  have hmc : ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw
      (Measure.dirac ⟨v₁ ^ 2, sq_nonneg v₁⟩) (scalarNonnegKernel r 1)), η ∈ S := by
    have hae := scalarNonnegChain_supercritical_one hrc w₁
    rw [show (⟨‖w₁‖ ^ 2, sq_nonneg _⟩ : NonnegReal) = ⟨v₁ ^ 2, sq_nonneg v₁⟩ from
      Subtype.ext hw₁_sq] at hae
    exact hae.mono fun η hη ↦ ⟨hη.1, hη.2.1, fun hv ↦ hη.2.2 (hw₁_ne.mpr hv)⟩
  rw [← markovChainLaw_signedScalarKernel_map_sq hr v₁] at hmc
  filter_upwards [(ae_map_iff measurable_sqPath.aemeasurable hS_meas).mp hmc] with ω hω
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_, hω.2.1, hω.2.2⟩
  simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp hω.1

/-- **One-dimensional subcritical dichotomy (`prop:sync_v_convergence` (ii))**. -/
theorem signedScalarChain_subcritical {r : ℝ} (hr0 : 0 < r) (hr1 : r < criticalRadiusOne)
    {v₁ : ℝ} (hv₁ : v₁ ≠ 0) :
    (∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac v₁) (signedScalarKernel r)),
      ¬ Tendsto ω atTop (nhds 0)) ∧
    IsProbabilityMeasure (stationaryScalarLaw r 1) ∧
    (scalarChainKernel r 1).Invariant (stationaryScalarLaw r 1) ∧
    (∀ ν : Measure PosReal, IsProbabilityMeasure ν → (scalarChainKernel r 1).Invariant ν →
      ν = stationaryScalarLaw r 1) ∧
    0 < stationaryScalarLaw r 1
      (Ioi (⟨Real.exp (subcritLeftThreshold r 1), Real.exp_pos _⟩ : PosReal)) ∧
    Tendsto (fun i : ℕ ↦ MeasureTheory.tvDist
      ((TauCeti.Probability.markovChainLaw (Measure.dirac v₁) (signedScalarKernel r)).map
        (fun ω ↦ (⟨ω i ^ 2, sq_nonneg _⟩ : NonnegReal)))
      ((stationaryScalarLaw r 1).map posToNonneg)) atTop (nhds 0) ∧
    Tendsto (fun i : ℕ ↦ MeasureTheory.tvDist
      (((scalarChainKernel r 1) ^ i) ⟨v₁ ^ 2, sq_pos_of_ne_zero hv₁⟩)
      (stationaryScalarLaw r 1)) atTop (nhds 0) := by
  let _ := isMarkovKernel_scalarChainKernel le_rfl r
  let w₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ v₁
  have hw₁ : w₁ ≠ 0 := fun h ↦
    hv₁ (by simpa [w₁] using congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h)
  have hsub := scalarChain_subcritical_one hr0 hr1 hw₁
  let u₁ : PosReal := ⟨v₁ ^ 2, sq_pos_of_ne_zero hv₁⟩
  have hu₁ : (⟨‖w₁‖ ^ 2, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw₁)⟩ : PosReal) = u₁ :=
    Subtype.ext (by simp [w₁, EuclideanSpace.real_norm_sq_eq, u₁])
  have hm_pos : Measurable (fun (η : ℕ → PosReal) (i : ℕ) ↦ posToNonneg (η i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_posToNonneg.comp (measurable_pi_apply i)
  have hnot_tend : ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw (Measure.dirac v₁)
      (signedScalarKernel r)), ¬ Tendsto ω atTop (nhds 0) := by
    let S : Set (ℕ → NonnegReal) := {ξ | ¬ Tendsto (fun i ↦ (ξ i).1) atTop (nhds 0)}
    have hS_meas : MeasurableSet S := (MeasureTheory.measurableSet_tendsto_fun
      (fun i ↦ measurable_subtype_coe.comp (measurable_pi_apply i)) measurable_const).compl
    have hae_pos : ∀ᵐ η ∂(TauCeti.Probability.markovChainLaw (Measure.dirac u₁)
        (scalarChainKernel r 1)), ¬ Tendsto (fun i ↦ (η i).1) atTop (nhds 0) := by
      simpa only [hu₁] using hsub.1
    have hae_nonneg : ∀ᵐ ξ ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (posToNonneg u₁))
        (scalarNonnegKernel r 1)), ξ ∈ S := by
      rw [← markovChainLaw_scalarChainKernel_map_posToNonneg hr0 le_rfl u₁]
      exact (ae_map_iff hm_pos.aemeasurable hS_meas).mpr hae_pos
    rw [show posToNonneg u₁ = (⟨v₁ ^ 2, sq_nonneg v₁⟩ : NonnegReal) from rfl,
      ← markovChainLaw_signedScalarKernel_map_sq hr0 v₁] at hae_nonneg
    filter_upwards [(ae_map_iff measurable_sqPath.aemeasurable hS_meas).mp hae_nonneg]
      with ω hω htend
    exact hω (by simpa only [Function.comp_def, zero_pow two_ne_zero] using
      (continuous_pow 2).continuousAt.tendsto.comp htend)
  have htv_pos : Tendsto (fun i : ℕ ↦ MeasureTheory.tvDist
      (((scalarChainKernel r 1) ^ i) u₁) (stationaryScalarLaw r 1)) atTop (nhds 0) := by
    simpa [hu₁] using hsub.2.2.2.2.1 u₁
  have htv_sq : Tendsto (fun i : ℕ ↦ MeasureTheory.tvDist
      ((TauCeti.Probability.markovChainLaw (Measure.dirac v₁) (signedScalarKernel r)).map
        (fun ω ↦ (⟨ω i ^ 2, sq_nonneg _⟩ : NonnegReal)))
      ((stationaryScalarLaw r 1).map posToNonneg)) atTop (nhds 0) := by
    have hmap_eq (i : ℕ) :
        (TauCeti.Probability.markovChainLaw (Measure.dirac v₁) (signedScalarKernel r)).map
          (fun ω ↦ (⟨ω i ^ 2, sq_nonneg _⟩ : NonnegReal)) =
        (((scalarChainKernel r 1) ^ i) u₁).map posToNonneg := by
      rw [show (fun ω : ℕ → ℝ ↦ (⟨ω i ^ 2, sq_nonneg _⟩ : NonnegReal)) =
          (fun ξ : ℕ → NonnegReal ↦ ξ i) ∘ (fun ω j ↦ ⟨ω j ^ 2, sq_nonneg _⟩) from rfl,
        ← Measure.map_map (measurable_pi_apply i) measurable_sqPath,
        markovChainLaw_signedScalarKernel_map_sq hr0 v₁,
        show (⟨v₁ ^ 2, sq_nonneg v₁⟩ : NonnegReal) = posToNonneg u₁ from rfl,
        ← markovChainLaw_scalarChainKernel_map_posToNonneg hr0 le_rfl u₁,
        Measure.map_map (measurable_pi_apply i) hm_pos,
        show (fun ξ : ℕ → NonnegReal ↦ ξ i) ∘ (fun η : ℕ → PosReal ↦ fun j ↦ posToNonneg (η j)) =
          posToNonneg ∘ (fun η ↦ η i) from rfl,
        ← Measure.map_map measurable_posToNonneg (measurable_pi_apply i),
        Measure.markovChainLaw_map_eval,
        Measure.dirac_bind ((scalarChainKernel r 1) ^ i).measurable]
    simp_rw [hmap_eq]
    exact squeeze_zero (fun _ ↦ MeasureTheory.tvDist_nonneg)
      (fun i ↦ MeasureTheory.tvDist_map_le measurable_posToNonneg _ _) htv_pos
  exact ⟨hnot_tend, hsub.2.1, hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.2.2, htv_sq, htv_pos⟩

end Papers.arxiv_2606_08218
