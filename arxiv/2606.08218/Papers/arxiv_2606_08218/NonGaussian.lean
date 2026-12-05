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

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2606_08218.ScalarChain

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Papers.arxiv_2606_08218.StationaryMoments
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Marginals and Non-Gaussianity of the Subcritical Stationary Position Law

This module formalizes Theorem `prop:sync_not_gaussian` of Mark Kozdoba and Shie Mannor, *How Deep
Are Deep GPs, Really? A Sharp Threshold and a Non-Gaussian Limit for Compositional GPs*
(`arXiv:2606.08218v1`): in the subcritical regime `0 < r < criticalRadius d` (`1 ≤ d`), every
coordinate marginal of the GP step law and of any `RealizableSqDist` mixture `π_Z` is
`𝒩(0, I_d)`, whereas no pair `(w s, w t)` (`s ≠ t`) — and hence for `2 ≤ n` the joint law `π_Z`
itself — is Gaussian whenever `π_u`'s pairwise marginal equals `stationaryScalarLaw r d`.

## Main declarations

* `gpStepLaw_map_eval_eq_stdGaussian`, `gpStepLaw_realizable_map_eval`,
  `gpPositionKernel_pow_succ_map_eval`, `mixture_map_eval_eq_stdGaussian`: every coordinate
  projection `w ↦ w t` has law `stdGaussian (EuclideanSpace ℝ (Fin d))`.
* `gpStepLaw_map_sub_eq_scaled_stdGaussian`, `mixture_map_sub_isometry_invariant`: one-step
  differences `w s - w t` (`s ≠ t`) are scaled isotropic Gaussians and their `RealizableSqDist`
  mixtures are `O(d)`-invariant.
* `isGaussian_of_isometry_invariant`: any `O(d)`-invariant Gaussian measure on `ℝ^d` (`1 ≤ d`) is
  centred isotropic Gaussian `𝒩(0, σ² I_d)` (`0 ≤ σ²`).
* `not_invariant_scaled_chiSquaredPosMeasure`: no scaled `e^ζ χ²_d` measure is invariant under
  `scalarChainKernel r d`.
* `not_isGaussian_pair_of_marginal_stationaryScalarLaw`: pairwise and joint non-Gaussianity when
  the `(s, t)`-marginal of `π_u` equals `stationaryScalarLaw r d` (`prop:sync_not_gaussian`).

## Source correspondence

* `main.tex`:
  - Section 4: `prop:sync_not_gaussian` (L290–304).
  - Section 7: Proof of `prop:sync_not_gaussian` (L663–699).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_08218

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Kronecker RealInnerProductSpace Topology

/-! ### 1. Coordinate Marginals Are Standard Gaussian (`𝒩(0, I_d)`) -/

private def evalCoordCLM (n d : ℕ) (t : Fin n) :
    EuclideanSpace ℝ (Fin n × Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap :=
    { toFun := fun x ↦ gpConfigEquiv n d x t
      map_add' := fun x y ↦ by ext k; rfl
      map_smul' := fun c x ↦ by ext k; rfl }
  cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
    PiLp.continuous_apply 2 _ (t, k))

/-- Every coordinate marginal `w ↦ w t` of `gpStepLaw r u` is standard Gaussian `𝒩(0, I_d)`
whenever `jointCovMatrix r d u` is positive semidefinite. -/
theorem gpStepLaw_map_eval_eq_stdGaussian {r : ℝ} {n d : ℕ} {u : PairIdx n → ℝ}
    (hu : (jointCovMatrix r d u).PosSemidef) (t : Fin n) :
    (gpStepLaw r (n := n) (d := d) u).map (fun w ↦ w t) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  have _ : IsProbabilityMeasure
      ((multivariateGaussian 0 (jointCovMatrix r d u)).map (evalCoordCLM n d t)) :=
    (Measure.isProbabilityMeasure_map_iff
      (evalCoordCLM n d t).continuous.measurable.aemeasurable).mpr inferInstance
  have hmap_eq : (gpStepLaw r (n := n) (d := d) u).map (fun w ↦ w t) =
      (multivariateGaussian 0 (jointCovMatrix r d u)).map (evalCoordCLM n d t) := by
    rw [gpStepLaw_def, Measure.map_map (measurable_pi_apply t) (gpConfigEquiv n d).measurable]
    rfl
  rw [hmap_eq]
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [MeasureTheory.charFun_apply, ProbabilityTheory.charFun_stdGaussian]
  let η : EuclideanSpace ℝ (Fin n × Fin d) :=
    WithLp.toLp 2 fun sk ↦ if sk.1 = t then ξ sk.2 else 0
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n × Fin d),
      ⟪evalCoordCLM n d t x, ξ⟫ = ⟪x, η⟫ := fun x ↦ by
    have happ : ∀ k : Fin d, evalCoordCLM n d t x k = x (t, k) := fun _ ↦ rfl
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, happ, η, Fintype.sum_prod_type]
    have hsum : ∀ k : Fin d, (∑ a : Fin n,
        (if a = t then ξ.ofLp k else 0) * x.ofLp (a, k)) = ξ.ofLp k * x.ofLp (t, k) := fun k ↦ by
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp_rw [hsum]
  have hint : ∫ y : EuclideanSpace ℝ (Fin d), Complex.exp (⟪y, ξ⟫ * Complex.I)
        ∂((multivariateGaussian 0 (jointCovMatrix r d u)).map (evalCoordCLM n d t)) =
      charFun (multivariateGaussian 0 (jointCovMatrix r d u)) η := by
    rw [integral_map (evalCoordCLM n d t).continuous.measurable.aemeasurable
      (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
        Complex.exp (⟪y, ξ⟫ * Complex.I)).aestronglyMeasurable, MeasureTheory.charFun_apply]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [hinner x])
  rw [hint, ProbabilityTheory.charFun_multivariateGaussian hu η]
  have hquad : η.ofLp ⬝ᵥ (jointCovMatrix r d u) *ᵥ η.ofLp = ‖ξ‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, jointCovMatrix_apply, η, Fintype.sum_prod_type]
    have hrow : ∀ (a : Fin n) (k : Fin d),
        (∑ b : Fin n, ∑ l : Fin d, corrMatrix r u a b * (1 : Matrix (Fin d) (Fin d) ℝ) k l *
          (if b = t then ξ.ofLp l else 0)) = corrMatrix r u a t * ξ.ofLp k := fun a k ↦ by
      simp_rw [show ∀ b : Fin n, (∑ l : Fin d,
          corrMatrix r u a b * (1 : Matrix (Fin d) (Fin d) ℝ) k l *
            (if b = t then ξ.ofLp l else 0)) =
          corrMatrix r u a b * (if b = t then ξ.ofLp k else 0) from fun b ↦ by
        simp [Matrix.one_apply]]
      simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hrow]
    have houter : ∀ k : Fin d, (∑ a : Fin n,
        (if a = t then ξ.ofLp k else 0) * (corrMatrix r u a t * ξ.ofLp k)) =
        (ξ.ofLp k) ^ 2 := fun k ↦ by
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        corrMatrix_diag, one_mul, sq]
    rw [Finset.sum_comm]
    simp_rw [houter, ← EuclideanSpace.real_norm_sq_eq]
  rw [inner_zero_right, hquad]
  push_cast
  ring_nf

/-- Coordinate marginals of `gpStepLaw r u.1` are standard Gaussian `𝒩(0, I_d)` for every
realizable squared-distance vector `u : RealizableSqDist n d` (`0 < r`). -/
theorem gpStepLaw_realizable_map_eval {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (u : RealizableSqDist n d) (t : Fin n) :
    (gpStepLaw r (n := n) (d := d) u.1).map (fun w ↦ w t) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  gpStepLaw_map_eval_eq_stdGaussian (posSemidef_jointCovMatrix_of_realizable hr u) t

/-- At any depth `i ≥ 1` and from any initial probability law `ν` on `(ℝ^d)^n`, every coordinate
marginal of `(gpPositionKernel r n d ^ i) ∘ₘ ν` is standard Gaussian `𝒩(0, I_d)`. -/
theorem gpPositionKernel_pow_succ_map_eval {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (ν : Measure (Fin n → EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    {i : ℕ} (hi : 1 ≤ i) (t : Fin n) :
    (((gpPositionKernel r n d ^ i) ∘ₘ ν)).map (fun w ↦ w t) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [show k.succ = 1 + k from Nat.add_comm k 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
  set μ : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    ((gpPositionKernel r n d ^ k : Kernel _ _) ∘ₘ ν)
  have _ : IsProbabilityMeasure μ := inferInstance
  change (μ.bind (gpPositionKernel r n d)).map (fun w ↦ w t) = _
  rw [Measure.map_bind (gpPositionKernel r n d).measurable.aemeasurable
    (measurable_pi_apply t).aemeasurable]
  have hstep : ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
      (gpPositionKernel r n d z).map (fun w ↦ w t) =
        ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := fun z ↦ by
    rw [gpPositionKernel_apply]
    have hcov : (jointCovMatrix r d (pairwiseSqDist z)).PosSemidef := by
      rw [jointCovMatrix_def, corrMatrix_pairwiseSqDist_eq_gramMatrix]
      exact ((isStrictPdKernel_rbfKernel hr d).isPsdKernel.posSemidef_gramMatrix z).kronecker
        Matrix.PosSemidef.one
    exact gpStepLaw_map_eval_eq_stdGaussian hcov t
  simp_rw [hstep, Measure.bind_const, measure_univ, one_smul]

/-- For any probability measure `π_u` on `RealizableSqDist n d` (`0 < r`), every coordinate
marginal of the mixture `π_u.bind (fun u ↦ gpStepLaw r u.1)` is `𝒩(0, I_d)`. -/
theorem mixture_map_eval_eq_stdGaussian {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (π_u : Measure (RealizableSqDist n d)) [IsProbabilityMeasure π_u] (t : Fin n) :
    (π_u.bind (fun u ↦ gpStepLaw r (n := n) (d := d) u.1)).map (fun w ↦ w t) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [Measure.map_bind
    (show Measurable (fun u : RealizableSqDist n d ↦ gpStepLaw r (n := n) (d := d) u.1) from
      (measurable_gpStepLaw r n d).comp measurable_subtype_coe).aemeasurable
    (measurable_pi_apply t).aemeasurable]
  simp_rw [gpStepLaw_realizable_map_eval hr _ t, Measure.bind_const, measure_univ, one_smul]

/-! ### 2. Difference Isotropy (`O(d)`-Invariance) Under `gpStepLaw` and Mixtures -/

/-- For `0 < r`, `u : RealizableSqDist n d`, and `p : PairIdx n`, the one-step difference
`w p.1.1 - w p.1.2` under `gpStepLaw r u.1` has law `𝒩(0, F(u_p) I_d)`. -/
theorem gpStepLaw_map_sub_eq_scaled_stdGaussian {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (u : RealizableSqDist n d) (p : PairIdx n) :
    (gpStepLaw r (n := n) (d := d) u.1).map (fun w ↦ w p.1.1 - w p.1.2) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun x ↦ Real.sqrt (rbfStepVariance r (u.1 p)) • x) := by
  obtain ⟨z, hz⟩ := u.2
  dsimp only at hz
  have hpi := gpStepLaw_map_sub_eq_pi hr z.1 p.2.ne
  have hsq : ‖z.1 p.1.1 - z.1 p.1.2‖ ^ 2 = u.1 p := by rw [← hz, pairwiseSqDist_apply]
  conv_lhs => rw [← hz]
  let v : ℝ≥0 :=
    ⟨rbfStepVariance r (u.1 p), rbfStepVariance_nonneg hr (realizableSqDist_pos u p).le⟩
  have hpi' : (gpStepLaw r (n := n) (d := d) (pairwiseSqDist z.1)).map
      (fun w ↦ w p.1.1 - w p.1.2) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2) := by
    simpa only [v, hsq] using hpi
  rw [hpi']
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin d ↦ gaussianReal 0 v) := inferInstance
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2)) :=
    (Measure.isProbabilityMeasure_map_iff
      (PiLp.continuous_toLp 2 _).measurable.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun x ↦ Real.sqrt (v : ℝ) • x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  have hlhs : charFun ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2)) ξ =
      Complex.exp (-((v : ℂ) * ∑ k : Fin d, (ξ.ofLp k : ℂ) ^ 2) / 2) := by
    have h1 : charFun ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 v).map (WithLp.toLp 2)) ξ =
        ∏ k : Fin d, charFun (gaussianReal 0 v) (ξ.ofLp k) := by
      simpa using MeasureTheory.charFun_pi (μ := fun _ : Fin d ↦ gaussianReal 0 v) ξ
    rw [h1]
    simp_rw [show ∀ k : Fin d, charFun (gaussianReal 0 v) (ξ.ofLp k) =
        Complex.exp (-((v : ℂ) * (ξ.ofLp k : ℂ) ^ 2 / 2)) from fun k ↦ by
      rw [ProbabilityTheory.charFun_gaussianReal]; congr 1; push_cast; ring, ← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  have hnorm : ‖Real.sqrt (rbfStepVariance r (u.1 p)) • ξ‖ ^ 2 =
      (v : ℝ) * ∑ k : Fin d, (ξ.ofLp k) ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (rbfStepVariance_nonneg hr (realizableSqDist_pos u p).le),
      EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hlhs, MeasureTheory.charFun_map_smul, ProbabilityTheory.charFun_stdGaussian,
    ← Complex.ofReal_pow, hnorm]
  congr 1
  push_cast
  ring

private lemma scaled_stdGaussian_map_isometry {d : ℕ} (c : ℝ)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ c • x)).map U =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ c • x) := by
  rw [Measure.map_map U.continuous.measurable (by fun_prop)]
  have hcomm : (⇑U ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) =
      (fun x : EuclideanSpace ℝ (Fin d) ↦ c • x) ∘ ⇑U := funext fun x ↦ U.map_smul c x
  rw [hcomm, ← Measure.map_map (by fun_prop) U.continuous.measurable,
    ProbabilityTheory.stdGaussian_map U]

private lemma gpStepLaw_map_sub_isometry_invariant {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (u : RealizableSqDist n d) {s t : Fin n} (hst : s ≠ t)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ((gpStepLaw r (n := n) (d := d) u.1).map (fun w ↦ w s - w t)).map U =
      (gpStepLaw r (n := n) (d := d) u.1).map (fun w ↦ w s - w t) := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [gpStepLaw_map_sub_eq_scaled_stdGaussian hr u ⟨(s, t), hlt⟩]
    exact scaled_stdGaussian_map_isometry _ U
  · exact absurd rfl hst
  · have hneg : (fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ w s - w t) =
        (LinearIsometryEquiv.neg ℝ) ∘ (fun w ↦ w t - w s) := by
      funext w
      simp [neg_sub]
    rw [hneg, ← Measure.map_map (g := ⇑(LinearIsometryEquiv.neg ℝ))
        (f := fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ w t - w s)
        (LinearIsometryEquiv.neg ℝ).continuous.measurable
        ((measurable_pi_apply t).sub (measurable_pi_apply s)),
      gpStepLaw_map_sub_eq_scaled_stdGaussian hr u ⟨(t, s), hgt⟩,
      scaled_stdGaussian_map_isometry _ (LinearIsometryEquiv.neg ℝ)]
    exact scaled_stdGaussian_map_isometry _ U

/-- For any measure `π_u` on `RealizableSqDist n d` and distinct `s ≠ t`, the difference
marginal `(π_u.bind (fun u ↦ gpStepLaw r u.1)).map (fun w ↦ w s - w t)` is `O(d)`-invariant. -/
theorem mixture_map_sub_isometry_invariant {r : ℝ} (hr : 0 < r) {n d : ℕ}
    (π_u : Measure (RealizableSqDist n d)) {s t : Fin n} (hst : s ≠ t)
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    ((π_u.bind (fun u ↦ gpStepLaw r (n := n) (d := d) u.1)).map (fun w ↦ w s - w t)).map U =
      (π_u.bind (fun u ↦ gpStepLaw r (n := n) (d := d) u.1)).map (fun w ↦ w s - w t) := by
  have hm_gp : AEMeasurable (fun u : RealizableSqDist n d ↦
      gpStepLaw r (n := n) (d := d) u.1) π_u :=
    ((measurable_gpStepLaw r n d).comp measurable_subtype_coe).aemeasurable
  have hm_sub : Measurable (fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ w s - w t) :=
    (measurable_pi_apply s).sub (measurable_pi_apply t)
  rw [Measure.map_map (g := ⇑U) (f := fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ w s - w t)
      U.continuous.measurable hm_sub,
    Measure.map_bind hm_gp (U.continuous.measurable.comp hm_sub).aemeasurable,
    Measure.map_bind hm_gp hm_sub.aemeasurable]
  refine Measure.bind_congr_right (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [← Measure.map_map (g := ⇑U) (f := fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ w s - w t)
      U.continuous.measurable hm_sub]
  exact gpStepLaw_map_sub_isometry_invariant hr u hst U

/-! ### 3. `O(d)`-Invariant Gaussian Measures on `ℝ^d` Are `𝒩(0, σ² I_d)` -/

/-- Any `O(d)`-invariant Gaussian measure on `ℝ^d` (`1 ≤ d`) is centred and isotropic:
`μ = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ Real.sqrt σ2 • x)` for some `0 ≤ σ2`. -/
theorem isGaussian_of_isometry_invariant {d : ℕ} (hd : 1 ≤ d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [ProbabilityTheory.IsGaussian μ]
    (hμ : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), μ.map U = μ) :
    ∃ σ2 : ℝ, 0 ≤ σ2 ∧
      μ = (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun x ↦ Real.sqrt σ2 • x) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hmean : ∀ t : E, μ[fun x ↦ ⟪t, x⟫] = 0 := fun t ↦ by
    have hneg : μ[fun x ↦ ⟪t, x⟫] = -μ[fun x ↦ ⟪t, x⟫] := by
      conv_lhs => rw [← hμ (LinearIsometryEquiv.neg ℝ)]
      rw [integral_map (LinearIsometryEquiv.neg ℝ).continuous.measurable.aemeasurable
        (by fun_prop)]
      simp [inner_neg_right, integral_neg]
    linarith
  let e₀ : E := EuclideanSpace.basisFun (Fin d) ℝ ⟨0, hd⟩
  set σ2 : ℝ := Var[fun x ↦ ⟪e₀, x⟫; μ]
  have hσ2 : 0 ≤ σ2 := variance_nonneg _ _
  have _ : IsProbabilityMeasure
      ((ProbabilityTheory.stdGaussian E).map (fun x ↦ Real.sqrt σ2 • x)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  refine ⟨σ2, hσ2, Measure.ext_of_charFun (funext fun t ↦ ?_)⟩
  have hvar : Var[fun x ↦ ⟪t, x⟫; μ] = σ2 * ‖t‖ ^ 2 := by
    by_cases ht : t = 0
    · subst ht
      rw [show (fun x : E ↦ ⟪(0 : E), x⟫) = 0 from funext fun _ ↦ inner_zero_left _,
        variance_zero]
      simp
    · let u : E := ‖t‖⁻¹ • t
      have hu_norm : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]
      have he₀_norm : ‖e₀‖ = 1 :=
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one ⟨0, hd⟩
      let H : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (u - e₀))ᗮ
      have hHu : H u = e₀ := Submodule.reflection_sub (hu_norm.trans he₀_norm.symm)
      have hvar_u : Var[fun x ↦ ⟪u, x⟫; μ] = σ2 := by
        conv_lhs => rw [← hμ H]
        rw [variance_map (by fun_prop) H.continuous.measurable.aemeasurable]
        have hcomp : ((fun x : E ↦ ⟪u, x⟫) ∘ H) = fun x : E ↦ ⟪e₀, x⟫ := funext fun x ↦ by
          dsimp only [Function.comp_apply]
          calc
            ⟪u, H x⟫ = ⟪H (H.symm u), H x⟫ := by rw [H.apply_symm_apply]
            _ = ⟪H.symm u, x⟫ := H.inner_map_map _ _
            _ = ⟪e₀, x⟫ := by rw [show H.symm = H from Submodule.reflection_symm, hHu]
        rw [hcomp]
      have ht_eq : (fun x : E ↦ ⟪t, x⟫) = fun x : E ↦ ‖t‖ * ⟪u, x⟫ := funext fun x ↦ by
        dsimp only [u]
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ht), one_mul]
      rw [ht_eq, variance_const_mul, hvar_u, mul_comm]
  have hnorm : ‖Real.sqrt σ2 • t‖ ^ 2 = σ2 * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg σ2), mul_pow, Real.sq_sqrt hσ2]
  rw [IsGaussian.charFun_eq, integral_complex_ofReal, hmean t, hvar, charFun_map_smul,
    charFun_stdGaussian, ← Complex.ofReal_pow, hnorm]
  congr 1
  push_cast
  ring

/-! ### 4. No Scaled `e^ζ χ²_d` Is Invariant Under `scalarChainKernel r d` -/

/-- Step 2 of `prop:sync_not_gaussian`: for every `0 < r`, `1 ≤ d`, and `ζ : ℝ`, the scaled
chi-squared law `e^ζ χ²_d` on `PosReal` is not invariant under `scalarChainKernel r d`. -/
theorem not_invariant_scaled_chiSquaredPosMeasure {r : ℝ} (hr : 0 < r) {d : ℕ} (hd : 1 ≤ d)
    (ζ : ℝ) :
    ¬ (scalarChainKernel r d).Invariant
      ((chiSquaredPosMeasure d).map
        (fun x : PosReal ↦ ⟨Real.exp ζ * x.1, mul_pos (Real.exp_pos ζ) x.2⟩)) := by
  intro hinv
  let scale : PosReal → PosReal := fun x ↦ ⟨Real.exp ζ * x.1, mul_pos (Real.exp_pos ζ) x.2⟩
  have hscale_meas : Measurable scale := (measurable_const.mul measurable_subtype_coe).subtype_mk
  let ν : Measure PosReal := (chiSquaredPosMeasure d).map scale
  have _ : IsProbabilityMeasure (chiSquaredPosMeasure d) :=
    isProbabilityMeasure_chiSquaredPosMeasure hd
  have _ : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hscale_meas.aemeasurable).mpr inferInstance
  have _ : IsMarkovKernel (scalarChainKernel r d) := isMarkovKernel_scalarChainKernel hd r
  let logMap : PosReal → ℝ := fun u ↦ Real.log u.1
  have hlog_meas : Measurable logMap := Real.measurable_log.comp measurable_subtype_coe
  let g : PosReal → ℝ := fun x ↦ Real.log (rbfStepVariance r (Real.exp ζ * x.1))
  have hg_meas : Measurable g :=
    Real.measurable_log.comp
      ((measurable_rbfStepVariance r).comp (measurable_const.mul measurable_subtype_coe))
  have hcf : ∀ t : ℝ, charFun ((chiSquaredPosMeasure d).map g) t = charFun (Measure.dirac ζ) t := by
    intro t
    have hrhs : charFun (ν.map logMap) t =
        chiSquaredLogCharFun d t * Complex.exp ((t : ℂ) * (ζ : ℂ) * Complex.I) := by
      have hmap_ν : ν.map logMap = ((chiSquaredPosMeasure d).map logMap).map (ζ + ·) := by
        rw [Measure.map_map hlog_meas hscale_meas,
          Measure.map_map (f := logMap) (g := fun x : ℝ ↦ ζ + x)
            (measurable_const.add measurable_id) hlog_meas]
        refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_apply, logMap, scale]
        rw [Real.log_mul (Real.exp_pos ζ).ne' x.2.ne', Real.log_exp]
      rw [hmap_ν, charFun_map_const_add, ← chiSquaredLogCharFun_eq_charFun]
      congr 2
      simp only [RCLike.inner_apply, conj_trivial]
      push_cast
      ring
    have hlhs : charFun ((scalarChainKernel r d ∘ₘ ν).map logMap) t =
        charFun ((chiSquaredPosMeasure d).map g) t * chiSquaredLogCharFun d t := by
      let φ : PosReal → ℂ := fun v ↦ Complex.exp ((t : ℂ) * (Real.log v.1 : ℂ) * Complex.I)
      have hφ_meas : Measurable φ :=
        Complex.continuous_exp.measurable.comp
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hlog_meas)).mul
            measurable_const)
      have hbind_eq : scalarChainKernel r d ∘ₘ ν = ν.bind (scalarChainKernel r d) := rfl
      have hφ_int : Integrable φ (ν.bind (scalarChainKernel r d)) := by
        have _ : IsProbabilityMeasure (ν.bind (scalarChainKernel r d)) := by
          rw [← hbind_eq, hinv.def]; infer_instance
        refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun v ↦ ?_)
        dsimp only [φ]
        rw [show (t : ℂ) * (Real.log v.1 : ℂ) * Complex.I =
            ((t * Real.log v.1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [charFun_apply_real, integral_map hlog_meas.aemeasurable (by fun_prop), hbind_eq]
      have hconv : (fun v : PosReal ↦ Complex.exp ((t : ℂ) * (logMap v : ℂ) * Complex.I)) = φ :=
        funext fun v ↦ by simp [φ, logMap]
      rw [hconv, Measure.integral_bind (scalarChainKernel r d).aemeasurable hφ_int]
      have hinner : ∀ u : PosReal, (∫ v : PosReal, φ v ∂(scalarChainKernel r d u)) =
          Complex.exp ((t : ℂ) * (Real.log (rbfStepVariance r u.1) : ℂ) * Complex.I) *
            chiSquaredLogCharFun d t := fun u ↦ by
        have hm_step : Measurable (fun x : PosReal ↦
            (⟨rbfStepVariance r u.1 * x.1, mul_pos (rbfStepVariance_pos hr u.2) x.2⟩ : PosReal)) :=
          (measurable_const.mul measurable_subtype_coe).subtype_mk
        rw [scalarChainKernel_apply hr d u,
          integral_map hm_step.aemeasurable hφ_meas.aestronglyMeasurable]
        have hsplit : (fun x : PosReal ↦
            φ ⟨rbfStepVariance r u.1 * x.1, mul_pos (rbfStepVariance_pos hr u.2) x.2⟩) =
            fun x : PosReal ↦
              Complex.exp ((t : ℂ) * (Real.log (rbfStepVariance r u.1) : ℂ) * Complex.I) *
                Complex.exp ((t : ℂ) * (logMap x : ℂ) * Complex.I) := funext fun x ↦ by
          dsimp only [φ, logMap]
          rw [Real.log_mul (rbfStepVariance_pos hr u.2).ne' x.2.ne', Complex.ofReal_add,
            ← Complex.exp_add]
          congr 1
          ring
        have hmeas_y : Measurable (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) := by
          fun_prop
        rw [hsplit, integral_const_mul,
          ← integral_map hlog_meas.aemeasurable hmeas_y.aestronglyMeasurable,
          ← charFun_apply_real, ← chiSquaredLogCharFun_eq_charFun]
      simp_rw [hinner, integral_mul_const]
      congr 1
      dsimp only [ν]
      have hmeas_int : Measurable (fun u : PosReal ↦
          Complex.exp ((t : ℂ) * (Real.log (rbfStepVariance r u.1) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.measurable.comp
          ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (Real.measurable_log.comp ((measurable_rbfStepVariance r).comp
              measurable_subtype_coe)))).mul measurable_const)
      have hmeas_g : Measurable (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) := by
        fun_prop
      rw [integral_map hscale_meas.aemeasurable hmeas_int.aestronglyMeasurable, charFun_apply_real,
        integral_map hg_meas.aemeasurable hmeas_g.aestronglyMeasurable]
    have heq : charFun ((scalarChainKernel r d ∘ₘ ν).map logMap) t = charFun (ν.map logMap) t := by
      rw [hinv.def]
    rw [hlhs, hrhs, mul_comm (chiSquaredLogCharFun d t)] at heq
    have hprod := mul_right_cancel₀ (chiSquaredLogCharFun_ne_zero hd t) heq
    rw [hprod, charFun_dirac]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 1
    push_cast
    ring
  have _ : IsProbabilityMeasure ((chiSquaredPosMeasure d).map g) :=
    (Measure.isProbabilityMeasure_map_iff hg_meas.aemeasurable).mpr inferInstance
  have hmeas_eq : (chiSquaredPosMeasure d).map g = Measure.dirac ζ :=
    Measure.ext_of_charFun (funext hcf)
  have hone : (chiSquaredPosMeasure d) (g ⁻¹' {ζ}) = 1 := by
    rw [← Measure.map_apply hg_meas (measurableSet_singleton ζ), hmeas_eq,
      Measure.dirac_apply' _ (measurableSet_singleton ζ)]
    simp
  have hsub : (g ⁻¹' {ζ}).Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦ by
    have hlog1 : g x₁ = ζ := hx₁
    have hlog2 : g x₂ = ζ := hx₂
    have hpos1 : 0 < rbfStepVariance r (Real.exp ζ * x₁.1) :=
      rbfStepVariance_pos hr (mul_pos (Real.exp_pos ζ) x₁.2)
    have hpos2 : 0 < rbfStepVariance r (Real.exp ζ * x₂.1) :=
      rbfStepVariance_pos hr (mul_pos (Real.exp_pos ζ) x₂.2)
    have hF : rbfStepVariance r (Real.exp ζ * x₁.1) = rbfStepVariance r (Real.exp ζ * x₂.1) := by
      rw [← Real.exp_log hpos1, ← Real.exp_log hpos2]
      exact congrArg Real.exp (hlog1.trans hlog2.symm)
    have hmul := (rbfStepVariance_strictMono hr).injective hF
    exact Subtype.ext (mul_left_cancel₀ (Real.exp_pos ζ).ne' hmul)
  have hzero : (chiSquaredPosMeasure d) (g ⁻¹' {ζ}) = 0 := by
    rcases (g ⁻¹' {ζ}).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, measure_empty]
    · rw [hsub.eq_singleton_of_mem hx₀]
      have hle : (chiSquaredPosMeasure d) {x₀} ≤
          ((chiSquaredPosMeasure d).map Subtype.val) {x₀.1} := by
        rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton x₀.1)]
        exact measure_mono (fun x hx ↦ by simp [Set.mem_singleton_iff.mp hx])
      rw [map_coe_chiSquaredPosMeasure hd,
        TauCeti.Probability.chiSquaredMeasure_singleton (Nat.cast_pos.mpr hd) x₀.1] at hle
      exact le_antisymm hle bot_le
  exact absurd (hzero.symm.trans hone) zero_ne_one

/-! ### 5. Pairwise and Joint Non-Gaussianity (`prop:sync_not_gaussian`) -/

private lemma gpStepLaw_realizable_map_norm_sq {r : ℝ} (hr : 0 < r) {n d : ℕ} (hd : 1 ≤ d)
    (u : RealizableSqDist n d) {s t : Fin n} (hst : s ≠ t) :
    (gpStepLaw r (n := n) (d := d) u.1).map (fun w ↦ ‖w s - w t‖ ^ 2) =
      (scalarChainKernel r d ⟨u.1 ⟨(min s t, max s t), min_lt_max.mpr hst⟩,
        realizableSqDist_pos u _⟩).map Subtype.val := by
  obtain ⟨z, hz⟩ := u.2
  dsimp only at hz
  conv_lhs => rw [← hz]
  rw [gpStepLaw_pairwiseSqDist_map_norm_sq_of_ne hr hd z.1 hst (z.2.ne hst)]
  congr 2
  ext
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · simp [hlt.le, ← hz]
  · exact absurd rfl hst
  · simp [hgt.le, ← hz, norm_sub_rev]

/-- **Pairwise and joint non-Gaussianity (`prop:sync_not_gaussian`)**: for `1 ≤ d`,
`0 < r < criticalRadius d`, any probability measure `π_u` on `RealizableSqDist n d`, and any
`s ≠ t` whose `(min s t, max s t)`-marginal under `π_u` equals `stationaryScalarLaw r d`, the
mixture `π_Z := π_u.bind (fun u ↦ gpStepLaw r u.1)` has `𝒩(0, I_d)` coordinate marginals, its
`(s, t)`-pair marginal is not Gaussian, and (`2 ≤ n`) `π_Z` itself is not jointly Gaussian. -/
theorem not_isGaussian_pair_of_marginal_stationaryScalarLaw {r : ℝ} (hr0 : 0 < r)
    {d : ℕ} (hd : 1 ≤ d) (hr1 : r < criticalRadius d) {n : ℕ}
    (π_u : Measure (RealizableSqDist n d)) [IsProbabilityMeasure π_u]
    {s t : Fin n} (hst : s ≠ t)
    (hmarg : π_u.map (fun u : RealizableSqDist n d ↦
      (⟨u.1 ⟨(min s t, max s t), min_lt_max.mpr hst⟩,
        realizableSqDist_pos u _⟩ : PosReal)) = stationaryScalarLaw r d) :
    let π_Z := π_u.bind (fun u ↦ gpStepLaw r (n := n) (d := d) u.1)
    (∀ k : Fin n, π_Z.map (fun w ↦ w k) =
      ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) ∧
    ¬ ProbabilityTheory.IsGaussian (π_Z.map (fun w ↦ (w s, w t))) ∧
    (2 ≤ n → ¬ ProbabilityTheory.IsGaussian π_Z) := by
  intro π_Z
  have hm_gp : AEMeasurable (fun u : RealizableSqDist n d ↦
      gpStepLaw r (n := n) (d := d) u.1) π_u :=
    ((measurable_gpStepLaw r n d).comp measurable_subtype_coe).aemeasurable
  have hm_pair : Measurable (fun w : Fin n → EuclideanSpace ℝ (Fin d) ↦ (w s, w t)) :=
    (measurable_pi_apply s).prodMk (measurable_pi_apply t)
  let E := EuclideanSpace ℝ (Fin d)
  let pairCLM : (Fin n → E) →L[ℝ] E × E :=
    { toLinearMap :=
        { toFun := fun w ↦ (w s, w t)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := (continuous_apply s).prodMk (continuous_apply t) }
  have hnot_pair : ¬ ProbabilityTheory.IsGaussian (π_Z.map (fun w ↦ (w s, w t))) := by
    intro hG
    let subCLM : E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E
    have hdiff_eq : π_Z.map (fun w ↦ w s - w t) = (π_Z.map (fun w ↦ (w s, w t))).map subCLM := by
      rw [Measure.map_map subCLM.continuous.measurable hm_pair]
      rfl
    have hdiff_gauss : ProbabilityTheory.IsGaussian (π_Z.map (fun w ↦ w s - w t)) := by
      rw [hdiff_eq]
      infer_instance
    have hdiff_iso : ∀ U : E ≃ₗᵢ[ℝ] E,
        (π_Z.map (fun w ↦ w s - w t)).map U = π_Z.map (fun w ↦ w s - w t) :=
      mixture_map_sub_isometry_invariant hr0 π_u hst
    obtain ⟨σ2, hσ2, hlaw_diff⟩ := isGaussian_of_isometry_invariant hd hdiff_iso
    have hnorm_rhs : (π_Z.map (fun w ↦ w s - w t)).map (fun x ↦ ‖x‖ ^ 2) =
        (TauCeti.Probability.chiSquaredMeasure d).map (fun y : ℝ ↦ σ2 * y) := by
      rw [hlaw_diff, Measure.map_map (by fun_prop) (by fun_prop), ← map_norm_sq_stdGaussian d,
        Measure.map_map (by fun_prop) (by fun_prop)]
      refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg σ2), mul_pow, Real.sq_sqrt hσ2]
    let p : PairIdx n := ⟨(min s t, max s t), min_lt_max.mpr hst⟩
    let toPos : RealizableSqDist n d → PosReal := fun u ↦ ⟨u.1 p, realizableSqDist_pos u p⟩
    have hm_toPos : Measurable toPos :=
      ((measurable_pi_apply p).comp measurable_subtype_coe).subtype_mk
    have _ : IsMarkovKernel (scalarChainKernel r d) := isMarkovKernel_scalarChainKernel hd r
    have hnorm_lhs : (π_Z.map (fun w ↦ w s - w t)).map (fun x ↦ ‖x‖ ^ 2) =
        (stationaryScalarLaw r d).map Subtype.val := by
      rw [Measure.map_map (g := fun x : E ↦ ‖x‖ ^ 2) (f := fun w : Fin n → E ↦ w s - w t)
          (by fun_prop) ((measurable_pi_apply s).sub (measurable_pi_apply t))]
      change (π_u.bind (fun u ↦ gpStepLaw r (n := n) (d := d) u.1)).map
          (fun w ↦ ‖w s - w t‖ ^ 2) = _
      rw [Measure.map_bind hm_gp (by fun_prop)]
      simp_rw [gpStepLaw_realizable_map_norm_sq hr0 hd _ hst]
      rw [← Measure.map_bind
          (show Measurable (fun u : RealizableSqDist n d ↦ scalarChainKernel r d (toPos u)) from
            (Kernel.measurable _).comp hm_toPos).aemeasurable
          measurable_subtype_coe.aemeasurable,
        ← Measure.bind_map hm_toPos.aemeasurable (Kernel.measurable _).aemeasurable, hmarg]
      change (scalarChainKernel r d ∘ₘ stationaryScalarLaw r d).map Subtype.val = _
      rw [(invariant_stationaryScalarLaw hr0 hr1 hd).def]
    have hchi_eq : (stationaryScalarLaw r d).map Subtype.val =
        (TauCeti.Probability.chiSquaredMeasure d).map (fun y : ℝ ↦ σ2 * y) :=
      hnorm_lhs.symm.trans hnorm_rhs
    rcases hσ2.eq_or_lt with rfl | hσ2_pos
    · have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure d) :=
        TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg d)
      have hdir : (stationaryScalarLaw r d).map Subtype.val = Measure.dirac 0 := by
        simpa [Measure.map_const] using hchi_eq
      let c : PosReal := ⟨Real.exp (subcritLeftThreshold r d), Real.exp_pos _⟩
      have hpos := stationaryScalarLaw_Ioi_pos hr0 hr1 hd
      have hlhs_pos : 0 < ((stationaryScalarLaw r d).map Subtype.val) (Ioi c.1) := by
        rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioi]
        have hpre : (Subtype.val : PosReal → ℝ) ⁻¹' Ioi c.1 = Ioi c := by
          ext u
          simp [← Subtype.coe_lt_coe]
        rwa [hpre]
      rw [hdir, Measure.dirac_apply' _ measurableSet_Ioi] at hlhs_pos
      have hnot : (0 : ℝ) ∉ Ioi c.1 := notMem_Ioi.mpr c.2.le
      simp [hnot] at hlhs_pos
    · set ζ : ℝ := Real.log σ2
      let scale : PosReal → PosReal := fun x ↦ ⟨Real.exp ζ * x.1, mul_pos (Real.exp_pos ζ) x.2⟩
      have hscale_meas : Measurable scale :=
        (measurable_const.mul measurable_subtype_coe).subtype_mk
      let ν : Measure PosReal := (chiSquaredPosMeasure d).map scale
      have hν_val : ν.map Subtype.val =
          (TauCeti.Probability.chiSquaredMeasure d).map (fun y : ℝ ↦ σ2 * y) := by
        rw [Measure.map_map measurable_subtype_coe hscale_meas, ← map_coe_chiSquaredPosMeasure hd,
          Measure.map_map (by fun_prop) measurable_subtype_coe]
        refine Measure.map_congr (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Function.comp_apply, scale, ζ]
        rw [Real.exp_log hσ2_pos]
      have hstat_eq : ν = stationaryScalarLaw r d := by
        rw [← measurableEmbedding_posReal.comap_map ν,
          ← measurableEmbedding_posReal.comap_map (stationaryScalarLaw r d), hν_val, hchi_eq]
      have hinv_ν : (scalarChainKernel r d).Invariant ν := by
        rw [hstat_eq]
        exact invariant_stationaryScalarLaw hr0 hr1 hd
      exact not_invariant_scaled_chiSquaredPosMeasure hr0 hd ζ hinv_ν
  refine ⟨fun k ↦ mixture_map_eval_eq_stdGaussian hr0 π_u k, hnot_pair, fun _ hZ ↦ ?_⟩
  have _ : ProbabilityTheory.IsGaussian (π_Z.map pairCLM) := inferInstance
  exact hnot_pair (by simpa [pairCLM] using ‹ProbabilityTheory.IsGaussian (π_Z.map pairCLM)›)

end Papers.arxiv_2606_08218
