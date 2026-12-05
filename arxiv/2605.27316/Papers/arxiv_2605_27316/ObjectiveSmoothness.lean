module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kukyoung Jang, Taehyun Cho, Junrui Zhang,
   Ping Xu, Kyungjae Lee, "Probabilistic Smoothing with Ratio-Monotone Transforms for Global
   Optimization", arXiv:2605.27316 (v1), https://arxiv.org/abs/2605.27316. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_27316.KernelCalculus

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Differentiability and Smoothness of the Transformed Smoothed Objective

This module establishes integrability, differentiation under the integral sign (`smoothedGrad`
equals the Fréchet gradient of `smoothedObj`), second-order differentiation under the integral
sign for the score-form gradient, and the symmetric Schur-bound Lipschitz constant for
`smoothedGrad` (`TauCeti.HasLipschitzGrad`) for `arXiv:2605.27316v1`.

## Main declarations

- `Papers.«arxiv-2605.27316».integrableOn_trunc_prodKernel`: Lebesgue integrability of
  `x ↦ g(θ, f(x)) * prodKernel d p μ σ x` on compact `S`.
- `Papers.«arxiv-2605.27316».hasFDerivAt_smoothedObj`: score-function gradient identity for
  `smoothedObj` on a compact set `S`.
- `Papers.«arxiv-2605.27316».smoothedGrad_lipschitz`: global `L`-Lipschitz bound on
  `smoothedGrad` via the Hessian Schur bound.
- `Papers.«arxiv-2605.27316».hasLipschitzGrad_smoothedObj`: `TauCeti.HasLipschitzGrad` witness for
  `(smoothedObj, smoothedGrad)`.

## Source correspondence

- `arXiv:2605.27316v1`, Appendix B.3 (`\label{app:existence-general}`, `\label{app:lip_grad_GNs}`)
  and Appendix B.4 (`\label{app:dimwise-rate}`).
-/

public section

namespace Papers.arxiv_2605_27316

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators RealInnerProductSpace Topology

section ObjectiveSmoothness

private lemma aestronglyMeasurable_comp_on {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hg : Monotone (g θ)) :
    AEStronglyMeasurable (fun x ↦ g θ (f x)) (volume.restrict S) :=
  (hg.measurable.comp_aemeasurable (hf.aemeasurable hS.measurableSet)).aestronglyMeasurable

private lemma exists_abs_bound_on_compact {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    (hS : IsCompact S) (hf : ContinuousOn f S) (hg : Monotone (g θ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, |g θ (f x)| ≤ M := by
  by_cases hne : S.Nonempty
  · obtain ⟨xmin, _, hxmin⟩ := hS.exists_isMinOn hne hf
    obtain ⟨xmax, _, hxmax⟩ := hS.exists_isMaxOn hne hf
    refine ⟨max |g θ (f xmin)| |g θ (f xmax)|, le_trans (abs_nonneg _) (le_max_left _ _),
      fun x hx ↦ ?_⟩
    rw [abs_le]
    exact ⟨by linarith [hg (hxmin hx), neg_abs_le (g θ (f xmin)),
        le_max_left |g θ (f xmin)| |g θ (f xmax)|],
      by linarith [hg (hxmax hx), le_abs_self (g θ (f xmax)),
        le_max_right |g θ (f xmin)| |g θ (f xmax)|]⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨0, le_rfl, fun x hx ↦ by simp [hne] at hx⟩

/-- Integrability of `x ↦ g(θ, f(x)) * prodKernel d p μ σ x` on a compact set `S`. -/
theorem integrableOn_trunc_prodKernel {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg : Monotone (g θ))
    (μ : EuclideanSpace ℝ (Fin d)) (hσ : ∀ i : Fin d, 0 < σ i) :
    IntegrableOn (fun x ↦ g θ (f x) * prodKernel d p μ σ x) S volume := by
  have hr := isFisherRegularKernel_iff.mp hreg
  obtain ⟨M, _, hbound⟩ := exists_abs_bound_on_compact hS hf hg
  have hmeas : AEStronglyMeasurable (fun x ↦ g θ (f x) * prodKernel d p μ σ x)
      (volume.restrict S) :=
    (aestronglyMeasurable_comp_on hS hf hg).mul
      (continuous_prodKernel hr.1.continuous μ σ).aestronglyMeasurable
  refine ((integrable_prodKernel hr.2.2.1 μ hσ).integrableOn.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (prodKernel_nonneg hr.2.1 μ hσ x)]
  exact mul_le_mul_of_nonneg_right (hbound x hx) (prodKernel_nonneg hr.2.1 μ hσ x)

private noncomputable def prodKernelPartial (d : ℕ) (p : ℝ → ℝ) (σ : Fin d → ℝ)
    (x μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℝ :=
  -((σ i)⁻¹ ^ 2 * deriv p ((x i - μ i) / σ i)) *
    ∏ j ∈ Finset.univ.erase i, (σ j)⁻¹ * p ((x j - μ j) / σ j)

private noncomputable def prodKernelHess (d : ℕ) (p : ℝ → ℝ) (σ : Fin d → ℝ)
    (x μ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) : ℝ :=
  if j = i then
    ((σ i)⁻¹ ^ 3 * iteratedDeriv 2 p ((x i - μ i) / σ i)) *
      ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k)
  else
    ((σ i)⁻¹ ^ 2 * deriv p ((x i - μ i) / σ i)) *
      ((σ j)⁻¹ ^ 2 * deriv p ((x j - μ j) / σ j)) *
      ∏ k ∈ (Finset.univ.erase i).erase j, (σ k)⁻¹ * p ((x k - μ k) / σ k)

private lemma prodKernelPartial_eq_mul_scoreVec {d : ℕ} {p : ℝ → ℝ}
    (hdiff : Differentiable ℝ p) (hnn : ∀ z : ℝ, 0 ≤ p z)
    (σ : Fin d → ℝ) (x μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    prodKernelPartial d p σ x μ i = prodKernel d p μ σ x * scoreVec d p μ σ x i :=
  (prodKernel_mul_scoreVec_coord hdiff hnn μ σ x i).symm

private lemma prodKernelHess_symm {d : ℕ} (p : ℝ → ℝ) (σ : Fin d → ℝ)
    (x μ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    prodKernelHess d p σ x μ i j = prodKernelHess d p σ x μ j i := by
  unfold prodKernelHess
  by_cases hji : j = i
  · subst hji; simp
  · simp only [hji, Ne.symm hji, ↓reduceIte, Finset.erase_right_comm]; ring

private lemma continuous_factor_pair {d : ℕ} {q : ℝ → ℝ} (hq : Continuous q)
    (σ : Fin d → ℝ) (i : Fin d) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q ((z.2 i - z.1 i) / σ i)) := by
  have h2 : Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ z.1 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst
  exact hq.comp ((h2.sub h1).div_const (σ i))

private lemma continuous_prodKernelPartial_pair {d : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (σ : Fin d → ℝ) (i : Fin d) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      prodKernelPartial d p σ z.2 z.1 i) := by
  unfold prodKernelPartial
  exact (continuous_const.mul
    (continuous_factor_pair (hp.continuous_deriv (by decide)) σ i)).neg.mul
    (continuous_finsetProd _ fun j _ ↦
      continuous_const.mul (continuous_factor_pair hp.continuous σ j))

private lemma continuous_prodKernelHess_pair {d : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (σ : Fin d → ℝ) (i j : Fin d) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      prodKernelHess d p σ z.2 z.1 i j) := by
  unfold prodKernelHess
  split_ifs with hji
  · subst hji
    exact (continuous_const.mul
      (continuous_factor_pair (hp.continuous_iteratedDeriv 2 le_rfl) σ j)).mul
      (continuous_finsetProd _ fun k _ ↦
        continuous_const.mul (continuous_factor_pair hp.continuous σ k))
  · exact ((continuous_const.mul
      (continuous_factor_pair (hp.continuous_deriv (by decide)) σ i)).mul
      (continuous_const.mul
        (continuous_factor_pair (hp.continuous_deriv (by decide)) σ j))).mul
      (continuous_finsetProd _ fun k _ ↦
        continuous_const.mul (continuous_factor_pair hp.continuous σ k))

private lemma continuous_prodKernelHess_x {d : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (σ : Fin d → ℝ) (μ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ prodKernelHess d p σ x μ i j) := by
  have hfac : ∀ {q : ℝ → ℝ}, Continuous q → ∀ k : Fin d,
      Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ q ((x k - μ k) / σ k)) := fun hq k ↦
    hq.comp (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).sub continuous_const).div_const _)
  unfold prodKernelHess
  split_ifs with hji
  · subst hji
    exact (continuous_const.mul (hfac (hp.continuous_iteratedDeriv 2 le_rfl) j)).mul
      (continuous_finsetProd _ fun k _ ↦ continuous_const.mul (hfac hp.continuous k))
  · exact ((continuous_const.mul (hfac (hp.continuous_deriv (by decide)) i)).mul
      (continuous_const.mul (hfac (hp.continuous_deriv (by decide)) j))).mul
      (continuous_finsetProd _ fun k _ ↦ continuous_const.mul (hfac hp.continuous k))

private lemma hasFDerivAt_coord_factor {d : ℕ} {q : ℝ → ℝ} (hq : Differentiable ℝ q)
    (σ : Fin d → ℝ) (x μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin d) ↦ q ((x i - ν i) / σ i))
      ((-(σ i)⁻¹ * deriv q ((x i - μ i) / σ i)) • EuclideanSpace.proj (𝕜 := ℝ) i) μ := by
  have h1 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin d) ↦ x i - ν i)
      (-(EuclideanSpace.proj (𝕜 := ℝ) i)) μ := by
    simpa using (hasFDerivAt_const (x i) μ).fun_sub (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have h2 : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin d) ↦ (σ i)⁻¹ * (x i - ν i))
      ((-(σ i)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) i) μ :=
    (h1.const_mul (σ i)⁻¹).congr_fderiv (by ext v; simp)
  have heq : (fun ν : EuclideanSpace ℝ (Fin d) ↦ (x i - ν i) / σ i) =
      fun ν ↦ (σ i)⁻¹ * (x i - ν i) := funext fun ν ↦ by rw [div_eq_inv_mul]
  have hlin : HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin d) ↦ (x i - ν i) / σ i)
      ((-(σ i)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) i) μ := by rwa [heq]
  exact ((hq ((x i - μ i) / σ i)).hasDerivAt.comp_hasFDerivAt μ hlin).congr_fderiv (by
    ext v; simp [smul_eq_mul]; ring)

private lemma hasFDerivAt_prodKernel_mu {d : ℕ} {p : ℝ → ℝ} (hdiff : Differentiable ℝ p)
    (hnn : ∀ z : ℝ, 0 ≤ p z) (σ : Fin d → ℝ) (x μ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin d) ↦ prodKernel d p ν σ x)
      (innerSL ℝ (prodKernel d p μ σ x • scoreVec d p μ σ x)) μ := by
  have hfun : (fun ν : EuclideanSpace ℝ (Fin d) ↦ prodKernel d p ν σ x) =
      fun ν ↦ ∏ i : Fin d, (σ i)⁻¹ * p ((x i - ν i) / σ i) :=
    funext fun ν ↦ prodKernel_def d p ν σ x
  rw [hfun]
  have hprod := HasFDerivAt.finsetProd fun i (_ : i ∈ Finset.univ) ↦
    (hasFDerivAt_coord_factor hdiff σ x μ i).const_mul (σ i)⁻¹
  refine hprod.congr_fderiv ?_
  ext v
  simp only [innerSL_apply_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpar := prodKernelPartial_eq_mul_scoreVec hdiff hnn σ x μ i
  rw [PiLp.smul_apply, smul_eq_mul, ← hpar, prodKernelPartial]
  ring

private lemma hasFDerivAt_prodKernelPartial_mu {d : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (σ : Fin d → ℝ) (x μ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    HasFDerivAt (fun ν : EuclideanSpace ℝ (Fin d) ↦ prodKernelPartial d p σ x ν i)
      (∑ j : Fin d, (prodKernelHess d p σ x μ i j) • EuclideanSpace.proj (𝕜 := ℝ) j) μ := by
  have hdiff1 : Differentiable ℝ p := hp.differentiable (by decide)
  have hdiff2 : Differentiable ℝ (deriv p) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hp).2.2.differentiable (by decide)
  have ha1 := (hasFDerivAt_coord_factor hdiff2 σ x μ i).const_mul (-(σ i)⁻¹ ^ 2)
  have hfa : (fun ν : EuclideanSpace ℝ (Fin d) ↦
        -((σ i)⁻¹ ^ 2 * deriv p ((x i - ν i) / σ i))) =
      fun ν ↦ (-(σ i)⁻¹ ^ 2) * deriv p ((x i - ν i) / σ i) := funext fun _ ↦ by ring
  have ha : HasFDerivAt
      (fun ν : EuclideanSpace ℝ (Fin d) ↦ -((σ i)⁻¹ ^ 2 * deriv p ((x i - ν i) / σ i)))
      ((-(σ i)⁻¹ ^ 2) • ((-(σ i)⁻¹ * deriv (deriv p) ((x i - μ i) / σ i)) •
        EuclideanSpace.proj (𝕜 := ℝ) i)) μ := by rwa [hfa]
  have hb := HasFDerivAt.finsetProd (u := Finset.univ.erase i) fun j _ ↦
    (hasFDerivAt_coord_factor hdiff1 σ x μ j).const_mul (σ j)⁻¹
  have hfun : (fun ν : EuclideanSpace ℝ (Fin d) ↦ prodKernelPartial d p σ x ν i) =
      (fun ν ↦ -((σ i)⁻¹ ^ 2 * deriv p ((x i - ν i) / σ i))) *
        fun ν ↦ ∏ j ∈ Finset.univ.erase i, (σ j)⁻¹ * p ((x j - ν j) / σ j) :=
    funext fun _ ↦ rfl
  rw [hfun]
  refine (ha.mul hb).congr_fderiv ?_
  ext v
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, Finset.mul_sum]
  have hdiag : prodKernelHess d p σ x μ i i * v i =
      (∏ j ∈ Finset.univ.erase i, (σ j)⁻¹ * p ((x j - μ j) / σ j)) *
        (-(σ i)⁻¹ ^ 2 * (-(σ i)⁻¹ * deriv (deriv p) ((x i - μ i) / σ i) * v i)) := by
    unfold prodKernelHess
    simp only [↓reduceIte, iteratedDeriv_succ, iteratedDeriv_zero]
    ring
  have hoff : ∑ j ∈ Finset.univ.erase i, prodKernelHess d p σ x μ i j * v j =
      ∑ j ∈ Finset.univ.erase i,
        -((σ i)⁻¹ ^ 2 * deriv p ((x i - μ i) / σ i)) *
          ((∏ k ∈ (Finset.univ.erase i).erase j, (σ k)⁻¹ * p ((x k - μ k) / σ k)) *
            ((σ j)⁻¹ * (-(σ j)⁻¹ * deriv p ((x j - μ j) / σ j) * v j))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    unfold prodKernelHess
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    ring
  rw [hdiag, hoff, add_comm]

/-- Score-function gradient identity for the transformed smoothed objective `smoothedObj` on a
compact domain `S`. -/
theorem hasFDerivAt_smoothedObj {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg : Monotone (g θ))
    (hσ : ∀ i : Fin d, 0 < σ i) (μ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (smoothedObj d S f p g θ σ) (innerSL ℝ (smoothedGrad d S f p g θ σ μ)) μ := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hdiff : Differentiable ℝ p := hr.1.differentiable (by decide)
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  obtain ⟨Mg, hMg, hbound_g⟩ := exists_abs_bound_on_compact hS hf hg
  have hF_eq : smoothedObj d S f p g θ σ =
      fun ν ↦ ∫ x in S, g θ (f x) * prodKernel d p ν σ x :=
    funext fun ν ↦ smoothedObj_def d S f p g θ σ ν
  rw [hF_eq]
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun ν x ↦ innerSL ℝ ((g θ (f x) * prodKernel d p ν σ x) • scoreVec d p ν σ x)
  have hcont_vec : Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      prodKernel d p z.1 σ z.2 • scoreVec d p z.1 σ z.2) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        prodKernel d p z.1 σ z.2 • scoreVec d p z.1 σ z.2) =
        fun z ↦ WithLp.toLp 2 (fun i : Fin d ↦ prodKernelPartial d p σ z.2 z.1 i) := by
      funext z; ext i
      rw [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]
      exact (prodKernelPartial_eq_mul_scoreVec hdiff hr.2.1 σ z.2 z.1 i).symm
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_prodKernelPartial_pair hr.1 σ i)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall μ 1).prod hS).exists_bound_of_continuousOn
    hcont_vec.continuousOn
  have hnorm_inner : ∀ v : EuclideanSpace ℝ (Fin d), ‖innerSL ℝ v‖ ≤ ‖v‖ := fun v ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ by
      simpa [innerSL_apply_apply] using abs_real_inner_le_norm v w
  have hsmul_meas : AEStronglyMeasurable
      (fun x ↦ (g θ (f x) * prodKernel d p μ σ x) • scoreVec d p μ σ x)
      (volume.restrict S) := by
    have heq : (fun x ↦ (g θ (f x) * prodKernel d p μ σ x) • scoreVec d p μ σ x) =
        fun x ↦ g θ (f x) • (prodKernel d p μ σ x • scoreVec d p μ σ x) := by
      funext x; rw [mul_smul]
    rw [heq]
    exact (aestronglyMeasurable_comp_on hS hf hg).smul
      (hcont_vec.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict S) (s := Metric.ball μ 1)
    (F := fun ν x ↦ g θ (f x) * prodKernel d p ν σ x) (F' := F')
    (bound := fun _ ↦ Mg * max C 0)
    (Metric.ball_mem_nhds μ zero_lt_one)
    (Eventually.of_forall fun ν ↦
      (aestronglyMeasurable_comp_on hS hf hg).mul
        (continuous_prodKernel hr.1.continuous ν σ).aestronglyMeasurable)
    (integrableOn_trunc_prodKernel hS hf hreg hg μ hσ)
    ((innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).continuous.comp_aestronglyMeasurable hsmul_meas)
    (by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx ν hν
      have hvec : ‖prodKernel d p ν σ x • scoreVec d p ν σ x‖ ≤ max C 0 :=
        (hC (ν, x) ⟨Metric.ball_subset_closedBall hν, hx⟩).trans (le_max_left C 0)
      calc ‖F' ν x‖
          ≤ ‖(g θ (f x) * prodKernel d p ν σ x) • scoreVec d p ν σ x‖ := hnorm_inner _
        _ = |g θ (f x)| * ‖prodKernel d p ν σ x • scoreVec d p ν σ x‖ := by
            rw [mul_smul, norm_smul, Real.norm_eq_abs]
        _ ≤ Mg * max C 0 := mul_le_mul (hbound_g x hx) hvec (norm_nonneg _) hMg)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x _ ν _
      have hd := (hasFDerivAt_prodKernel_mu hdiff hr.2.1 σ x ν).const_mul (g θ (f x))
      exact hd.congr_fderiv (by ext v; simp [F', mul_smul]))
  have hint_vec : Integrable
      (fun x ↦ (g θ (f x) * prodKernel d p μ σ x) • scoreVec d p μ σ x)
      (volume.restrict S) := by
    refine (integrable_const (Mg * max C 0)).mono' hsmul_meas ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hvec : ‖prodKernel d p μ σ x • scoreVec d p μ σ x‖ ≤ max C 0 :=
      (hC (μ, x) ⟨Metric.mem_closedBall_self zero_le_one, hx⟩).trans (le_max_left C 0)
    rw [mul_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hbound_g x hx) hvec (norm_nonneg _) hMg
  have hcomm : ∫ x in S, F' μ x = innerSL ℝ (smoothedGrad d S f p g θ σ μ) := by
    rw [smoothedGrad_def]
    exact (innerSL ℝ (E := EuclideanSpace ℝ (Fin d))).integral_comp_comm hint_vec
  rwa [hcomm] at hderiv

private noncomputable def matrixCLM {d : ℕ} (M : Fin d → Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin d, ∑ j : Fin d,
    (M i j) • (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i (1 : ℝ))

private lemma matrixCLM_apply_coord {d : ℕ} (M : Fin d → Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matrixCLM M v i = ∑ j : Fin d, M i j * v j := by
  unfold matrixCLM
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj,
    WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j _ ↦ by simp
  · intro k _ hki
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma continuous_matrixCLM_prodKernelHess {d : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (σ : Fin d → ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      matrixCLM (fun i j ↦ prodKernelHess d p σ z.2 z.1 i j)) := by
  unfold matrixCLM
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    (continuous_prodKernelHess_pair hp σ i j).smul continuous_const

private lemma norm_matrixCLM_le_of_symm_row_sum {d : ℕ} {M : Fin d → Fin d → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hsymm : ∀ i j : Fin d, M i j = M j i)
    (hrow : ∀ i : Fin d, ∑ j : Fin d, |M i j| ≤ L) :
    ‖matrixCLM M‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
  have hsq : ‖matrixCLM M v‖ ^ 2 ≤ (L * ‖v‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    have hstep1 : ∀ i : Fin d,
        ‖matrixCLM M v i‖ ^ 2 ≤
          (∑ j : Fin d, |M i j|) * (∑ j : Fin d, |M i j| * ‖v j‖ ^ 2) := fun i ↦ by
      rw [matrixCLM_apply_coord, Real.norm_eq_abs]
      have habs : |∑ j : Fin d, M i j * v j| ≤
          ∑ j : Fin d, Real.sqrt |M i j| * (Real.sqrt |M i j| * |v j|) := by
        calc |∑ j : Fin d, M i j * v j|
            ≤ ∑ j : Fin d, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin d, Real.sqrt |M i j| * (Real.sqrt |M i j| * |v j|) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
      have hsq1 : |∑ j : Fin d, M i j * v j| ^ 2 ≤
          (∑ j : Fin d, Real.sqrt |M i j| * (Real.sqrt |M i j| * |v j|)) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (∑ j : Fin d, M i j * v j)]) habs
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin d ↦ Real.sqrt |M i j|) (fun j : Fin d ↦ Real.sqrt |M i j| * |v j|)
      have hlhs : ∑ j : Fin d, (Real.sqrt |M i j|) ^ 2 = ∑ j : Fin d, |M i j| :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
      have hrhs : ∑ j : Fin d, (Real.sqrt |M i j| * |v j|) ^ 2 =
          ∑ j : Fin d, |M i j| * ‖v j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.norm_eq_abs]
      rw [hlhs, hrhs] at hcs
      exact hsq1.trans hcs
    calc ∑ i : Fin d, ‖matrixCLM M v i‖ ^ 2
        ≤ ∑ i : Fin d, (∑ j : Fin d, |M i j|) * (∑ j : Fin d, |M i j| * ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hstep1 i
      _ ≤ ∑ i : Fin d, L * (∑ j : Fin d, |M i j| * ‖v j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i)
            (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
      _ = L * ∑ j : Fin d, (∑ i : Fin d, |M i j|) * ‖v j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      _ ≤ L * ∑ j : Fin d, L * ‖v j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (by simpa [hsymm] using hrow j) (sq_nonneg _)) hL
      _ = L ^ 2 * ∑ j : Fin d, ‖v j‖ ^ 2 := by rw [← Finset.mul_sum]; ring
  nlinarith [norm_nonneg (matrixCLM M v), mul_nonneg hL (norm_nonneg v)]

private lemma integral_abs_prodKernelHess_diag {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) (i : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |prodKernelHess d p σ x μ i i|) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), |prodKernelHess d p σ x μ i i| = (σ i)⁻¹ ^ 2 * K := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ |prodKernelHess d p σ x μ i i|) =
      fun x ↦ ((σ i)⁻¹ ^ 2 * ((σ i)⁻¹ * |iteratedDeriv 2 p ((x i - μ i) / σ i)|)) *
        ∏ k ∈ Finset.univ.erase i, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by
    funext x
    unfold prodKernelHess
    simp only [↓reduceIte]
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (hσ i).le) 3),
      abs_of_nonneg (Finset.prod_nonneg fun k _ ↦
        mul_nonneg (inv_nonneg.mpr (hσ k).le) (hr.2.1 _))]
    ring
  have hψ : Integrable (fun t : ℝ ↦ (σ i)⁻¹ ^ 2 *
      ((σ i)⁻¹ * |iteratedDeriv 2 p ((t - μ i) / σ i)|)) volume :=
    ((integrable_affine_scale hr.2.2.2.2.2.2.2.2.1 (μ i) (σ i) (hσ i)).const_mul
      (σ i)⁻¹).const_mul _
  have hrep := prod_replace_one hr.2.2.1 hr.2.2.2.1 hψ μ hσ i
  rw [hfun]
  refine ⟨hrep.1, ?_⟩
  rw [hrep.2, integral_const_mul,
    integral_affine_scale (φ := fun z ↦ |iteratedDeriv 2 p z|) (μ i) (σ i) (hσ i),
    hr.2.2.2.2.2.2.2.2.2]

private lemma integral_abs_prodKernelHess_offDiag {d : ℕ} {p : ℝ → ℝ} {I K : ℝ}
    (hreg : IsFisherRegularKernel p I K) (μ : EuclideanSpace ℝ (Fin d))
    {σ : Fin d → ℝ} (hσ : ∀ i : Fin d, 0 < σ i) {i j : Fin d} (hij : j ≠ i) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |prodKernelHess d p σ x μ i j|) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin d), |prodKernelHess d p σ x μ i j| ≤
        (σ i)⁻¹ * (σ j)⁻¹ * I := by
  have hint_d := integrable_deriv_of_fisherRegular hreg
  have hr := isFisherRegularKernel_iff.mp hreg
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ |prodKernelHess d p σ x μ i j|) =
      fun x ↦ ((σ i)⁻¹ * ((σ i)⁻¹ * |deriv p ((x i - μ i) / σ i)|)) *
        ((σ j)⁻¹ * ((σ j)⁻¹ * |deriv p ((x j - μ j) / σ j)|)) *
        ∏ k ∈ (Finset.univ.erase i).erase j, (σ k)⁻¹ * p ((x k - μ k) / σ k) := by
    funext x
    unfold prodKernelHess
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg (σ i)⁻¹), abs_of_nonneg (sq_nonneg (σ j)⁻¹),
      abs_of_nonneg (Finset.prod_nonneg fun k _ ↦
        mul_nonneg (inv_nonneg.mpr (hσ k).le) (hr.2.1 _))]
    ring
  have hψi : Integrable (fun t : ℝ ↦ (σ i)⁻¹ * ((σ i)⁻¹ * |deriv p ((t - μ i) / σ i)|)) volume :=
    ((integrable_affine_scale hint_d.abs (μ i) (σ i) (hσ i)).const_mul (σ i)⁻¹).const_mul _
  have hψj : Integrable (fun t : ℝ ↦ (σ j)⁻¹ * ((σ j)⁻¹ * |deriv p ((t - μ j) / σ j)|)) volume :=
    ((integrable_affine_scale hint_d.abs (μ j) (σ j) (hσ j)).const_mul (σ j)⁻¹).const_mul _
  have hrep := prod_replace_two hr.2.2.1 hr.2.2.2.1 hψi hψj μ hσ hij
  rw [hfun]
  refine ⟨hrep.1, ?_⟩
  have hI : ∀ k : Fin d,
      ∫ t : ℝ, (σ k)⁻¹ * ((σ k)⁻¹ * |deriv p ((t - μ k) / σ k)|) =
        (σ k)⁻¹ * ∫ z : ℝ, |deriv p z| := fun k ↦ by
    rw [integral_const_mul, integral_affine_scale (φ := fun z ↦ |deriv p z|) (μ k) (σ k) (hσ k)]
  rw [hrep.2, hI i, hI j]
  have hid : (σ i)⁻¹ * (∫ z : ℝ, |deriv p z|) * ((σ j)⁻¹ * ∫ z : ℝ, |deriv p z|) =
      (σ i)⁻¹ * (σ j)⁻¹ * (∫ z : ℝ, |deriv p z|) ^ 2 := by ring
  rw [hid]
  exact mul_le_mul_of_nonneg_left (integral_abs_deriv_sq_le_fisher hreg)
    (mul_nonneg (inv_nonneg.mpr (hσ i).le) (inv_nonneg.mpr (hσ j).le))

private lemma hasFDerivAt_smoothedGrad_integrand {d : ℕ} {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p)
    (g : ℝ → ℝ → ℝ) (θ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (σ : Fin d → ℝ) (x ν : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin d,
        (g θ (f x) * prodKernelPartial d p σ x w i) • EuclideanSpace.single i (1 : ℝ))
      (g θ (f x) • matrixCLM fun i j ↦ prodKernelHess d p σ x ν i j) ν := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt
        (fun w : EuclideanSpace ℝ (Fin d) ↦
          (g θ (f x) * prodKernelPartial d p σ x w i) • EuclideanSpace.single i (1 : ℝ))
        (∑ j : Fin d, (g θ (f x) * prodKernelHess d p σ x ν i j) •
          (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i (1 : ℝ)))
        ν := fun i _ ↦ by
    have h1 := ((hasFDerivAt_prodKernelPartial_mu hp σ x ν i).const_mul
      (g θ (f x))).smul_const (EuclideanSpace.single i (1 : ℝ))
    refine h1.congr_fderiv ?_
    ext v k
    simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.smulRight_apply,
      Finset.sum_apply, Pi.smul_apply, EuclideanSpace.coe_proj,
      WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
  ext v k
  rw [smul_apply, PiLp.smul_apply, smul_eq_mul, matrixCLM_apply_coord, Finset.mul_sum]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp; ring
  · intro i _ hik
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hik.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma integrableOn_prodKernelHess_entry {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S) (hp : ContDiff ℝ 2 p)
    (hg_mono : Monotone (g θ)) (hgMax : 0 ≤ gMax)
    (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (μ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    IntegrableOn (fun x ↦ g θ (f x) * prodKernelHess d p σ x μ i j) S volume := by
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have hcont_ij := continuous_prodKernelHess_x hp σ μ i j
  obtain ⟨Cij, hCij⟩ := hS.exists_bound_of_continuousOn hcont_ij.continuousOn
  refine (integrable_const (gMax * max Cij 0)).mono'
    ((aestronglyMeasurable_comp_on hS hf hg_mono).mul hcont_ij.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_bound x hx).1]
  exact mul_le_mul (hg_bound x hx).2
    ((by simpa [Real.norm_eq_abs] using hCij x hx :
      |prodKernelHess d p σ x μ i j| ≤ Cij).trans (le_max_left Cij 0))
    (abs_nonneg _) hgMax

private lemma hasFDerivAt_smoothedGrad {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (μ : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (smoothedGrad d S f p g θ σ)
      (matrixCLM fun i j ↦ ∫ x in S, g θ (f x) * prodKernelHess d p σ x μ i j) μ := by
  have hr := isFisherRegularKernel_iff.mp hreg
  have hdiff : Differentiable ℝ p := hr.1.differentiable (by decide)
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
  have hgrad_eq : smoothedGrad d S f p g θ σ =
      fun ν ↦ ∫ x in S, ∑ i : Fin d,
        (g θ (f x) * prodKernelPartial d p σ x ν i) • EuclideanSpace.single i (1 : ℝ) := by
    funext ν
    rw [smoothedGrad_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, mul_assoc,
      ← prodKernelPartial_eq_mul_scoreVec hdiff hr.2.1 σ x ν i]
    simp [WithLp.ofLp_sum, Pi.single_apply]
  rw [hgrad_eq]
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun ν x ↦ ∑ i : Fin d,
      (g θ (f x) * prodKernelPartial d p σ x ν i) • EuclideanSpace.single i (1 : ℝ)
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun ν x ↦ g θ (f x) • matrixCLM (fun i j ↦ prodKernelHess d p σ x ν i j)
  have hcont_hess := continuous_matrixCLM_prodKernelHess hr.1 σ
  obtain ⟨C, hC⟩ := ((isCompact_closedBall μ 1).prod hS).exists_bound_of_continuousOn
    hcont_hess.continuousOn
  have hcont_p : ∀ ν, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∑ i : Fin d, prodKernelPartial d p σ x ν i • EuclideanSpace.single i (1 : ℝ)) := fun ν ↦
    continuous_finsetSum _ fun i _ ↦
      ((continuous_prodKernelPartial_pair hr.1 σ i).comp
        (continuous_const.prodMk continuous_id)).smul continuous_const
  have hF_meas : ∀ ν, AEStronglyMeasurable (F ν) (volume.restrict S) := fun ν ↦ by
    have hpull : F ν = fun x ↦ g θ (f x) •
        ∑ i : Fin d, prodKernelPartial d p σ x ν i • EuclideanSpace.single i (1 : ℝ) := by
      funext x; simp [F, Finset.smul_sum, smul_smul]
    rw [hpull]
    exact (aestronglyMeasurable_comp_on hS hf hg_mono).smul (hcont_p ν).aestronglyMeasurable
  have hF_int : Integrable (F μ) (volume.restrict S) := by
    obtain ⟨C₀, hC₀⟩ := hS.exists_bound_of_continuousOn (hcont_p μ).continuousOn
    refine (integrable_const (gMax * max C₀ 0)).mono' (hF_meas μ) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have hpull : F μ x = g θ (f x) •
        ∑ i : Fin d, prodKernelPartial d p σ x μ i • EuclideanSpace.single i (1 : ℝ) := by
      simp [F, Finset.smul_sum, smul_smul]
    rw [hpull, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_bound x hx).1]
    exact mul_le_mul (hg_bound x hx).2 ((hC₀ x hx).trans (le_max_left C₀ 0))
      (norm_nonneg _) hgMax
  have hF'_meas : AEStronglyMeasurable (F' μ) (volume.restrict S) :=
    (aestronglyMeasurable_comp_on hS hf hg_mono).smul
      (hcont_hess.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict S) (s := Metric.ball μ 1) (F := F) (F' := F')
    (bound := fun _ ↦ gMax * max C 0)
    (Metric.ball_mem_nhds μ zero_lt_one)
    (Eventually.of_forall hF_meas)
    hF_int
    hF'_meas
    (by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x hx ν hν
      dsimp only [F']
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg_bound x hx).1]
      exact mul_le_mul (hg_bound x hx).2
        ((hC (ν, x) ⟨Metric.ball_subset_closedBall hν, hx⟩).trans (le_max_left C 0))
        (norm_nonneg _) hgMax)
    (integrable_const _)
    (by
      filter_upwards [ae_restrict_mem hS.measurableSet] with x _ ν _
      exact hasFDerivAt_smoothedGrad_integrand hr.1 g θ f σ x ν)
  have hint_entry : ∀ i j : Fin d,
      IntegrableOn (fun x ↦ g θ (f x) * prodKernelHess d p σ x μ i j) S volume :=
    integrableOn_prodKernelHess_entry hS hf hr.1 hg_mono hgMax hg_bound μ
  have hcomm : ∫ x in S, F' μ x =
      matrixCLM (fun i j ↦ ∫ x in S, g θ (f x) * prodKernelHess d p σ x μ i j) := by
    have hF'eq : F' μ = fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        (g θ (f x) * prodKernelHess d p σ x μ i j) •
          (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i (1 : ℝ)) := by
      funext x; simp only [F', matrixCLM, Finset.smul_sum, smul_smul]
    rw [hF'eq]
    unfold matrixCLM
    rw [integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ (hint_entry i j).smul_const _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_entry i j).smul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _
  rwa [hcomm] at hderiv

/-- Lipschitz continuity of the score-function gradient `smoothedGrad` on `ℝ^d` via second-order
differentiation under the integral sign and the symmetric Schur bound (`\label{lem:lip_grad_GNs}`,
`\label{app:dimwise-rate}`). -/
theorem smoothedGrad_lipschitz {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) :
    ∀ μ₁ μ₂ : EuclideanSpace ℝ (Fin d),
      ‖smoothedGrad d S f p g θ σ μ₁ - smoothedGrad d S f p g θ σ μ₂‖ ≤
        (gMax * max K I * scaleSumSq d σ) * ‖μ₁ - μ₂‖ := by
  have hr := isFisherRegularKernel_iff.mp hreg
  set L : ℝ := gMax * max K I * scaleSumSq d σ
  have hL : 0 ≤ L :=
    mul_nonneg (mul_nonneg hgMax (le_trans hr.2.2.2.2.1 (le_max_right K I)))
      (scaleSumSq_nonneg d σ)
  let Hmat : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
    fun μ i j ↦ ∫ x in S, g θ (f x) * prodKernelHess d p σ x μ i j
  have hnorm_H : ∀ μ : EuclideanSpace ℝ (Fin d), ‖matrixCLM (Hmat μ)‖ ≤ L := fun μ ↦ by
    refine norm_matrixCLM_le_of_symm_row_sum hL (fun i j ↦ by simp [Hmat, prodKernelHess_symm])
      fun i ↦ ?_
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Fin.pos i)
    let Mσ : ℝ := scaleSumSq d σ / (d : ℝ)
    have hMσ_nonneg : 0 ≤ Mσ := div_nonneg (scaleSumSq_nonneg d σ) hd_pos.le
    have hpair : ∀ k l : Fin d, (σ k)⁻¹ * (σ l)⁻¹ ≤ Mσ := fun k l ↦ by
      have hk := inv_sq_le_scaleSumSq_div σ k
      have hl := inv_sq_le_scaleSumSq_div σ l
      nlinarith [sq_nonneg ((σ k)⁻¹ - (σ l)⁻¹)]
    have hentry : ∀ j : Fin d, |Hmat μ i j| ≤ gMax * max K I * Mσ := fun j ↦ by
      have hint_abs : IntegrableOn (fun x ↦ |prodKernelHess d p σ x μ i j|) S volume := by
        by_cases hji : j = i
        · subst hji; exact (integral_abs_prodKernelHess_diag hreg μ hσ j).1.integrableOn
        · exact (integral_abs_prodKernelHess_offDiag hreg μ hσ hji).1.integrableOn
      have hstep1 : |Hmat μ i j| ≤ gMax * ∫ x in S, |prodKernelHess d p σ x μ i j| := by
        calc |∫ x in S, g θ (f x) * prodKernelHess d p σ x μ i j|
            ≤ ∫ x in S, |g θ (f x) * prodKernelHess d p σ x μ i j| := abs_integral_le_integral_abs
          _ ≤ ∫ x in S, gMax * |prodKernelHess d p σ x μ i j| := by
              refine setIntegral_mono_on ?_ (hint_abs.const_mul gMax) hS.measurableSet fun x hx ↦ ?_
              · refine (hint_abs.const_mul gMax).mono'
                  (continuous_abs.comp_aestronglyMeasurable
                    ((aestronglyMeasurable_comp_on hS hf hg_mono).mul
                      ((continuous_prodKernelHess_pair hr.1 σ i j).comp
                        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)) ?_
                filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
                rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hg_bound x hx).1]
                exact mul_le_mul_of_nonneg_right (hg_bound x hx).2 (abs_nonneg _)
              · rw [abs_mul, abs_of_nonneg (hg_bound x hx).1]
                exact mul_le_mul_of_nonneg_right (hg_bound x hx).2 (abs_nonneg _)
          _ = gMax * ∫ x in S, |prodKernelHess d p σ x μ i j| := integral_const_mul _ _
      by_cases hji : j = i
      · subst hji
        have hdiag := integral_abs_prodKernelHess_diag hreg μ hσ j
        have hset : ∫ x in S, |prodKernelHess d p σ x μ j j| ≤ (σ j)⁻¹ ^ 2 * K := by
          rw [← hdiag.2]
          exact setIntegral_le_integral hdiag.1 (ae_of_all _ fun _ ↦ abs_nonneg _)
        have h2 : (σ j)⁻¹ ^ 2 * K ≤ max K I * Mσ := by
          calc (σ j)⁻¹ ^ 2 * K
              ≤ Mσ * K := mul_le_mul_of_nonneg_right (inv_sq_le_scaleSumSq_div σ j)
                hr.2.2.2.2.2.2.2.1
            _ ≤ Mσ * max K I := mul_le_mul_of_nonneg_left (le_max_left K I) hMσ_nonneg
            _ = max K I * Mσ := mul_comm _ _
        have h1 := hstep1.trans (mul_le_mul_of_nonneg_left hset hgMax)
        exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 hgMax])
      · have hoff := integral_abs_prodKernelHess_offDiag hreg μ hσ hji
        have hset : ∫ x in S, |prodKernelHess d p σ x μ i j| ≤ (σ i)⁻¹ * (σ j)⁻¹ * I :=
          (setIntegral_le_integral hoff.1 (ae_of_all _ fun _ ↦ abs_nonneg _)).trans hoff.2
        have h2 : (σ i)⁻¹ * (σ j)⁻¹ * I ≤ max K I * Mσ := by
          calc (σ i)⁻¹ * (σ j)⁻¹ * I
              ≤ Mσ * I := mul_le_mul_of_nonneg_right (hpair i j) hr.2.2.2.2.1
            _ ≤ Mσ * max K I := mul_le_mul_of_nonneg_left (le_max_right K I) hMσ_nonneg
            _ = max K I * Mσ := mul_comm _ _
        have h1 := hstep1.trans (mul_le_mul_of_nonneg_left hset hgMax)
        exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h2 hgMax])
    calc ∑ j : Fin d, |Hmat μ i j|
        ≤ ∑ _j : Fin d, gMax * max K I * Mσ := Finset.sum_le_sum fun j _ ↦ hentry j
      _ = (d : ℝ) * (gMax * max K I * Mσ) := by simp
      _ = L := by simp only [L, Mσ]; field_simp [hd_pos.ne']
  intro μ₁ μ₂
  exact convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun μ _ ↦ (hasFDerivAt_smoothedGrad hS hf hreg hg_mono hgMax hg_bound μ).hasFDerivWithinAt)
    (fun μ _ ↦ hnorm_H μ) (Set.mem_univ μ₂) (Set.mem_univ μ₁)

/-- `TauCeti.HasLipschitzGrad` smoothness witness for the transformed smoothed objective
`smoothedObj` and its score-function gradient `smoothedGrad`. -/
theorem hasLipschitzGrad_smoothedObj {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ → ℝ} {I K : ℝ} {g : ℝ → ℝ → ℝ} {θ gMax : ℝ}
    {σ : Fin d → ℝ} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hreg : IsFisherRegularKernel p I K) (hg_mono : Monotone (g θ))
    (hgMax : 0 ≤ gMax) (hg_bound : ∀ x ∈ S, 0 ≤ g θ (f x) ∧ g θ (f x) ≤ gMax)
    (hσ : ∀ i : Fin d, 0 < σ i) :
    TauCeti.HasLipschitzGrad (gMax * max K I * scaleSumSq d σ)
      (smoothedObj d S f p g θ σ) (smoothedGrad d S f p g θ σ) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  have hr := isFisherRegularKernel_iff.mp hreg
  refine ⟨mul_nonneg (mul_nonneg hgMax (le_trans hr.2.2.2.2.1 (le_max_right K I)))
      (scaleSumSq_nonneg d σ),
    fun μ ↦ hasFDerivAt_smoothedObj hS hf hreg hg_mono hσ μ,
    smoothedGrad_lipschitz hS hf hreg hg_mono hgMax hg_bound hσ⟩

end ObjectiveSmoothness

end Papers.arxiv_2605_27316
