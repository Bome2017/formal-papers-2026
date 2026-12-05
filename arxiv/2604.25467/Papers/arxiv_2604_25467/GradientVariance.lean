module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuchen Zhu, Zhengyang Huang, Yuqi Xu,
   Peijin Li, "Subspace Optimization for Efficient Federated Learning under Heterogeneous Data",
   arXiv:2604.25467 (v1), https://arxiv.org/abs/2604.25467v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25467.ProbAPI

import Mathlib.Probability.Independence.Integration

/-!
# Gradient and Variance Bounds and Algorithm 1 Noise Averaging

Formalizes Lemma 1 of Zhu–Huang–Xu–Li across fixed-point,
pushforward (`prob.map ξ = μ`), and independent random-iterate/projector settings, together with
the reusable Algorithm 1 orthogonal-noise inner-product and averaging variance bounds needed for
Lemmas 2--4 (`ControlVariate.lean`, `OneRoundProgress.lean`). All results use standard Lean axioms.

## Main declarations

* Lemma 1 (`lem:gradient_variance`):
  - Unbiasedness: `gradVariance_unbiased_measure`, `gradVariance_unbiased`,
    `gradVariance_unbiased_indep`.
  - Bounded variance: `gradVariance_bounded_measure`, `gradVariance_bounded`,
    `gradVariance_bounded_indep`.
  - Bounded second moment: `gradVariance_secondMoment_measure`, `gradVariance_secondMoment`,
    `gradVariance_secondMoment_indep`.
  - Projected variance (`Matrix.spectralNorm P ≤ 1` and `Pᵀ.IsOrthonormalCols` corollaries):
    `gradVariance_projected_fixed_measure`, `gradVariance_projected_fixed`,
    `gradVariance_projected_random`, `gradVariance_projected_isOrthonormalCols_measure`,
    `gradVariance_projected_isOrthonormalCols`, `gradVariance_projected_random_isOrthonormalCols`,
    and the combined four-part statement `lem_gradient_variance`.
* Algorithm 1 noise averaging: `integral_norm_localNoise_sq_le`,
  `integral_norm_projMat_sq_le`, `integral_inner_localNoise_eq_zero`,
  `integral_inner_projMat_localNoise_eq_zero`, `integral_norm_clientNoise_avg_sq`,
  `integral_norm_projMat_clientNoise_avg_sq`, `integral_norm_avgLocalNoise_sq`,
  `integral_norm_projMat_avgLocalNoise_sq`.

## Source correspondence

* `theory.tex` (`sec:theory`): Lemma `\label{lem:gradient_variance}` (`L47--L77`) and
  noise-averaging bounds used in `lemma:one_round_progress` (`L562--L610`) and
  `lemma:control_variate` (`L795--L824`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2604_25467

/-! ### 1. Helpers for measurability, integrability, and Lipschitz gradients -/

section Helpers

private lemma continuous_toEuclideanLin_fixed {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ M.toEuclideanLin v) :=
  continuous_toEuclideanLin_prod.comp (continuous_const.prodMk continuous_id)

private lemma measurable_toEuclideanLin_apply {m n : ℕ} {Ω : Type*} [mS : MeasurableSpace Ω]
    {A : Ω → Matrix (Fin m) (Fin n) ℝ} (hA : Measurable[mS] A)
    {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : Measurable[mS] f) :
    Measurable[mS] (fun ω ↦ (A ω).toEuclideanLin (f ω)) := by
  have hfun : (fun ω ↦ (A ω).toEuclideanLin (f ω)) =
      WithLp.toLp 2 ∘ (fun ω i ↦ ∑ j : Fin n, A ω i j * (f ω).ofLp j) := by
    ext ω i
    rfl
  rw [hfun]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable.comp
    (measurable_pi_iff.2 fun i ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hAij : Measurable[mS] (fun ω ↦ A ω i j) := by
    have hM : Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M i j) := by
      change Measurable (fun M : Fin m → Fin n → ℝ ↦ M i j)
      exact (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact hM.comp hA
  have hfj : Measurable[mS] (fun ω ↦ (f ω).ofLp j) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hf
  exact hAij.mul hfj

private lemma measurable_transpose_apply_fun {d r : ℕ} {Ω : Type*} [mS : MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable[mS] P)
    {f : Ω → EuclideanSpace ℝ (Fin r)} (hf : Measurable[mS] f) :
    Measurable[mS] (fun ω ↦ (P ω)ᵀ.toEuclideanLin (f ω)) := by
  refine measurable_toEuclideanLin_apply ?_ hf
  change Measurable[mS] (fun ω (j : Fin d) (i : Fin r) ↦ P ω i j)
  refine measurable_pi_iff.2 fun j ↦ measurable_pi_iff.2 fun i ↦ ?_
  have hM : Measurable (fun M : Matrix (Fin r) (Fin d) ℝ ↦ M i j) := by
    change Measurable (fun M : Fin r → Fin d → ℝ ↦ M i j)
    exact (measurable_pi_apply j).comp (measurable_pi_apply i)
  exact hM.comp hP

private lemma measurable_projMat_apply_fun {d r : ℕ} {Ω : Type*} [mS : MeasurableSpace Ω]
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : Measurable[mS] P)
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Measurable[mS] f) :
    Measurable[mS] (fun ω ↦ (projMat (P ω)).toEuclideanLin (f ω)) := by
  have hfun : (fun ω ↦ (projMat (P ω)).toEuclideanLin (f ω)) =
      fun ω ↦ (P ω)ᵀ.toEuclideanLin ((P ω).toEuclideanLin (f ω)) :=
    funext fun ω ↦ by rw [projMat_def, mul_toEuclideanLin]
  rw [hfun]
  exact measurable_transpose_apply_fun hP (measurable_toEuclideanLin_apply hP hf)

private lemma lipschitz_grad_continuous_memLp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {prob : Measure Ω} [IsFiniteMeasure prob]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hgrad_lip : ∃ L : ℝ, ∀ x y, ‖gradFi x - gradFi y‖ ≤ L * ‖x - y‖)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hXL2 : MemLp X 2 prob) :
    Continuous gradFi ∧ MemLp (fun ω ↦ gradFi (X ω)) 2 prob := by
  obtain ⟨L, hL⟩ := hgrad_lip
  have hgrad_cont : Continuous gradFi := by
    have hlip : LipschitzWith (Real.toNNReal (max L 0)) gradFi :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_right L 0)]
        exact (hL x y).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    exact hlip.continuous
  have hgrad_L2 : MemLp (fun ω ↦ gradFi (X ω)) 2 prob := by
    have hbd : MemLp (fun ω ↦ ‖gradFi 0‖ + max L 0 * ‖X ω‖) 2 prob :=
      (memLp_const ‖gradFi 0‖).add (hXL2.norm.const_mul (max L 0))
    refine hbd.mono' (hgrad_cont.comp_aestronglyMeasurable hXL2.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have h0 := (hL (X ω) 0).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))
    rw [sub_zero] at h0
    have htri : ‖gradFi (X ω)‖ ≤ ‖gradFi (X ω) - gradFi 0‖ + ‖gradFi 0‖ := by
      calc ‖gradFi (X ω)‖ = ‖(gradFi (X ω) - gradFi 0) + gradFi 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖gradFi (X ω) - gradFi 0‖ + ‖gradFi 0‖ := norm_add_le _ _
    linarith
  exact ⟨hgrad_cont, hgrad_L2⟩

private lemma integrable_inner_of_memLp {E Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {prob : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 prob) (hv : MemLp v 2 prob) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫) prob := by
  have hsm : AEStronglyMeasurable (fun ω ↦ ⟪u ω, v ω⟫) prob :=
    (continuous_fst.inner continuous_snd).comp_aestronglyMeasurable
      (hu.aestronglyMeasurable.prodMk hv.aestronglyMeasurable)
  have hdom : Integrable (fun ω ↦ ‖u ω‖ * ‖v ω‖) prob := hu.norm.integrable_mul hv.norm
  exact hdom.mono' hsm (Eventually.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (u ω) (v ω))

private lemma oracle_apply_stronglyMeasurable {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d)) :
    StronglyMeasurable (g x) :=
  hg.stronglyMeasurable.comp_measurable (measurable_const.prodMk measurable_id)

end Helpers

/-! ### 2. Lemma 1 (`lem:gradient_variance`): Unbiasedness, variance, second moment, projection -/

section Lemma1

/-- Lemma 1, Part 1 (measure form): stochastic gradient unbiasedness `E_μ[g(x, ξ)] = ∇F_i(x)`. -/
theorem gradVariance_unbiased_measure {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s, g x s ∂μ = gradFi x :=
  hg.integral_eq x

/-- Lemma 1, Part 1 (pushforward form): `E[g(x, ξ)] = ∇F_i(x)` when `prob.map ξ = μ`. -/
theorem gradVariance_unbiased {d : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} {μ : Measure Ωs}
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d))
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ) :
    ∫ ω, g x (ξ ω) ∂prob = gradFi x := by
  have hsm : AEStronglyMeasurable (g x) (prob.map ξ) :=
    (oracle_apply_stronglyMeasurable hg x).aestronglyMeasurable
  rw [← integral_map hξ.aemeasurable hsm, hξ_map, hg.integral_eq x]

/-- Lemma 1, Part 1 (independent random point form): when `X` is independent of `ξ`,
`E[g(X, ξ)] = E[∇F_i(X)]`. -/
theorem gradVariance_unbiased_indep {d : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} [IsProbabilityMeasure prob] {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ)
    (hgrad_lip : ∃ L : ℝ, ∀ x y, ‖gradFi x - gradFi y‖ ≤ L * ‖x - y‖)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (hXL2 : MemLp X 2 prob)
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ)
    (hIndep : IndepFun X ξ prob) :
    ∫ ω, g (X ω) (ξ ω) ∂prob = ∫ ω, gradFi (X ω) ∂prob := by
  have ⟨_, hgrad_L2⟩ := lipschitz_grad_continuous_memLp hgrad_lip hXL2
  have hInd0 : IndepFun (fun ω ↦ ((0 : EuclideanSpace ℝ (Fin d)), X ω)) ξ prob :=
    hIndep.comp (measurable_const.prodMk measurable_id) measurable_id
  have hOrac0 := oracle_indep_facts hg hgrad_lip measurable_const
    (memLp_const (μ := prob) (0 : EuclideanSpace ℝ (Fin d))) hX hXL2 hξ hξ_map hInd0
  set m : EuclideanSpace ℝ (Fin d) := ∫ ω, (g (X ω) (ξ ω) - gradFi (X ω)) ∂prob
  have hInd_m : IndepFun (fun ω ↦ (m, X ω)) ξ prob :=
    hIndep.comp (measurable_const.prodMk measurable_id) measurable_id
  have hOrac_m := oracle_indep_facts hg hgrad_lip measurable_const (memLp_const (μ := prob) m)
    hX hXL2 hξ hξ_map hInd_m
  have hm_norm : ‖m‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,
      ← integral_inner (hOrac0.2.1.integrable one_le_two) m]
    exact hOrac_m.2.2.2
  have hm_zero : ∫ ω, (g (X ω) (ξ ω) - gradFi (X ω)) ∂prob = 0 :=
    norm_eq_zero.1 (sq_eq_zero_iff.1 hm_norm)
  have hsub : ∫ ω, (g (X ω) (ξ ω) - gradFi (X ω)) ∂prob =
      (∫ ω, g (X ω) (ξ ω) ∂prob) - ∫ ω, gradFi (X ω) ∂prob :=
    integral_sub (hOrac0.1.integrable one_le_two) (hgrad_L2.integrable one_le_two)
  rw [hsub] at hm_zero
  exact sub_eq_zero.1 hm_zero

/-- Lemma 1, Part 2 (measure form): bounded variance `E_μ[‖g(x, ξ) - ∇F_i(x)‖²] ≤ σ²`. -/
theorem gradVariance_bounded_measure {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s, ‖g x s - gradFi x‖ ^ 2 ∂μ ≤ σ ^ 2 :=
  hg.variance_le x

/-- Lemma 1, Part 2 (pushforward form): `E[‖g(x, ξ) - ∇F_i(x)‖²] ≤ σ²` when `prob.map ξ = μ`. -/
theorem gradVariance_bounded {d : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} {μ : Measure Ωs}
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d))
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ) :
    ∫ ω, ‖g x (ξ ω) - gradFi x‖ ^ 2 ∂prob ≤ σ ^ 2 := by
  have hsm : AEStronglyMeasurable (fun s ↦ ‖g x s - gradFi x‖ ^ 2) (prob.map ξ) :=
    ((oracle_apply_stronglyMeasurable hg x).sub stronglyMeasurable_const).norm.pow 2
      |>.aestronglyMeasurable
  rw [← integral_map hξ.aemeasurable hsm, hξ_map]
  exact hg.variance_le x

/-- Lemma 1, Part 2 (independent random point form): when `X` is independent of `ξ`,
`E[‖g(X, ξ) - ∇F_i(X)‖²] ≤ σ²`. -/
theorem gradVariance_bounded_indep {d : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} [IsProbabilityMeasure prob] {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ)
    (hgrad_lip : ∃ L : ℝ, ∀ x y, ‖gradFi x - gradFi y‖ ≤ L * ‖x - y‖)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (hXL2 : MemLp X 2 prob)
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ)
    (hIndep : IndepFun X ξ prob) :
    ∫ ω, ‖g (X ω) (ξ ω) - gradFi (X ω)‖ ^ 2 ∂prob ≤ σ ^ 2 := by
  have hInd0 : IndepFun (fun ω ↦ ((0 : EuclideanSpace ℝ (Fin d)), X ω)) ξ prob :=
    hIndep.comp (measurable_const.prodMk measurable_id) measurable_id
  exact (oracle_indep_facts hg hgrad_lip measurable_const
    (memLp_const (μ := prob) (0 : EuclideanSpace ℝ (Fin d))) hX hXL2 hξ hξ_map hInd0).2.2.1

/-- Lemma 1, Part 3 (measure form): bounded second moment
`E_μ[‖g(x, ξ)‖²] ≤ ‖∇F_i(x)‖² + σ²`. -/
theorem gradVariance_secondMoment_measure {d : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    [IsProbabilityMeasure μ]
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ s, ‖g x s‖ ^ 2 ∂μ ≤ ‖gradFi x‖ ^ 2 + σ ^ 2 := by
  have hvar := Optimization.integral_norm_sq_eq_norm_integral_sq_add_variance (hg.memLp x)
  rw [hg.integral_eq x] at hvar
  linarith [hg.variance_le x]

/-- Lemma 1, Part 3 (pushforward form): `E[‖g(x, ξ)‖²] ≤ ‖∇F_i(x)‖² + σ²` when
`prob.map ξ = μ`. -/
theorem gradVariance_secondMoment {d : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d))
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ) :
    ∫ ω, ‖g x (ξ ω)‖ ^ 2 ∂prob ≤ ‖gradFi x‖ ^ 2 + σ ^ 2 := by
  have hsm : AEStronglyMeasurable (fun s ↦ ‖g x s‖ ^ 2) (prob.map ξ) :=
    ((oracle_apply_stronglyMeasurable hg x).norm.pow 2).aestronglyMeasurable
  rw [← integral_map hξ.aemeasurable hsm, hξ_map]
  exact gradVariance_secondMoment_measure hg x

/-- Lemma 1, Part 3 (independent random point form): when `X` is independent of `ξ`,
`E[‖g(X, ξ)‖²] ≤ E[‖∇F_i(X)‖²] + σ²`. -/
theorem gradVariance_secondMoment_indep {d : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ)
    (hgrad_lip : ∃ L : ℝ, ∀ x y, ‖gradFi x - gradFi y‖ ≤ L * ‖x - y‖)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : Measurable X) (hXL2 : MemLp X 2 prob)
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ)
    (hIndep : IndepFun X ξ prob) :
    ∫ ω, ‖g (X ω) (ξ ω)‖ ^ 2 ∂prob ≤ ∫ ω, ‖gradFi (X ω)‖ ^ 2 ∂prob + σ ^ 2 := by
  have ⟨hgrad_cont, hgrad_L2⟩ := lipschitz_grad_continuous_memLp hgrad_lip hXL2
  have hWX_indep : IndepFun (fun ω ↦ (gradFi (X ω), X ω)) ξ prob :=
    hIndep.comp (hgrad_cont.measurable.prodMk measurable_id) measurable_id
  have hOrac := oracle_indep_facts hg hgrad_lip (hgrad_cont.measurable.comp hX) hgrad_L2
    hX hXL2 hξ hξ_map hWX_indep
  have hcross : ∫ ω, ⟪gradFi (X ω), g (X ω) (ξ ω) - gradFi (X ω)⟫ ∂prob = 0 := hOrac.2.2.2
  have hsplit : (fun ω ↦ ‖g (X ω) (ξ ω)‖ ^ 2) =
      fun ω ↦ ‖gradFi (X ω)‖ ^ 2 + 2 * ⟪gradFi (X ω), g (X ω) (ξ ω) - gradFi (X ω)⟫ +
        ‖g (X ω) (ξ ω) - gradFi (X ω)‖ ^ 2 := by
    ext ω
    have hsum : g (X ω) (ξ ω) = gradFi (X ω) + (g (X ω) (ξ ω) - gradFi (X ω)) :=
      (add_sub_cancel _ _).symm
    conv_lhs => rw [hsum, norm_add_sq_real]
  have hi_grad : Integrable (fun ω ↦ ‖gradFi (X ω)‖ ^ 2) prob :=
    hgrad_L2.integrable_norm_pow (by norm_num)
  have hi_inner : Integrable (fun ω ↦ 2 * ⟪gradFi (X ω), g (X ω) (ξ ω) - gradFi (X ω)⟫) prob :=
    (integrable_inner_of_memLp hgrad_L2 hOrac.2.1).const_mul 2
  have hi_noise : Integrable (fun ω ↦ ‖g (X ω) (ξ ω) - gradFi (X ω)‖ ^ 2) prob :=
    hOrac.2.1.integrable_norm_pow (by norm_num)
  have hi1 := integral_add (hi_grad.add hi_inner) hi_noise
  have hi2 := integral_add hi_grad hi_inner
  dsimp only [Pi.add_apply] at hi1 hi2
  rw [hsplit, hi1, hi2, integral_const_mul, hcross, mul_zero, add_zero]
  linarith [hOrac.2.2.1]

/-- Lemma 1, Part 4 (fixed matrix, measure form): for any `P` with `Matrix.spectralNorm P ≤ 1`,
`E_μ[‖P(g(x, ξ) - ∇F_i(x))‖²] ≤ σ²`. -/
theorem gradVariance_projected_fixed_measure {d r : ℕ} {Ωs : Type*} [MeasurableSpace Ωs]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)} {μ : Measure Ωs}
    [IsProbabilityMeasure μ]
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin r) (Fin d) ℝ} (hP : Matrix.spectralNorm P ≤ 1) :
    ∫ s, ‖P.toEuclideanLin (g x s - gradFi x)‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  have hsub_sm : StronglyMeasurable (fun s ↦ g x s - gradFi x) :=
    (oracle_apply_stronglyMeasurable hg x).sub stronglyMeasurable_const
  have hsub_L2 : MemLp (fun s ↦ g x s - gradFi x) 2 μ :=
    (hg.memLp x).sub (memLp_const (gradFi x))
  have hsub_int : Integrable (fun s ↦ ‖g x s - gradFi x‖ ^ 2) μ :=
    hsub_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ s, ‖P.toEuclideanLin (g x s - gradFi x)‖ ^ 2 ≤ ‖g x s - gradFi x‖ ^ 2 := fun s ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_toEuclideanLin_le_of_spectralNorm_le_one hP _) 2
  have hproj_sm : AEStronglyMeasurable (fun s ↦ ‖P.toEuclideanLin (g x s - gradFi x)‖ ^ 2) μ :=
    (((continuous_toEuclideanLin_fixed P).comp_stronglyMeasurable hsub_sm).norm.pow 2)
      |>.aestronglyMeasurable
  have hproj_int : Integrable (fun s ↦ ‖P.toEuclideanLin (g x s - gradFi x)‖ ^ 2) μ :=
    hsub_int.mono' hproj_sm (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt s)
  exact (integral_mono hproj_int hsub_int hpt).trans (hg.variance_le x)

/-- Lemma 1, Part 4 (fixed matrix, pushforward form): for any `P` with
`Matrix.spectralNorm P ≤ 1`, `E[‖P(g(x, ξ) - ∇F_i(x))‖²] ≤ σ²`. -/
theorem gradVariance_projected_fixed {d r : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ωs] {prob : Measure Ω} {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin r) (Fin d) ℝ} (hP : Matrix.spectralNorm P ≤ 1)
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ) :
    ∫ ω, ‖P.toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2 ∂prob ≤ σ ^ 2 := by
  have hsm : AEStronglyMeasurable (fun s ↦ ‖P.toEuclideanLin (g x s - gradFi x)‖ ^ 2)
      (prob.map ξ) :=
    (((continuous_toEuclideanLin_fixed P).comp_stronglyMeasurable
      ((oracle_apply_stronglyMeasurable hg x).sub stronglyMeasurable_const)).norm.pow 2)
      |>.aestronglyMeasurable
  rw [← integral_map hξ.aemeasurable hsm, hξ_map]
  exact gradVariance_projected_fixed_measure hg x hP

/-- Lemma 1, Part 4 (random projector and random point): when `(P, X)` is independent of `ξ`
and `∀ ω, Matrix.spectralNorm (P ω) ≤ 1`, `E[‖(P ω)(g(X ω, ξ ω) - ∇F_i(X ω))‖²] ≤ σ²`. -/
theorem gradVariance_projected_random {d r : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ)
    (hgrad_lip : ∃ L : ℝ, ∀ x y, ‖gradFi x - gradFi y‖ ≤ L * ‖x - y‖)
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_norm : ∀ ω, Matrix.spectralNorm (P ω) ≤ 1)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_m : Measurable X) (hX_L2 : MemLp X 2 prob)
    {ξ : Ω → Ωs} (hξ_m : Measurable ξ) (hξ_map : prob.map ξ = μ)
    (hIndep : IndepFun (fun ω ↦ (P ω, X ω)) ξ prob) :
    ∫ ω, ‖(P ω).toEuclideanLin (g (X ω) (ξ ω) - gradFi (X ω))‖ ^ 2 ∂prob ≤ σ ^ 2 := by
  have ⟨hgrad_cont, _⟩ := lipschitz_grad_continuous_memLp hgrad_lip hX_L2
  have hXξ : IndepFun X ξ prob := hIndep.comp measurable_snd measurable_id
  have hInd0 : IndepFun (fun ω ↦ ((0 : EuclideanSpace ℝ (Fin d)), X ω)) ξ prob :=
    hXξ.comp (measurable_const.prodMk measurable_id) measurable_id
  have hOrac := oracle_indep_facts hg hgrad_lip measurable_const
    (memLp_const (μ := prob) (0 : EuclideanSpace ℝ (Fin d))) hX_m hX_L2 hξ_m hξ_map hInd0
  have hnoise_int : Integrable (fun ω ↦ ‖g (X ω) (ξ ω) - gradFi (X ω)‖ ^ 2) prob :=
    hOrac.2.1.integrable_norm_pow (by norm_num)
  have hnoise_m : Measurable (fun ω ↦ g (X ω) (ξ ω) - gradFi (X ω)) :=
    (hg.stronglyMeasurable.measurable.comp (hX_m.prodMk hξ_m)).sub
      (hgrad_cont.measurable.comp hX_m)
  have hproj_m : Measurable (fun ω ↦ (P ω).toEuclideanLin (g (X ω) (ξ ω) - gradFi (X ω))) :=
    measurable_toEuclideanLin_apply hP_m hnoise_m
  have hproj_sm : AEStronglyMeasurable
      (fun ω ↦ ‖(P ω).toEuclideanLin (g (X ω) (ξ ω) - gradFi (X ω))‖ ^ 2) prob :=
    ((continuous_norm.pow 2).measurable.comp hproj_m).aestronglyMeasurable
  have hpt : ∀ ω, ‖(P ω).toEuclideanLin (g (X ω) (ξ ω) - gradFi (X ω))‖ ^ 2 ≤
      ‖g (X ω) (ξ ω) - gradFi (X ω)‖ ^ 2 := fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (norm_toEuclideanLin_le_of_spectralNorm_le_one (hP_norm ω) _) 2
  have hproj_int : Integrable
      (fun ω ↦ ‖(P ω).toEuclideanLin (g (X ω) (ξ ω) - gradFi (X ω))‖ ^ 2) prob :=
    hnoise_int.mono' hproj_sm (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt ω)
  exact (integral_mono hproj_int hnoise_int hpt).trans hOrac.2.2.1

/-- Corollary of `gradVariance_projected_fixed_measure` for orthonormal-row projectors
`Pᵀ.IsOrthonormalCols`. -/
theorem gradVariance_projected_isOrthonormalCols_measure {d r : ℕ} {Ωs : Type*}
    [MeasurableSpace Ωs] {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ} {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin r) (Fin d) ℝ} (hP : Pᵀ.IsOrthonormalCols) :
    ∫ s, ‖P.toEuclideanLin (g x s - gradFi x)‖ ^ 2 ∂μ ≤ σ ^ 2 :=
  gradVariance_projected_fixed_measure hg x (spectralNorm_le_one_of_isOrthonormalCols hP)

/-- Corollary of `gradVariance_projected_fixed` for orthonormal-row projectors
`Pᵀ.IsOrthonormalCols`. -/
theorem gradVariance_projected_isOrthonormalCols {d r : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} {μ : Measure Ωs}
    [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d))
    {P : Matrix (Fin r) (Fin d) ℝ} (hP : Pᵀ.IsOrthonormalCols)
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ) :
    ∫ ω, ‖P.toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2 ∂prob ≤ σ ^ 2 :=
  gradVariance_projected_fixed hg x (spectralNorm_le_one_of_isOrthonormalCols hP) hξ hξ_map

/-- Corollary of `gradVariance_projected_random` for random orthonormal-row projectors
`(P ω)ᵀ.IsOrthonormalCols`. -/
theorem gradVariance_projected_random_isOrthonormalCols {d r : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ)
    (hgrad_lip : ∃ L : ℝ, ∀ x y, ‖gradFi x - gradFi y‖ ≤ L * ‖x - y‖)
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_m : Measurable X) (hX_L2 : MemLp X 2 prob)
    {ξ : Ω → Ωs} (hξ_m : Measurable ξ) (hξ_map : prob.map ξ = μ)
    (hIndep : IndepFun (fun ω ↦ (P ω, X ω)) ξ prob) :
    ∫ ω, ‖(P ω).toEuclideanLin (g (X ω) (ξ ω) - gradFi (X ω))‖ ^ 2 ∂prob ≤ σ ^ 2 :=
  gradVariance_projected_random hg hgrad_lip hP_m
    (fun ω ↦ spectralNorm_le_one_of_isOrthonormalCols (hP_orth ω))
    hX_m hX_L2 hξ_m hξ_map hIndep

/-- Lemma 1 (`lem:gradient_variance`): combined unbiasedness, bounded variance, bounded second
moment, and projected variance (both fixed matrix `P` and random `P` independent of `ξ` with
`Matrix.spectralNorm ≤ 1`). -/
theorem lem_gradient_variance {d : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
    {prob : Measure Ω} {μ : Measure Ωs} [IsProbabilityMeasure μ]
    {gradFi : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : IsStochasticGradOracle gradFi σ g μ) (x : EuclideanSpace ℝ (Fin d))
    {ξ : Ω → Ωs} (hξ : Measurable ξ) (hξ_map : prob.map ξ = μ) :
    (∫ ω, g x (ξ ω) ∂prob = gradFi x) ∧
      (∫ ω, ‖g x (ξ ω) - gradFi x‖ ^ 2 ∂prob ≤ σ ^ 2) ∧
      (∫ ω, ‖g x (ξ ω)‖ ^ 2 ∂prob ≤ ‖gradFi x‖ ^ 2 + σ ^ 2) ∧
      ((∀ {r : ℕ} (P : Matrix (Fin r) (Fin d) ℝ), Matrix.spectralNorm P ≤ 1 →
          ∫ ω, ‖P.toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2 ∂prob ≤ σ ^ 2) ∧
        (∀ {r : ℕ} (P : Ω → Matrix (Fin r) (Fin d) ℝ), Measurable P →
          (∀ ω, Matrix.spectralNorm (P ω) ≤ 1) → IndepFun P ξ prob →
          ∀ S : Set (Matrix (Fin r) (Fin d) ℝ), MeasurableSet S →
            ∫ ω in P ⁻¹' S, ‖(P ω).toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2 ∂prob ≤
              prob.real (P ⁻¹' S) * σ ^ 2)) := by
  refine ⟨gradVariance_unbiased hg x hξ hξ_map, gradVariance_bounded hg x hξ hξ_map,
    gradVariance_secondMoment hg x hξ hξ_map, ?_, ?_⟩
  · intro r P hP
    exact gradVariance_projected_fixed hg x hP hξ hξ_map
  · intro r P hP_m hP_norm hIndP S hS_m
    have : IsProbabilityMeasure prob := ⟨by
      rw [← Set.preimage_univ (f := ξ), ← Measure.map_apply hξ MeasurableSet.univ, hξ_map]
      exact IsProbabilityMeasure.measure_univ⟩
    have hsub_sm : StronglyMeasurable (fun s ↦ g x s - gradFi x) :=
      (oracle_apply_stronglyMeasurable hg x).sub stronglyMeasurable_const
    have hsub_int_μ : Integrable (fun s ↦ ‖g x s - gradFi x‖ ^ 2) μ :=
      ((hg.memLp x).sub (memLp_const (gradFi x))).integrable_norm_pow (by norm_num)
    have hsub_int : Integrable (fun ω ↦ ‖g x (ξ ω) - gradFi x‖ ^ 2) prob := by
      refine (integrable_map_measure (hsub_sm.norm.pow 2).aestronglyMeasurable
        hξ.aemeasurable).1 ?_
      rwa [hξ_map]
    have hnoise_m : Measurable (fun ω ↦ g x (ξ ω) - gradFi x) := hsub_sm.measurable.comp hξ
    have hproj_m : Measurable (fun ω ↦ (P ω).toEuclideanLin (g x (ξ ω) - gradFi x)) :=
      measurable_toEuclideanLin_apply hP_m hnoise_m
    have hproj_sm : AEStronglyMeasurable
        (fun ω ↦ ‖(P ω).toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2) prob :=
      ((continuous_norm.pow 2).measurable.comp hproj_m).aestronglyMeasurable
    have hpt : ∀ ω, ‖(P ω).toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2 ≤
        ‖g x (ξ ω) - gradFi x‖ ^ 2 := fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_toEuclideanLin_le_of_spectralNorm_le_one (hP_norm ω) _) 2
    have hproj_int : Integrable
        (fun ω ↦ ‖(P ω).toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2) prob :=
      hsub_int.mono' hproj_sm (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt ω)
    have hPS_m : MeasurableSet (P ⁻¹' S) := hP_m hS_m
    have hmono_set :
        ∫ ω in P ⁻¹' S, ‖(P ω).toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2 ∂prob ≤
          ∫ ω in P ⁻¹' S, ‖g x (ξ ω) - gradFi x‖ ^ 2 ∂prob :=
      setIntegral_mono hproj_int.integrableOn hsub_int.integrableOn hpt
    have hset_eq : ∫ ω in P ⁻¹' S, ‖g x (ξ ω) - gradFi x‖ ^ 2 ∂prob =
        ∫ ω, (P ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) ω * ‖g x (ξ ω) - gradFi x‖ ^ 2 ∂prob := by
      rw [← integral_indicator hPS_m]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ P ⁻¹' S
      · simp [Set.indicator_of_mem hω]
      · simp [Set.indicator_of_notMem hω]
    have hind_real : IndepFun (fun ω ↦ (P ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) ω)
        (fun ω ↦ ‖g x (ξ ω) - gradFi x‖ ^ 2) prob := by
      have hIndM : Measurable (S.indicator fun _ : Matrix (Fin r) (Fin d) ℝ ↦ (1 : ℝ)) :=
        measurable_const.indicator hS_m
      have hcomp := hIndP.comp hIndM (hsub_sm.norm.pow 2).measurable
      refine hcomp.congr (Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
      by_cases hω : P ω ∈ S <;> simp [Set.indicator, hω]
    have hPS_ind_m : Measurable ((P ⁻¹' S).indicator fun _ : Ω ↦ (1 : ℝ)) :=
      measurable_const.indicator hPS_m
    have hind_int := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind_real
      hPS_ind_m.aestronglyMeasurable ((hsub_sm.norm.pow 2).measurable.comp hξ).aestronglyMeasurable
    have hind_one : ∫ ω, (P ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) ω ∂prob = prob.real (P ⁻¹' S) := by
      rw [integral_indicator hPS_m, setIntegral_const, smul_eq_mul, mul_one]
    calc ∫ ω in P ⁻¹' S, ‖(P ω).toEuclideanLin (g x (ξ ω) - gradFi x)‖ ^ 2 ∂prob
        ≤ ∫ ω in P ⁻¹' S, ‖g x (ξ ω) - gradFi x‖ ^ 2 ∂prob := hmono_set
      _ = prob.real (P ⁻¹' S) * ∫ ω, ‖g x (ξ ω) - gradFi x‖ ^ 2 ∂prob := by
          rw [hset_eq, hind_int, hind_one]
      _ ≤ prob.real (P ⁻¹' S) * σ ^ 2 :=
          mul_le_mul_of_nonneg_left (gradVariance_bounded hg x hξ hξ_map) measureReal_nonneg

end Lemma1

/-! ### 3. Reusable Algorithm 1 noise-averaging lemmas -/

section Algorithm1NoiseAveraging

private lemma measurable_compl_localProjIterates {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    {j : Fin N} {m : Fin K} (i : Fin N) (n : ℕ) (hdisj : i ≠ j ∨ n ≤ m.1) :
    Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)]
      (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n) := by
  let S : Set (Option (Fin N × Fin K)) := {some (j, m)}ᶜ
  let mS := blockSigma (roundFamily P ξ) S
  have hP_m : Measurable[mS] P := measurable_P_blockSigma P ξ (by simp [S])
  have hxProj_m : ∀ v : EuclideanSpace ℝ (Fin d),
      Measurable[mS] (fun ω ↦ xProj (P ω) v) := fun v ↦ by
    have hfun : (fun ω ↦ xProj (P ω) v) = fun ω ↦ (P ω).toEuclideanLin v :=
      funext fun ω ↦ xProj_def _ _
    rw [hfun]
    exact measurable_toEuclideanLin_apply hP_m measurable_const
  induction n with
  | zero =>
    have h0 : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i 0) =
        fun ω ↦ xProj (P ω) x := funext fun ω ↦ localProjIterates_zero _ _ _ _ _ _ _ _
    rw [h0]
    exact hxProj_m x
  | succ n ih =>
    have ih' := ih (hdisj.imp id Nat.le_of_succ_le)
    by_cases hn : n < K
    · have hmem : some (i, (⟨n, hn⟩ : Fin K)) ∈ S := by
        intro heq
        simp only [Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at heq
        have hn_eq : n = m.1 := congrArg Fin.val heq.2
        rcases hdisj with hne | hle
        · exact hne heq.1
        · omega
      have hξn : Measurable[mS] (ξ i ⟨n, hn⟩) := measurable_xi_blockSigma P ξ hmem
      have hT : Measurable[mS]
          (fun ω ↦ (P ω)ᵀ.toEuclideanLin
            (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n)) :=
        measurable_transpose_apply_fun hP_m ih'
      have hxRes_m : Measurable[mS] (fun ω ↦ xRes (P ω) x) :=
        (continuous_xRes_apply x).measurable.comp hP_m
      have hyk := hT.add hxRes_m
      have hg_m : Measurable[mS]
          (fun ω ↦ g i ((P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i n) + xRes (P ω) x) (ξ i ⟨n, hn⟩ ω)) :=
        (hg i).measurable.comp (hyk.prodMk hξn)
      have hproj_g : Measurable[mS]
          (fun ω ↦ xProj (P ω) (g i ((P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω)
            x cClient cGlob (fun a b ↦ ξ a b ω) i n) + xRes (P ω) x) (ξ i ⟨n, hn⟩ ω))) := by
        have hfun : (fun ω ↦ xProj (P ω) (g i ((P ω)ᵀ.toEuclideanLin
              (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n) +
              xRes (P ω) x) (ξ i ⟨n, hn⟩ ω))) =
            fun ω ↦ (P ω).toEuclideanLin (g i ((P ω)ᵀ.toEuclideanLin
              (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n) +
              xRes (P ω) x) (ξ i ⟨n, hn⟩ ω)) := funext fun ω ↦ xProj_def _ _
        rw [hfun]
        exact measurable_toEuclideanLin_apply hP_m hg_m
      have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i (n + 1)) =
          fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n -
            ηl • (xProj (P ω) (g i ((P ω)ᵀ.toEuclideanLin (localProjIterates g ηl (P ω) x
              cClient cGlob (fun a b ↦ ξ a b ω) i n) + xRes (P ω) x) (ξ i ⟨n, hn⟩ ω)) -
              xProj (P ω) (cClient i) + xProj (P ω) cGlob) :=
        funext fun ω ↦ localProjIterates_succ_of_lt _ _ _ _ _ _ _ _ hn
      rw [hcongr]
      exact ih'.sub (((hproj_g.sub (hxProj_m (cClient i))).add (hxProj_m cGlob)).const_smul ηl)
    · have hcongr : (fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i (n + 1)) =
          fun ω ↦ localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n :=
        funext fun ω ↦ localProjIterates_succ_of_not_lt _ _ _ _ _ _ _ _ hn
      rw [hcongr]
      exact ih'

private lemma measurable_compl_localFullIterates {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs]
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ i : Fin N, StronglyMeasurable (Function.uncurry (g i)))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    {j : Fin N} {m : Fin K} (i : Fin N) (n : ℕ) (hdisj : i ≠ j ∨ n ≤ m.1) :
    Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)]
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n) := by
  let S : Set (Option (Fin N × Fin K)) := {some (j, m)}ᶜ
  let mS := blockSigma (roundFamily P ξ) S
  have hP_m : Measurable[mS] P := measurable_P_blockSigma P ξ (by simp [S])
  have hy := measurable_compl_localProjIterates hg ηl P x cClient cGlob ξ i n hdisj
  have hfun : (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n) =
      fun ω ↦ (P ω)ᵀ.toEuclideanLin
        (localProjIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i n) + xRes (P ω) x :=
    funext fun ω ↦ localFullIterates_def _ _ _ _ _ _ _ _ _
  rw [hfun]
  exact (measurable_transpose_apply_fun hP_m hy).add
    ((continuous_xRes_apply x).measurable.comp hP_m)

private lemma measurable_compl_localNoise_pairs {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ωs] {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    {μ : Fin N → Measure Ωs}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    (ηl : ℝ) (P : Ω → Matrix (Fin r) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) (ξ : Fin N → Fin K → Ω → Ωs)
    {i j : Fin N} {k m : Fin K} (hord : i ≠ j ∨ k.1 < m.1) :
    Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)]
        (fun ω ↦ (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k,
          localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m.1)) ∧
      Measurable[blockSigma (roundFamily P ξ) ({some (j, m)}ᶜ)]
        (fun ω ↦ ((projMat (P ω)).toEuclideanLin
            (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k),
          localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m.1)) := by
  let S : Set (Option (Fin N × Fin K)) := {some (j, m)}ᶜ
  have hg_sm : ∀ a : Fin N, StronglyMeasurable (Function.uncurry (g a)) :=
    fun a ↦ (hA2 a).stronglyMeasurable
  have hmem_ik : some (i, k) ∈ S := by
    intro heq
    simp only [Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at heq
    have hk_eq : k.1 = m.1 := congrArg Fin.val heq.2
    rcases hord with hne | hlt
    · exact hne heq.1
    · omega
  have hhy : Measurable[blockSigma (roundFamily P ξ) S]
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) :=
    measurable_compl_localFullIterates hg_sm ηl P x cClient cGlob ξ i k.1
      (hord.imp id Nat.le_of_lt)
  have hξk : Measurable[blockSigma (roundFamily P ξ) S] (ξ i k) :=
    measurable_xi_blockSigma P ξ hmem_ik
  have hW1 : Measurable[blockSigma (roundFamily P ξ) S]
      (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) := by
    have hfun : (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        fun ω ↦ g i (localFullIterates g ηl (P ω) x cClient cGlob
          (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω) -
          gradF i (localFullIterates g ηl (P ω) x cClient cGlob
            (fun a b ↦ ξ a b ω) i k.1) :=
      funext fun ω ↦ by rw [localNoise_def, localGrad_def]
    rw [hfun]
    exact ((hg_sm i).measurable.comp (hhy.prodMk hξk)).sub
      (((hasClientLipschitzGrad_iff.1 hA1) i).continuous_grad.measurable.comp hhy)
  have hP_block : Measurable[blockSigma (roundFamily P ξ) S] P :=
    measurable_P_blockSigma P ξ (by simp [S])
  have hW2 : Measurable[blockSigma (roundFamily P ξ) S]
      (fun ω ↦ (projMat (P ω)).toEuclideanLin
        (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)) :=
    measurable_projMat_apply_fun (mS := blockSigma (roundFamily P ξ) S) hP_block hW1
  have hY : Measurable[blockSigma (roundFamily P ξ) S]
      (fun ω ↦ localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m.1) :=
    measurable_compl_localFullIterates hg_sm ηl P x cClient cGlob ξ j m.1 (Or.inr le_rfl)
  exact ⟨hW1.prodMk hY, hW2.prodMk hY⟩

private lemma integral_inner_localNoise_ordered {d r N K : ℕ} {Ω Ωs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ωs] {prob : Measure Ω} [IsProbabilityMeasure prob]
    {μ : Fin N → Measure Ωs} [∀ i, IsProbabilityMeasure (μ i)]
    {L σ : ℝ} {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
    (hA1 : HasClientLipschitzGrad L F gradF)
    (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
    (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
    (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
    (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
    (hIndep : iIndepFun (roundFamily P ξ) prob)
    {i j : Fin N} {k m : Fin K} (hord : i ≠ j ∨ k.1 < m.1) :
    ∫ ω, ⟪localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k,
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m⟫ ∂prob = 0 ∧
      ∫ ω, ⟪(projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k),
        (projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫ ∂prob = 0 := by
  have hg_sm : ∀ a : Fin N, StronglyMeasurable (Function.uncurry (g a)) :=
    fun a ↦ (hA2 a).stronglyMeasurable
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hm := measurable_round_quantities hg_sm ηl x cClient cGlob hP.measurable hξ_m
  have hpairs := measurable_compl_localNoise_pairs hA1 hA2 ηl P x cClient cGlob ξ hord
  have hnot : some (j, m) ∉ ({some (j, m)}ᶜ : Set (Option (Fin N × Fin K))) :=
    Set.notMem_compl_iff.2 (Set.mem_singleton _)
  have hW1_m : Measurable
      (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) := by
    have hfun : (fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        fun ω ↦ localGrad g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k -
          gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) :=
      funext fun ω ↦ localNoise_def _ _ _ _ _ _ _ _ _ _
    rw [hfun]
    exact (hm.2.2 i k).sub
      (((hasClientLipschitzGrad_iff.1 hA1) i).continuous_grad.measurable.comp (hm.2.1 i k.1))
  have hW2_m : Measurable
      (fun ω ↦ (projMat (P ω)).toEuclideanLin
        (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)) :=
    measurable_projMat_apply_fun hP.measurable hW1_m
  have hW2_L2 : MemLp
      (fun ω ↦ (projMat (P ω)).toEuclideanLin
        (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)) 2 prob :=
    memLp_projMat_apply hP.measurable hP.isOrthonormalCols (hL2.2.2.2 i k)
  have hInd1 := indepFun_of_blockSigma_not_mem hP.measurable hξ_m hIndep hnot hpairs.1
  have hInd2 := indepFun_of_blockSigma_not_mem hP.measurable hξ_m hIndep hnot hpairs.2
  have hlip_j : ∃ c : ℝ, ∀ u v, ‖gradF j u - gradF j v‖ ≤ c * ‖u - v‖ :=
    ⟨L, ((hasClientLipschitzGrad_iff.1 hA1) j).lipschitz⟩
  have hOrac1 := oracle_indep_facts (hA2 j) hlip_j hW1_m (hL2.2.2.2 i k)
    (hm.2.1 j m.1) (hL2.2.1 j m.1) (hξ_m j m) (hξ_map j m) hInd1
  have hOrac2 := oracle_indep_facts (hA2 j) hlip_j hW2_m hW2_L2
    (hm.2.1 j m.1) (hL2.2.1 j m.1) (hξ_m j m) (hξ_map j m) hInd2
  have hnoise_jm : ∀ ω, g j (localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) j m.1) (ξ j m ω) -
      gradF j (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m.1) =
      localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m := fun ω ↦ by
    rw [localNoise_def, localGrad_def]
  have h1 : ∫ ω, ⟪localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k,
      localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m⟫ ∂prob = 0 := by
    have h := hOrac1.2.2.2
    simp_rw [hnoise_jm] at h
    exact h
  have h2 : ∫ ω, ⟪(projMat (P ω)).toEuclideanLin
        (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k),
      (projMat (P ω)).toEuclideanLin
        (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫ ∂prob = 0 := by
    have hcongr : (fun ω ↦ ⟪(projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k),
        (projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫) =
        fun ω ↦ ⟪(projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k),
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m⟫ := by
      ext ω
      rw [← inner_projMat_left (P ω), projMat_projMat (hP.isOrthonormalCols ω)]
    rw [hcongr]
    have h := hOrac2.2.2.2
    simp_rw [hnoise_jm] at h
    exact h
  exact ⟨h1, h2⟩

private lemma integral_norm_inv_card_smul_sum_sq_le {E Ω ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ω] {prob : Measure Ω} [Fintype ι]
    {Z : ι → Ω → E} {σ : ℝ} (hcard : 0 < Fintype.card ι)
    (hZ_L2 : ∀ a : ι, MemLp (Z a) 2 prob)
    (hZ_orth : ∀ a b : ι, a ≠ b → ∫ ω, ⟪Z a ω, Z b ω⟫ ∂prob = 0)
    (hZ_var : ∀ a : ι, ∫ ω, ‖Z a ω‖ ^ 2 ∂prob ≤ σ ^ 2) :
    ∫ ω, ‖((Fintype.card ι : ℝ)⁻¹ • ∑ a : ι, Z a ω)‖ ^ 2 ∂prob ≤
      σ ^ 2 / Fintype.card ι := by
  have hc_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hcard
  have hc_ne : (Fintype.card ι : ℝ) ≠ 0 := hc_pos.ne'
  have hscale : (fun ω ↦ ‖((Fintype.card ι : ℝ)⁻¹ • ∑ a : ι, Z a ω)‖ ^ 2) =
      fun ω ↦ ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ‖∑ a : ι, Z a ω‖ ^ 2 := by
    ext ω
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_pos.le), mul_pow]
  have hsum_eq : (fun ω ↦ ‖∑ a : ι, Z a ω‖ ^ 2) =
      fun ω ↦ ∑ a : ι, ∑ b : ι, ⟪Z a ω, Z b ω⟫ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun a _ ↦ inner_sum _ _ _
  have hab_int : ∀ a b : ι, Integrable (fun ω ↦ ⟪Z a ω, Z b ω⟫) prob :=
    fun a b ↦ integrable_inner_of_memLp (hZ_L2 a) (hZ_L2 b)
  rw [hscale, integral_const_mul, hsum_eq,
    integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hab_int a b]
  have hsum_le : ∑ a : ι, ∫ ω, ∑ b : ι, ⟪Z a ω, Z b ω⟫ ∂prob ≤ Fintype.card ι * σ ^ 2 := by
    calc ∑ a : ι, ∫ ω, ∑ b : ι, ⟪Z a ω, Z b ω⟫ ∂prob
        = ∑ a : ι, ∑ b : ι, ∫ ω, ⟪Z a ω, Z b ω⟫ ∂prob :=
          Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hab_int a b
      _ = ∑ a : ι, ∫ ω, ‖Z a ω‖ ^ 2 ∂prob := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a (fun b _ hba ↦ hZ_orth a b hba.symm) (by simp)]
          simp_rw [real_inner_self_eq_norm_sq]
      _ ≤ ∑ _a : ι, σ ^ 2 := Finset.sum_le_sum fun a _ ↦ hZ_var a
      _ = Fintype.card ι * σ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg (Fintype.card ι : ℝ)⁻¹)
  calc ((Fintype.card ι : ℝ)⁻¹) ^ 2 * ∑ a : ι, ∫ ω, ∑ b : ι, ⟪Z a ω, Z b ω⟫ ∂prob
      ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 * (Fintype.card ι * σ ^ 2) := hmul
    _ = σ ^ 2 / Fintype.card ι := by field_simp [hc_ne]

/-- Contraction in expectation under the random orthogonal projector `projMat (P ω)`. -/
theorem integral_norm_projMat_sq_le {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {prob : Measure Ω}
    {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP_m : Measurable P)
    (hP_orth : ∀ ω, (P ω)ᵀ.IsOrthonormalCols)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 prob) :
    ∫ ω, ‖(projMat (P ω)).toEuclideanLin (v ω)‖ ^ 2 ∂prob ≤ ∫ ω, ‖v ω‖ ^ 2 ∂prob := by
  have hv_sq : Integrable (fun ω ↦ ‖v ω‖ ^ 2) prob := hv.integrable_norm_pow (by norm_num)
  have hproj_L2 : MemLp (fun ω ↦ (projMat (P ω)).toEuclideanLin (v ω)) 2 prob :=
    memLp_projMat_apply hP_m hP_orth hv
  have hproj_sq : Integrable (fun ω ↦ ‖(projMat (P ω)).toEuclideanLin (v ω)‖ ^ 2) prob :=
    hproj_L2.integrable_norm_pow (by norm_num)
  refine integral_mono hproj_sq hv_sq fun ω ↦ ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_projMat_le (hP_orth ω) (v ω)) 2

section RoundNoise

variable {d r N K : ℕ} {Ω Ωs : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs]
  {prob : Measure Ω} [IsProbabilityMeasure prob] {μ : Fin N → Measure Ωs}
  [∀ i, IsProbabilityMeasure (μ i)] {L σ : ℝ}
  {F : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {g : Fin N → EuclideanSpace ℝ (Fin d) → Ωs → EuclideanSpace ℝ (Fin d)}
  (hA1 : HasClientLipschitzGrad L F gradF)
  (hA2 : ∀ i, IsStochasticGradOracle (gradF i) σ (g i) (μ i))
  {P : Ω → Matrix (Fin r) (Fin d) ℝ} (hP : IsRandomSubspaceProjector r d P prob)
  (ηl : ℝ) (x : EuclideanSpace ℝ (Fin d)) (cClient : Fin N → EuclideanSpace ℝ (Fin d))
  (cGlob : EuclideanSpace ℝ (Fin d)) {ξ : Fin N → Fin K → Ω → Ωs}
  (hξ_m : ∀ i k, Measurable (ξ i k)) (hξ_map : ∀ i k, prob.map (ξ i k) = μ i)
  (hIndep : iIndepFun (roundFamily P ξ) prob)

include hA1 hA2 hP hξ_m hξ_map hIndep

/-- Pointwise second-moment bound for each local gradient noise vector `‖ξ_i^{t,k}‖² ≤ σ²` in
expectation. -/
theorem integral_norm_localNoise_sq_le (i : Fin N) (k : Fin K) :
    ∫ ω, ‖localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k‖ ^ 2 ∂prob ≤
      σ ^ 2 := by
  have hg_sm : ∀ a : Fin N, StronglyMeasurable (Function.uncurry (g a)) :=
    fun a ↦ (hA2 a).stronglyMeasurable
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hm := measurable_round_quantities hg_sm ηl x cClient cGlob hP.measurable hξ_m
  have hind := indepFun_localFullIterates_prod_P_noise hg_sm ηl x cClient cGlob
    hP.measurable hξ_m hIndep i i k.1 k (Or.inr le_rfl)
  have hY_ind : IndepFun (fun ω ↦ ((0 : EuclideanSpace ℝ (Fin d)),
      localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1)) (ξ i k) prob :=
    hind.comp (measurable_const.prodMk measurable_fst) measurable_id
  have hlip_i : ∃ c : ℝ, ∀ u v, ‖gradF i u - gradF i v‖ ≤ c * ‖u - v‖ :=
    ⟨L, ((hasClientLipschitzGrad_iff.1 hA1) i).lipschitz⟩
  have hOrac := oracle_indep_facts (hA2 i) hlip_i measurable_const
    (memLp_const (μ := prob) (0 : EuclideanSpace ℝ (Fin d)))
    (hm.2.1 i k.1) (hL2.2.1 i k.1) (hξ_m i k) (hξ_map i k) hY_ind
  have hnoise_ik : ∀ ω, g i (localFullIterates g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω) i k.1) (ξ i k ω) -
      gradF i (localFullIterates g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k.1) =
      localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k := fun ω ↦ by
    rw [localNoise_def, localGrad_def]
  have h := hOrac.2.2.1
  simp_rw [hnoise_ik] at h
  exact h

private lemma integral_inner_localNoise_both {i j : Fin N} {k m : Fin K}
    (hne : (i, k) ≠ (j, m)) :
    ∫ ω, ⟪localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k,
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m⟫ ∂prob = 0 ∧
      ∫ ω, ⟪(projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k),
        (projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫ ∂prob = 0 := by
  by_cases h1 : i ≠ j ∨ k.1 < m.1
  · exact integral_inner_localNoise_ordered hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep h1
  · have h2 : j ≠ i ∨ m.1 < k.1 := by
      push Not at h1
      have hij : i = j := h1.1
      subst hij
      have hkm : k ≠ m := fun hkm ↦ hne (by rw [hkm])
      exact Or.inr (lt_of_le_of_ne h1.2 (fun hval ↦ hkm (Fin.ext hval.symm)))
    have hord := integral_inner_localNoise_ordered hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep h2
    refine ⟨?_, ?_⟩
    · simpa only [real_inner_comm] using hord.1
    · simpa only [real_inner_comm] using hord.2

/-- Cross-term orthogonality `E[⟪ξ_i^{t,k}, ξ_j^{t,m}⟫] = 0` for `(i, k) ≠ (j, m)`. -/
theorem integral_inner_localNoise_eq_zero {i j : Fin N} {k m : Fin K}
    (hne : (i, k) ≠ (j, m)) :
    ∫ ω, ⟪localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k,
      localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m⟫ ∂prob = 0 :=
  (integral_inner_localNoise_both hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep hne).1

/-- Projected cross-term orthogonality `E[⟪𝒫 ξ_i^{t,k}, 𝒫 ξ_j^{t,m}⟫] = 0` for
`(i, k) ≠ (j, m)`. -/
theorem integral_inner_projMat_localNoise_eq_zero {i j : Fin N} {k m : Fin K}
    (hne : (i, k) ≠ (j, m)) :
    ∫ ω, ⟪(projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k),
        (projMat (P ω)).toEuclideanLin
          (localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) j m)⟫ ∂prob = 0 :=
  (integral_inner_localNoise_both hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep hne).2

/-- Per-client averaged local noise variance `E[‖K⁻¹ ∑_k ξ_i^{t,k}‖²] ≤ σ² / K`. -/
theorem integral_norm_clientNoise_avg_sq (hK : 0 < K) (i : Fin N) :
    ∫ ω, ‖(K : ℝ)⁻¹ • ∑ k : Fin K,
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k‖ ^ 2 ∂prob ≤
      σ ^ 2 / K := by
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hbd := integral_norm_inv_card_smul_sum_sq_le
    (Z := fun k ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)
    (σ := σ) (by simpa only [Fintype.card_fin] using hK)
    (fun k ↦ hL2.2.2.2 i k)
    (fun k m hkm ↦ integral_inner_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep (fun h ↦ hkm (congrArg Prod.snd h)))
    (fun k ↦ integral_norm_localNoise_sq_le hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep i k)
  simpa only [Fintype.card_fin] using hbd

/-- Projected per-client averaged local noise variance
`E[‖𝒫 (K⁻¹ ∑_k ξ_i^{t,k})‖²] ≤ σ² / K`. -/
theorem integral_norm_projMat_clientNoise_avg_sq (hK : 0 < K) (i : Fin N) :
    ∫ ω, ‖(projMat (P ω)).toEuclideanLin ((K : ℝ)⁻¹ • ∑ k : Fin K,
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k)‖ ^ 2 ∂prob ≤
      σ ^ 2 / K := by
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have hsum_L2 : MemLp (fun ω ↦ (K : ℝ)⁻¹ • ∑ k : Fin K,
      localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) 2 prob := by
    have hfun : (fun ω ↦ ∑ k : Fin K,
          localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        ∑ k ∈ (Finset.univ : Finset (Fin K)),
          fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k :=
      funext fun ω ↦ by simp
    refine MemLp.const_smul ?_ (K : ℝ)⁻¹
    rw [hfun]
    exact memLp_finsetSum' Finset.univ fun k _ ↦ hL2.2.2.2 i k
  exact (integral_norm_projMat_sq_le hP.measurable hP.isOrthonormalCols hsum_L2).trans
    (integral_norm_clientNoise_avg_sq hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep hK i)

/-- Globally averaged local noise variance `E[‖ξ̄_t‖²] ≤ σ² / (N K)`. -/
theorem integral_norm_avgLocalNoise_sq (hN : 0 < N) (hK : 0 < K) :
    ∫ ω, ‖avgLocalNoise gradF g ηl (P ω) x cClient cGlob
        (fun a b ↦ ξ a b ω)‖ ^ 2 ∂prob ≤
      σ ^ 2 / ((N : ℝ) * K) := by
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have havg_eq : ∀ ω, avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) =
      (Fintype.card (Fin N × Fin K) : ℝ)⁻¹ • ∑ p : Fin N × Fin K,
        localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) p.1 p.2 := fun ω ↦ by
    rw [avgLocalNoise_def, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_mul]
  have hcard : 0 < Fintype.card (Fin N × Fin K) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_pos hN hK
  have hbd := integral_norm_inv_card_smul_sum_sq_le
    (Z := fun p : Fin N × Fin K ↦ fun ω ↦
      localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) p.1 p.2)
    (σ := σ) hcard
    (fun p ↦ hL2.2.2.2 p.1 p.2)
    (fun p q hpq ↦ integral_inner_localNoise_eq_zero hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep hpq)
    (fun p ↦ integral_norm_localNoise_sq_le hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep p.1 p.2)
  simp_rw [havg_eq]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using hbd

/-- Projected globally averaged local noise variance `E[‖𝒫 ξ̄_t‖²] ≤ σ² / (N K)`. -/
theorem integral_norm_projMat_avgLocalNoise_sq (hN : 0 < N) (hK : 0 < K) :
    ∫ ω, ‖(projMat (P ω)).toEuclideanLin
        (avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω))‖ ^ 2 ∂prob ≤
      σ ^ 2 / ((N : ℝ) * K) := by
  have hL2 := round_memLp_iterates hA1 hA2 hP ηl x cClient cGlob hξ_m hξ_map hIndep
  have havg_L2 : MemLp (fun ω ↦ avgLocalNoise gradF g ηl (P ω) x cClient cGlob
      (fun a b ↦ ξ a b ω)) 2 prob := by
    have hfun : (fun ω ↦ avgLocalNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω)) =
        fun ω ↦ ((N : ℝ) * K)⁻¹ • ∑ i : Fin N, ∑ k : Fin K,
          localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k :=
      funext fun ω ↦ avgLocalNoise_def _ _ _ _ _ _ _ _
    rw [hfun]
    refine MemLp.const_smul ?_ ((N : ℝ) * K)⁻¹
    have hsum : (fun ω ↦ ∑ i : Fin N, ∑ k : Fin K,
          localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k) =
        ∑ i ∈ (Finset.univ : Finset (Fin N)), ∑ k ∈ (Finset.univ : Finset (Fin K)),
          fun ω ↦ localNoise gradF g ηl (P ω) x cClient cGlob (fun a b ↦ ξ a b ω) i k := by
      ext ω
      simp
    rw [hsum]
    exact memLp_finsetSum' Finset.univ fun i _ ↦
      memLp_finsetSum' Finset.univ fun k _ ↦ hL2.2.2.2 i k
  exact (integral_norm_projMat_sq_le hP.measurable hP.isOrthonormalCols havg_L2).trans
    (integral_norm_avgLocalNoise_sq hA1 hA2 hP ηl x cClient cGlob
      hξ_m hξ_map hIndep hN hK)

end RoundNoise

end Algorithm1NoiseAveraging

end Papers.arxiv_2604_25467

end
