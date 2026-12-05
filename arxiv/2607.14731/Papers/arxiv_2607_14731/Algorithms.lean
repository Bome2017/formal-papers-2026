module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Kshitij Patel, Rustem Islamov,
   Sebastian U Stich, Aurelien Lucchi, Eduard Gorbunov, Lingxiao Wang, "What's in a Smoothness
   Constant? Tighter Rates for Local SGD with Bounded Second-order Heterogeneity",
   arXiv:2607.14731 (v1), https://arxiv.org/abs/2607.14731v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2607_14731.Heterogeneity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Intermittent-Communication Algorithms, Product Sample Laws, and Filtration Tower Law

This module formalizes the cross-client product law `\bigotimes_{m=1}^M \mathcal{D}_m`, independent
zero-mean variance reduction (`\sigma^2 / M`), multi-step sample histories `\mathcal{H}_t` with
measure-preserving prefix projections and the Fubini tower identity, and the intermittent
communication optimization algorithms from `arXiv:2607.14731v1` (vanilla Local SGD, two-step-size
Local SGD / Federated Averaging with server step-size `\beta` and `\beta = 1` equivalence,
deterministic Local SGD bridge, and Large Mini-batch SGD), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_14731.StepSample`, `Papers.arxiv_2607_14731.ProblemInstance.stepLaw`,
  `Papers.arxiv_2607_14731.integral_inner_indep_eq_zero`,
  `Papers.arxiv_2607_14731.integral_norm_finAvgVec_indep_sq`: cross-client product measure and
  exact `\sigma^2 / M` variance reduction across independent clients.
* `Papers.arxiv_2607_14731.SampleHist`, `Papers.arxiv_2607_14731.ProblemInstance.histLaw`,
  `Papers.arxiv_2607_14731.histInit`, `Papers.arxiv_2607_14731.histLast`,
  `Papers.arxiv_2607_14731.histSnoc`, `Papers.arxiv_2607_14731.histPrefix`,
  `Papers.arxiv_2607_14731.InProblemClassAt.integral_histLaw_succ`: natural filtration sample
  histories `\mathcal{H}_t`, measure-preserving prefix maps, and Fubini tower expectation.
* `Papers.arxiv_2607_14731.commRound`, `Papers.arxiv_2607_14731.localSGD`,
  `Papers.arxiv_2607_14731.ghostIter`, `Papers.arxiv_2607_14731.localSGDOutput`,
  `Papers.arxiv_2607_14731.twoStepLocalSGD`, `Papers.arxiv_2607_14731.detLocalSGD`,
  `Papers.arxiv_2607_14731.minibatchSGD`: synchronization schedule `\delta(t)`, vanilla Local SGD,
  universal ghost-iterate recursion, Algorithm 1 `\beta = 1` equivalence, deterministic bridge, and
  Algorithm 2 Large Mini-batch SGD.

## Source correspondence

From `neurips_2026.tex` (`arXiv:2607.14731v1`):
* Section 2.1, Eq. & Algorithms 1–2: Local SGD, Federated Averaging with server step-size
  `\beta`, and Large
  Mini-batch SGD.
* Appendix A (`neurips_2026.tex:1054–1090`): ghost iterate `\bar{x}_t` and filtration
  `\mathcal{H}_t`.
-/

public section

namespace Papers.arxiv_2607_14731

open MeasureTheory Set Finset
open scoped RealInnerProductSpace BigOperators

/-! ### 1. Cross-Client Product Measure and Independent Variance Reduction -/

/-- One synchronous round of independent client data draws `(z^1, \dots, z^M) \in \mathcal{Z}^M`. -/
abbrev StepSample (M : ℕ) (𝒵 : Type*) := Fin M → 𝒵

section StepLaw

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Product probability law `\bigotimes_{m=1}^M \mathcal{D}_m` of one step of independent client
samples. -/
noncomputable def ProblemInstance.stepLaw (P : ProblemInstance M d 𝒵) :
    Measure (StepSample M 𝒵) :=
  Measure.pi P.dist

/-- Definitional unfolding of `ProblemInstance.stepLaw`. -/
theorem ProblemInstance.stepLaw_def (P : ProblemInstance M d 𝒵) :
    P.stepLaw = Measure.pi P.dist := by rfl

/-- Helper scaling Bochner integrability on `EuclideanSpace ℝ (Fin d)` without altering topological
typeclass instances. -/
theorem integrable_const_smul_euclidean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (c : ℝ) {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Integrable g μ) :
    Integrable (fun ω ↦ c • g ω) μ := by
  simpa only [smul_apply, ContinuousLinearMap.id_apply] using
    (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp hg

/-- Helper scaling measurability on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_const_smul_euclidean {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ) {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Measurable g) :
    Measurable (fun ω ↦ c • g ω) :=
  ((c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).continuous.measurable).comp hg

/-- Cross-client orthogonality: under a product of probability measures `\bigotimes_m \mu_m`, two
square-integrable vector fields on distinct coordinates `m₁ ≠ m₂` with `\mathbb{E}[\xi_{m₁}] = 0`
have zero expected inner product. -/
theorem integral_inner_indep_eq_zero {μ : Fin M → Measure 𝒵} [∀ m, IsProbabilityMeasure (μ m)]
    {ξ : Fin M → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hξ_meas : ∀ m, Measurable (ξ m))
    (hξ_sq : ∀ m, Integrable (fun u ↦ ‖ξ m u‖ ^ 2) (μ m))
    {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂)
    (hzero : ∫ u, ξ m₁ u ∂(μ m₁) = 0) :
    ∫ z : StepSample M 𝒵, ⟪ξ m₁ (z m₁), ξ m₂ (z m₂)⟫ ∂(Measure.pi μ) = 0 := by
  have hξ_int : ∀ m, Integrable (ξ m) (μ m) := fun m ↦
    integrable_of_integrable_norm_sq (hξ_meas m).aestronglyMeasurable (hξ_sq m)
  have hcoord_eq : ∀ (v : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      v j = innerSL ℝ (EuclideanSpace.single j (1 : ℝ)) v := fun v j ↦ by
    simp [PiLp.inner_apply, EuclideanSpace.single]
  have hcoord_int : ∀ (m : Fin M) (j : Fin d), Integrable (fun u ↦ ξ m u j) (μ m) := fun m j ↦ by
    simp_rw [hcoord_eq _ j]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).integrable_comp (hξ_int m)
  have hcoord_zero : ∀ j : Fin d, ∫ u, ξ m₁ u j ∂(μ m₁) = 0 := fun j ↦ by
    simp_rw [hcoord_eq _ j]
    rw [(innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).integral_comp_comm (hξ_int m₁), hzero]
    simp
  have hprod_term : ∀ j : Fin d,
      Integrable (fun z : StepSample M 𝒵 ↦ ξ m₂ (z m₂) j * ξ m₁ (z m₁) j) (Measure.pi μ) ∧
        ∫ z : StepSample M 𝒵, ξ m₂ (z m₂) j * ξ m₁ (z m₁) j ∂(Measure.pi μ) = 0 := fun j ↦ by
    let f : Fin M → 𝒵 → ℝ := fun m u ↦
      if m = m₁ then ξ m₁ u j else if m = m₂ then ξ m₂ u j else 1
    have hf_int : ∀ m, Integrable (f m) (μ m) := fun m ↦ by
      by_cases h1 : m = m₁
      · subst h1; simpa [f] using hcoord_int m j
      · by_cases h2 : m = m₂
        · subst h2; simpa [f, h1] using hcoord_int m j
        · simp [f, h1, h2]
    have hprod_eq : (fun z : StepSample M 𝒵 ↦ ξ m₂ (z m₂) j * ξ m₁ (z m₁) j) =
        fun z ↦ ∏ m : Fin M, f m (z m) := by
      ext z
      rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ f m (z m)) (Finset.mem_univ m₁),
        ← Finset.mul_prod_erase (Finset.univ.erase m₁) (fun m ↦ f m (z m))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m₂⟩)]
      have hrest : ∏ m ∈ (Finset.univ.erase m₁).erase m₂, f m (z m) = 1 := by
        refine Finset.prod_eq_one fun m hm ↦ ?_
        have hm2 : m ≠ m₂ := (Finset.mem_erase.mp hm).1
        have hm1 : m ≠ m₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        simp [f, hm1, hm2]
      rw [hrest, mul_one]; simp [f, hne.symm, mul_comm]
    refine ⟨hprod_eq ▸ Integrable.fintype_prod hf_int, ?_⟩
    rw [hprod_eq, integral_fintype_prod_eq_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ m₁) ?_
    simpa [f] using hcoord_zero j
  have hexp : (fun z : StepSample M 𝒵 ↦ ⟪ξ m₁ (z m₁), ξ m₂ (z m₂)⟫) =
      fun z ↦ ∑ j : Fin d, ξ m₂ (z m₂) j * ξ m₁ (z m₁) j := by
    ext z; simp [PiLp.inner_apply]
  rw [hexp, integral_finsetSum Finset.univ fun j _ ↦ (hprod_term j).1]
  exact Finset.sum_eq_zero fun j _ ↦ (hprod_term j).2

/-- **Exact cross-client variance identity**: for independent zero-mean client vectors `\xi_m`,
`\mathbb{E}[‖\frac{1}{M}\sum_{m=1}^M \xi_m(z^m)‖^2] = \frac{1}{M^2} \sum_{m=1}^M
\mathbb{E}[‖\xi_m‖^2]`. -/
theorem integral_norm_finAvgVec_indep_sq {μ : Fin M → Measure 𝒵} [∀ m, IsProbabilityMeasure (μ m)]
    {ξ : Fin M → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hξ_meas : ∀ m, Measurable (ξ m))
    (hξ_sq : ∀ m, Integrable (fun u ↦ ‖ξ m u‖ ^ 2) (μ m))
    (hzero : ∀ m, ∫ u, ξ m u ∂(μ m) = 0) :
    ∫ z : StepSample M 𝒵, ‖finAvgVec (fun m : Fin M ↦ ξ m (z m))‖ ^ 2 ∂(Measure.pi μ) =
      (Fintype.card (Fin M) : ℝ)⁻¹ * finAvg (fun m : Fin M ↦ ∫ u, ‖ξ m u‖ ^ 2 ∂(μ m)) := by
  let sq_fn : Fin M → 𝒵 → ℝ := fun m u ↦ ‖ξ m u‖ ^ 2
  have heval_sq : ∀ m : Fin M,
      Integrable (fun z : StepSample M 𝒵 ↦ ‖ξ m (z m)‖ ^ 2) (Measure.pi μ) := fun m ↦
    integrable_comp_eval (X := fun _ : Fin M ↦ 𝒵) (μ := μ) (i := m) (f := sq_fn m) (hξ_sq m)
  have heval_meas : ∀ m : Fin M, Measurable fun z : StepSample M 𝒵 ↦ ξ m (z m) :=
    fun m ↦ (hξ_meas m).comp (measurable_pi_apply m)
  have hinn_int : ∀ m₁ m₂ : Fin M,
      Integrable (fun z : StepSample M 𝒵 ↦ ⟪ξ m₁ (z m₁), ξ m₂ (z m₂)⟫) (Measure.pi μ) :=
    fun m₁ m₂ ↦ integrable_inner_of_integrable_norm_sq (heval_meas m₁) (heval_meas m₂)
      (heval_sq m₁) (heval_sq m₂)
  have hexp : (fun z : StepSample M 𝒵 ↦ ‖finAvgVec (fun m : Fin M ↦ ξ m (z m))‖ ^ 2) =
      fun z ↦ ((Fintype.card (Fin M) : ℝ)⁻¹) ^ 2 *
        ∑ m₁ : Fin M, ∑ m₂ : Fin M, ⟪ξ m₁ (z m₁), ξ m₂ (z m₂)⟫ := by
    ext z
    rw [← real_inner_self_eq_norm_sq, finAvgVec_def, real_inner_smul_left, real_inner_smul_right,
      sum_inner]
    simp_rw [inner_sum]; ring
  rw [hexp, integral_const_mul, integral_finsetSum Finset.univ fun m₁ _ ↦
    integrable_finsetSum Finset.univ fun m₂ _ ↦ hinn_int m₁ m₂]
  have hrow : ∀ m₁ : Fin M,
      ∫ z : StepSample M 𝒵, (∑ m₂ : Fin M, ⟪ξ m₁ (z m₁), ξ m₂ (z m₂)⟫) ∂(Measure.pi μ) =
        ∫ u, ‖ξ m₁ u‖ ^ 2 ∂(μ m₁) := fun m₁ ↦ by
    rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hinn_int m₁ m₂,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m₁)]
    have hoff : ∑ m₂ ∈ Finset.univ.erase m₁,
        ∫ z : StepSample M 𝒵, ⟪ξ m₁ (z m₁), ξ m₂ (z m₂)⟫ ∂(Measure.pi μ) = 0 :=
      Finset.sum_eq_zero fun m₂ hm₂ ↦
        integral_inner_indep_eq_zero hξ_meas hξ_sq (Finset.ne_of_mem_erase hm₂).symm (hzero m₁)
    rw [hoff, add_zero]
    have hdiag : (fun z : StepSample M 𝒵 ↦ ⟪ξ m₁ (z m₁), ξ m₁ (z m₁)⟫) =
        fun z ↦ sq_fn m₁ (z m₁) := funext fun z ↦ real_inner_self_eq_norm_sq _
    rw [hdiag]
    exact integral_comp_eval (X := fun _ : Fin M ↦ 𝒵) (μ := μ) (i := m₁) (f := sq_fn m₁)
      (((hξ_meas m₁).norm.pow_const 2).aestronglyMeasurable)
  simp_rw [hrow, finAvg_def]; ring

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- Under `InProblemClassAt`, `P.stepLaw` is a probability measure. -/
theorem isProbabilityMeasure_stepLaw (h : InProblemClassAt P H B σ xStar) :
    IsProbabilityMeasure P.stepLaw := by
  have := h.isProbabilityMeasure
  rw [ProblemInstance.stepLaw_def]; infer_instance

/-- Coordinate evaluation of a `P.dist m`-integrable function is integrable under `P.stepLaw`. -/
theorem integrable_stepLaw_eval (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    {E : Type*} [NormedAddCommGroup E] {g : 𝒵 → E} (hg : Integrable g (P.dist m)) :
    Integrable (fun z : StepSample M 𝒵 ↦ g (z m)) P.stepLaw := by
  have := h.isProbabilityMeasure
  exact integrable_comp_eval hg

/-- Coordinate evaluation preserves Bochner integrals under `P.stepLaw`. -/
theorem integral_stepLaw_eval (h : InProblemClassAt P H B σ xStar) (m : Fin M)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : 𝒵 → E}
    (hg : AEStronglyMeasurable g (P.dist m)) :
    ∫ z : StepSample M 𝒵, g (z m) ∂P.stepLaw = ∫ u, g u ∂(P.dist m) := by
  have := h.isProbabilityMeasure
  exact integral_comp_eval hg

/-- Unbiasedness and integrability of the cross-client averaged stochastic gradient at any tuple of
client iterates `x : Fin M → EuclideanSpace ℝ (Fin d)`. -/
theorem integral_finAvgVec_gradLoss (h : InProblemClassAt P H B σ xStar)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : StepSample M 𝒵 ↦ finAvgVec (fun m ↦ P.gradLoss (x m) (z m))) P.stepLaw ∧
      ∫ z : StepSample M 𝒵, finAvgVec (fun m ↦ P.gradLoss (x m) (z m)) ∂P.stepLaw =
        finAvgVec (fun m ↦ P.gradF m (x m)) := by
  have hm_int : ∀ m : Fin M,
      Integrable (fun z : StepSample M 𝒵 ↦ P.gradLoss (x m) (z m)) P.stepLaw :=
    fun m ↦ h.integrable_stepLaw_eval m (h.integrable_gradLoss m (x m))
  have hsum_int : Integrable (fun z : StepSample M 𝒵 ↦ ∑ m : Fin M, P.gradLoss (x m) (z m))
      P.stepLaw := integrable_finsetSum Finset.univ fun m _ ↦ hm_int m
  refine ⟨?_, ?_⟩
  · simpa only [finAvgVec_def] using
      integrable_const_smul_euclidean (Fintype.card (Fin M) : ℝ)⁻¹ hsum_int
  · simp only [finAvgVec_def]
    rw [integral_smul, integral_finsetSum Finset.univ fun m _ ↦ hm_int m]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [h.integral_stepLaw_eval m (h.measurable_gradLoss_at (x m)).aestronglyMeasurable,
      h.unbiased m (x m)]

/-- **Cross-client variance reduction (`\sigma^2 / M`)**: at any fixed client iterate tuple `x`,
the cross-client average stochastic gradient noise has second moment at most `\sigma^2 / M`. -/
theorem integral_norm_finAvgVec_noise_sq_le (h : InProblemClassAt P H B σ xStar)
    (x : Fin M → EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z : StepSample M 𝒵 ↦
        ‖finAvgVec (fun m ↦ P.gradLoss (x m) (z m) - P.gradF m (x m))‖ ^ 2) P.stepLaw ∧
      ∫ z : StepSample M 𝒵,
        ‖finAvgVec (fun m ↦ P.gradLoss (x m) (z m) - P.gradF m (x m))‖ ^ 2 ∂P.stepLaw ≤
        σ ^ 2 / M := by
  have := h.isProbabilityMeasure
  have : Nonempty (Fin M) := h.nonempty_finM
  let ξ : Fin M → 𝒵 → EuclideanSpace ℝ (Fin d) := fun m u ↦ P.gradLoss (x m) u - P.gradF m (x m)
  have hξ_meas : ∀ m, Measurable (ξ m) :=
    fun m ↦ (h.measurable_gradLoss_at (x m)).sub measurable_const
  have hξ_sq : ∀ m, Integrable (fun u ↦ ‖ξ m u‖ ^ 2) (P.dist m) :=
    fun m ↦ h.integrable_noise_sq m (x m)
  have hint : Integrable (fun z : StepSample M 𝒵 ↦ ‖finAvgVec (fun m ↦ ξ m (z m))‖ ^ 2)
      P.stepLaw := by
    have hsum : Integrable (fun z : StepSample M 𝒵 ↦ finAvg (fun m ↦ ‖ξ m (z m)‖ ^ 2))
        P.stepLaw := by
      simp only [finAvg_def]
      exact (integrable_finsetSum Finset.univ fun m _ ↦
        h.integrable_stepLaw_eval m (hξ_sq m)).const_mul _
    refine hsum.mono' ?_ (Filter.Eventually.of_forall fun z ↦ ?_)
    · have hm_sum : Measurable fun z : StepSample M 𝒵 ↦ ∑ m : Fin M, ξ m (z m) :=
        Finset.measurable_sum Finset.univ fun m _ ↦ (hξ_meas m).comp (measurable_pi_apply m)
      have hm : Measurable fun z : StepSample M 𝒵 ↦ finAvgVec (fun m ↦ ξ m (z m)) := by
        simpa only [finAvgVec_def] using
          measurable_const_smul_euclidean (Fintype.card (Fin M) : ℝ)⁻¹ hm_sum
      exact (hm.norm.pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_norm_finAvgVec_le _
  refine ⟨hint, ?_⟩
  rw [ProblemInstance.stepLaw_def,
    integral_norm_finAvgVec_indep_sq hξ_meas hξ_sq (fun m ↦ h.integral_noise_eq_zero m (x m)),
    Fintype.card_fin, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (finAvg_le_of_forall_le fun m ↦ h.variance_le m (x m))
    (inv_nonneg.mpr (Nat.cast_nonneg M))

/-- Second-moment identity and `\sigma^2 / M` bound for the cross-client average stochastic
gradient around `finAvgVec (fun m ↦ P.gradF m (x m))`. -/
theorem integral_norm_sub_finAvgVec_gradLoss_sq_le (h : InProblemClassAt P H B σ xStar)
    (u : EuclideanSpace ℝ (Fin d)) (x : Fin M → EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    ∫ z : StepSample M 𝒵,
        ‖u - η • finAvgVec (fun m ↦ P.gradLoss (x m) (z m))‖ ^ 2 ∂P.stepLaw ≤
      ‖u - η • finAvgVec (fun m ↦ P.gradF m (x m))‖ ^ 2 + η ^ 2 * σ ^ 2 / M := by
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  let gbar := finAvgVec (fun m ↦ P.gradF m (x m))
  let ξ : StepSample M 𝒵 → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ η • finAvgVec (fun m ↦ P.gradLoss (x m) (z m) - P.gradF m (x m))
  have hξ_meas : Measurable ξ := by
    have hm_sum : Measurable fun z : StepSample M 𝒵 ↦
        ∑ m : Fin M, (P.gradLoss (x m) (z m) - P.gradF m (x m)) :=
      Finset.measurable_sum Finset.univ fun m _ ↦
        ((h.measurable_gradLoss_at (x m)).sub measurable_const).comp (measurable_pi_apply m)
    have hm_avg : Measurable fun z : StepSample M 𝒵 ↦
        finAvgVec (fun m ↦ P.gradLoss (x m) (z m) - P.gradF m (x m)) := by
      simpa only [finAvgVec_def] using
        measurable_const_smul_euclidean (Fintype.card (Fin M) : ℝ)⁻¹ hm_sum
    exact measurable_const_smul_euclidean η hm_avg
  have hnoise := h.integral_norm_finAvgVec_noise_sq_le x
  have hξ_sq : Integrable (fun z ↦ ‖ξ z‖ ^ 2) P.stepLaw := by
    have heq : (fun z ↦ ‖ξ z‖ ^ 2) =
        fun z ↦ η ^ 2 * ‖finAvgVec (fun m ↦ P.gradLoss (x m) (z m) - P.gradF m (x m))‖ ^ 2 := by
      ext z; simp [ξ, norm_smul, mul_pow]
    rw [heq]; exact hnoise.1.const_mul (η ^ 2)
  have hξ_zero : ∫ z, ξ z ∂P.stepLaw = 0 := by
    have hmean := h.integral_finAvgVec_gradLoss x
    have hsub_eq : ξ = fun z ↦
        η • (finAvgVec (fun m ↦ P.gradLoss (x m) (z m)) - gbar) := by
      ext z i; simp [ξ, gbar, ← finAvgVec_sub]
    rw [hsub_eq, integral_smul, integral_sub hmean.1 (integrable_const gbar), hmean.2,
      integral_const, probReal_univ, one_smul, sub_self, smul_zero]
  have hdecomp : (fun z ↦ ‖u - η • finAvgVec (fun m ↦ P.gradLoss (x m) (z m))‖ ^ 2) =
      fun z ↦ ‖(u - η • gbar) - ξ z‖ ^ 2 := by
    ext z; congr 2
    have hvec : finAvgVec (fun m ↦ P.gradLoss (x m) (z m)) =
        gbar + finAvgVec (fun m ↦ P.gradLoss (x m) (z m) - P.gradF m (x m)) := by
      rw [← finAvgVec_add]; congr 1; ext m i; simp
    dsimp only [ξ]
    ext i; rw [hvec]; simp; ring
  rw [hdecomp, integral_norm_sub_sq_of_integral_eq_zero (u - η • gbar) hξ_meas hξ_sq hξ_zero]
  have hξ_int_le : ∫ z, ‖ξ z‖ ^ 2 ∂P.stepLaw ≤ η ^ 2 * (σ ^ 2 / M) := by
    have heq : (fun z ↦ ‖ξ z‖ ^ 2) =
        fun z ↦ η ^ 2 * ‖finAvgVec (fun m ↦ P.gradLoss (x m) (z m) - P.gradF m (x m))‖ ^ 2 := by
      ext z; simp [ξ, norm_smul, mul_pow]
    rw [heq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hnoise.2 (sq_nonneg η)
  linarith [show η ^ 2 * (σ ^ 2 / M) = η ^ 2 * σ ^ 2 / M by ring]

end InProblemClassAt

end StepLaw

/-! ### 2. Multi-Step Sample Histories, Prefix Projections, and Filtration Tower Law -/

/-- Sample history `(z_0, \dots, z_{t-1}) \in (\mathcal{Z}^M)^t` up to step `t`, representing the
natural filtration `\mathcal{H}_t` of all samples drawn strictly before step `t`. -/
abbrev SampleHist (M : ℕ) (𝒵 : Type*) (t : ℕ) := Fin t → StepSample M 𝒵

section HistPure

variable {M : ℕ} {𝒵 : Type*}

/-- Initial `t`-step prefix `(z_0, \dots, z_{t-1})` of a `(t + 1)`-step history. -/
def histInit {t : ℕ} (ω' : SampleHist M 𝒵 (t + 1)) : SampleHist M 𝒵 t :=
  Fin.init ω'

/-- Pointwise evaluation of `histInit`. -/
theorem histInit_apply {t : ℕ} (ω' : SampleHist M 𝒵 (t + 1)) (j : Fin t) :
    histInit ω' j = ω' (Fin.castSucc j) := by rfl

/-- Final step sample `z_t` of a `(t + 1)`-step history. -/
def histLast {t : ℕ} (ω' : SampleHist M 𝒵 (t + 1)) : StepSample M 𝒵 :=
  ω' (Fin.last t)

/-- Definitional formula for `histLast`. -/
theorem histLast_def {t : ℕ} (ω' : SampleHist M 𝒵 (t + 1)) :
    histLast ω' = ω' (Fin.last t) := by rfl

/-- Pointwise evaluation of `histLast`. -/
theorem histLast_apply {t : ℕ} (ω' : SampleHist M 𝒵 (t + 1)) :
    histLast ω' = ω' (Fin.last t) := by rfl

/-- Append a step sample `z` to a `t`-step history `ω`, yielding a `(t + 1)`-step history. -/
def histSnoc {t : ℕ} (ω : SampleHist M 𝒵 t) (z : StepSample M 𝒵) :
    SampleHist M 𝒵 (t + 1) :=
  Fin.snoc ω z

/-- Definitional formula for `histSnoc`. -/
theorem histSnoc_def {t : ℕ} (ω : SampleHist M 𝒵 t) (z : StepSample M 𝒵) :
    histSnoc ω z = Fin.snoc ω z := by rfl

/-- Prefix projection from a `t`-step history to an `s`-step history (`s ≤ t`). -/
def histPrefix {s t : ℕ} (hst : s ≤ t) (ω : SampleHist M 𝒵 t) : SampleHist M 𝒵 s :=
  fun j ↦ ω (Fin.castLE hst j)

/-- Pointwise evaluation of `histPrefix`. -/
theorem histPrefix_apply {s t : ℕ} (hst : s ≤ t) (ω : SampleHist M 𝒵 t) (j : Fin s) :
    histPrefix hst ω j = ω (Fin.castLE hst j) := by rfl

/-- Taking `histInit` after `histSnoc` recovers the initial history `ω`. -/
@[simp]
theorem histInit_histSnoc {t : ℕ} (ω : SampleHist M 𝒵 t) (z : StepSample M 𝒵) :
    histInit (histSnoc ω z) = ω := by
  simp [histInit, histSnoc]

/-- Taking `histLast` after `histSnoc` recovers the appended sample `z`. -/
@[simp]
theorem histLast_histSnoc {t : ℕ} (ω : SampleHist M 𝒵 t) (z : StepSample M 𝒵) :
    histLast (histSnoc ω z) = z := by
  simp [histLast, histSnoc]

/-- Reassembling `histInit ω'` and `histLast ω'` via `histSnoc` recovers `ω'`. -/
@[simp]
theorem histSnoc_histInit_histLast {t : ℕ} (ω' : SampleHist M 𝒵 (t + 1)) :
    histSnoc (histInit ω') (histLast ω') = ω' := by
  simp [histInit, histLast, histSnoc]

/-- Reflexive `histPrefix` is the identity. -/
@[simp]
theorem histPrefix_rfl {t : ℕ} (ω : SampleHist M 𝒵 t) :
    histPrefix (le_refl t) ω = ω := by rfl

/-- Transitivity of `histPrefix`. -/
@[simp]
theorem histPrefix_trans {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (ω : SampleHist M 𝒵 t) :
    histPrefix hrs (histPrefix hst ω) = histPrefix (hrs.trans hst) ω := by rfl

/-- Prefix projection to `t` from `t + 1` agrees with `histInit`. -/
@[simp]
theorem histPrefix_succ_self {t : ℕ} (ω' : SampleHist M 𝒵 (t + 1)) :
    histPrefix (Nat.le_succ t) ω' = histInit ω' := by rfl

/-- Prefix projection through `t + 1` factors through `histInit`. -/
theorem histPrefix_le_succ {s t : ℕ} (hst : s ≤ t) (ω' : SampleHist M 𝒵 (t + 1)) :
    histPrefix (Nat.le_succ_of_le hst) ω' = histPrefix hst (histInit ω') := by rfl

end HistPure

section HistLaw

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- Product probability law `\bigotimes_{s=0}^{t-1} \bigotimes_{m=1}^M \mathcal{D}_m` over `t`-step
sample histories. -/
noncomputable def ProblemInstance.histLaw (P : ProblemInstance M d 𝒵) (t : ℕ) :
    Measure (SampleHist M 𝒵 t) :=
  Measure.pi fun _ : Fin t ↦ P.stepLaw

/-- Definitional unfolding of `ProblemInstance.histLaw`. -/
theorem ProblemInstance.histLaw_def (P : ProblemInstance M d 𝒵) (t : ℕ) :
    P.histLaw t = Measure.pi fun _ : Fin t ↦ P.stepLaw := by rfl

/-- Agreement of `(MeasurableEquiv.piFinSuccAbove _ (Fin.last t)).symm (z, ω)` with `histSnoc ω z`.
-/
private theorem piFinSuccAbove_last_symm_eq_histSnoc {t : ℕ} (z : StepSample M 𝒵)
    (ω : SampleHist M 𝒵 t) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ StepSample M 𝒵) (Fin.last t)).symm
      (z, ω) = histSnoc ω z := by
  ext i m
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [histSnoc]
  · simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, ← Fin.succAbove_last,
      histSnoc]

/-- Measurability of `histInit`. -/
theorem measurable_histInit {t : ℕ} :
    Measurable (histInit (M := M) (𝒵 := 𝒵) (t := t)) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)

/-- Measurability of `histLast`. -/
theorem measurable_histLast {t : ℕ} :
    Measurable (histLast (M := M) (𝒵 := 𝒵) (t := t)) :=
  measurable_pi_apply (Fin.last t)

/-- Measurability of `(z, ω) ↦ histSnoc ω z`. -/
theorem measurable_histSnoc_swap {t : ℕ} :
    Measurable (fun p : StepSample M 𝒵 × SampleHist M 𝒵 t ↦ histSnoc p.2 p.1) := by
  have heq : (fun p : StepSample M 𝒵 × SampleHist M 𝒵 t ↦ histSnoc p.2 p.1) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ StepSample M 𝒵) (Fin.last t)).symm :=
    funext fun ⟨z, ω⟩ ↦ (piFinSuccAbove_last_symm_eq_histSnoc z ω).symm
  rw [heq]; exact MeasurableEquiv.measurable _

/-- Measurability of `histPrefix`. -/
theorem measurable_histPrefix {s t : ℕ} (hst : s ≤ t) :
    Measurable (histPrefix (M := M) (𝒵 := 𝒵) hst) :=
  measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE hst j)

namespace InProblemClassAt

variable {P : ProblemInstance M d 𝒵} {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}

/-- Under `InProblemClassAt`, `P.histLaw t` is a probability measure for every `t : ℕ`. -/
theorem isProbabilityMeasure_histLaw (h : InProblemClassAt P H B σ xStar) (t : ℕ) :
    IsProbabilityMeasure (P.histLaw t) := by
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  rw [ProblemInstance.histLaw_def]; infer_instance

/-- Integrability on `P.histLaw (t + 1)` is equivalent to product integrability on
`P.stepLaw.prod (P.histLaw t)` via `histSnoc`. -/
theorem integrable_histLaw_succ_iff (h : InProblemClassAt P H B σ xStar) {t : ℕ}
    {E : Type*} [NormedAddCommGroup E] {g : SampleHist M 𝒵 (t + 1) → E} :
    Integrable g (P.histLaw (t + 1)) ↔
      Integrable (fun p : StepSample M 𝒵 × SampleHist M 𝒵 t ↦ g (histSnoc p.2 p.1))
        (P.stepLaw.prod (P.histLaw t)) := by
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ StepSample M 𝒵)
    (Fin.last t)).symm
  have mp : MeasurePreserving e (P.stepLaw.prod (P.histLaw t)) (P.histLaw (t + 1)) := by
    simpa only [e, ProblemInstance.histLaw_def, Fin.succAbove_last] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ P.stepLaw) (Fin.last t)).symm
  have hcomp : (g ∘ e) = fun p : StepSample M 𝒵 × SampleHist M 𝒵 t ↦ g (histSnoc p.2 p.1) :=
    funext fun ⟨z, ω⟩ ↦ congr_arg g (piFinSuccAbove_last_symm_eq_histSnoc z ω)
  rw [← mp.integrable_comp_emb e.measurableEmbedding, hcomp]

/-- **Conditional-expectation integrability criterion**: if `g` is measurable, integrable in the
fresh draw `z` for each history `ω`, and its conditional `L¹` norm is dominated by a
`P.histLaw t`-integrable majorant `W`, then `g` is integrable on `P.histLaw (t + 1)`. -/
theorem integrable_histLaw_succ_of_le (h : InProblemClassAt P H B σ xStar) {t : ℕ}
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    {g : SampleHist M 𝒵 (t + 1) → E} {W : SampleHist M 𝒵 t → ℝ}
    (hg_meas : Measurable g)
    (hcond_int : ∀ ω, Integrable (fun z ↦ g (histSnoc ω z)) P.stepLaw)
    (hW_int : Integrable W (P.histLaw t))
    (hdom : ∀ ω, ∫ z, ‖g (histSnoc ω z)‖ ∂P.stepLaw ≤ W ω) :
    Integrable g (P.histLaw (t + 1)) := by
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  rw [h.integrable_histLaw_succ_iff]
  have hm_prod : Measurable (fun p : StepSample M 𝒵 × SampleHist M 𝒵 t ↦ g (histSnoc p.2 p.1)) :=
    hg_meas.comp measurable_histSnoc_swap
  rw [integrable_prod_iff' hm_prod.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hcond_int, ?_⟩
  refine hW_int.mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
  · exact hm_prod.norm.aestronglyMeasurable.prod_swap.integral_prod_right'
  · rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hdom ω

/-- **Fubini / Filtration Tower Identity** at step `t + 1`:
`\mathbb{E}_{\mathcal{H}_{t+1}}[g] = \mathbb{E}_{\mathcal{H}_t}[\mathbb{E}_{z_t}[g(\omega, z_t)]]`,
together with integrability of the conditional expectation. -/
theorem integral_histLaw_succ (h : InProblemClassAt P H B σ xStar) {t : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : SampleHist M 𝒵 (t + 1) → E} (hg : Integrable g (P.histLaw (t + 1))) :
    Integrable (fun ω ↦ ∫ z, g (histSnoc ω z) ∂P.stepLaw) (P.histLaw t) ∧
      ∫ ω', g ω' ∂(P.histLaw (t + 1)) =
        ∫ ω, (∫ z, g (histSnoc ω z) ∂P.stepLaw) ∂(P.histLaw t) := by
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ StepSample M 𝒵)
    (Fin.last t)).symm
  have mp : MeasurePreserving e (P.stepLaw.prod (P.histLaw t)) (P.histLaw (t + 1)) := by
    simpa only [e, ProblemInstance.histLaw_def, Fin.succAbove_last] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ P.stepLaw) (Fin.last t)).symm
  have hprod : Integrable (fun p : StepSample M 𝒵 × SampleHist M 𝒵 t ↦ g (histSnoc p.2 p.1))
      (P.stepLaw.prod (P.histLaw t)) := h.integrable_histLaw_succ_iff.mp hg
  refine ⟨hprod.integral_prod_right, ?_⟩
  rw [← mp.integral_comp' g]
  have heq : (fun p : StepSample M 𝒵 × SampleHist M 𝒵 t ↦ g (e p)) =
      fun p ↦ g (histSnoc p.2 p.1) :=
    funext fun ⟨z, ω⟩ ↦ congr_arg g (piFinSuccAbove_last_symm_eq_histSnoc z ω)
  rw [heq]
  exact integral_prod_symm (fun p : StepSample M 𝒵 × SampleHist M 𝒵 t ↦ g (histSnoc p.2 p.1)) hprod

/-- `histInit` is measure-preserving from `P.histLaw (t + 1)` to `P.histLaw t`. -/
theorem measurePreserving_histInit (h : InProblemClassAt P H B σ xStar) (t : ℕ) :
    MeasurePreserving (histInit (M := M) (𝒵 := 𝒵) (t := t)) (P.histLaw (t + 1)) (P.histLaw t) := by
  have : IsProbabilityMeasure P.stepLaw := h.isProbabilityMeasure_stepLaw
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ StepSample M 𝒵) (Fin.last t)
  have mp : MeasurePreserving e (P.histLaw (t + 1)) (P.stepLaw.prod (P.histLaw t)) := by
    simpa only [e, ProblemInstance.histLaw_def, Fin.succAbove_last] using
      measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ P.stepLaw) (Fin.last t)
  have hcomp : (Prod.snd ∘ e) = histInit (M := M) (𝒵 := 𝒵) (t := t) := by
    ext ω' j m; simp [e, histInit, Fin.init]
  rw [← hcomp]
  exact measurePreserving_snd.comp mp

/-- `histPrefix hst` is measure-preserving from `P.histLaw t` to `P.histLaw s` for all `s ≤ t`. -/
theorem measurePreserving_histPrefix (h : InProblemClassAt P H B σ xStar) {s t : ℕ}
    (hst : s ≤ t) :
    MeasurePreserving (histPrefix (M := M) (𝒵 := 𝒵) hst) (P.histLaw t) (P.histLaw s) := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hst
    exact MeasurePreserving.id (P.histLaw 0)
  | succ t ih =>
    rcases Nat.of_le_succ hst with hle | rfl
    · have hcomp : histPrefix (M := M) (𝒵 := 𝒵) hst =
          histPrefix (M := M) (𝒵 := 𝒵) hle ∘ histInit (M := M) (𝒵 := 𝒵) (t := t) := rfl
      rw [hcomp]
      exact (ih hle).comp (h.measurePreserving_histInit t)
    · exact MeasurePreserving.id (P.histLaw (t + 1))

/-- Pulling an integrable function back along `histPrefix hst` preserves integrability. -/
theorem integrable_comp_histPrefix (h : InProblemClassAt P H B σ xStar) {s t : ℕ}
    (hst : s ≤ t) {E : Type*} [NormedAddCommGroup E] {g : SampleHist M 𝒵 s → E}
    (hg : Integrable g (P.histLaw s)) :
    Integrable (fun ω ↦ g (histPrefix hst ω)) (P.histLaw t) := by
  rw [← (h.measurePreserving_histPrefix hst).map_eq] at hg
  exact hg.comp_measurable (measurable_histPrefix hst)

/-- Pulling a measurable function back along `histPrefix hst` preserves its Bochner integral. -/
theorem integral_comp_histPrefix (h : InProblemClassAt P H B σ xStar) {s t : ℕ}
    (hst : s ≤ t) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : SampleHist M 𝒵 s → E} (hg : AEStronglyMeasurable g (P.histLaw s)) :
    ∫ ω, g (histPrefix hst ω) ∂(P.histLaw t) = ∫ ω₀, g ω₀ ∂(P.histLaw s) := by
  have mp := h.measurePreserving_histPrefix hst
  rw [← mp.map_eq, integral_map (measurable_histPrefix hst).aemeasurable]
  rwa [mp.map_eq]

end InProblemClassAt

end HistLaw

/-! ### 3. Intermittent-Communication Optimization Algorithms -/

section Algorithms

/-- Last communication round `\delta(t) := \lfloor t / K \rfloor K` at or before step `t`. -/
def commRound (K t : ℕ) : ℕ := (t / K) * K

/-- Definitional formula for `commRound`. -/
theorem commRound_def (K t : ℕ) : commRound K t = (t / K) * K := by rfl

/-- `commRound K 0 = 0`. -/
@[simp]
theorem commRound_zero (K : ℕ) : commRound K 0 = 0 := by simp [commRound_def]

/-- `commRound K t ≤ t`. -/
theorem commRound_le (K t : ℕ) : commRound K t ≤ t := Nat.div_mul_le_self t K

/-- Exact remainder formula `t - commRound K t = t % K`. -/
@[simp]
theorem sub_commRound_eq_mod (K t : ℕ) : t - commRound K t = t % K := by
  have hdiv := (Nat.div_add_mod t K).symm
  rw [commRound_def, mul_comm]
  omega

/-- Local step offset `t - commRound K t < K` whenever `0 < K`. -/
theorem sub_commRound_lt {K : ℕ} (hK : 0 < K) (t : ℕ) : t - commRound K t < K := by
  rw [sub_commRound_eq_mod]; exact Nat.mod_lt t hK

/-- `commRound K t = t` if and only if `t % K = 0`. -/
theorem commRound_eq_self_iff (K t : ℕ) : commRound K t = t ↔ t % K = 0 := by
  have hle := commRound_le K t
  have hmod := sub_commRound_eq_mod K t
  omega

/-- At multiples of `K`, `commRound K (K * r) = K * r`. -/
@[simp]
theorem commRound_mul_right (K r : ℕ) : commRound K (K * r) = K * r :=
  (commRound_eq_self_iff K (K * r)).mpr (Nat.mul_mod_right K r)

/-- Between synchronization steps (`(t + 1) % K ≠ 0`), `commRound` stays unchanged. -/
theorem commRound_succ_of_mod_ne_zero {K t : ℕ} (h : (t + 1) % K ≠ 0) :
    commRound K (t + 1) = commRound K t := by
  by_cases hK : K = 0
  · subst hK; simp [commRound_def]
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
    have h1 := (Nat.div_add_mod t K).symm
    have h2 := (Nat.div_add_mod (t + 1) K).symm
    have hlt1 : t % K < K := Nat.mod_lt t hK_pos
    have hlt2 : (t + 1) % K < K := Nat.mod_lt (t + 1) hK_pos
    rw [commRound_def, commRound_def]
    have hdiv_eq : (t + 1) / K = t / K := by
      by_contra hne
      have hge : t / K + 1 ≤ (t + 1) / K := by
        have hmono : t / K ≤ (t + 1) / K := Nat.div_le_div_right (Nat.le_succ t)
        omega
      have hmul : K * (t / K + 1) ≤ K * ((t + 1) / K) := Nat.mul_le_mul_left K hge
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    rw [hdiv_eq]

variable {M d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]

/-- **Vanilla Local SGD**: initialized at `0`, each client takes a
stochastic gradient step `x_t^m - \eta \nabla f(x_t^m; z_t^m)` and synchronizes by averaging across
all `M` clients whenever `(t + 1) % K = 0`. -/
noncomputable def localSGD (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) :
    (t : ℕ) → SampleHist M 𝒵 t → Fin M → EuclideanSpace ℝ (Fin d)
  | 0, _, _ => 0
  | t + 1, ω', m =>
    let xPrev := localSGD P K η t (histInit ω')
    let z := histLast ω'
    let half : Fin M → EuclideanSpace ℝ (Fin d) :=
      fun n ↦ xPrev n - η • P.gradLoss (xPrev n) (z n)
    if (t + 1) % K = 0 then finAvgVec half else half m

/-- Tentative pre-communication update `x_{t+1/2}^m = x_t^m - \eta \nabla f(x_t^m; z_t^m)`. -/
noncomputable def tentativeLocalSGD (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ)
    (ω : SampleHist M 𝒵 t) (z : StepSample M 𝒵) (m : Fin M) : EuclideanSpace ℝ (Fin d) :=
  localSGD P K η t ω m - η • P.gradLoss (localSGD P K η t ω m) (z m)

/-- Definitional formula for `tentativeLocalSGD`. -/
theorem tentativeLocalSGD_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ)
    (ω : SampleHist M 𝒵 t) (z : StepSample M 𝒵) (m : Fin M) :
    tentativeLocalSGD P K η t ω z m =
      localSGD P K η t ω m - η • P.gradLoss (localSGD P K η t ω m) (z m) := by rfl

/-- **Ghost (virtual average) iterate** `\bar{x}_t = \frac{1}{M} \sum_{m=1}^M x_t^m`. -/
noncomputable def ghostIter (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ)
    (ω : SampleHist M 𝒵 t) : EuclideanSpace ℝ (Fin d) :=
  finAvgVec (localSGD P K η t ω)

/-- Definitional formula for `ghostIter`. -/
theorem ghostIter_def (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ)
    (ω : SampleHist M 𝒵 t) :
    ghostIter P K η t ω = finAvgVec (localSGD P K η t ω) := by rfl

/-- **Averaged Local SGD output** `\hat{x}^{\mathrm{Local\text{-}SGD}} = \frac{1}{KR}
\sum_{t=0}^{KR-1} \bar{x}_t = \frac{1}{MKR} \sum_{t=0}^{KR-1} \sum_{m=1}^M x_t^m`. -/
noncomputable def localSGDOutput (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (ω : SampleHist M 𝒵 (K * R)) : EuclideanSpace ℝ (Fin d) :=
  finAvgVec (fun s : Fin (K * R) ↦ ghostIter P K η s.1 (histPrefix s.2.le ω))

/-- Definitional formula for `localSGDOutput`. -/
theorem localSGDOutput_def (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (ω : SampleHist M 𝒵 (K * R)) :
    localSGDOutput P K R η ω =
      finAvgVec (fun s : Fin (K * R) ↦ ghostIter P K η s.1 (histPrefix s.2.le ω)) := by rfl

/-- Double-sum formula `\hat{x}^{\mathrm{Local\text{-}SGD}} = \frac{1}{K R M} \sum_{t, m} x_t^m`
matching Theorems 6, 7, and 8 verbatim. -/
theorem localSGDOutput_eq_double_sum (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (ω : SampleHist M 𝒵 (K * R)) :
    localSGDOutput P K R η ω = ((K * R * M : ℕ) : ℝ)⁻¹ •
      ∑ s : Fin (K * R), ∑ m : Fin M, localSGD P K η s.1 (histPrefix s.2.le ω) m := by
  rw [localSGDOutput_def, finAvgVec_def, Fintype.card_fin]
  simp_rw [ghostIter_def, finAvgVec_def, Fintype.card_fin, ← Finset.smul_sum, smul_smul]
  congr 1; push_cast; ring

/-- Initialization `localSGD P K η 0 ω m = 0`. -/
@[simp]
theorem localSGD_zero (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (ω : SampleHist M 𝒵 0) (m : Fin M) : localSGD P K η 0 ω m = 0 := by rfl

/-- Initialization `ghostIter P K η 0 ω = 0`. -/
@[simp]
theorem ghostIter_zero (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (ω : SampleHist M 𝒵 0) : ghostIter P K η 0 ω = 0 := by
  simp [ghostIter_def, finAvgVec_def]

/-- Synchronization step (`(t + 1) % K = 0`) of `localSGD`. -/
theorem localSGD_succ_of_mod_eq_zero (P : ProblemInstance M d 𝒵) {K t : ℕ} (η : ℝ)
    (hmod : (t + 1) % K = 0) (ω' : SampleHist M 𝒵 (t + 1)) (m : Fin M) :
    localSGD P K η (t + 1) ω' m =
      finAvgVec (tentativeLocalSGD P K η t (histInit ω') (histLast ω')) := by
  simp only [localSGD, hmod, ↓reduceIte]; rfl

/-- Local update step (`(t + 1) % K ≠ 0`) of `localSGD`. -/
theorem localSGD_succ_of_mod_ne_zero (P : ProblemInstance M d 𝒵) {K t : ℕ} (η : ℝ)
    (hmod : (t + 1) % K ≠ 0) (ω' : SampleHist M 𝒵 (t + 1)) (m : Fin M) :
    localSGD P K η (t + 1) ω' m =
      tentativeLocalSGD P K η t (histInit ω') (histLast ω') m := by
  simp only [localSGD, hmod, ↓reduceIte]; rfl

/-- Evaluation of `localSGD` on `histSnoc ω z`. -/
@[simp]
theorem localSGD_histSnoc (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (t : ℕ)
    (ω : SampleHist M 𝒵 t) (z : StepSample M 𝒵) (m : Fin M) :
    localSGD P K η (t + 1) (histSnoc ω z) m =
      if (t + 1) % K = 0 then finAvgVec (tentativeLocalSGD P K η t ω z)
      else tentativeLocalSGD P K η t ω z m := by
  simp only [localSGD, histInit_histSnoc, histLast_histSnoc]; rfl

/-- At every communication step (`t % K = 0`), all clients agree with `ghostIter` (`0 < M`). -/
theorem localSGD_eq_ghostIter_of_mod_eq_zero (P : ProblemInstance M d 𝒵) {K t : ℕ} (η : ℝ)
    (hM : 0 < M) (hmod : t % K = 0) (ω : SampleHist M 𝒵 t) (m : Fin M) :
    localSGD P K η t ω m = ghostIter P K η t ω := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  cases t with
  | zero => simp
  | succ t =>
    rw [ghostIter_def, localSGD_succ_of_mod_eq_zero P η hmod,
      show localSGD P K η (t + 1) ω =
        fun _ ↦ finAvgVec (tentativeLocalSGD P K η t (histInit ω) (histLast ω)) from
        funext fun n ↦ localSGD_succ_of_mod_eq_zero P η hmod ω n,
      finAvgVec_const]

/-- **Universal ghost iterate one-step update**: regardless of whether `(t + 1)` is a communication
step or a local step, `\bar{x}_{t+1} = \bar{x}_t - \frac{\eta}{M} \sum_{m=1}^M \nabla f(x_t^m;
z_t^m)` whenever `0 < M`. -/
theorem ghostIter_succ (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) {t : ℕ} (hM : 0 < M)
    (ω' : SampleHist M 𝒵 (t + 1)) :
    ghostIter P K η (t + 1) ω' = ghostIter P K η t (histInit ω') -
      η • finAvgVec (fun m : Fin M ↦
        P.gradLoss (localSGD P K η t (histInit ω') m) (histLast ω' m)) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have havg_tent : finAvgVec (tentativeLocalSGD P K η t (histInit ω') (histLast ω')) =
      ghostIter P K η t (histInit ω') - η • finAvgVec (fun m : Fin M ↦
        P.gradLoss (localSGD P K η t (histInit ω') m) (histLast ω' m)) := by
    change finAvgVec (fun m : Fin M ↦ localSGD P K η t (histInit ω') m -
      η • P.gradLoss (localSGD P K η t (histInit ω') m) (histLast ω' m)) = _
    rw [finAvgVec_sub, finAvgVec_smul, ghostIter_def]
  by_cases hmod : (t + 1) % K = 0
  · rw [ghostIter_def,
      show localSGD P K η (t + 1) ω' =
        fun _ ↦ finAvgVec (tentativeLocalSGD P K η t (histInit ω') (histLast ω')) from
        funext fun m ↦ localSGD_succ_of_mod_eq_zero P η hmod ω' m,
      finAvgVec_const, havg_tent]
  · rw [ghostIter_def,
      show localSGD P K η (t + 1) ω' = tentativeLocalSGD P K η t (histInit ω') (histLast ω') from
        funext fun m ↦ localSGD_succ_of_mod_ne_zero P η hmod ω' m,
      havg_tent]

/-- Specialization of `ghostIter_succ` to `histSnoc ω z`. -/
theorem ghostIter_histSnoc (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) {t : ℕ} (hM : 0 < M)
    (ω : SampleHist M 𝒵 t) (z : StepSample M 𝒵) :
    ghostIter P K η (t + 1) (histSnoc ω z) = ghostIter P K η t ω -
      η • finAvgVec (fun m : Fin M ↦ P.gradLoss (localSGD P K η t ω m) (z m)) := by
  simpa using ghostIter_succ P K η hM (histSnoc ω z)

/-- Helper evolving client `m`'s local model for `k` inner SGD steps from `xStart` using samples
starting at step index `offset`. -/
noncomputable def localInnerLoop (P : ProblemInstance M d 𝒵) (η : ℝ)
    (xStart : EuclideanSpace ℝ (Fin d)) (m : Fin M) :
    (offset k : ℕ) → SampleHist M 𝒵 (offset + k) → EuclideanSpace ℝ (Fin d)
  | _, 0, _ => xStart
  | offset, k + 1, ω' =>
    let xPrev := localInnerLoop P η xStart m offset k (histInit ω')
    xPrev - η • P.gradLoss xPrev (histLast ω' m)

/-- **Two-step-size Local SGD / Federated Averaging** (Algorithm 1) with
inner step-size `\eta` and outer server step-size `\beta`. -/
noncomputable def twoStepLocalSGD (P : ProblemInstance M d 𝒵) (K : ℕ) (η β : ℝ) :
    (r : ℕ) → SampleHist M 𝒵 (K * r) → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | r + 1, ω =>
    let hEq : K * r + K = K * (r + 1) := by ring
    let ωCast : SampleHist M 𝒵 (K * r + K) := fun j ↦ ω (Fin.cast hEq j)
    let xPrev := twoStepLocalSGD P K η β r (histPrefix (Nat.le_add_right (K * r) K) ωCast)
    xPrev + β • finAvgVec (fun m : Fin M ↦ localInnerLoop P η xPrev m (K * r) K ωCast - xPrev)

/-- Within one communication round (`k < K`), `localSGD` matches `localInnerLoop` initialized at
`ghostIter` at the start of the round. -/
private theorem localSGD_eq_localInnerLoop (P : ProblemInstance M d 𝒵) {K : ℕ} (η : ℝ)
    (hM : 0 < M) (r : ℕ) :
    ∀ {k : ℕ} (_ : k < K) (ω : SampleHist M 𝒵 (K * r + k)) (m : Fin M),
      localSGD P K η (K * r + k) ω m =
        localInnerLoop P η (ghostIter P K η (K * r)
          (histPrefix (Nat.le_add_right (K * r) k) ω)) m (K * r) k ω := by
  intro k hk ω m
  induction k with
  | zero =>
    simpa [localInnerLoop, histPrefix] using
      localSGD_eq_ghostIter_of_mod_eq_zero P η hM (Nat.mul_mod_right K r) ω m
  | succ k ih =>
    have hk_lt : k < K := Nat.lt_of_succ_lt hk
    have hmod_ne : ((K * r + k) + 1) % K ≠ 0 := by
      rw [show (K * r + k) + 1 = K * r + (k + 1) by omega, Nat.mul_add_mod K r (k + 1),
        Nat.mod_eq_of_lt hk]
      exact Nat.succ_ne_zero k
    change localSGD P K η ((K * r + k) + 1) ω m = _
    rw [localSGD_succ_of_mod_ne_zero P η hmod_ne, tentativeLocalSGD_def, ih hk_lt (histInit ω)]
    rfl

private theorem ghostIter_cast (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) {t₁ t₂ : ℕ}
    (ht : t₁ = t₂) (ω : SampleHist M 𝒵 t₂) :
    ghostIter P K η t₁ (fun j ↦ ω (Fin.cast ht j)) = ghostIter P K η t₂ ω := by
  subst ht; rfl

/-- **Equivalence of Algorithm 1 at `\beta = 1` with Vanilla Local SGD**: setting server step-size
`\beta = 1` recovers the synchronized global iterate of vanilla Local SGD at every round `r`. -/
theorem twoStepLocalSGD_beta_one_eq_ghostIter (P : ProblemInstance M d 𝒵) {K : ℕ} (η : ℝ)
    (hM : 0 < M) (hK : 0 < K) (r : ℕ) (ω : SampleHist M 𝒵 (K * r)) :
    twoStepLocalSGD P K η 1 r ω = ghostIter P K η (K * r) ω := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  induction r with
  | zero => simp [twoStepLocalSGD]
  | succ r ih =>
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := Nat.exists_eq_succ_of_ne_zero hK.ne'
    let hEq : (k + 1) * r + (k + 1) = (k + 1) * (r + 1) := by ring
    let ωCast : SampleHist M 𝒵 ((k + 1) * r + (k + 1)) := fun j ↦ ω (Fin.cast hEq j)
    have hxPrev : twoStepLocalSGD P (k + 1) η 1 r
        (histPrefix (Nat.le_add_right ((k + 1) * r) (k + 1)) ωCast) =
        ghostIter P (k + 1) η ((k + 1) * r)
          (histPrefix (Nat.le_add_right ((k + 1) * r) (k + 1)) ωCast) :=
      ih _
    simp only [twoStepLocalSGD, one_smul, finAvgVec_sub, finAvgVec_const, add_sub_cancel]
    rw [hxPrev]
    have hstep : (fun m : Fin M ↦
        localInnerLoop P η (ghostIter P (k + 1) η ((k + 1) * r)
          (histPrefix (Nat.le_add_right ((k + 1) * r) (k + 1)) ωCast)) m ((k + 1) * r) (k + 1)
          ωCast) = tentativeLocalSGD P (k + 1) η (((k + 1) * r) + k) (histInit ωCast)
            (histLast ωCast) := by
      ext m i
      simp only [localInnerLoop, tentativeLocalSGD_def]
      rw [localSGD_eq_localInnerLoop P η hM r (Nat.lt_succ_self k) (histInit ωCast) m]
      rfl
    rw [hstep]
    have hsync : ghostIter P (k + 1) η (((k + 1) * r + k) + 1) ωCast =
        finAvgVec (tentativeLocalSGD P (k + 1) η (((k + 1) * r) + k) (histInit ωCast)
          (histLast ωCast)) := by
      have hmod : (((k + 1) * r + k) + 1) % (k + 1) = 0 := by
        rw [show ((k + 1) * r + k) + 1 = (k + 1) * (r + 1) by ring]
        exact Nat.mul_mod_right (k + 1) (r + 1)
      rw [ghostIter_def,
        show localSGD P (k + 1) η (((k + 1) * r + k) + 1) ωCast =
          fun _ ↦ finAvgVec (tentativeLocalSGD P (k + 1) η (((k + 1) * r) + k)
            (histInit ωCast) (histLast ωCast)) from
          funext fun m ↦ localSGD_succ_of_mod_eq_zero P η hmod ωCast m,
        finAvgVec_const]
    rw [← hsync]
    exact ghostIter_cast P (k + 1) η hEq ω

/-- **Deterministic Local SGD recurrence** (`\sigma = 0`) independent of sample histories, used by
the deterministic lower-bound constructions and bridged directly to `localSGD` on
`ProblemInstance.ofDeterministic`. -/
noncomputable def detLocalSGD
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η : ℝ) : ℕ → Fin M → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | t + 1, m =>
    let half : Fin M → EuclideanSpace ℝ (Fin d) :=
      fun n ↦ detLocalSGD gradF K η t n - η • gradF n (detLocalSGD gradF K η t n)
    if (t + 1) % K = 0 then finAvgVec half else half m

/-- Deterministic ghost iterate `\bar{x}_t = \frac{1}{M} \sum_{m=1}^M x_t^m`. -/
noncomputable def detGhostIter
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  finAvgVec (detLocalSGD gradF K η t)

/-- Definitional unfolding of `detGhostIter`. -/
theorem detGhostIter_def (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η : ℝ) (t : ℕ) :
    detGhostIter gradF K η t = finAvgVec (detLocalSGD gradF K η t) := by rfl

/-- Initialization `detLocalSGD gradF K η 0 m = 0`. -/
@[simp]
theorem detLocalSGD_zero (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η : ℝ) (m : Fin M) : detLocalSGD gradF K η 0 m = 0 := by rfl

/-- Initialization `detGhostIter gradF K η 0 = 0`. -/
@[simp]
theorem detGhostIter_zero (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η : ℝ) : detGhostIter gradF K η 0 = 0 := by
  simp [detGhostIter_def, finAvgVec_def]

/-- Step equation of `detLocalSGD`. -/
theorem detLocalSGD_succ (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η : ℝ) (t : ℕ) (m : Fin M) :
    detLocalSGD gradF K η (t + 1) m =
      if (t + 1) % K = 0 then
        finAvgVec (fun n ↦ detLocalSGD gradF K η t n - η • gradF n (detLocalSGD gradF K η t n))
      else detLocalSGD gradF K η t m - η • gradF m (detLocalSGD gradF K η t m) := by rfl

/-- Universal one-step ghost recurrence for `detGhostIter` (`0 < M`). -/
theorem detGhostIter_succ (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (K : ℕ) (η : ℝ) (t : ℕ) (hM : 0 < M) :
    detGhostIter gradF K η (t + 1) = detGhostIter gradF K η t -
      η • finAvgVec (fun m : Fin M ↦ gradF m (detLocalSGD gradF K η t m)) := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [detGhostIter_def, detGhostIter_def]
  by_cases hmod : (t + 1) % K = 0
  · have heq : detLocalSGD gradF K η (t + 1) = fun _ ↦
        finAvgVec (fun n ↦ detLocalSGD gradF K η t n - η • gradF n (detLocalSGD gradF K η t n)) :=
      funext fun m ↦ by simp only [detLocalSGD_succ, hmod, ↓reduceIte]
    rw [heq, finAvgVec_const, finAvgVec_sub, finAvgVec_smul]
  · have heq : detLocalSGD gradF K η (t + 1) =
        fun m ↦ detLocalSGD gradF K η t m - η • gradF m (detLocalSGD gradF K η t m) :=
      funext fun m ↦ by simp only [detLocalSGD_succ, hmod, ↓reduceIte]
    rw [heq, finAvgVec_sub, finAvgVec_smul]

/-- At multiples of `K`, every client in `detLocalSGD` equals `detGhostIter` (`0 < M`). -/
theorem detLocalSGD_eq_detGhostIter_of_mod_eq_zero
    (gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {K t : ℕ} (η : ℝ) (hM : 0 < M) (hmod : t % K = 0) (m : Fin M) :
    detLocalSGD gradF K η t m = detGhostIter gradF K η t := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  cases t with
  | zero => simp
  | succ t =>
    have heq : detLocalSGD gradF K η (t + 1) = fun _ ↦
        finAvgVec (fun n ↦ detLocalSGD gradF K η t n - η • gradF n (detLocalSGD gradF K η t n)) :=
      funext fun j ↦ by simp only [detLocalSGD_succ, hmod, ↓reduceIte]
    rw [detGhostIter_def, heq, finAvgVec_const]

/-- Pointwise evaluation of `localSGD` on the canonical deterministic history `fun _ m ↦ m`. -/
private theorem localSGD_ofDeterministic_at_const {F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (K : ℕ) (η : ℝ) :
    ∀ (t : ℕ) (m : Fin M),
      localSGD (ProblemInstance.ofDeterministic F gradF) K η t (fun _ n ↦ n) m =
        detLocalSGD gradF K η t m
  | 0, _ => rfl
  | t + 1, m => by
    have hinit : histInit (t := t) (fun _ (n : Fin M) ↦ n) = fun _ n ↦ n := rfl
    have hlast : histLast (t := t) (fun _ (n : Fin M) ↦ n) = fun n ↦ n := rfl
    have htent : (fun n : Fin M ↦
        localSGD (ProblemInstance.ofDeterministic F gradF) K η t (fun _ j ↦ j) n -
          η • (ProblemInstance.ofDeterministic F gradF).gradLoss
            (localSGD (ProblemInstance.ofDeterministic F gradF) K η t (fun _ j ↦ j) n) n) =
        fun n ↦ detLocalSGD gradF K η t n - η • gradF n (detLocalSGD gradF K η t n) := by
      ext n i
      rw [localSGD_ofDeterministic_at_const K η t n, ProblemInstance.ofDeterministic_gradLoss]
    have htent_m := congr_fun htent m
    simp only [localSGD, detLocalSGD_succ, hinit, hlast, htent, htent_m]

/-- **Deterministic bridge**: on `P = ProblemInstance.ofDeterministic F gradF`, `localSGD` agrees
almost everywhere (under `P.histLaw t`) with the history-independent `detLocalSGD`. -/
theorem localSGD_ae_eq_detLocalSGD {F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (K : ℕ) (η : ℝ) (t : ℕ) :
    ∀ᵐ ω ∂(ProblemInstance.ofDeterministic F gradF).histLaw t,
      ∀ m : Fin M,
        localSGD (ProblemInstance.ofDeterministic F gradF) K η t ω m =
          detLocalSGD gradF K η t m := by
  let P := ProblemInstance.ofDeterministic F gradF
  let ω₀ : SampleHist M (Fin M) t := fun _ m ↦ m
  have hprob_dist : ∀ m : Fin M, IsProbabilityMeasure (P.dist m) := fun m ↦ by
    rw [ProblemInstance.ofDeterministic_dist]; exact Measure.dirac.isProbabilityMeasure
  have hprob_step : IsProbabilityMeasure P.stepLaw := by
    rw [ProblemInstance.stepLaw_def]; infer_instance
  have hprob_hist : IsProbabilityMeasure (P.histLaw t) := by
    rw [ProblemInstance.histLaw_def]; infer_instance
  have hstep_one : P.stepLaw {fun m : Fin M ↦ m} = 1 := by
    rw [ProblemInstance.stepLaw_def, Measure.pi_singleton]
    refine Finset.prod_eq_one fun m _ ↦ ?_
    rw [ProblemInstance.ofDeterministic_dist, Measure.dirac_apply' m (measurableSet_singleton m)]
    simp
  have hhist_one : P.histLaw t {ω₀} = 1 := by
    rw [ProblemInstance.histLaw_def, Measure.pi_singleton]
    exact Finset.prod_eq_one fun _ _ ↦ hstep_one
  have hae_ω₀ : ∀ᵐ ω ∂P.histLaw t, ω = ω₀ := by
    rw [ae_iff]
    have hcompl : {ω : SampleHist M (Fin M) t | ¬ ω = ω₀} = ({ω₀} : Set _)ᶜ := rfl
    rw [hcompl, measure_compl (measurableSet_singleton ω₀) (measure_ne_top _ _),
      measure_univ, hhist_one, tsub_self]
  filter_upwards [hae_ω₀] with ω hω m
  rw [hω]
  exact localSGD_ofDeterministic_at_const K η t m

/-- **Deterministic ghost-iterate expectation bridge**: on `P = ProblemInstance.ofDeterministic F
gradF`, the expected suboptimality of `\bar{x}_t` under `P.histLaw t` equals the deterministic
value `P.globalObj (detGhostIter gradF K η t) - P.globalObj xStar`. -/
theorem integral_globalObj_ghostIter_ofDeterministic {F : Fin M → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin M → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {H B σ : ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    (h : InProblemClassAt (ProblemInstance.ofDeterministic F gradF) H B σ xStar)
    (K : ℕ) (η : ℝ) (t : ℕ) :
    ∫ ω, ((ProblemInstance.ofDeterministic F gradF).globalObj
        (ghostIter (ProblemInstance.ofDeterministic F gradF) K η t ω) -
      (ProblemInstance.ofDeterministic F gradF).globalObj xStar)
        ∂((ProblemInstance.ofDeterministic F gradF).histLaw t) =
      (ProblemInstance.ofDeterministic F gradF).globalObj (detGhostIter gradF K η t) -
        (ProblemInstance.ofDeterministic F gradF).globalObj xStar := by
  let P := ProblemInstance.ofDeterministic F gradF
  have : IsProbabilityMeasure (P.histLaw t) := h.isProbabilityMeasure_histLaw t
  have hae : (fun ω ↦ P.globalObj (ghostIter P K η t ω) - P.globalObj xStar) =ᵐ[P.histLaw t]
      fun _ ↦ P.globalObj (detGhostIter gradF K η t) - P.globalObj xStar := by
    filter_upwards [localSGD_ae_eq_detLocalSGD (F := F) (gradF := gradF) K η t] with ω hω
    have hg : ghostIter P K η t ω = detGhostIter gradF K η t := by
      rw [ghostIter_def, detGhostIter_def, show localSGD P K η t ω = detLocalSGD gradF K η t from
        funext hω]
    rw [hg]
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Large Mini-batch SGD** in the intermittent communication setting (Algorithm 2): at round
`r + 1`, all `M` clients evaluate `K` stochastic gradients at the
shared global model `x_r` and aggregate `x_{r+1} = x_r - \frac{\eta}{M} \sum_{k=0}^{K-1}
\sum_{m=1}^M \nabla f(x_r; z_{r,k}^m)`. -/
noncomputable def minibatchSGD (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) :
    (r : ℕ) → SampleHist M 𝒵 (K * r) → EuclideanSpace ℝ (Fin d)
  | 0, _ => 0
  | r + 1, ω =>
    let hEq : K * r + K = K * (r + 1) := by ring
    let ωCast : SampleHist M 𝒵 (K * r + K) := fun j ↦ ω (Fin.cast hEq j)
    let xPrev := minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) K) ωCast)
    xPrev - η • ∑ k : Fin K, finAvgVec (fun m : Fin M ↦
      P.gradLoss xPrev (ωCast ⟨K * r + k.1, Nat.add_lt_add_left k.2 (K * r)⟩ m))

/-- Initialization `minibatchSGD P K η 0 ω = 0`. -/
@[simp]
theorem minibatchSGD_zero (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ)
    (ω : SampleHist M 𝒵 (K * 0)) :
    minibatchSGD P K η 0 ω = 0 := by rfl

/-- One-round recursion for `minibatchSGD`. -/
theorem minibatchSGD_succ (P : ProblemInstance M d 𝒵) (K : ℕ) (η : ℝ) (r : ℕ)
    (ω : SampleHist M 𝒵 (K * (r + 1))) :
    minibatchSGD P K η (r + 1) ω =
      let hEq : K * r + K = K * (r + 1) := by ring
      let ωCast : SampleHist M 𝒵 (K * r + K) := fun j ↦ ω (Fin.cast hEq j)
      let xPrev := minibatchSGD P K η r (histPrefix (Nat.le_add_right (K * r) K) ωCast)
      xPrev - η • ∑ k : Fin K, finAvgVec (fun m : Fin M ↦
        P.gradLoss xPrev (ωCast ⟨K * r + k.1, Nat.add_lt_add_left k.2 (K * r)⟩ m)) := by rfl

/-- Averaged Mini-batch SGD output `\hat{x}^{\mathrm{MB\text{-}SGD}} = \frac{1}{R} \sum_{r=0}^{R-1}
x_r`. -/
noncomputable def minibatchSGDOutput (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (ω : SampleHist M 𝒵 (K * R)) : EuclideanSpace ℝ (Fin d) :=
  finAvgVec (fun r : Fin R ↦
    minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω))

/-- Definitional unfolding of `minibatchSGDOutput`. -/
theorem minibatchSGDOutput_def (P : ProblemInstance M d 𝒵) (K R : ℕ) (η : ℝ)
    (ω : SampleHist M 𝒵 (K * R)) :
    minibatchSGDOutput P K R η ω = finAvgVec (fun r : Fin R ↦
      minibatchSGD P K η r.1 (histPrefix (Nat.mul_le_mul_left K r.2.le) ω)) := by rfl

end Algorithms

end Papers.arxiv_2607_14731

end
