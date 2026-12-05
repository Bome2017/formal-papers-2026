module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28926.Defs
public import Papers.arxiv_2606_28926.IntegralMVT

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Automatic Exponential-Family Calculus, Moments, Identities, and MLE Measurability

Proves automatic polynomial-moment integrability, $C^3$ smoothness of the log-partition function
and log-density, score/Hessian/FIM/third-derivative identities, Bartlett's first and second
identities, the Bregman-divergence KL identity, and automatic measurability of the maximum
likelihood estimator for a `ConditionalExponentialFamily` built on
`PaperLib.Statistics.ExponentialFamily.Basic`, supporting Corollary 1 and Theorem 2 of
*A Theoretical Interpretation of In-Context Learning via Probabilistic Modeling* (Zhenyu Liu, Huaze
Tang, Shao-Lun Huang, `arXiv:2606.28926v1`).

## Main declarations

* Polynomial moments: `integrable_abs_pow_coord_expFamilyIntegrand`,
  `integrable_pow_coord_condMeasure`, `integrable_prod_three_coord_condMeasure`,
  `integrable_pow_four_vecNorm_score`.
* Derivatives and $C^3$ smoothness: `differentiableAt_logPartition`,
  `partialDeriv_logPartition_eq_meanParam`, `grad_logPartition_eq_meanParam`,
  `hessian_logPartition_eq_covMatrix`, `hasFDerivAt_expFamilyCovMatrix`,
  `contDiffOn_logPartition_three`, `contDiffOn_logDensity_three`.
* Score, Hessian, FIM, Bartlett, and Bregman-KL identities: `score_toConditionalDensityFamily`,
  `logDensityHessian_toConditionalDensityFamily`, `fim_toConditionalDensityFamily`,
  `partialDeriv3_toConditionalDensityFamily`, `hasZeroMeanScore_toConditionalDensityFamily`,
  `posSemidef_fim_toConditionalDensityFamily`, `integrable_score_mul_score_condMeasure`,
  `integral_score_mul_score_eq_fim`, `condKLDiv_toConditionalDensityFamily`.
* MLE Lipschitz stability and measurability: `vecNorm_mle_sub_mle_le`, `measurable_of_isMLE`.

## Formalization notes

None. All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_28926

open Matrix MeasureTheory ProbabilityTheory Real Filter Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace ConditionalExponentialFamily

variable {K : ℕ} {𝒳 𝒴 : Type*}

/-! ### Private Algebraic and Dominated-Convergence Helpers -/

private lemma mul_mul_le_pow_three_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
  have h1 : a ≤ max a (max b c) := le_max_left _ _
  have h2 : b ≤ max a (max b c) := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : c ≤ max a (max b c) := (le_max_right _ _).trans (le_max_right _ _)
  refine (show a * b * c ≤ (max a (max b c)) ^ 3 by
    rw [pow_three, ← mul_assoc]
    exact mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (by positivity)).trans ?_
  rcases max_choice a (max b c) with h | h
  · rw [h]; linarith [pow_nonneg hb 3, pow_nonneg hc 3]
  · rw [h]; rcases max_choice b c with h' | h' <;>
      (rw [h']; linarith [pow_nonneg ha 3, pow_nonneg hb 3, pow_nonneg hc 3])

private noncomputable def suffStatLin (T : 𝒴 → Fin K → ℝ) (y : 𝒴) : (Fin K → ℝ) →L[ℝ] ℝ :=
  ∑ l : Fin K, T y l • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l

private lemma suffStatLin_apply (T : 𝒴 → Fin K → ℝ) (y : 𝒴) (v : Fin K → ℝ) :
    suffStatLin T y v = ∑ l : Fin K, v l * T y l := by
  simp only [suffStatLin, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_comm]

private lemma smul_suffStatLin_eq (c : ℝ) (T : 𝒴 → Fin K → ℝ) (y : 𝒴) :
    c • suffStatLin T y = ∑ l : Fin K, (T y l * c) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l := by
  ext v; rw [smul_apply, suffStatLin_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma norm_suffStatLin_le (T : 𝒴 → Fin K → ℝ) (y : 𝒴) :
    ‖suffStatLin T y‖ ≤ ∑ l : Fin K, |T y l| :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_)
    rw [one_mul, ContinuousLinearMap.proj_apply]; exact norm_le_pi_norm v l)

private lemma hasFDerivAt_expFamilyIntegrand_local (a : 𝒴 → ℝ) (T : 𝒴 → Fin K → ℝ)
    (α : Fin K → ℝ) (y : 𝒴) :
    HasFDerivAt (fun α' ↦ expFamilyIntegrand a T α' y)
      (expFamilyIntegrand a T α y • suffStatLin T y) α := by
  have hlin : HasFDerivAt (fun α' : Fin K → ℝ ↦ ∑ l : Fin K, α' l * T y l) (suffStatLin T y) α :=
    (show (fun α' : Fin K → ℝ ↦ ∑ l : Fin K, α' l * T y l) = fun α' ↦ suffStatLin T y α'
      from funext fun α' ↦ (suffStatLin_apply T y α').symm) ▸ (suffStatLin T y).hasFDerivAt
  simpa only [expFamilyIntegrand_apply, smul_smul] using hlin.exp.const_mul (a y)

private def cornerPt (α₀ : Fin K → ℝ) (δ : ℝ) (s : Finset (Fin K)) : Fin K → ℝ :=
  fun l ↦ α₀ l + if l ∈ s then δ else -δ

private lemma cornerPt_mem_of_ball {Ω : Set (Fin K → ℝ)} {α : Fin K → ℝ} {r δ : ℝ}
    (hball : Metric.ball α r ⊆ Ω) (hδ : 0 ≤ δ) (h3 : 3 * δ ≤ r) (hr : 0 < r)
    (s : Finset (Fin K)) : cornerPt α δ s ∈ Ω := by
  have hnorm : ‖cornerPt α δ s - α‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ).mpr fun l ↦ by
    simp only [cornerPt, Pi.sub_apply, add_sub_cancel_left]; split_ifs <;> simp [abs_of_nonneg hδ]
  exact hball (by rw [mem_ball, dist_eq_norm]; linarith)

private lemma expFamilyIntegrand_le_sum_cornerPt {a : 𝒴 → ℝ} (ha_nn : ∀ y, 0 ≤ a y)
    (T : 𝒴 → Fin K → ℝ) {α₀ α : Fin K → ℝ} {δ : ℝ} (hα : ‖α - α₀‖ ≤ δ) (y : 𝒴) :
    expFamilyIntegrand a T α y ≤ ∑ s ∈ (Finset.univ : Finset (Fin K)).powerset,
      expFamilyIntegrand a T (cornerPt α₀ δ s) y := by
  have hcoord : ∀ l : Fin K,
      Real.exp ((α l - α₀ l) * T y l) ≤ Real.exp (δ * T y l) + Real.exp (-δ * T y l) := fun l ↦ by
    have hl : |α l - α₀ l| ≤ δ := (norm_le_pi_norm (α - α₀) l).trans hα
    rcases le_total 0 (T y l) with ht | ht
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hl) ht),
        Real.exp_pos (-δ * T y l)]
    · have hneg : -(α l - α₀ l) ≤ δ := (neg_le_abs _).trans hl
      linarith [Real.exp_le_exp.mpr (by nlinarith : (α l - α₀ l) * T y l ≤ -δ * T y l),
        Real.exp_pos (δ * T y l)]
  have hprod : Real.exp (∑ l : Fin K, (α l - α₀ l) * T y l) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin K)).powerset,
        Real.exp (∑ l : Fin K, (if l ∈ s then δ else -δ) * T y l) := by
    rw [Real.exp_sum]
    refine (Finset.prod_le_prod₀ (fun l _ ↦ (Real.exp_pos _).le) fun l _ ↦ hcoord l).trans_eq ?_
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]; congr 1
    rw [← Finset.sum_sdiff (Finset.mem_powerset.mp hs), add_comm]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.mem_sdiff.mp hl).2])
      (Finset.sum_congr rfl fun l hl ↦ by simp [hl])
  have hfac : ∀ β : Fin K → ℝ, expFamilyIntegrand a T β y =
      expFamilyIntegrand a T α₀ y * Real.exp (∑ l : Fin K, (β l - α₀ l) * T y l) := fun β ↦ by
    simp only [expFamilyIntegrand_apply, mul_assoc, ← Real.exp_add, ← Finset.sum_add_distrib]
    congr 2; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfac α]
  refine (mul_le_mul_of_nonneg_left hprod (expFamilyIntegrand_nonneg (ha_nn y))).trans_eq ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hfac (cornerPt α₀ δ s)]; congr 2
  exact Finset.sum_congr rfl fun l _ ↦ by simp [cornerPt]

private lemma contDiffOn_succ_of_hasFDerivAt {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {n : ℕ} {f : E' → F'} {L : E' → E' →L[ℝ] F'} {s : Set E'} (hs : IsOpen s)
    (hf : ∀ x ∈ s, HasFDerivAt f (L x) x) (hL : ContDiffOn ℝ (n : ℕ∞ω) L s) :
    ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) f s := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hs.uniqueDiffOn]
  refine ⟨fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
    hL.congr fun x hx ↦ ?_⟩
  rw [fderivWithin_of_isOpen hs hx, (hf x hx).fderiv]

variable [MeasurableSpace 𝒴]

private lemma aesm_and_integral_proj_sum_local {μ : Measure 𝒴} {c : Fin K → 𝒴 → ℝ}
    (hc : ∀ l, Integrable (c l) μ) :
    AEStronglyMeasurable (fun y ↦ ∑ l : Fin K, c l y •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l) μ ∧
      (∫ y, ∑ l : Fin K, c l y •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l ∂μ) =
        ∑ l : Fin K, (∫ y, c l y ∂μ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l := by
  refine ⟨?_, ?_⟩
  · classical
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => exact aestronglyMeasurable_zero
    | insert l s hl ih =>
      simp_rw [Finset.sum_insert hl]; exact ((hc l).aestronglyMeasurable.smul_const _).add ih
  · rw [integral_finsetSum Finset.univ fun l _ ↦ (hc l).smul_const _]
    exact Finset.sum_congr rfl fun l _ ↦ integral_smul_const _ _

private lemma integrable_coord_cm (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (k : Fin K) :
    Integrable (fun y ↦ E.embedding x y k) (E.condMeasure α x) := by
  rw [condMeasure_def]
  exact integrable_coord_expFamilyMeasure (E.measurable_baseDensity x)
    (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
    (E.paramDomain_subset_naturalParamDomain x) hα k

private lemma integrable_coord2_cm (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k : Fin K) :
    Integrable (fun y ↦ E.embedding x y j * E.embedding x y k) (E.condMeasure α x) := by
  rw [condMeasure_def]
  exact integrable_coord_mul_coord_expFamilyMeasure (E.measurable_baseDensity x)
    (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
    (E.paramDomain_subset_naturalParamDomain x) hα j k

private lemma covMatrix_eq_inv_mul_sub (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k : Fin K) :
    expFamilyCovMatrix E.refMeasure (E.baseDensity x) (E.embedding x) α j k =
      (partitionFn E.refMeasure (E.baseDensity x) (E.embedding x) α)⁻¹ *
        (∫ y, E.embedding x y j * E.embedding x y k *
          expFamilyIntegrand (E.baseDensity x) (E.embedding x) α y ∂E.refMeasure) -
      expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α j *
        expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α k := by
  rw [expFamilyCovMatrix_eq_integral_mul_sub (E.measurable_baseDensity x)
    (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
    (E.paramDomain_subset_naturalParamDomain x) hα j k,
    integral_expFamilyMeasure_eq_div (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x)
      (E.paramDomain_subset_naturalParamDomain x hα)]
  congr 2; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)

/-! ### Section 1: Polynomial Moments -/

/-- Any polynomial power of an embedding coordinate times the unnormalized exponential-family
integrand is integrable with respect to `E.refMeasure` for every $\alpha \in \mathcal{A}$. -/
theorem integrable_abs_pow_coord_expFamilyIntegrand (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (k : Fin K) (p : ℕ) :
    Integrable (fun y ↦ |E.embedding x y k| ^ p *
      expFamilyIntegrand (E.baseDensity x) (E.embedding x) α y) E.refMeasure :=
  integrable_abs_coord_mul_expFamilyIntegrand (E.measurable_baseDensity x)
    (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
    (E.paramDomain_subset_naturalParamDomain x) hα k p

/-- Any polynomial power $|f_k(x, y)|^p$ of an embedding coordinate is integrable under the
conditional distribution `E.condMeasure α x` for every $\alpha \in \mathcal{A}$. -/
theorem integrable_pow_coord_condMeasure (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (k : Fin K) (p : ℕ) :
    Integrable (fun y ↦ |E.embedding x y k| ^ p) (E.condMeasure α x) := by
  rw [condMeasure_def, integrable_expFamilyMeasure_iff (E.measurable_baseDensity x)
    (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) α]
  have hmem := E.paramDomain_subset_naturalParamDomain x hα
  rw [show (fun y ↦ expFamilyPDFReal E.refMeasure (E.baseDensity x) (E.embedding x) α y *
        |E.embedding x y k| ^ p) =
      fun y ↦ (partitionFn E.refMeasure (E.baseDensity x) (E.embedding x) α)⁻¹ *
        (|E.embedding x y k| ^ p * expFamilyIntegrand (E.baseDensity x) (E.embedding x) α y)
    from funext fun y ↦ by rw [expFamilyPDFReal_eq_div hmem y]; ring]
  exact (E.integrable_abs_pow_coord_expFamilyIntegrand hα x k p).const_mul _

/-- Integrability of the triple absolute product $|f_j(x,y)| |f_k(x,y)| |f_l(x,y)|$ under
`E.condMeasure α x` for every $\alpha \in \mathcal{A}$. -/
theorem integrable_prod_three_coord_condMeasure (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k l : Fin K) :
    Integrable (fun y ↦ |E.embedding x y j| * |E.embedding x y k| * |E.embedding x y l|)
      (E.condMeasure α x) := by
  have hm : ∀ m : Fin K, Measurable (fun y ↦ |E.embedding x y m|) := fun m ↦
    continuous_abs.measurable.comp ((measurable_pi_apply m).comp (E.measurable_embedding x))
  refine Integrable.mono'
    (((E.integrable_pow_coord_condMeasure hα x j 3).add
      (E.integrable_pow_coord_condMeasure hα x k 3)).add
      (E.integrable_pow_coord_condMeasure hα x l 3))
    (((hm j).mul (hm k)).mul (hm l)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))]
  exact mul_mul_le_pow_three_add (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

private lemma integrable_prod_three_expFamilyIntegrand (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k l : Fin K) :
    Integrable (fun y ↦ E.embedding x y j * E.embedding x y k * E.embedding x y l *
      expFamilyIntegrand (E.baseDensity x) (E.embedding x) α y) E.refMeasure := by
  have hm : ∀ m : Fin K, Measurable (fun y ↦ E.embedding x y m) :=
    fun m ↦ (measurable_pi_apply m).comp (E.measurable_embedding x)
  refine Integrable.mono'
    (((E.integrable_abs_pow_coord_expFamilyIntegrand hα x j 3).add
      (E.integrable_abs_pow_coord_expFamilyIntegrand hα x k 3)).add
      (E.integrable_abs_pow_coord_expFamilyIntegrand hα x l 3))
    ((((hm j).mul (hm k)).mul (hm l)).mul (measurable_expFamilyIntegrand
      (E.measurable_baseDensity x) (E.measurable_embedding x) α)).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg (expFamilyIntegrand_nonneg (E.baseDensity_pos x y).le)]
  have h3 := mul_mul_le_pow_three_add (abs_nonneg (E.embedding x y j))
    (abs_nonneg (E.embedding x y k)) (abs_nonneg (E.embedding x y l))
  dsimp only [Pi.add_apply]
  nlinarith [expFamilyIntegrand_nonneg (η := α) (T := E.embedding x) (E.baseDensity_pos x y).le]

private lemma integrable_prod_three_condMeasure (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k l : Fin K) :
    Integrable (fun y ↦ E.embedding x y j * E.embedding x y k * E.embedding x y l)
      (E.condMeasure α x) := by
  have hm : ∀ m : Fin K, Measurable (fun y ↦ E.embedding x y m) :=
    fun m ↦ (measurable_pi_apply m).comp (E.measurable_embedding x)
  refine Integrable.mono' (E.integrable_prod_three_coord_condMeasure hα x j k l)
    (((hm j).mul (hm k)).mul (hm l)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]

/-! ### Section 2: First, Second, and Third Derivatives of `logPartition` -/

/-- The log-partition function $\alpha \mapsto b(\alpha, x)$ is Fréchet differentiable at every
$\alpha \in \mathcal{A}$. -/
theorem differentiableAt_logPartition (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) :
    DifferentiableAt ℝ (fun α' ↦ E.logPartition α' x) α := by
  rw [show (fun α' ↦ E.logPartition α' x) =
      ProbabilityTheory.logPartition E.refMeasure (E.baseDensity x) (E.embedding x)
    from funext fun α' ↦ E.logPartition_def α' x]
  exact (hasFDerivAt_logPartition (E.measurable_baseDensity x)
    (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
    (E.paramDomain_subset_naturalParamDomain x) hα).differentiableAt

/-- First partial derivative of `E.logPartition` equals the corresponding coordinate of the
canonical mean parameter `ProbabilityTheory.expFamilyMeanParam`. -/
theorem partialDeriv_logPartition_eq_meanParam (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (k : Fin K) :
    partialDeriv k (fun α' ↦ E.logPartition α' x) α =
      expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α k := by
  rw [partialDeriv_def, show (fun t ↦ E.logPartition (Function.update α k t) x) =
      fun t ↦ ProbabilityTheory.logPartition E.refMeasure (E.baseDensity x) (E.embedding x)
        (Function.update α k t) from funext fun t ↦ E.logPartition_def _ x]
  exact (ProbabilityTheory.partialDeriv_logPartition_eq_meanParam (E.measurable_baseDensity x)
    (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
    (E.paramDomain_subset_naturalParamDomain x) hα k).deriv

/-- Gradient of `E.logPartition` equals the canonical mean parameter map
`ProbabilityTheory.expFamilyMeanParam`. -/
theorem grad_logPartition_eq_meanParam (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) :
    grad (fun α' ↦ E.logPartition α' x) α =
      expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α := by
  ext k; exact E.partialDeriv_logPartition_eq_meanParam hα x k

/-- Hessian matrix of `E.logPartition` equals the canonical exponential-family covariance matrix
`ProbabilityTheory.expFamilyCovMatrix`. -/
theorem hessian_logPartition_eq_covMatrix (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) :
    hessian (fun α' ↦ E.logPartition α' x) α =
      expFamilyCovMatrix E.refMeasure (E.baseDensity x) (E.embedding x) α := by
  ext j k; rw [hessian_apply]
  have hev : partialDeriv j (fun α' ↦ E.logPartition α' x) =ᶠ[𝓝 α]
      fun α' ↦ expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α' j := by
    filter_upwards [E.isOpen_paramDomain.mem_nhds hα] with α' hα'
    exact E.partialDeriv_logPartition_eq_meanParam hα' x j
  rw [partialDeriv_congr_of_eventuallyEq k hev, partialDeriv_def,
    (partialDeriv_expFamilyMeanParam_eq_cov (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
      (E.paramDomain_subset_naturalParamDomain x) hα k j).deriv, expFamilyCovMatrix_comm]

private lemma integrable_cornerPt_triple (E : ConditionalExponentialFamily K 𝒳 𝒴) (x : 𝒳)
    {α : Fin K → ℝ} {r δ : ℝ} (hball : Metric.ball α r ⊆ E.paramDomain) (hδ : 0 ≤ δ)
    (h3 : 3 * δ ≤ r) (hr : 0 < r) (j k l : Fin K) :
    Integrable (fun y ↦
      (|E.embedding x y j| ^ 3 + |E.embedding x y k| ^ 3 + |E.embedding x y l| ^ 3) *
        ∑ s ∈ (Finset.univ : Finset (Fin K)).powerset,
          expFamilyIntegrand (E.baseDensity x) (E.embedding x) (cornerPt α δ s) y)
      E.refMeasure := by
  have hi : ∀ m : Fin K, Integrable (fun y ↦ ∑ s ∈ (Finset.univ : Finset (Fin K)).powerset,
      |E.embedding x y m| ^ 3 *
        expFamilyIntegrand (E.baseDensity x) (E.embedding x) (cornerPt α δ s) y) E.refMeasure :=
    fun m ↦ integrable_finsetSum _ fun s _ ↦
      E.integrable_abs_pow_coord_expFamilyIntegrand (cornerPt_mem_of_ball hball hδ h3 hr s) x m 3
  rw [show (fun y ↦ (|E.embedding x y j| ^ 3 + |E.embedding x y k| ^ 3 + |E.embedding x y l| ^ 3) *
        ∑ s ∈ (Finset.univ : Finset (Fin K)).powerset,
          expFamilyIntegrand (E.baseDensity x) (E.embedding x) (cornerPt α δ s) y) =
      fun y ↦ (∑ s ∈ (Finset.univ : Finset (Fin K)).powerset, |E.embedding x y j| ^ 3 *
        expFamilyIntegrand (E.baseDensity x) (E.embedding x) (cornerPt α δ s) y) +
      (∑ s ∈ (Finset.univ : Finset (Fin K)).powerset, |E.embedding x y k| ^ 3 *
        expFamilyIntegrand (E.baseDensity x) (E.embedding x) (cornerPt α δ s) y) +
      (∑ s ∈ (Finset.univ : Finset (Fin K)).powerset, |E.embedding x y l| ^ 3 *
        expFamilyIntegrand (E.baseDensity x) (E.embedding x) (cornerPt α δ s) y)
    from funext fun y ↦ by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring]
  exact ((hi j).add (hi k)).add (hi l)

private lemma hasFDerivAt_secondMoment (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k : Fin K) :
    HasFDerivAt
      (fun α' ↦ ∫ y, E.embedding x y j * E.embedding x y k *
        expFamilyIntegrand (E.baseDensity x) (E.embedding x) α' y ∂E.refMeasure)
      (∑ l : Fin K,
        (∫ y, E.embedding x y j * E.embedding x y k * E.embedding x y l *
          expFamilyIntegrand (E.baseDensity x) (E.embedding x) α y ∂E.refMeasure) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l) α := by
  set a := E.baseDensity x; set T := E.embedding x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp E.isOpen_paramDomain α hα
  set δ : ℝ := r / 3; have hδ : 0 < δ := by positivity
  have h3δ : 3 * δ ≤ r := by dsimp only [δ]; linarith
  let G : (Fin K → ℝ) → 𝒴 → ℝ := fun α' y ↦ T y j * T y k * expFamilyIntegrand a T α' y
  let G' : (Fin K → ℝ) → 𝒴 → (Fin K → ℝ) →L[ℝ] ℝ :=
    fun α' y ↦ (T y j * T y k * expFamilyIntegrand a T α' y) • suffStatLin T y
  let bound : 𝒴 → ℝ := fun y ↦ ∑ l : Fin K, (|T y j| ^ 3 + |T y k| ^ 3 + |T y l| ^ 3) *
    ∑ s ∈ (Finset.univ : Finset (Fin K)).powerset, expFamilyIntegrand a T (cornerPt α δ s) y
  have hG_meas : ∀ᶠ α' in 𝓝 α, AEStronglyMeasurable (G α') E.refMeasure :=
    Eventually.of_forall fun α' ↦ ((((measurable_pi_apply j).comp (E.measurable_embedding x)).mul
      ((measurable_pi_apply k).comp (E.measurable_embedding x))).mul (measurable_expFamilyIntegrand
      (E.measurable_baseDensity x) (E.measurable_embedding x) α')).aestronglyMeasurable
  have hG_int : Integrable (G α) E.refMeasure := by
    have hmem := E.paramDomain_subset_naturalParamDomain x hα
    have h2 := E.integrable_coord2_cm hα x j k
    rw [condMeasure_def, integrable_expFamilyMeasure_iff (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) α] at h2
    have hZ_ne : partitionFn E.refMeasure (E.baseDensity x) (E.embedding x) α ≠ 0 := hmem.2.ne'
    rw [show G α = fun y ↦ partitionFn E.refMeasure (E.baseDensity x) (E.embedding x) α *
        (expFamilyPDFReal E.refMeasure (E.baseDensity x) (E.embedding x) α y *
          (E.embedding x y j * E.embedding x y k))
      from funext fun y ↦ by dsimp only [G, a, T]; rw [expFamilyPDFReal_eq_div hmem y]; field_simp]
    exact h2.const_mul _
  have hG'_eq : G' α = fun y ↦ ∑ l : Fin K,
      (T y j * T y k * T y l * expFamilyIntegrand a T α y) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l := by
    ext y v; simp only [G', smul_suffStatLin_eq, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  obtain ⟨hG'_meas, hint_eq⟩ := aesm_and_integral_proj_sum_local
    (fun l ↦ E.integrable_prod_three_expFamilyIntegrand hα x j k l)
  rw [← hG'_eq] at hG'_meas hint_eq
  have h_bound : ∀ᵐ y ∂E.refMeasure, ∀ α' ∈ Metric.ball α δ, ‖G' α' y‖ ≤ bound y :=
    ae_of_all _ fun y α' hα' ↦ by
      rw [mem_ball, dist_eq_norm] at hα'
      have h1 : |T y j| * |T y k| * ‖suffStatLin T y‖ ≤
          ∑ l : Fin K, (|T y j| ^ 3 + |T y k| ^ 3 + |T y l| ^ 3) := by
        calc |T y j| * |T y k| * ‖suffStatLin T y‖
            ≤ |T y j| * |T y k| * ∑ l : Fin K, |T y l| :=
              mul_le_mul_of_nonneg_left (norm_suffStatLin_le T y) (by positivity)
          _ = ∑ l : Fin K, |T y j| * |T y k| * |T y l| := Finset.mul_sum _ _ _
          _ ≤ _ := Finset.sum_le_sum fun l _ ↦
              mul_mul_le_pow_three_add (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      calc ‖G' α' y‖
          = |T y j| * |T y k| * ‖suffStatLin T y‖ * expFamilyIntegrand a T α' y := by
            rw [norm_smul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              Real.norm_of_nonneg (expFamilyIntegrand_nonneg (E.baseDensity_pos x y).le)]; ring
        _ ≤ (∑ l : Fin K, (|T y j| ^ 3 + |T y k| ^ 3 + |T y l| ^ 3)) *
              ∑ s ∈ (Finset.univ : Finset (Fin K)).powerset,
                expFamilyIntegrand a T (cornerPt α δ s) y :=
            mul_le_mul h1 (expFamilyIntegrand_le_sum_cornerPt (fun z ↦ (E.baseDensity_pos x z).le)
              T hα'.le y) (expFamilyIntegrand_nonneg (E.baseDensity_pos x y).le) (by positivity)
        _ = bound y := Finset.sum_mul _ _ _
  have h_bound_int : Integrable bound E.refMeasure :=
    integrable_finsetSum _ fun l _ ↦ E.integrable_cornerPt_triple x hball hδ.le h3δ hr j k l
  have h_diff : ∀ᵐ y ∂E.refMeasure, ∀ α' ∈ Metric.ball α δ, HasFDerivAt (G · y) (G' α' y) α' :=
    ae_of_all _ fun y α' _ ↦ by
      convert (hasFDerivAt_expFamilyIntegrand_local a T α' y).const_mul (T y j * T y k) using 1
      ext v; simp only [G', smul_apply, smul_eq_mul]; ring
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds α hδ) hG_meas
    hG_int hG'_meas h_bound h_bound_int h_diff
  rwa [hint_eq] at hres

private lemma continuousAt_thirdMoment (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k l : Fin K) :
    ContinuousAt
      (fun α' ↦ ∫ y, E.embedding x y j * E.embedding x y k * E.embedding x y l *
        expFamilyIntegrand (E.baseDensity x) (E.embedding x) α' y ∂E.refMeasure) α := by
  set a := E.baseDensity x; set T := E.embedding x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp E.isOpen_paramDomain α hα
  set δ : ℝ := r / 3; have hδ : 0 < δ := by positivity
  have h3δ : 3 * δ ≤ r := by dsimp only [δ]; linarith
  have hm : ∀ m : Fin K, Measurable (fun y ↦ T y m) :=
    fun m ↦ (measurable_pi_apply m).comp (E.measurable_embedding x)
  refine continuousAt_of_dominated (Eventually.of_forall fun α' ↦ ((((hm j).mul (hm k)).mul
    (hm l)).mul (measurable_expFamilyIntegrand (E.measurable_baseDensity x)
      (E.measurable_embedding x) α')).aestronglyMeasurable) ?_
    (E.integrable_cornerPt_triple x hball hδ.le h3δ hr j k l) (ae_of_all _ fun y ↦
      continuousAt_const.mul (hasFDerivAt_expFamilyIntegrand_local a T α y).continuousAt)
  filter_upwards [ball_mem_nhds α hδ] with α' hα'
  rw [mem_ball, dist_eq_norm] at hα'
  refine ae_of_all _ fun y ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg (expFamilyIntegrand_nonneg (E.baseDensity_pos x y).le)]
  exact mul_le_mul (mul_mul_le_pow_three_add (abs_nonneg _) (abs_nonneg _) (abs_nonneg _))
    (expFamilyIntegrand_le_sum_cornerPt (fun z ↦ (E.baseDensity_pos x z).le) T hα'.le y)
    (expFamilyIntegrand_nonneg (E.baseDensity_pos x y).le) (by positivity)

/-- Fréchet differentiability of the covariance matrix entry
$\alpha' \mapsto \mathrm{Cov}_{\alpha'}(f_j(x, Y), f_k(x, Y))$ at $\alpha \in \mathcal{A}$, with
partial derivatives equal to the third central moments (third cumulants). -/
theorem hasFDerivAt_expFamilyCovMatrix (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k : Fin K) :
    HasFDerivAt
      (fun α' ↦ expFamilyCovMatrix E.refMeasure (E.baseDensity x) (E.embedding x) α' j k)
      (∑ l : Fin K,
        (∫ y, (E.embedding x y j -
            expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α j) *
          (E.embedding x y k -
            expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α k) *
          (E.embedding x y l -
            expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α l)
          ∂(E.condMeasure α x)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) l) α := by
  set a := E.baseDensity x; set T := E.embedding x
  have hprob := E.isProbabilityMeasure_condMeasure hα x
  have hmem := E.paramDomain_subset_naturalParamDomain x hα
  have hZ := hasFDerivAt_partitionFn (E.measurable_baseDensity x)
    (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
    (E.paramDomain_subset_naturalParamDomain x) hα
  have hμ : ∀ m, HasFDerivAt (fun α' ↦ expFamilyMeanParam E.refMeasure a T α' m) _ α := fun m ↦
    hasFDerivAt_expFamilyMeanParam (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
      (E.paramDomain_subset_naturalParamDomain x) hα m
  have hquot := (((hasDerivAt_inv hmem.2.ne').comp_hasFDerivAt α hZ).mul
    (E.hasFDerivAt_secondMoment hα x j k)).sub ((hμ j).mul (hμ k))
  have hev : (fun α' ↦ (partitionFn E.refMeasure a T α')⁻¹ *
        (∫ y, T y j * T y k * expFamilyIntegrand a T α' y ∂E.refMeasure) -
        expFamilyMeanParam E.refMeasure a T α' j * expFamilyMeanParam E.refMeasure a T α' k) =ᶠ[𝓝 α]
      fun α' ↦ expFamilyCovMatrix E.refMeasure a T α' j k := by
    filter_upwards [E.isOpen_paramDomain.mem_nhds hα] with α' hα'
    exact (E.covMatrix_eq_inv_mul_sub hα' x j k).symm
  refine (hquot.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul, ← sub_smul]
  congr 1
  set P := E.condMeasure α x
  set μ : Fin K → ℝ := expFamilyMeanParam E.refMeasure a T α
  set Z := partitionFn E.refMeasure a T α
  have hi := E.integrable_coord_cm hα x
  have hii := E.integrable_coord2_cm hα x
  have hiii := E.integrable_prod_three_condMeasure hα x j k l
  have h1 : Integrable (fun y ↦ T y j * T y k * T y l - μ j * (T y k * T y l)) P :=
    hiii.sub ((hii k l).const_mul (μ j))
  have h2 : Integrable (fun y ↦ μ k * (T y j * T y l) + μ l * (T y j * T y k)) P :=
    ((hii j l).const_mul (μ k)).add ((hii j k).const_mul (μ l))
  have h3 : Integrable (fun y ↦ (μ j * μ k) * T y l + (μ j * μ l) * T y k) P :=
    ((hi l).const_mul _).add ((hi k).const_mul _)
  have h4 : Integrable (fun y ↦ (μ k * μ l) * T y j - μ j * μ k * μ l) P :=
    ((hi j).const_mul _).sub (integrable_const _)
  have h12 : Integrable (fun y ↦ (T y j * T y k * T y l - μ j * (T y k * T y l)) -
      (μ k * (T y j * T y l) + μ l * (T y j * T y k))) P := h1.sub h2
  have h34 : Integrable (fun y ↦ ((μ j * μ k) * T y l + (μ j * μ l) * T y k) +
      ((μ k * μ l) * T y j - μ j * μ k * μ l)) P := h3.add h4
  have hexpand : (fun y ↦ (T y j - μ j) * (T y k - μ k) * (T y l - μ l)) =
      fun y ↦ ((T y j * T y k * T y l - μ j * (T y k * T y l)) -
        (μ k * (T y j * T y l) + μ l * (T y j * T y k))) +
        (((μ j * μ k) * T y l + (μ j * μ l) * T y k) +
          ((μ k * μ l) * T y j - μ j * μ k * μ l)) := funext fun y ↦ by ring
  rw [hexpand, integral_add h12 h34, integral_sub h1 h2, integral_sub hiii ((hii k l).const_mul _),
    integral_add ((hii j l).const_mul _) ((hii j k).const_mul _), integral_add h3 h4,
    integral_add ((hi l).const_mul _) ((hi k).const_mul _),
    integral_sub ((hi j).const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hP : P = expFamilyMeasure E.refMeasure a T α := E.condMeasure_def α x
  have hmean : ∀ m : Fin K, ∫ y, T y m ∂P = μ m := fun m ↦ by rw [hP]; rfl
  have hE : ∀ f : 𝒴 → ℝ, ∫ y, f y ∂P =
      Z⁻¹ * ∫ y, f y * expFamilyIntegrand a T α y ∂E.refMeasure := fun f ↦ by
    rw [hP, integral_expFamilyMeasure_eq_div (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) hmem]
    congr 1; exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  have hcov : ∀ m : Fin K, expFamilyCovMatrix E.refMeasure a T α l m =
      (∫ y, T y m * T y l ∂P) - μ m * μ l := fun m ↦ by
    rw [expFamilyCovMatrix_comm, expFamilyCovMatrix_eq_integral_mul_sub (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
      (E.paramDomain_subset_naturalParamDomain x) hα m l, hP]
  have hμl : μ l = Z⁻¹ * ∫ y, T y l * expFamilyIntegrand a T α y ∂E.refMeasure :=
    expFamilyMeanParam_eq_div (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) hmem l
  rw [hmean j, hmean k, hmean l, hE (fun y ↦ T y j * T y k * T y l), hE (fun y ↦ T y j * T y k),
    hcov j, hcov k, hμl]
  have hZ_ne : Z ≠ 0 := hmem.2.ne'
  dsimp only [Function.comp_def, Z]; field_simp; ring

/-- The log-partition function $\alpha \mapsto b(\alpha, x)$ is $C^3$-smooth on the open parameter
domain $\mathcal{A}$. -/
theorem contDiffOn_logPartition_three (E : ConditionalExponentialFamily K 𝒳 𝒴) (x : 𝒳) :
    ContDiffOn ℝ 3 (fun α' ↦ E.logPartition α' x) E.paramDomain := by
  set a := E.baseDensity x; set T := E.embedding x
  have hZ_fd : ∀ α ∈ E.paramDomain, HasFDerivAt (partitionFn E.refMeasure a T) _ α := fun α hα ↦
    hasFDerivAt_partitionFn (E.measurable_baseDensity x) (fun y ↦ (E.baseDensity_pos x y).le)
      (E.measurable_embedding x) E.isOpen_paramDomain (E.paramDomain_subset_naturalParamDomain x) hα
  have hμ_fd : ∀ j α, α ∈ E.paramDomain →
      HasFDerivAt (fun α' ↦ expFamilyMeanParam E.refMeasure a T α' j) _ α := fun j α hα ↦
    hasFDerivAt_expFamilyMeanParam (E.measurable_baseDensity x) (fun y ↦ (E.baseDensity_pos x y).le)
      (E.measurable_embedding x) E.isOpen_paramDomain (E.paramDomain_subset_naturalParamDomain x)
      hα j
  have hZ_c0 : ContinuousOn (partitionFn E.refMeasure a T) E.paramDomain :=
    fun α hα ↦ (hZ_fd α hα).continuousAt.continuousWithinAt
  have hμ_c0 : ∀ j, ContinuousOn (fun α' ↦ expFamilyMeanParam E.refMeasure a T α' j)
      E.paramDomain := fun j α hα ↦ (hμ_fd j α hα).continuousAt.continuousWithinAt
  have hZ_c1 : ContDiffOn ℝ 1 (partitionFn E.refMeasure a T) E.paramDomain :=
    contDiffOn_succ_of_hasFDerivAt (n := 0) E.isOpen_paramDomain hZ_fd
      (ContDiffOn.sum fun l _ ↦ (contDiffOn_zero.mpr ((hZ_c0.mul (hμ_c0 l)).congr fun α hα ↦ by
        have hmem := E.paramDomain_subset_naturalParamDomain x hα; dsimp only [Pi.mul_apply]
        rw [expFamilyMeanParam_eq_div (E.measurable_baseDensity x)
          (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) hmem l,
          ← mul_assoc, mul_inv_cancel₀ hmem.2.ne', one_mul])).smul contDiffOn_const)
  have hM₂_c1 : ∀ j k, ContDiffOn ℝ 1 (fun α' ↦ ∫ y, T y j * T y k *
      expFamilyIntegrand a T α' y ∂E.refMeasure) E.paramDomain := fun j k ↦
    contDiffOn_succ_of_hasFDerivAt (n := 0) E.isOpen_paramDomain
      (fun α hα ↦ E.hasFDerivAt_secondMoment hα x j k)
      (ContDiffOn.sum fun l _ ↦ (contDiffOn_zero.mpr fun α hα ↦
        (E.continuousAt_thirdMoment hα x j k l).continuousWithinAt).smul contDiffOn_const)
  have hμ_c1 : ∀ j, ContDiffOn ℝ 1 (fun α' ↦ expFamilyMeanParam E.refMeasure a T α' j)
      E.paramDomain := fun j ↦
    contDiffOn_succ_of_hasFDerivAt (n := 0) E.isOpen_paramDomain (hμ_fd j)
      (ContDiffOn.sum fun l _ ↦ (contDiffOn_zero.mpr ((((hZ_c0.inv₀ fun α hα ↦
        (E.paramDomain_subset_naturalParamDomain x hα).2.ne').mul (hM₂_c1 l j).continuousOn).sub
        ((hμ_c0 l).mul (hμ_c0 j))).congr fun α hα ↦ E.covMatrix_eq_inv_mul_sub hα x l j)).smul
        contDiffOn_const)
  have hμ_c2 : ∀ j, ContDiffOn ℝ 2 (fun α' ↦ expFamilyMeanParam E.refMeasure a T α' j)
      E.paramDomain := fun j ↦
    contDiffOn_succ_of_hasFDerivAt (n := 1) E.isOpen_paramDomain (hμ_fd j)
      (ContDiffOn.sum fun l _ ↦ ((((hZ_c1.inv fun α hα ↦
        (E.paramDomain_subset_naturalParamDomain x hα).2.ne').mul (hM₂_c1 l j)).sub
        ((hμ_c1 l).mul (hμ_c1 j))).congr fun α hα ↦ E.covMatrix_eq_inv_mul_sub hα x l j).smul
        contDiffOn_const)
  rw [show (fun α' ↦ E.logPartition α' x) = ProbabilityTheory.logPartition E.refMeasure a T
    from funext fun α' ↦ E.logPartition_def α' x]
  exact contDiffOn_succ_of_hasFDerivAt (n := 2) E.isOpen_paramDomain
    (fun α hα ↦ hasFDerivAt_logPartition (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
      (E.paramDomain_subset_naturalParamDomain x) hα)
    (ContDiffOn.sum fun j _ ↦ (hμ_c2 j).smul contDiffOn_const)

/-- The conditional log-density $\alpha \mapsto \log P_{Y|X}^{(\alpha)}(y \mid x)$ is $C^3$-smooth
on the open parameter domain $\mathcal{A}$. -/
theorem contDiffOn_logDensity_three (E : ConditionalExponentialFamily K 𝒳 𝒴) (x : 𝒳) (y : 𝒴) :
    ContDiffOn ℝ 3 (fun α' ↦ E.toConditionalDensityFamily.logDensity α' x y) E.paramDomain := by
  rw [show (fun α' ↦ E.toConditionalDensityFamily.logDensity α' x y) =
      fun α' ↦ Real.log (E.baseDensity x y) + (∑ k : Fin K, α' k * E.embedding x y k) -
        E.logPartition α' x from funext fun α' ↦ E.toConditionalDensityFamily_logDensity α' x y]
  have hlin : ContDiffOn ℝ 3 (fun α' : Fin K → ℝ ↦ ∑ k : Fin K, α' k * E.embedding x y k)
      E.paramDomain := ContDiffOn.sum fun k _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff.contDiffOn).mul
      contDiffOn_const
  exact (contDiffOn_const.add hlin).sub (E.contDiffOn_logPartition_three x)

/-! ### Section 3: Score, Hessian, FIM, Third-Derivative, Bartlett, and Bregman-KL Identities -/

/-- The score function of a conditional exponential family equals $f(x, y) - \nabla_\alpha
b(\alpha, x)$ for every $\alpha \in \mathcal{A}$. -/
theorem score_toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (y : 𝒴) :
    E.toConditionalDensityFamily.score α x y =
      E.embedding x y - grad (fun α' ↦ E.logPartition α' x) α := by
  ext k
  rw [ConditionalDensityFamily.score_apply, Pi.sub_apply, grad_apply, partialDeriv_def,
    show (fun t : ℝ ↦ E.toConditionalDensityFamily.logDensity (Function.update α k t) x y) =
      fun t : ℝ ↦ Real.log (E.baseDensity x y) + (Function.update α k t ⬝ᵥ E.embedding x y) -
        E.logPartition (Function.update α k t) x
    from funext fun t ↦ E.toConditionalDensityFamily_logDensity (Function.update α k t) x y]
  have hd := ((hasDerivAt_const (α k) (Real.log (E.baseDensity x y))).fun_add
    (hasDerivAt_update_dotProduct α (E.embedding x y) k (α k))).fun_sub
    (hasDerivAt_update_of_differentiableAt k (E.differentiableAt_logPartition hα x))
  simpa only [zero_add] using hd.deriv

/-- Fourth-moment integrability of the Euclidean score norm under `E.condMeasure α x` for every
$\alpha \in \mathcal{A}$. -/
theorem integrable_pow_four_vecNorm_score (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) :
    Integrable (fun y ↦ vecNorm (E.toConditionalDensityFamily.score α x y) ^ 4)
      (E.condMeasure α x) := by
  have hprob := E.isProbabilityMeasure_condMeasure hα x
  set μ := grad (fun α' ↦ E.logPartition α' x) α
  have hmeas : Measurable (fun y ↦ vecNorm (E.toConditionalDensityFamily.score α x y) ^ 4) := by
    rw [show (fun y ↦ vecNorm (E.toConditionalDensityFamily.score α x y) ^ 4) =
        fun y ↦ (∑ k : Fin K, (E.embedding x y k - μ k) ^ 2) ^ 2 from funext fun y ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_vecNorm,
        E.score_toConditionalDensityFamily hα x y]; rfl]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦
      (((measurable_pi_apply k).comp (E.measurable_embedding x)).sub measurable_const).pow_const
        2).pow_const 2
  have hbound : Integrable (fun y ↦ ∑ j : Fin K, ∑ k : Fin K,
      (8 * (|E.embedding x y j| ^ 4 + |μ j| ^ 4) + 8 * (|E.embedding x y k| ^ 4 + |μ k| ^ 4)))
      (E.condMeasure α x) := integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      (((E.integrable_pow_coord_condMeasure hα x j 4).add (integrable_const _)).const_mul 8).add
        (((E.integrable_pow_coord_condMeasure hα x k 4).add (integrable_const _)).const_mul 8)
  refine Integrable.mono' hbound hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (vecNorm_nonneg _) 4)]
  conv_lhs => rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_vecNorm,
    E.score_toConditionalDensityFamily hα x y, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  have hstep : ∀ a b : ℝ, (a - b) ^ 4 ≤ 8 * (|a| ^ 4 + |b| ^ 4) := fun a b ↦ by
    have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
    have h2 : (a - b) ^ 4 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 2 := by
      conv_lhs => rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) h1 2
    have ha4 : a ^ 4 = |a| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    have hb4 : b ^ 4 = |b| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
  change (E.embedding x y j - μ j) ^ 2 * (E.embedding x y k - μ k) ^ 2 ≤ _
  nlinarith [sq_nonneg ((E.embedding x y j - μ j) ^ 2 - (E.embedding x y k - μ k) ^ 2),
    hstep (E.embedding x y j) (μ j), hstep (E.embedding x y k) (μ k)]

/-- The conditional log-density Hessian of a conditional exponential family is independent of $y$
and equals $-\nabla_\alpha^2 b(\alpha, x)$ for every $\alpha \in \mathcal{A}$. -/
theorem logDensityHessian_toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (y : 𝒴) :
    E.toConditionalDensityFamily.logDensityHessian α x y =
      -hessian (fun α' ↦ E.logPartition α' x) α := by
  ext j k; rw [ConditionalDensityFamily.logDensityHessian_apply, Matrix.neg_apply, hessian_apply]
  have hev : partialDeriv j (fun α' ↦ E.toConditionalDensityFamily.logDensity α' x y) =ᶠ[𝓝 α]
      fun α' ↦ E.embedding x y j - partialDeriv j (fun α'' ↦ E.logPartition α'' x) α' := by
    filter_upwards [E.isOpen_paramDomain.mem_nhds hα] with α' hα'
    simpa [ConditionalDensityFamily.score_apply, grad_apply] using
      congrFun (E.score_toConditionalDensityFamily hα' x y) j
  rw [partialDeriv_congr_of_eventuallyEq k hev, partialDeriv_const_sub]

/-- The Fisher information matrix of a conditional exponential family equals the Hessian of the
log-partition function $\nabla_\alpha^2 b(\alpha, x)$ for every $\alpha \in \mathcal{A}$. -/
theorem fim_toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) :
    E.toConditionalDensityFamily.fim α x = hessian (fun α' ↦ E.logPartition α' x) α := by
  have hprob := E.isProbabilityMeasure_condMeasure hα x
  ext j k; rw [ConditionalDensityFamily.fim_apply, toConditionalDensityFamily_condMeasure]
  simp_rw [E.logDensityHessian_toConditionalDensityFamily hα x, Matrix.neg_apply]
  rw [integral_const]; simp [measureReal_def]

/-- The third-order partial derivatives of the conditional log-density equal the negated
third-order partial derivatives of the log-partition function for every $\alpha \in \mathcal{A}$. -/
theorem partialDeriv3_toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (y : 𝒴) (j k l : Fin K) :
    partialDeriv3 j k l (fun α' ↦ E.toConditionalDensityFamily.logDensity α' x y) α =
      -partialDeriv3 j k l (fun α' ↦ E.logPartition α' x) α := by
  rw [partialDeriv3_def, partialDeriv3_def]
  have hev : partialDeriv k
        (partialDeriv j (fun α' ↦ E.toConditionalDensityFamily.logDensity α' x y)) =ᶠ[𝓝 α]
      fun α' ↦ -partialDeriv k (partialDeriv j (fun α'' ↦ E.logPartition α'' x)) α' := by
    filter_upwards [E.isOpen_paramDomain.mem_nhds hα] with α' hα'
    simpa [ConditionalDensityFamily.logDensityHessian_apply, hessian_apply] using
      congrFun (congrFun (E.logDensityHessian_toConditionalDensityFamily hα' x y) j) k
  rw [partialDeriv_congr_of_eventuallyEq l hev, partialDeriv_neg]

/-- Automatic Bartlett first identity (Assumption 1): every `ConditionalExponentialFamily` has
integrable zero-mean score on its parameter domain. -/
theorem hasZeroMeanScore_toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴) :
    E.toConditionalDensityFamily.HasZeroMeanScore := by
  rw [ConditionalDensityFamily.hasZeroMeanScore_iff]
  intro x α hα k; rw [toConditionalDensityFamily_paramDomain] at hα
  have hprob := E.isProbabilityMeasure_condMeasure hα x
  have hcoord := E.integrable_coord_cm hα x k
  have heq : (fun y ↦ E.toConditionalDensityFamily.score α x y k) = fun y ↦ E.embedding x y k -
      expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α k := funext fun y ↦ by
    rw [E.score_toConditionalDensityFamily hα x y, Pi.sub_apply,
      E.grad_logPartition_eq_meanParam hα x]
  rw [toConditionalDensityFamily_condMeasure, heq]
  refine ⟨hcoord.sub (integrable_const _), ?_⟩
  rw [integral_sub hcoord (integrable_const _), integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul]
  rw [expFamilyMeanParam_apply, condMeasure_def, sub_self]

/-- Positive semidefiniteness of the Fisher information matrix for every $\alpha \in \mathcal{A}$.
-/
theorem posSemidef_fim_toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) :
    (E.toConditionalDensityFamily.fim α x).PosSemidef := by
  rw [E.fim_toConditionalDensityFamily hα x, Matrix.posSemidef_iff_dotProduct_mulVec,
    E.hessian_logPartition_eq_covMatrix hα x]
  refine ⟨?_, fun v ↦ ?_⟩
  · change (Matrix.of (expFamilyCovMatrix E.refMeasure (E.baseDensity x) (E.embedding x) α))ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext j k; exact expFamilyCovMatrix_comm _ _ _ _ k j
  · have hq : star v ⬝ᵥ
        (expFamilyCovMatrix E.refMeasure (E.baseDensity x) (E.embedding x) α *ᵥ v) =
        ∑ j : Fin K, ∑ k : Fin K,
          v j * expFamilyCovMatrix E.refMeasure (E.baseDensity x) (E.embedding x) α j k * v k := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hq]
    exact dotProduct_mulVec_expFamilyCovMatrix_nonneg (E.measurable_baseDensity x)
      (fun y ↦ (E.baseDensity_pos x y).le) (E.measurable_embedding x) E.isOpen_paramDomain
      (E.paramDomain_subset_naturalParamDomain x) hα v

/-- Integrability of score coordinate products under `E.condMeasure α x` for every
$\alpha \in \mathcal{A}$. -/
theorem integrable_score_mul_score_condMeasure (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k : Fin K) :
    Integrable (fun y ↦ E.toConditionalDensityFamily.score α x y j *
      E.toConditionalDensityFamily.score α x y k) (E.condMeasure α x) := by
  have hprob := E.isProbabilityMeasure_condMeasure hα x
  set μ := expFamilyMeanParam E.refMeasure (E.baseDensity x) (E.embedding x) α
  rw [show (fun y ↦ E.toConditionalDensityFamily.score α x y j *
        E.toConditionalDensityFamily.score α x y k) =
      fun y ↦ (E.embedding x y j * E.embedding x y k - μ j * E.embedding x y k) -
        (μ k * E.embedding x y j - μ j * μ k) from funext fun y ↦ by
      rw [E.score_toConditionalDensityFamily hα x y, Pi.sub_apply, Pi.sub_apply,
        E.grad_logPartition_eq_meanParam hα x]; ring]
  exact ((E.integrable_coord2_cm hα x j k).sub ((E.integrable_coord_cm hα x k).const_mul (μ j))).sub
    (((E.integrable_coord_cm hα x j).const_mul (μ k)).sub (integrable_const _))

/-- Automatic Bartlett second identity: the outer-product expectation of the score equals the
Fisher information matrix for every $\alpha \in \mathcal{A}$. -/
theorem integral_score_mul_score_eq_fim (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : 𝒳) (j k : Fin K) :
    ∫ y, E.toConditionalDensityFamily.score α x y j *
      E.toConditionalDensityFamily.score α x y k ∂(E.condMeasure α x) =
      E.toConditionalDensityFamily.fim α x j k := by
  rw [E.fim_toConditionalDensityFamily hα x, E.hessian_logPartition_eq_covMatrix hα x,
    expFamilyCovMatrix_apply, condMeasure_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [E.score_toConditionalDensityFamily hα x y, Pi.sub_apply, Pi.sub_apply,
    E.grad_logPartition_eq_meanParam hα x]

/-- Exact Bregman-divergence identity for the conditional KL divergence of an exponential family:
$$D_{\mathrm{KL}}\bigl(P_{Y|X}^{(\alpha_{\mathrm{true}})} \parallel
  P_{Y|X}^{(\alpha_{\mathrm{est}})}\bigr)
  = b(\alpha_{\mathrm{est}}, x_{\mathrm{Q}}) - b(\alpha_{\mathrm{true}}, x_{\mathrm{Q}})
    - \nabla_\alpha b(\alpha_{\mathrm{true}}, x_{\mathrm{Q}}) \cdot
      (\alpha_{\mathrm{est}} - \alpha_{\mathrm{true}}).$$ -/
theorem condKLDiv_toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {αTrue αEst : Fin K → ℝ} (hTrue : αTrue ∈ E.paramDomain) (hEst : αEst ∈ E.paramDomain)
    (xQ : 𝒳) :
    E.toConditionalDensityFamily.condKLDiv αTrue αEst xQ =
      E.logPartition αEst xQ - E.logPartition αTrue xQ -
        grad (fun α' ↦ E.logPartition α' xQ) αTrue ⬝ᵥ (αEst - αTrue) := by
  have hprob := E.isProbabilityMeasure_condMeasure hTrue xQ
  have hdiff : (fun y ↦ E.toConditionalDensityFamily.logDensity αTrue xQ y -
        E.toConditionalDensityFamily.logDensity αEst xQ y) =
      fun y ↦ (∑ k : Fin K, (αTrue k - αEst k) * E.embedding xQ y k) +
        (E.logPartition αEst xQ - E.logPartition αTrue xQ) := funext fun y ↦ by
    rw [E.toConditionalDensityFamily_logDensity, E.toConditionalDensityFamily_logDensity]
    have hdot : (αTrue ⬝ᵥ E.embedding xQ y) - (αEst ⬝ᵥ E.embedding xQ y) =
        ∑ k : Fin K, (αTrue k - αEst k) * E.embedding xQ y k := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hsum_int : Integrable (fun y ↦ ∑ k : Fin K, (αTrue k - αEst k) * E.embedding xQ y k)
      (E.condMeasure αTrue xQ) :=
    integrable_finsetSum Finset.univ fun k _ ↦ (E.integrable_coord_cm hTrue xQ k).const_mul _
  have hInt : Integrable (fun y ↦ E.toConditionalDensityFamily.logDensity αTrue xQ y -
      E.toConditionalDensityFamily.logDensity αEst xQ y)
      (E.toConditionalDensityFamily.condMeasure αTrue xQ) := by
    rw [toConditionalDensityFamily_condMeasure, hdiff]; exact hsum_int.add (integrable_const _)
  rw [E.toConditionalDensityFamily.condKLDiv_eq_integral_sub
      (by rwa [toConditionalDensityFamily_paramDomain])
      (by rwa [toConditionalDensityFamily_paramDomain]) xQ hInt,
    toConditionalDensityFamily_condMeasure, hdiff, integral_add hsum_int (integrable_const _),
    integral_finsetSum Finset.univ fun k _ ↦ (E.integrable_coord_cm hTrue xQ k).const_mul _,
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hterm : (∑ k : Fin K, ∫ y, (αTrue k - αEst k) * E.embedding xQ y k
        ∂(E.condMeasure αTrue xQ)) =
      -(grad (fun α' ↦ E.logPartition α' xQ) αTrue ⬝ᵥ (αEst - αTrue)) := by
    rw [E.grad_logPartition_eq_meanParam hTrue xQ, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]; simp only [Pi.sub_apply, expFamilyMeanParam_apply, condMeasure_def]
    ring
  rw [hterm]; ring

/-! ### Section 4: MLE Lipschitz Stability and Automatic Measurability -/

/-- Lipschitz stability of the MLE with respect to the empirical mean sufficient statistic
$s(y^n) = \frac{1}{n} \sum_{i=1}^n f(x_i, y_i)$ under Assumption 3 on a convex open parameter
domain $\mathcal{A}$. -/
theorem vecNorm_mle_sub_mle_le (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {x : Fin n → 𝒳} {c₂ : ℝ} (hConv : Convex ℝ E.paramDomain)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    {y₁ y₂ : Fin n → 𝒴} {α₁ α₂ : Fin K → ℝ}
    (h₁ : E.toConditionalDensityFamily.IsMLE x y₁ α₁)
    (h₂ : E.toConditionalDensityFamily.IsMLE x y₂ α₂) :
    vecNorm (α₁ - α₂) ≤
      c₂⁻¹ * vecNorm (((n : ℝ)⁻¹ • ∑ i : Fin n, E.embedding (x i) (y₁ i)) -
        ((n : ℝ)⁻¹ • ∑ i : Fin n, E.embedding (x i) (y₂ i))) := by
  obtain ⟨hc₂, hH_lb⟩ :=
    (ConditionalDensityFamily.hasHessianSingularValueLowerBound_iff _ _ _).mp hH
  simp only [toConditionalDensityFamily_paramDomain] at hH_lb
  obtain ⟨h₁_mem, h₁_max⟩ := (ConditionalDensityFamily.isMLE_iff _ _ _ _).mp h₁
  obtain ⟨h₂_mem, _⟩ := (ConditionalDensityFamily.isMLE_iff _ _ _ _).mp h₂
  rw [toConditionalDensityFamily_paramDomain] at h₁_mem h₂_mem
  simp only [toConditionalDensityFamily_paramDomain] at h₁_max
  let ψ : (Fin K → ℝ) → ℝ :=
    fun α ↦ (n : ℝ)⁻¹ * E.toConditionalDensityFamily.jointLogLikelihood α x y₁
  have hψ_c2 : ContDiffOn ℝ 2 ψ E.paramDomain := by
    rw [show ψ = fun α ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        E.toConditionalDensityFamily.logDensity α (x i) (y₁ i)
      from funext fun α ↦ by dsimp only [ψ]; rw [ConditionalDensityFamily.jointLogLikelihood_def]]
    exact (contDiffOn_const.mul
      (ContDiffOn.sum fun i _ ↦ E.contDiffOn_logDensity_three (x i) (y₁ i))).of_le (by decide)
  have hdiff_ld : ∀ y : Fin n → 𝒴, ∀ α ∈ E.paramDomain, ∀ i : Fin n,
      DifferentiableAt ℝ (fun α' ↦ E.toConditionalDensityFamily.logDensity α' (x i) (y i)) α :=
    fun y α hα i ↦ ((E.contDiffOn_logDensity_three (x i) (y i)).differentiableOn
      (by decide)).differentiableAt (E.isOpen_paramDomain.mem_nhds hα)
  have hgrad_ψ : ∀ α ∈ E.paramDomain, grad ψ α = E.toConditionalDensityFamily.avgScore α x y₁ := by
    intro α hα; ext k
    rw [grad_apply, ConditionalDensityFamily.avgScore_apply, partialDeriv_const_mul,
      partialDeriv_def, show (fun t : ℝ ↦ E.toConditionalDensityFamily.jointLogLikelihood
          (Function.update α k t) x y₁) = fun t : ℝ ↦ ∑ i : Fin n,
          E.toConditionalDensityFamily.logDensity (Function.update α k t) (x i) (y₁ i)
      from funext fun t ↦ ConditionalDensityFamily.jointLogLikelihood_def _ _ _ _]
    congr 1
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ ↦
          E.toConditionalDensityFamily.logDensity (Function.update α k t) (x i) (y₁ i))
          (E.toConditionalDensityFamily.score α (x i) (y₁ i) k) (α k) := fun i _ ↦ by
      simpa only [ConditionalDensityFamily.score_apply] using
        hasDerivAt_update_of_differentiableAt k (hdiff_ld y₁ α hα i)
    exact (HasDerivAt.fun_sum hterm).deriv
  have hhess_ψ : ∀ α ∈ E.paramDomain,
      hessian ψ α = E.toConditionalDensityFamily.avgHessian α x y₁ := fun α hα ↦ by
    have hdiff_sc : ∀ i : Fin n, ∀ j : Fin K,
        DifferentiableAt ℝ (fun α' ↦ E.toConditionalDensityFamily.score α' (x i) (y₁ i) j) α :=
      fun i j ↦ by
        rw [show (fun α' ↦ E.toConditionalDensityFamily.score α' (x i) (y₁ i) j) =
            partialDeriv j (fun α' ↦ E.toConditionalDensityFamily.logDensity α' (x i) (y₁ i))
          from funext fun α' ↦ ConditionalDensityFamily.score_apply _ _ _ _ _]
        exact ((contDiffOn_partialDeriv (n := 2) j E.isOpen_paramDomain
          (E.contDiffOn_logDensity_three (x i) (y₁ i))).differentiableOn (by decide))
          |>.differentiableAt (E.isOpen_paramDomain.mem_nhds hα)
    rw [← E.toConditionalDensityFamily.jacobian_avgScore_eq_avgHessian α x y₁ hdiff_sc]
    ext j k; rw [hessian_apply, jacobian_apply]
    refine partialDeriv_congr_of_eventuallyEq k ?_
    filter_upwards [E.isOpen_paramDomain.mem_nhds hα] with α' hα'
    exact congrFun (hgrad_ψ α' hα') j
  have hMax : IsLocalMax ψ α₁ :=
    Filter.Eventually.mono (E.isOpen_paramDomain.mem_nhds h₁_mem) fun α hα ↦
      mul_le_mul_of_nonneg_left (h₁_max α hα) (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hpsd_int : (-integralHessian ψ α₁ α₂ - c₂ • (1 : Matrix (Fin K) (Fin K) ℝ)).PosSemidef :=
    posSemidef_neg_integralHessian_sub E.isOpen_paramDomain hConv hψ_c2 h₁_mem h₂_mem
      fun ξ hξ ↦ posSemidef_sub_of_minSingularValue_of_isLocalMax E.isOpen_paramDomain hConv hψ_c2
        h₁_mem hMax hc₂ (fun β hβ ↦ by rw [hhess_ψ β hβ]; exact hH_lb β hβ y₁)
        (mem_of_memLineSegment hConv h₁_mem h₂_mem hξ)
  have hmvt := integralHessian_mulVec_sub_eq_grad_sub E.isOpen_paramDomain hConv hψ_c2 h₁_mem h₂_mem
  have havg : ∀ {y α}, α ∈ E.paramDomain → E.toConditionalDensityFamily.IsMLE x y α →
      E.toConditionalDensityFamily.avgScore α x y = 0 := fun hα hm ↦
    E.toConditionalDensityFamily.avgScore_eq_zero_of_isMLE hm
      (by rwa [toConditionalDensityFamily_paramDomain, E.isOpen_paramDomain.interior_eq])
      (hdiff_ld _ _ hα)
  let s : (Fin n → 𝒴) → (Fin K → ℝ) := fun y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, E.embedding (x i) (y i)
  have hgrad_diff : grad ψ α₂ - grad ψ α₁ = s y₁ - s y₂ := by
    rw [hgrad_ψ α₂ h₂_mem, hgrad_ψ α₁ h₁_mem, havg h₁_mem h₁, sub_zero]
    have hsub : E.toConditionalDensityFamily.avgScore α₂ x y₁ -
        E.toConditionalDensityFamily.avgScore α₂ x y₂ = s y₁ - s y₂ := by
      ext k
      simp only [Pi.sub_apply, ConditionalDensityFamily.avgScore_apply, s, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, E.score_toConditionalDensityFamily h₂_mem, ← mul_sub,
        ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rwa [havg h₂_mem h₂, sub_zero] at hsub
  set v := α₂ - α₁
  have hq := hpsd_int.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
  rw [show (-integralHessian ψ α₁ α₂) *ᵥ v = s y₂ - s y₁ by
      rw [Matrix.neg_mulVec, hmvt, hgrad_diff, neg_sub],
    show v ⬝ᵥ v = vecNorm v ^ 2 by
      rw [sq_vecNorm, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by ring] at hq
  have hcs := (le_abs_self (v ⬝ᵥ (s y₂ - s y₁))).trans
    (abs_dotProduct_le_vecNorm_mul_vecNorm v (s y₂ - s y₁))
  have hc2v : c₂ * vecNorm v ≤ vecNorm (s y₂ - s y₁) := by
    rcases eq_or_lt_of_le (vecNorm_nonneg v) with hv0 | hvpos
    · rw [← hv0, mul_zero]; exact vecNorm_nonneg _
    · nlinarith
  have hle : vecNorm v ≤ c₂⁻¹ * vecNorm (s y₂ - s y₁) := by
    rw [← one_mul (vecNorm v), ← inv_mul_cancel₀ hc₂.ne', mul_assoc]
    exact mul_le_mul_of_nonneg_left hc2v (inv_nonneg.mpr hc₂.le)
  rwa [vecNorm_sub_comm α₂ α₁, vecNorm_sub_comm (s y₂) (s y₁)] at hle

/-- Automatic measurability of any maximum likelihood estimator map $y^n \mapsto \alpha^*(y^n)$
under Assumption 3 on a convex open parameter domain $\mathcal{A}$: Lipschitz stability in the
measurable empirical mean sufficient statistic $s(y^n)$ implies $\alpha^*$ factors continuously
through $\mathrm{range}(s)$. -/
theorem measurable_of_isMLE (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {x : Fin n → 𝒳} {c₂ : ℝ} (hConv : Convex ℝ E.paramDomain)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    Measurable αMLE := by
  have hc₂ : 0 < c₂ :=
    ((ConditionalDensityFamily.hasHessianSingularValueLowerBound_iff _ _ _).mp hH).1
  let s : (Fin n → 𝒴) → (Fin K → ℝ) := fun y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, E.embedding (x i) (y i)
  have hs_meas : Measurable s := (Finset.measurable_sum Finset.univ fun i _ ↦
    (E.measurable_embedding (x i)).comp (measurable_pi_apply i)).const_smul (n : ℝ)⁻¹
  have hlip : ∀ y₁ y₂, vecNorm (αMLE y₁ - αMLE y₂) ≤ c₂⁻¹ * vecNorm (s y₁ - s y₂) :=
    fun y₁ y₂ ↦ E.vecNorm_mle_sub_mle_le hConv hH (hMLE y₁) (hMLE y₂)
  let g : Set.range s → (Fin K → ℝ) := fun z ↦ αMLE z.2.choose
  have hg_eq : ∀ y : Fin n → 𝒴, g ⟨s y, y, rfl⟩ = αMLE y := fun y ↦ by
    have h0 : vecNorm (αMLE (⟨s y, y, rfl⟩ : Set.range s).2.choose - αMLE y) ≤ 0 := by
      simpa [vecNorm_zero, (⟨s y, y, rfl⟩ : Set.range s).2.choose_spec] using
        hlip (⟨s y, y, rfl⟩ : Set.range s).2.choose y
    exact sub_eq_zero.mp (congrArg WithLp.ofLp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))))
  have hnorm_le : ∀ v : Fin K → ℝ, ‖v‖ ≤ vecNorm v := fun v ↦
    (pi_norm_le_iff_of_nonneg (vecNorm_nonneg v)).mpr fun k ↦ by
      rw [Real.norm_eq_abs]; exact abs_apply_le_vecNorm v k
  have hvec_le : ∀ v : Fin K → ℝ, vecNorm v ≤ Real.sqrt K * ‖v‖ := fun v ↦ by
    rw [vecNorm_def]
    calc Real.sqrt (∑ k : Fin K, v k ^ 2)
        ≤ Real.sqrt (∑ _k : Fin K, ‖v‖ ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k) 2)
      _ = Real.sqrt K * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Real.sqrt_mul (Nat.cast_nonneg K), Real.sqrt_sq (norm_nonneg v)]
  have hg_cont : Continuous g := Metric.continuous_iff.mpr fun a ε hε ↦ by
    let L : ℝ := c₂⁻¹ * Real.sqrt K + 1; have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun b hab ↦ ?_⟩
    rw [dist_eq_norm]
    have h4 : ‖g b - g a‖ ≤ c₂⁻¹ * Real.sqrt K * dist b a :=
      (hnorm_le _).trans ((hlip b.2.choose a.2.choose).trans ((mul_le_mul_of_nonneg_left
        (hvec_le _) (inv_nonneg.mpr hc₂.le)).trans_eq (by
          rw [Subtype.dist_eq, dist_eq_norm, b.2.choose_spec, a.2.choose_spec]; ring)))
    have h6 : L * dist b a < ε := by
      simpa [mul_div_cancel₀ _ hL.ne'] using mul_lt_mul_of_pos_left hab hL
    exact (h4.trans (mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) dist_nonneg)).trans_lt
      h6
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hU.preimage hg_cont)
  rw [show αMLE ⁻¹' U = s ⁻¹' V from Set.ext fun y ↦ by
    change αMLE y ∈ U ↔ s y ∈ V; rw [← hg_eq y]
    exact (Set.ext_iff.mp hV_eq ⟨s y, y, rfl⟩).symm]
  exact hV_open.measurableSet.preimage hs_meas

end ConditionalExponentialFamily

end Papers.arxiv_2606_28926

end
