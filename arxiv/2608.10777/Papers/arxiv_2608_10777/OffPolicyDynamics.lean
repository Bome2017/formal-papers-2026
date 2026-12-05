module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bangyan Liao, Chenglei Yu, Yuchen Yang,
   Chuanrui Wang, Zhisheng Song, Peidong Liu, Tailin Wu, "Path Integral Value Matching for
   Linear Quadratic Stochastic Optimal Control", arXiv:2608.10777 (v1),
   https://arxiv.org/abs/2608.10777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.ConditionalVariance
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeNovikov
public import Papers.arxiv_2608_10777.ControlledDiffusionFrom

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Off-Policy Estimator Itô Dynamics, Factorization, and Conditional Isometry

This module formalizes Steps 1–3 of the Appendix C proof of Theorem 4.3 for `arXiv:2608.10777v1`
under standard Lean axioms, generalized to any post-`t₀` controlled diffusion
`IsControlledDiffusionFrom prob t₀ hB u X` (`t₀ ≤ t ≤ s ≤ 1`):

* `logOffPolicyPathEstimator` (`Y_{t, s} = log ℳ(X_{[t, s]})`) and `controlDiscrepancyIntegrand`
  (`1_{(t, s]} (u* - u)`).
* **Step 1**: `logOffPolicyPathEstimator_ito_eq` (space-time Itô formula + HJB completion of the
  square) and `offPolicyPathEstimator_eq_exp_mul_stochasticExp` (Doléans–Dade factorization).
* **Step 2**: `offPolicyPathEstimator_integral_eq` (`eq:M_dynamics` martingale integral
  representation) and `condExp_offPolicyPathEstimator_eq` (conditional unbiasedness).
* **Step 3**: `condVar_offPolicyPathEstimator_eq_condExp_integral` and
  `condVar_offPolicyPathEstimator_le_mul_condExp_integral` (`eq:var_integral_bound`).

## Main declarations

* `Papers.arxiv_2608_10777.logOffPolicyPathEstimator`
* `Papers.arxiv_2608_10777.controlDiscrepancyIntegrand`
* `Papers.arxiv_2608_10777.logOffPolicyPathEstimator_ito_eq`
* `Papers.arxiv_2608_10777.offPolicyPathEstimator_eq_exp_mul_stochasticExp`
* `Papers.arxiv_2608_10777.offPolicyPathEstimator_integral_eq`
* `Papers.arxiv_2608_10777.condExp_offPolicyPathEstimator_eq`
* `Papers.arxiv_2608_10777.condVar_offPolicyPathEstimator_eq_condExp_integral`
* `Papers.arxiv_2608_10777.condVar_offPolicyPathEstimator_le_mul_condExp_integral`

## Source correspondence

* `chapters/3_method.tex`.
* `chapters/5_appendix.tex`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Finance
  TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2608_10777

/-! ### Off-Policy Estimator Dynamics, Doléans–Dade Factorization, and Isometry -/

section OffPolicyDynamics

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P_u : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

/-- Private helper: finite sums of `IntegrableOn` functions are `IntegrableOn`. -/
private lemma integrableOn_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ I, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ I, f i x) s μ := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Log-estimator `Y_{t, s} = log ℳ(X_{[t, s]}) = -V(X_s, s) - Ŝ(X_{[t, s]}, u) - Ŵ(X_{[t, s]})`
(Appendix C, proof of Theorem 4.3). -/
def logOffPolicyPathEstimator (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) : ℝ :=
  -V (X s ω) (s : ℝ) - girsanovActionFunctional hB u X t s ω - segmentWork prob X t s ω

/-- Function-level unfolding of `logOffPolicyPathEstimator`. -/
theorem logOffPolicyPathEstimator_def (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    logOffPolicyPathEstimator prob hB V u X t s = fun ω ↦
      -V (X s ω) (s : ℝ) - girsanovActionFunctional hB u X t s ω - segmentWork prob X t s ω := by
  rfl

/-- Pointwise evaluation of `logOffPolicyPathEstimator`. -/
@[simp, grind =] theorem logOffPolicyPathEstimator_apply (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    logOffPolicyPathEstimator prob hB V u X t s ω =
      -V (X s ω) (s : ℝ) - girsanovActionFunctional hB u X t s ω - segmentWork prob X t s ω := by
  rfl

/-- Compatibility `exp(Y_{t, s}) = ℳ(X_{[t, s]})`. -/
theorem exp_logOffPolicyPathEstimator (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (ω : Ω) :
    Real.exp (logOffPolicyPathEstimator prob hB V u X t s ω) =
      offPolicyPathEstimator prob hB V u X t s ω := by
  rw [logOffPolicyPathEstimator_apply, offPolicyPathEstimator_apply]

/-- Indicator-localized control discrepancy integrand `1_{(t, s]}(τ) (u*(X_τ, τ) - u(X_τ, τ))_k`. -/
def controlDiscrepancyIntegrand (prob : LQOptimalControl d m)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0)
    (k : Fin m) (τ : ℝ≥0) (ω : Ω) : ℝ :=
  (Set.Ioc t s).indicator
    (fun _ ↦ (optimalControl prob.σ V (X τ ω) (τ : ℝ) - u (X τ ω) (τ : ℝ)) k) τ

/-- Function-level unfolding of `controlDiscrepancyIntegrand`. -/
theorem controlDiscrepancyIntegrand_def (prob : LQOptimalControl d m)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) :
    controlDiscrepancyIntegrand prob V u X t s = fun k τ ω ↦ (Set.Ioc t s).indicator
      (fun _ ↦ (optimalControl prob.σ V (X τ ω) (τ : ℝ) - u (X τ ω) (τ : ℝ)) k) τ := by rfl

/-- Pointwise evaluation of `controlDiscrepancyIntegrand`. -/
@[simp, grind =] theorem controlDiscrepancyIntegrand_apply (prob : LQOptimalControl d m)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t s : ℝ≥0) (k : Fin m) (τ : ℝ≥0) (ω : Ω) :
    controlDiscrepancyIntegrand prob V u X t s k τ ω = (Set.Ioc t s).indicator
      (fun _ ↦ (optimalControl prob.σ V (X τ ω) (τ : ℝ) - u (X τ ω) (τ : ℝ)) k) τ := by rfl

/-- Under `u = optimalControl prob.σ V`, `controlDiscrepancyIntegrand` vanishes identically. -/
@[simp] theorem controlDiscrepancyIntegrand_optimalControl (prob : LQOptimalControl d m)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (t s : ℝ≥0) :
    controlDiscrepancyIntegrand prob V (optimalControl prob.σ V) X t s = 0 := by
  ext k τ ω; simp

private lemma locallyBrownianIntegrable_indicator_Ioc
    {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P_u H) {t s : ℝ≥0} (hts : t ≤ s) :
    LocallyBrownianIntegrable ℱ P_u (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ H τ ω) τ) := by
  have heq : (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ H τ ω) τ) =
      (fun τ ω ↦ if τ ≤ s then H τ ω else 0) - (fun τ ω ↦ if τ ≤ t then H τ ω else 0) := by
    ext τ ω; dsimp only [Pi.sub_apply]
    by_cases h1 : τ ≤ t
    · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t s) ↦ h1.not_gt h.1),
        ite_eq_left_iff.mpr fun (h : ¬ τ ≤ s) ↦ absurd (h1.trans hts) h,
        ite_eq_left_iff.mpr fun (h : ¬ τ ≤ t) ↦ absurd h1 h, sub_self]
    · by_cases h2 : τ ≤ s
      · rw [Set.indicator_of_mem (show τ ∈ Set.Ioc t s from ⟨lt_of_not_ge h1, h2⟩),
          ite_eq_left_iff.mpr fun (h : ¬ τ ≤ s) ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun (h : τ ≤ t) ↦ absurd h h1, sub_zero]
      · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t s) ↦ h2 h.2),
          ite_eq_right_iff.mpr fun (h : τ ≤ s) ↦ absurd h h2,
          ite_eq_right_iff.mpr fun (h : τ ≤ t) ↦ absurd h h1, sub_self]
  rw [heq]; exact (hH.ite_le_const s).sub (hH.ite_le_const t)

private lemma locallyBrownianIntegrable_finset_sum' {ι : Type*} (I : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ I, LocallyBrownianIntegrable ℱ P_u (H i)) :
    LocallyBrownianIntegrable ℱ P_u (fun τ ω ↦ ∑ i ∈ I, H i τ ω) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (⟨stronglyMeasurable_zero, Eventually.of_forall fun _ _ ↦ MemLp.zero⟩ :
        LocallyBrownianIntegrable ℱ P_u (fun _ _ ↦ 0))
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a I)).add (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

theorem locallyBrownianIntegrable_neg_optimalControl_coord
    {prob : LQOptimalControl d m} {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsSpaceTimeC12 (fun r y ↦ V y r)) (k : Fin m) :
    LocallyBrownianIntegrable ℱ P_u (fun τ ω ↦
      ∑ i : Fin d,
        spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω) * prob.σ (τ : ℝ) i k) := by
  obtain ⟨_, _, hX_pred, hcX, hσ, _, _⟩ := (isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX
  refine locallyBrownianIntegrable_finset_sum' Finset.univ fun i _ ↦ ?_
  have hg_pred : IsStronglyPredictable ℱ
      (fun τ ω ↦ spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω)) := by
    have hcoe : IsStronglyPredictable ℱ (fun (τ : ℝ≥0) (_ : Ω) ↦ (τ : ℝ)) :=
      MeasureTheory.StronglyAdapted.isStronglyPredictable_of_continuous
        (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ NNReal.continuous_coe)
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (hV.continuous_spaceTimeGradCoord i).stronglyMeasurable.comp_measurable
      (hcoe.measurable.prodMk hX_pred.measurable)
  exact (hσ i k).mul_continuous_predictable hg_pred (hcX.mono fun ω hcω ↦
    (hV.continuous_spaceTimeGradCoord i).comp (NNReal.continuous_coe.prodMk hcω))

theorem locallyBrownianIntegrable_controlDiscrepancyIntegrand
    {prob : LQOptimalControl d m} {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsSpaceTimeC12 (fun r y ↦ V y r))
    {t s : ℝ≥0} (hts : t ≤ s)
    (hu_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u
      (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ)) (k : Fin m) :
    LocallyBrownianIntegrable ℱ P_u (controlDiscrepancyIntegrand prob V u X t s k) := by
  have hopt := locallyBrownianIntegrable_indicator_Ioc
    (locallyBrownianIntegrable_neg_optimalControl_coord hX hV k).neg hts
  have heq : controlDiscrepancyIntegrand prob V u X t s k =
      (fun (τ : ℝ≥0) (ω : Ω) ↦ (Set.Ioc t s).indicator (fun _ ↦ -(∑ i : Fin d,
        spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω) * prob.σ (τ : ℝ) i k)) τ) -
      (fun (τ : ℝ≥0) (ω : Ω) ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ) := by
    ext τ ω; simp only [controlDiscrepancyIntegrand_apply, Pi.sub_apply]
    by_cases hmem : τ ∈ Set.Ioc t s
    · simp only [Set.indicator_of_mem hmem, PiLp.sub_apply, optimalControl_coord]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · simp [Set.indicator_of_notMem hmem]
  rw [heq]; exact hopt.sub (hu_loc k)

theorem sum_itoQuadVar_controlDiscrepancyIntegrand (prob : LQOptimalControl d m)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) {t s r : ℝ≥0} (ω : Ω)
    (hint : ∀ k : Fin m, IntegrableOn (fun τ : ℝ≥0 ↦
      (controlDiscrepancyIntegrand prob V u X t s k τ ω) ^ 2) (Set.Ioc 0 r) nnvolume) :
    ∑ k : Fin m, itoQuadVar (controlDiscrepancyIntegrand prob V u X t s k) r ω =
      ∫ τ in Set.Ioc t (min r s),
        ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume := by
  simp_rw [itoQuadVar_apply]
  rw [← integral_finsetSum Finset.univ fun k _ ↦ hint k]
  have hfn : (fun τ : ℝ≥0 ↦ ∑ k : Fin m, (controlDiscrepancyIntegrand prob V u X t s k τ ω) ^ 2) =
      (Set.Ioc t s).indicator (fun τ ↦
        ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2) := by
    ext τ; by_cases hmem : τ ∈ Set.Ioc t s
    · simp only [controlDiscrepancyIntegrand_apply, Set.indicator_of_mem hmem]
      rw [norm_sub_rev, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    · simp [controlDiscrepancyIntegrand_apply, Set.indicator_of_notMem hmem]
  have hinter : Set.Ioc 0 r ∩ Set.Ioc t s = Set.Ioc t (min r s) := by
    ext τ; simp only [Set.mem_inter_iff, Set.mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨_, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h3, h2, h4⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨bot_le.trans_lt h1, h2⟩, h1, h3⟩⟩
  rw [hfn, setIntegral_indicator measurableSet_Ioc, hinter]

/-- **Step 1a (`logOffPolicyPathEstimator_ito_eq`, Appendix C L301–323)**:
applying the multidimensional space-time Itô formula to `Y_{t, s} = log ℳ(X_{[t, s]})` along a
post-`t₀` controlled diffusion `IsControlledDiffusionFrom prob t₀ hB u X` (`t₀ ≤ t ≤ s ≤ 1`) and
substituting `IsHJBSolution prob V` yields
`Y_{t, s} = -V(X_t, t) - (1/2) ∫_t^s ‖u - u*‖² dr + ∫_t^s (u* - u) · dB_r` a.s. -/
theorem logOffPolicyPathEstimator_ito_eq {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u
      (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume) :
    logOffPolicyPathEstimator prob hB V u X t s =ᵐ[P_u] fun ω ↦
      -V (X t ω) (t : ℝ) -
        (1 / 2) * ∫ τ in Set.Ioc t s,
          ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume +
        multiLocalItoIntegral hB (controlDiscrepancyIntegrand prob V u X t s) s ω := by
  obtain ⟨_, hcB, _, hcX, hσ, hb, _⟩ := (isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX
  have hopt_loc (k : Fin m) := locallyBrownianIntegrable_indicator_Ioc
    (locallyBrownianIntegrable_neg_optimalControl_coord hX hV.isSpaceTimeC12 k) hts
  have hstoch_sub (k : Fin m) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (controlDiscrepancyIntegrand prob V u X t s k) s =ᵐ[P_u] fun ω ↦
      -(hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦
          ∑ i : Fin d, spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω') *
            prob.σ (τ : ℝ) i k) τ) s ω -
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω') (τ : ℝ) k) τ) s ω := by
    have heq : controlDiscrepancyIntegrand prob V u X t s k =
        -(fun (τ : ℝ≥0) (ω' : Ω) ↦ (Set.Ioc t s).indicator (fun _ ↦
          ∑ i : Fin d, spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω') *
            prob.σ (τ : ℝ) i k) τ) -
        (fun (τ : ℝ≥0) (ω' : Ω) ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω') (τ : ℝ) k) τ) := by
      ext τ ω'; simp only [controlDiscrepancyIntegrand_apply, Pi.sub_apply, Pi.neg_apply]
      by_cases hmem : τ ∈ Set.Ioc t s
      · simp only [Set.indicator_of_mem hmem, PiLp.sub_apply, optimalControl_coord]
        congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · simp [Set.indicator_of_notMem hmem]
    rw [heq]
    filter_upwards [((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist (hcB k)
        (hopt_loc k).neg (hu_loc k)).ae_eq_eval s,
      ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_neg_indist (hcB k)
        (hopt_loc k)).ae_eq_eval s] with ω h1 h2
    dsimp only [Pi.sub_apply, Pi.neg_apply] at h1 h2 ⊢; rw [h1, h2]
  have hu_sq : ∀ᵐ ω ∂P_u,
      IntegrableOn (fun τ ↦ ‖u (X τ ω) (τ : ℝ)‖ ^ 2) (Set.Ioc t s) nnvolume := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hu_loc k).ae_integrableOn_sq] with ω hω
    have hk (k : Fin m) : IntegrableOn (fun τ ↦ (u (X τ ω) (τ : ℝ) k) ^ 2)
        (Set.Ioc t s) nnvolume := by
      have hsub : Set.Ioc t s ⊆ Set.Ioc 0 s := Set.Ioc_subset_Ioc_left bot_le
      exact ((hω k s).mono_set hsub).congr_fun
        (fun τ hτ ↦ by simp [Set.indicator_of_mem hτ]) measurableSet_Ioc
    simp_rw [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    exact integrableOn_sum_finset Finset.univ fun k _ ↦ hk k
  have hD_int : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ : ℝ≥0 ↦ timeDeriv V (X τ ω) (τ : ℝ) +
      ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
      (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume := by
    filter_upwards [hcX, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ (hσ i k).ae_integrableOn_sq]
      with ω hcXω hbω hσsqω
    have hpath : Continuous (fun τ : ℝ≥0 ↦ ((τ : ℝ), X τ ω)) := NNReal.continuous_coe.prodMk hcXω
    have ht_int : IntegrableOn (fun τ : ℝ≥0 ↦ timeDeriv V (X τ ω) (τ : ℝ))
        (Set.Ioc t s) nnvolume := by
      simp_rw [timeDeriv_eq_spaceTimeTimeDeriv]
      exact (((hV.isSpaceTimeC12.continuous_spaceTimeTimeDeriv.comp
        hpath).continuousOn).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hgrad_int : IntegrableOn (fun τ : ℝ≥0 ↦
        ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ)
        (Set.Ioc t s) nnvolume := by
      simp_rw [inner_spaceGrad_eq_sum]
      refine integrableOn_sum_finset Finset.univ fun i _ ↦ ?_
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hV.isSpaceTimeC12.continuous_spaceTimeGradCoord i).comp hpath).continuousOn
        (s := Set.Icc t s)
      have hbi := (hbω i).mono_set (Set.Ioc_subset_Ioc ht0t hs1)
      exact (hbi.norm.const_mul C).mono'
        (((hV.isSpaceTimeC12.continuous_spaceTimeGradCoord i).comp hpath).aestronglyMeasurable.mul
          hbi.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hC τ (Set.Ioc_subset_Icc_self hτ)) (abs_nonneg _))
    have hhess_int : IntegrableOn (fun τ : ℝ≥0 ↦
        (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume := by
      simp_rw [diffusionHessianTrace_eq_sum_hessCoord]
      refine Integrable.const_mul (integrableOn_sum_finset Finset.univ fun i _ ↦
        integrableOn_sum_finset Finset.univ fun j _ ↦ ?_) (1 / 2)
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hV.isSpaceTimeC12.continuous_spaceTimeHessCoord i j).comp hpath).continuousOn
        (s := Set.Icc t s)
      have hcross : IntegrableOn
          (fun τ : ℝ≥0 ↦ ∑ k : Fin m, prob.σ (τ : ℝ) i k * prob.σ (τ : ℝ) j k)
          (Set.Ioc t s) nnvolume := by
        refine integrableOn_sum_finset Finset.univ fun k _ ↦ ?_
        have hsub : Set.Ioc t s ⊆ Set.Ioc 0 1 := Set.Ioc_subset_Ioc bot_le hs1
        have hm : AEStronglyMeasurable (fun τ : ℝ≥0 ↦ prob.σ (τ : ℝ) i k * prob.σ (τ : ℝ) j k)
            (nnvolume.restrict (Set.Ioc t s)) :=
          (((hσ i k).isStronglyPredictable.mul (hσ j k).isStronglyPredictable).mono
            ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk (measurable_const (a := ω))) |>.aestronglyMeasurable
        exact (((hσsqω i k 1).mono_set hsub).add ((hσsqω j k 1).mono_set hsub)).mono' hm
          (.of_forall fun τ ↦ by
            rw [Real.norm_eq_abs, abs_mul]; dsimp only [Pi.add_apply]
            nlinarith [sq_nonneg (|prob.σ (τ : ℝ) i k| - |prob.σ (τ : ℝ) j k|),
              sq_abs (prob.σ (τ : ℝ) i k), sq_abs (prob.σ (τ : ℝ) j k)])
      exact (hcross.norm.const_mul C).mono'
        (((hV.isSpaceTimeC12.continuous_spaceTimeHessCoord i j).comp hpath).aestronglyMeasurable.mul
          hcross.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun τ hτ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa [Real.norm_eq_abs] using hC τ (Set.Ioc_subset_Icc_self hτ)) (abs_nonneg _))
    exact (ht_int.add hgrad_int).add hhess_int
  filter_upwards [hX.ito_formula_sub hV.isSpaceTimeC12 ht0t hts hs1, ae_all_iff.mpr hstoch_sub,
    hu_sq, hf_path, hD_int] with ω hito hst huω hfω hDω
  have hst_sum : multiLocalItoIntegral hB (controlDiscrepancyIntegrand prob V u X t s) s ω =
      -multiLocalItoIntegral hB (fun k τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦
        ∑ i : Fin d, spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω') *
          prob.σ (τ : ℝ) i k) τ) s ω -
      multiLocalItoIntegral hB (fun k τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦
        u (X τ ω') (τ : ℝ) k) τ) s ω := by
    simp only [multiLocalItoIntegral_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hst k
  have hdrift_eq :
      ∫ τ in Set.Ioc t s, ((1 / 2) * ‖u (X τ ω) (τ : ℝ)‖ ^ 2 + prob.f (X τ ω) (τ : ℝ) +
        (timeDeriv V (X τ ω) (τ : ℝ) +
          ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
          (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ))) ∂nnvolume =
      (1 / 2) * ∫ τ in Set.Ioc t s,
        ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
    have hpde := hV.pde (X τ ω) ⟨τ.coe_nonneg, NNReal.coe_le_coe.mpr (hτ.2.trans hs1)⟩
    have hsq := half_norm_sq_add_inner_spaceGrad_diffusionAction prob.σ V (X τ ω) (τ : ℝ)
      (u (X τ ω) (τ : ℝ))
    rw [controlledDrift_apply, inner_add_right]; linarith
  have hlin_int :
      ((1 / 2) * (∫ τ in Set.Ioc t s, ‖u (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume) +
      (∫ τ in Set.Ioc t s, prob.f (X τ ω) (τ : ℝ) ∂nnvolume)) +
      (∫ τ in Set.Ioc t s, (timeDeriv V (X τ ω) (τ : ℝ) +
        ⟪spaceGrad V (X τ ω) (τ : ℝ), controlledDrift prob u (X τ ω) (τ : ℝ)⟫_ℝ +
        (1 / 2) * diffusionHessianTrace prob.σ V (X τ ω) (τ : ℝ)) ∂nnvolume) =
      (1 / 2) * ∫ τ in Set.Ioc t s,
        ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume := by
    rw [← integral_const_mul, ← integral_add (huω.const_mul (1 / 2)) hfω]
    exact (integral_add ((huω.const_mul (1 / 2)).add hfω) hDω).symm.trans hdrift_eq
  rw [logOffPolicyPathEstimator_apply, girsanovActionFunctional_apply, segmentWork_apply, hst_sum]
  linarith

/-- **Step 1b (`offPolicyPathEstimator_eq_exp_mul_stochasticExp`)**:
`ℳ(X_{[t, s]})` factors `P_u`-almost surely as `exp(-V(X_t, t))` times the Doléans–Dade
stochastic exponential `multiStochasticExpGen hB (controlDiscrepancyIntegrand prob V u X t s) s`. -/
theorem offPolicyPathEstimator_eq_exp_mul_stochasticExp {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u
      (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume) :
    offPolicyPathEstimator prob hB V u X t s =ᵐ[P_u] fun ω ↦
      Real.exp (-V (X t ω) (t : ℝ)) *
        multiStochasticExpGen hB (controlDiscrepancyIntegrand prob V u X t s) s ω := by
  have hH_loc := locallyBrownianIntegrable_controlDiscrepancyIntegrand hX hV.isSpaceTimeC12 hts
    hu_loc
  filter_upwards [logOffPolicyPathEstimator_ito_eq hX hV ht0t hts hs1 hu_loc hf_path,
    ae_all_iff.mpr fun k ↦ (hH_loc k).ae_integrableOn_sq] with ω hY hsq
  rw [← exp_logOffPolicyPathEstimator, hY, multiStochasticExpGen_apply, ← Real.exp_add,
    sum_itoQuadVar_controlDiscrepancyIntegrand prob V u X ω fun k ↦ hsq k s, min_self]
  congr 1; ring

/-- Private helper: under the uniform control error bound `‖u*(x, r) - u(x, r)‖^2 ≤ κ` on `[0, 1]`,
`u` is locally Brownian-integrable on `(t, s]`, every coordinate of `controlDiscrepancyIntegrand`
is bounded by `√κ`, and total quadratic variation is bounded by `κ * (s - t)`. -/
theorem controlDiscrepancy_bdd_and_quadVar_le
    {prob : LQOptimalControl d m} {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x r - u x r‖ ^ 2 ≤ κ) :
    (∀ (k : Fin m) (τ : ℝ≥0) (ω : Ω),
      |controlDiscrepancyIntegrand prob V u X t s k τ ω| ≤ Real.sqrt κ) ∧
    (∀ k : Fin m, BrownianIntegrable ℱ P_u (controlDiscrepancyIntegrand prob V u X t s k)) ∧
    (∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u
      (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ)) ∧
    (∀ r : ℝ≥0, ∀ᵐ ω ∂P_u,
      ∑ k : Fin m, itoQuadVar (controlDiscrepancyIntegrand prob V u X t s k) r ω ≤
        κ * ((s : ℝ) - (t : ℝ))) := by
  have := hB.isProbabilityMeasure
  have hbdd (k : Fin m) (τ : ℝ≥0) (ω : Ω) :
      |controlDiscrepancyIntegrand prob V u X t s k τ ω| ≤ Real.sqrt κ := by
    rw [controlDiscrepancyIntegrand_apply]
    by_cases hmem : τ ∈ Set.Ioc t s
    · rw [Set.indicator_of_mem hmem]
      have hr : (τ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨τ.coe_nonneg, NNReal.coe_le_coe.mpr (hmem.2.trans hs1)⟩
      have hcoord : |(optimalControl prob.σ V (X τ ω) (τ : ℝ) - u (X τ ω) (τ : ℝ)) k| ^ 2 ≤
          ‖optimalControl prob.σ V (X τ ω) (τ : ℝ) - u (X τ ω) (τ : ℝ)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, sq_abs]
        simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
          (f := fun j : Fin m ↦ ‖(optimalControl prob.σ V (X τ ω) (τ : ℝ) -
            u (X τ ω) (τ : ℝ)) j‖ ^ 2) (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
      exact Real.le_sqrt_of_sq_le (hcoord.trans (hu_err (X τ ω) (τ : ℝ) hr))
    · rw [Set.indicator_of_notMem hmem, abs_zero]; exact Real.sqrt_nonneg κ
  have hind_pred {g : ℝ≥0 → Ω → ℝ} (hg : IsStronglyPredictable ℱ g) :
      IsStronglyPredictable ℱ (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ g τ ω) τ) := by
    let ρ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then t else s
    have h1 : IsStronglyPredictable ℱ
        (fun τ (_ : Ω) ↦ (Set.Ioc t s).indicator (fun _ ↦ (1 : ℝ)) τ) := by
      rw [show (fun τ (_ : Ω) ↦ (Set.Ioc t s).indicator (fun _ ↦ (1 : ℝ)) τ) =
          simpleHolding ρ 1 (fun _ _ ↦ 1) by ext τ ω; simp [simpleHolding_def, ρ]]
      exact isStronglyPredictable_simpleHolding fun _ _ ↦ stronglyMeasurable_const
    have heq : (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ g τ ω) τ) =
        fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ (1 : ℝ)) τ * g τ ω := by
      ext τ ω; by_cases h : τ ∈ Set.Ioc t s <;> simp [h]
    rw [heq]; exact h1.mul hg
  have hH_bi (k : Fin m) :
      BrownianIntegrable ℱ P_u (controlDiscrepancyIntegrand prob V u X t s k) := by
    have hopt_pred := (locallyBrownianIntegrable_neg_optimalControl_coord hX hV.isSpaceTimeC12
      k).neg.isStronglyPredictable
    have hdiff_pred : IsStronglyPredictable ℱ
        (fun τ ω ↦ (optimalControl prob.σ V (X τ ω) (τ : ℝ) - u (X τ ω) (τ : ℝ)) k) := by
      have heq : (fun (τ : ℝ≥0) (ω : Ω) ↦
            (optimalControl prob.σ V (X τ ω) (τ : ℝ) - u (X τ ω) (τ : ℝ)) k) =
          (fun (τ : ℝ≥0) (ω : Ω) ↦ -(∑ i : Fin d,
            spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω) * prob.σ (τ : ℝ) i k)) -
          (fun (τ : ℝ≥0) (ω : Ω) ↦ u (X τ ω) (τ : ℝ) k) := by
        ext τ ω; simp only [PiLp.sub_apply, Pi.sub_apply, optimalControl_coord]
        congr 2; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [heq]; exact hopt_pred.sub (hu_pred k)
    have hsp : IsStronglyPredictable ℱ (controlDiscrepancyIntegrand prob V u X t s k) :=
      hind_pred hdiff_pred
    refine ⟨hsp, fun T ↦ ?_⟩
    have : IsFiniteMeasure ((timeMeasure T).prod P_u) := by infer_instance
    exact MemLp.of_bound (hsp.mono ℱ.predictable_le_prod).aestronglyMeasurable (Real.sqrt κ)
      (.of_forall fun ⟨τ, ω⟩ ↦ by rw [Real.norm_eq_abs]; exact hbdd k τ ω)
  have hu_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P_u
      (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ) := by
    have hopt := locallyBrownianIntegrable_indicator_Ioc
      (locallyBrownianIntegrable_neg_optimalControl_coord hX hV.isSpaceTimeC12 k).neg hts
    have heq : (fun (τ : ℝ≥0) (ω : Ω) ↦
          (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ) =
        (fun (τ : ℝ≥0) (ω : Ω) ↦ (Set.Ioc t s).indicator (fun _ ↦ -(∑ i : Fin d,
          spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω) * prob.σ (τ : ℝ) i k)) τ) -
        controlDiscrepancyIntegrand prob V u X t s k := by
      ext τ ω; simp only [controlDiscrepancyIntegrand_apply, Pi.sub_apply]
      by_cases hmem : τ ∈ Set.Ioc t s
      · simp only [Set.indicator_of_mem hmem, PiLp.sub_apply, optimalControl_coord]
        have : -∑ i : Fin d, spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω) *
            prob.σ (τ : ℝ) i k =
          -∑ i : Fin d, prob.σ (τ : ℝ) i k *
            spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω) := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        linarith
      · simp [Set.indicator_of_notMem hmem]
    rw [heq]; exact hopt.sub (hH_bi k).locallyBrownianIntegrable
  refine ⟨hbdd, hH_bi, hu_loc, fun r ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr fun k ↦ (hH_bi k).locallyBrownianIntegrable.ae_integrableOn_sq]
    with ω hsq
  rw [sum_itoQuadVar_controlDiscrepancyIntegrand prob V u X ω fun k ↦ hsq k r]
  by_cases htr : t < min r s
  · have hconst_int : IntegrableOn (fun _ : ℝ≥0 ↦ κ) (Set.Ioc t (min r s)) nnvolume := by
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc t (min r s))) :=
        isFiniteMeasure_restrict.mpr (by simp [nnvolume_Ioc])
      exact integrable_const κ
    have hfn_int : IntegrableOn (fun τ : ℝ≥0 ↦
        ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2)
        (Set.Ioc t (min r s)) nnvolume := by
      have hsum := integrableOn_sum_finset Finset.univ fun k _ ↦
        (hsq k r).mono_set (show Set.Ioc t (min r s) ⊆ Set.Ioc 0 r from
          fun τ hτ ↦ ⟨bot_le.trans_lt hτ.1, hτ.2.trans (min_le_left r s)⟩)
      refine hsum.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioc
      have hm : τ ∈ Set.Ioc t s := ⟨hτ.1, hτ.2.trans (min_le_right r s)⟩
      simp only [controlDiscrepancyIntegrand_apply, Set.indicator_of_mem hm]
      rw [norm_sub_rev, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    calc ∫ τ in Set.Ioc t (min r s),
            ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume
        ≤ ∫ _ in Set.Ioc t (min r s), κ ∂nnvolume :=
          setIntegral_mono_on hfn_int hconst_int measurableSet_Ioc fun τ hτ ↦ by
            rw [norm_sub_rev]
            exact hu_err (X τ ω) (τ : ℝ) ⟨τ.coe_nonneg,
              NNReal.coe_le_coe.mpr ((hτ.2.trans (min_le_right r s)).trans hs1)⟩
      _ = κ * (((min r s : ℝ≥0) : ℝ) - (t : ℝ)) := by
          rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral htr.le (fun _ ↦ κ),
            intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ κ * ((s : ℝ) - (t : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (sub_le_sub_right (NNReal.coe_le_coe.mpr (min_le_right r s)) _) hκ_nn
  · rw [Set.Ioc_eq_empty htr, setIntegral_empty]
    exact mul_nonneg hκ_nn (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))

/-- Private helper: pulling an arbitrary `ℱ t`-strongly measurable random variable `ξ` (with no
boundedness or moment assumptions) into a `multiLocalItoIntegral` supported on `Set.Ioc t s`. -/
private lemma multiLocalItoIntegral_indicator_Ioc_mul_ae_eq
    (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (hcB : ∀ k : Fin m, ∀ᵐ ω ∂P_u, Continuous (fun τ ↦ B k τ ω))
    {G : Fin m → ℝ≥0 → Ω → ℝ} (hG : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u (G k))
    {t s : ℝ≥0} (hts : t ≤ s) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[ℱ t] ξ) :
    multiLocalItoIntegral hB (fun k τ ω ↦ (Set.Ioc t s).indicator
      (fun _ ↦ ξ ω * G k τ ω) τ) s =ᵐ[P_u]
    fun ω ↦ ξ ω * multiLocalItoIntegral hB
      (fun k τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ G k τ ω') τ) s ω := by
  classical
  have := hB.isProbabilityMeasure
  have hcoord (k : Fin m) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω * G k τ ω) τ) s =ᵐ[P_u]
      fun ω ↦ ξ ω * (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun τ ω' ↦ (Set.Ioc t s).indicator (fun _ ↦ G k τ ω') τ) s ω := by
    let hW := hB.coord_isFilteredPreBrownianReal k
    let G_ind : ℝ≥0 → Ω → ℝ := fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ G k τ ω) τ
    have hG_ind : LocallyBrownianIntegrable ℱ P_u G_ind :=
      locallyBrownianIntegrable_indicator_Ioc (hG k) hts
    obtain ⟨ρ, hρ_loc, hρ_mono, _, hρ_bi⟩ := hG_ind.exists_isLocalizingSequence_brownianIntegrable
    let G_n (n : ℕ) (τ : ℝ≥0) (ω : Ω) : ℝ :=
      if (τ : WithTop ℝ≥0) ≤ ρ n ω then G_ind τ ω else 0
    let ξ_n (n : ℕ) (ω : Ω) : ℝ := {ω' | |ξ ω'| ≤ (n : ℝ)}.indicator ξ ω
    have hξn_sm (n : ℕ) : StronglyMeasurable[ℱ t] (ξ_n n) :=
      hξ.indicator (measurableSet_le hξ.norm.measurable measurable_const)
    have hξn_bdd (n : ℕ) (ω : Ω) : |ξ_n n ω| ≤ (n : ℝ) := by
      dsimp only [ξ_n]
      by_cases h : |ξ ω| ≤ (n : ℝ)
      · rwa [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, abs_zero]; positivity
    have hξG_pred : IsStronglyPredictable ℱ
        (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω * G k τ ω) τ) := by
      let σ_step : ℕ → ℝ≥0 := fun j ↦ if j = 0 then t else s
      have hξ_step : IsStronglyPredictable ℱ
          (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω) τ) := by
        rw [show (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω) τ) =
            simpleHolding σ_step 1 (fun _ ↦ ξ) by ext τ ω; simp [simpleHolding_def, σ_step]]
        exact isStronglyPredictable_simpleHolding fun j hj ↦ by
          obtain rfl := Nat.lt_one_iff.mp hj; simpa [σ_step] using hξ
      rw [show (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω * G k τ ω) τ) =
          fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω) τ * G k τ ω by
        ext τ ω; by_cases h : τ ∈ Set.Ioc t s <;> simp [h]]
      exact hξ_step.mul (hG k).isStronglyPredictable
    have hξG_loc : LocallyBrownianIntegrable ℱ P_u
        (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω * G k τ ω) τ) := by
      refine locallyBrownianIntegrable_iff_nat.mpr ⟨hξG_pred, fun N ↦ ?_⟩
      filter_upwards [hG_ind.ae_memLp] with ω hω
      exact ((hω N).const_mul (ξ ω)).mono
        ((hξG_pred.mono ℱ.predictable_le_prod).measurable.comp
          (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable
        (.of_forall fun τ ↦ by
          by_cases h : τ ∈ Set.Ioc t s <;> simp [G_ind, h])
    have hpull_n (n : ℕ) :
        hW.itoIntegral (fun u ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ_n n ω * G_n n u ω) u) s
          =ᵐ[P_u] fun ω ↦ ξ_n n ω * hW.itoIntegral (G_n n) s ω := by
      have hp := hW.itoIntegral_indicator_Ioc_mul_ae_eq (hcB k) hts le_rfl
        (hξn_sm n) (Nat.cast_nonneg n) (hξn_bdd n) (hρ_bi n)
      have hz : hW.itoIntegral (G_n n) t =ᵐ[P_u] 0 := by
        filter_upwards [hW.itoIntegral_eq_zero_on_event_ae (hcB k) (hρ_bi n) t] with ω hω
        exact hω fun τ hτ ↦ by
          dsimp only [G_n, G_ind]
          split_ifs
          · exact Set.indicator_of_notMem (fun h : τ ∈ Set.Ioc t s ↦ hτ.2.not_gt h.1) _
          · rfl
      filter_upwards [hp, hz] with ω h1 h2
      dsimp only [Pi.zero_apply] at h2
      rw [h1, show hW.itoIntegral (fun t ω ↦ if ↑t ≤ ρ n ω then G_ind t ω else 0) =
        hW.itoIntegral (G_n n) from rfl, h2, sub_zero]
    have hGn_bi (n : ℕ) : BrownianIntegrable ℱ P_u
        (fun u ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ_n n ω * G_n n u ω) u) :=
      brownianIntegrable_indicator_Ioc_mul s (hξn_sm n) (Nat.cast_nonneg n) (hξn_bdd n) (hρ_bi n)
    filter_upwards [hρ_loc.tendsto_top,
      ae_all_iff.mpr fun n ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae (hcB k) hξG_loc
        (hGn_bi n) s,
      ae_all_iff.mpr fun n ↦ hW.localItoIntegral_eq_itoIntegral_on_event_ae (hcB k) hG_ind
        (hρ_bi n) s,
      ae_all_iff.mpr hpull_n] with ω htop hev1 hev2 hp
    obtain ⟨n₁, hn₁⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top s))).exists
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge |ξ ω|
    let N := max n₁ n₂
    have hρN : (s : WithTop ℝ≥0) < ρ N ω := hn₁.trans_le (hρ_mono (le_max_left n₁ n₂) ω)
    have hξN : ξ_n N ω = ξ ω :=
      Set.indicator_of_mem (hn₂.trans (Nat.cast_le.mpr (le_max_right n₁ n₂))) _
    have h1 := hev1 N fun τ hτ ↦ by
      have hτN : (τ : WithTop ℝ≥0) ≤ ρ N ω := (WithTop.coe_le_coe.mpr hτ.2).trans hρN.le
      dsimp only [G_n, G_ind]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hτN h, hξN]
      by_cases hm : τ ∈ Set.Ioc t s <;> simp [hm]
    have h2 := hev2 N fun τ hτ ↦ by
      have hτN : (τ : WithTop ℝ≥0) ≤ ρ N ω := (WithTop.coe_le_coe.mpr hτ.2).trans hρN.le
      exact (ite_eq_left_iff.mpr fun h ↦ absurd hτN h).symm
    rw [h1, hp N, hξN, ← h2]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  simp only [multiLocalItoIntegral_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hω k

private lemma offPolicyPathEstimator_intermediate_ae_eq {prob : LQOptimalControl d m}
    {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s r : ℝ≥0} (ht0t : t₀ ≤ t) (htr : t ≤ r) (hrs : r ≤ s) (hs1 : s ≤ 1)
    (hu_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u
      (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume) :
    offPolicyPathEstimator prob hB V u X t r =ᵐ[P_u] fun ω ↦
      Real.exp (-V (X t ω) (t : ℝ)) *
        multiStochasticExpGen hB (controlDiscrepancyIntegrand prob V u X t s) r ω := by
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX).2.1
  have hu_loc_r (k : Fin m) : LocallyBrownianIntegrable ℱ P_u
      (fun τ ω ↦ (Set.Ioc t r).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ) := by
    have heq : (fun τ ω ↦ (Set.Ioc t r).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ) =
        fun τ ω ↦ if τ ≤ r then (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ else 0 := by
      ext τ ω; by_cases h1 : τ ≤ r
      · rw [ite_eq_left_iff.mpr fun (h : ¬ τ ≤ r) ↦ absurd h1 h]
        by_cases h2 : t < τ
        · rw [Set.indicator_of_mem (show τ ∈ Set.Ioc t r from ⟨h2, h1⟩),
            Set.indicator_of_mem (show τ ∈ Set.Ioc t s from ⟨h2, h1.trans hrs⟩)]
        · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t r) ↦ h2 h.1),
            Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t s) ↦ h2 h.1)]
      · rw [ite_eq_right_iff.mpr fun (h : τ ≤ r) ↦ absurd h h1,
          Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t r) ↦ h1 h.2)]
    rw [heq]; exact (hu_loc k).ite_le_const r
  have hf_r : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t r) nnvolume :=
    hf_path.mono fun ω hω ↦ hω.mono_set (Set.Ioc_subset_Ioc_right hrs)
  have hfac_r := offPolicyPathEstimator_eq_exp_mul_stochasticExp hX hV ht0t htr (hrs.trans hs1)
    hu_loc_r hf_r
  let H_s := controlDiscrepancyIntegrand prob V u X t s
  let H_r := controlDiscrepancyIntegrand prob V u X t r
  have hHs_loc := locallyBrownianIntegrable_controlDiscrepancyIntegrand hX hV.isSpaceTimeC12
    (htr.trans hrs) hu_loc
  have hHr_eq (k : Fin m) : H_r k = fun (τ : ℝ≥0) (ω : Ω) ↦
      if (τ : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) then H_s k τ ω else 0 := by
    ext τ ω; simp only [H_r, H_s, controlDiscrepancyIntegrand_apply, WithTop.coe_le_coe]
    by_cases h1 : τ ≤ r
    · rw [ite_eq_left_iff.mpr fun (h : ¬ τ ≤ r) ↦ absurd h1 h]
      by_cases h2 : t < τ
      · rw [Set.indicator_of_mem (show τ ∈ Set.Ioc t r from ⟨h2, h1⟩),
          Set.indicator_of_mem (show τ ∈ Set.Ioc t s from ⟨h2, h1.trans hrs⟩)]
      · rw [Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t r) ↦ h2 h.1),
          Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t s) ↦ h2 h.1)]
    · rw [ite_eq_right_iff.mpr fun (h : τ ≤ r) ↦ absurd h h1,
        Set.indicator_of_notMem (fun (h : τ ∈ Set.Ioc t r) ↦ h1 h.2)]
  have hstop := (stoppedProcess_multiStochasticExpGen_indist hB hcB hHs_loc
    (isStoppingTime_const ℱ r)).ae_eq_eval r
  filter_upwards [hfac_r, hstop] with ω h1 h2
  rw [h1]; congr 1
  change multiStochasticExpGen hB H_r r ω = multiStochasticExpGen hB H_s r ω
  rw [show H_r = fun k (τ : ℝ≥0) ω' ↦ if (τ : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)
      then H_s k τ ω' else 0 from funext hHr_eq, ← h2,
    stoppedProcess_eq_of_le (τ := fun _ : Ω ↦ (r : WithTop ℝ≥0)) le_rfl]

/-- **Step 2a (`offPolicyPathEstimator_integral_eq`, `eq:M_dynamics` Appendix C L325–337)**:
the off-policy estimator satisfies the exponential martingale integral representation
`ℳ(X_{[t, s]}) =ᵐ[P_u] exp(-V(X_t, t)) + ∫_t^s ℳ_{t, r} (u*(X_r, r) - u(X_r, r)) · dB_r`
where `ℳ_{t, r}(ω) = exp(-V(X_t(ω), t)) * ℰ(1_{(t, s]}(u* - u))_r(ω)` agrees `P_u`-a.s. with
`offPolicyPathEstimator prob hB V u X t r` for every `r ∈ [t, s]`. -/
theorem offPolicyPathEstimator_integral_eq {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_loc : ∀ k : Fin m, LocallyBrownianIntegrable ℱ P_u
      (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ u (X τ ω) (τ : ℝ) k) τ))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume) :
    let H := controlDiscrepancyIntegrand prob V u X t s
    let M_proc : ℝ≥0 → Ω → ℝ := fun r ω ↦
      Real.exp (-V (X t ω) (t : ℝ)) * multiStochasticExpGen hB H r ω
    (∀ r ∈ Set.Icc t s, offPolicyPathEstimator prob hB V u X t r =ᵐ[P_u] M_proc r) ∧
    (offPolicyPathEstimator prob hB V u X t s =ᵐ[P_u] fun ω ↦
      Real.exp (-V (X t ω) (t : ℝ)) +
        multiLocalItoIntegral hB (fun k r ω' ↦ (Set.Ioc t s).indicator
          (fun _ ↦ M_proc r ω' *
            (optimalControl prob.σ V (X r ω') (r : ℝ) - u (X r ω') (r : ℝ)) k) r) s ω) := by
  intro H M_proc
  have hX_iff := (isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX
  have hcB := hX_iff.2.1
  have hX_pred := hX_iff.2.2.1
  have hH_loc := locallyBrownianIntegrable_controlDiscrepancyIntegrand hX hV.isSpaceTimeC12 hts
    hu_loc
  let E := multiStochasticExpGen hB H
  have hZ_pred : IsStronglyPredictable ℱ E :=
    isStronglyPredictable_multiStochasticExpGen hB fun k ↦ (hH_loc k).isStronglyPredictable
  have hZ_cont : ∀ᵐ ω ∂P_u, Continuous (fun r ↦ E r ω) :=
    ae_continuous_multiStochasticExpGen hB hcB hH_loc
  have hEH_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P_u (fun r ω' ↦ E r ω' * H k r ω') :=
    (hH_loc k).mul_continuous_predictable hZ_pred hZ_cont
  have hξ_sm : StronglyMeasurable[ℱ t] (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) := by
    have hVt_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-V y (t : ℝ))) :=
      Real.continuous_exp.comp (continuous_neg.comp
        (hV.isSpaceTimeC12.continuous.comp
          ((continuous_const (y := (t : ℝ))).prodMk continuous_id)))
    exact hVt_cont.comp_stronglyMeasurable (hX_pred.stronglyAdapted t)
  have hpull := multiLocalItoIntegral_indicator_Ioc_mul_ae_eq hB hcB hEH_loc hts hξ_sm
  have hito_E := (hB.multiStochasticExpGen_eq_one_add_indist hcB hH_loc).ae_eq_eval s
  have hfac_s := offPolicyPathEstimator_eq_exp_mul_stochasticExp hX hV ht0t hts hs1 hu_loc hf_path
  have hlhs_eq : (fun k r ω' ↦ (Set.Ioc t s).indicator
        (fun _ ↦ M_proc r ω' *
          (optimalControl prob.σ V (X r ω') (r : ℝ) - u (X r ω') (r : ℝ)) k) r) =
      fun k r ω' ↦ (Set.Ioc t s).indicator
        (fun _ ↦ Real.exp (-V (X t ω') (t : ℝ)) * (E r ω' * H k r ω')) r := by
    ext k r ω'; dsimp only [M_proc, E, H, controlDiscrepancyIntegrand_apply]
    by_cases h : r ∈ Set.Ioc t s <;> simp [h, mul_assoc]
  have hrhs_eq : (fun k r ω' ↦ (Set.Ioc t s).indicator
        (fun _ ↦ E r ω' * H k r ω') r) = fun k r ω' ↦ E r ω' * H k r ω' := by
    ext k r ω'; dsimp only [H, controlDiscrepancyIntegrand_apply]
    by_cases h : r ∈ Set.Ioc t s <;> simp [h]
  refine ⟨fun r hr ↦ offPolicyPathEstimator_intermediate_ae_eq hX hV ht0t hr.1 hr.2 hs1 hu_loc
      hf_path, ?_⟩
  filter_upwards [hfac_s, hito_E, hpull] with ω h1 h2 h3
  rw [hlhs_eq]
  have h3' : multiLocalItoIntegral hB (fun k r ω' ↦ (Set.Ioc t s).indicator
        (fun _ ↦ Real.exp (-V (X t ω') (t : ℝ)) * (E r ω' * H k r ω')) r) s ω =
      Real.exp (-V (X t ω) (t : ℝ)) *
        multiLocalItoIntegral hB (fun k r ω' ↦ E r ω' * H k r ω') s ω := by
    rw [← hrhs_eq]; exact h3
  rw [h1, h2, h3']; ring

/-- Private helper: `multiStochasticExpGen hB (c • controlDiscrepancyIntegrand ... t s) r =ᵐ[P_u] 1`
whenever `r ≤ t`, because `controlDiscrepancyIntegrand` vanishes on `(0, t]`. -/
private lemma multiStochasticExpGen_smul_controlDiscrepancy_eq_one_of_le
    {prob : LQOptimalControl d m} (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (hcB : ∀ k : Fin m, ∀ᵐ ω ∂P_u, Continuous (fun τ ↦ B k τ ω))
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {t s r : ℝ≥0} (hrt : r ≤ t) (c : ℝ)
    (hH_bi : ∀ k : Fin m,
      BrownianIntegrable ℱ P_u (controlDiscrepancyIntegrand prob V u X t s k)) :
    multiStochasticExpGen hB
      (fun k τ ω ↦ c * controlDiscrepancyIntegrand prob V u X t s k τ ω) r =ᵐ[P_u] 1 := by
  let cH : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k τ ω ↦ c * controlDiscrepancyIntegrand prob V u X t s k τ ω
  have hcH_bi (k : Fin m) : BrownianIntegrable ℱ P_u (cH k) := (hH_bi k).const_mul c
  have hloc_eq : multiLocalItoIntegral hB cH r =ᵐ[P_u] indepMultiIto hB cH r :=
    (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hcH_bi).ae_eq_eval r
  have hind0 (k : Fin m) :
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral (cH k) r =ᵐ[P_u] 0 := by
    filter_upwards [(hB.coord_isFilteredPreBrownianReal k).itoIntegral_eq_zero_on_event_ae
      (hcB k) (hcH_bi k) r] with ω hω
    exact hω fun τ hτ ↦ by
      change c * controlDiscrepancyIntegrand prob V u X t s k τ ω = 0
      rw [controlDiscrepancyIntegrand_apply,
        Set.indicator_of_notMem (fun h : τ ∈ Set.Ioc t s ↦ (hτ.2.trans hrt).not_gt h.1),
        mul_zero]
  filter_upwards [hloc_eq, ae_all_iff.mpr hind0] with ω h1 h2
  have hito0 : multiLocalItoIntegral hB cH r ω = 0 := by
    rw [h1, indepMultiIto_apply]
    exact Finset.sum_eq_zero fun k _ ↦ h2 k
  have hqv0 : ∑ k : Fin m, itoQuadVar (cH k) r ω = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [itoQuadVar_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    change (c * controlDiscrepancyIntegrand prob V u X t s k τ ω) ^ 2 = 0
    rw [controlDiscrepancyIntegrand_apply,
      Set.indicator_of_notMem (fun h : τ ∈ Set.Ioc t s ↦ (hτ.2.trans hrt).not_gt h.1),
      mul_zero, sq, mul_zero]
  rw [multiStochasticExpGen_apply, hito0, hqv0, Pi.one_apply]
  simp

/-- Private helper: conditional expectation of `multiStochasticExpGen hB (c • H) r` given `ℱ t`
equals `1` a.s. for `t ≤ r` under bounded quadratic variation. -/
theorem condExp_multiStochasticExpGen_smul_controlDiscrepancy_eq_one
    {prob : LQOptimalControl d m} {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s r : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1) (htr : t ≤ r)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ) (c : ℝ) :
    P_u[multiStochasticExpGen hB
      (fun k τ ω ↦ c * controlDiscrepancyIntegrand prob V u X t s k τ ω) r | ℱ t] =ᵐ[P_u] 1 := by
  have := hB.isProbabilityMeasure
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX).2.1
  obtain ⟨_, hH_bi, _, hqv⟩ := controlDiscrepancy_bdd_and_quadVar_le hX hV hts hs1 hu_pred
    hκ_nn hu_err
  let cH : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k τ ω ↦ c * controlDiscrepancyIntegrand prob V u X t s k τ ω
  have hcH_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P_u (cH k) :=
    ((hH_bi k).const_mul c).locallyBrownianIntegrable
  have hcH_qv (τ : ℝ≥0) : ∀ᵐ ω ∂P_u, ∑ k : Fin m, itoQuadVar (cH k) τ ω ≤
      c ^ 2 * (κ * ((s : ℝ) - (t : ℝ))) := by
    filter_upwards [hqv τ] with ω hω
    have heq : ∑ k : Fin m, itoQuadVar (cH k) τ ω =
        c ^ 2 * ∑ k : Fin m, itoQuadVar (controlDiscrepancyIntegrand prob V u X t s k) τ ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦
        congr_fun₂ (itoQuadVar_const_mul c (controlDiscrepancyIntegrand prob V u X t s k)) τ ω
    rw [heq]
    exact mul_le_mul_of_nonneg_left hω (sq_nonneg c)
  have hmart := (hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hcB hcH_loc hcH_qv).1
  exact (hmart.condExp_ae_eq htr).trans
    (multiStochasticExpGen_smul_controlDiscrepancy_eq_one_of_le hB hcB le_rfl c hH_bi)

/-- Private helper: under `MemLp (exp(-V(X_t, t))) 2 P_u` and `‖u* - u‖^2 ≤ κ`, the factored
process `M_proc r ω = exp(-V(X_t ω, t)) * multiStochasticExpGen hB H r ω` belongs to `L^2(P_u)`
with `∫ (M_proc r)^2 ∂P_u ≤ exp(κ * (s - t)) * ∫ exp(-V(X_t, t))^2 ∂P_u`, and `M_proc * H k` is
globally `BrownianIntegrable ℱ P_u`. -/
theorem memLp_two_and_brownianIntegrable_offPolicyFactor
    {prob : LQOptimalControl d m} {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    let H := controlDiscrepancyIntegrand prob V u X t s
    let M_proc : ℝ≥0 → Ω → ℝ := fun r ω ↦
      Real.exp (-V (X t ω) (t : ℝ)) * multiStochasticExpGen hB H r ω
    StronglyMeasurable[ℱ t] (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) ∧
    (∀ r : ℝ≥0, MemLp (M_proc r) 2 P_u) ∧
    (∀ r : ℝ≥0, ∫ ω, (M_proc r ω) ^ 2 ∂P_u ≤
      Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (Real.exp (-V (X t ω) (t : ℝ))) ^ 2 ∂P_u) ∧
    (∀ k : Fin m, BrownianIntegrable ℱ P_u (fun r ω ↦ M_proc r ω * H k r ω)) := by
  intro H M_proc
  have := hB.isProbabilityMeasure
  have hX_iff := (isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX
  have hcB := hX_iff.2.1
  have hX_pred := hX_iff.2.2.1
  obtain ⟨hbdd, hH_bi, _, hqv⟩ := controlDiscrepancy_bdd_and_quadVar_le hX hV hts hs1 hu_pred
    hκ_nn hu_err
  let ξ : Ω → ℝ := fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))
  let E := multiStochasticExpGen hB H
  let E2 := multiStochasticExpGen hB (fun k τ ω ↦ 2 * H k τ ω)
  have hξ_sm : StronglyMeasurable[ℱ t] ξ := by
    have hVt_cont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-V y (t : ℝ))) :=
      Real.continuous_exp.comp (continuous_neg.comp
        (hV.isSpaceTimeC12.continuous.comp
          ((continuous_const (y := (t : ℝ))).prodMk continuous_id)))
    exact hVt_cont.comp_stronglyMeasurable (hX_pred.stronglyAdapted t)
  have hH_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P_u (H k) :=
    (hH_bi k).locallyBrownianIntegrable
  have h2H_qv (τ : ℝ≥0) : ∀ᵐ ω ∂P_u, ∑ k : Fin m, itoQuadVar (fun r' ω' ↦ 2 * H k r' ω') τ ω ≤
      4 * (κ * ((s : ℝ) - (t : ℝ))) := by
    filter_upwards [hqv τ] with ω hω
    have heq : ∑ k : Fin m, itoQuadVar (fun r' ω' ↦ 2 * H k r' ω') τ ω =
        4 * ∑ k : Fin m, itoQuadVar (H k) τ ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [congr_fun₂ (itoQuadVar_const_mul 2 (H k)) τ ω]; ring
    linarith
  have hmart_E2 := (hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hcB
    (fun k ↦ (hH_loc k).const_mul 2) h2H_qv).1
  have hmart_E := hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hcB hH_loc hqv
  have hE_sq_le (r : ℝ≥0) :
      (fun ω ↦ (E r ω) ^ 2) ≤ᵐ[P_u] fun ω ↦ Real.exp (κ * ((s : ℝ) - (t : ℝ))) * E2 r ω := by
    filter_upwards [(multiStochasticExpGen_rpow_indist hB hcB hH_loc 2).ae_eq_eval r,
      hqv r] with ω hpow hqω
    have hpow2 : (E r ω) ^ 2 = (E r ω) ^ (2 : ℝ) := (Real.rpow_two _).symm
    rw [hpow2, hpow, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (multiStochasticExpGen_nonneg hB _ r ω)
    nlinarith
  have hE2_ce (r : ℝ≥0) : P_u[E2 r | ℱ t] =ᵐ[P_u] 1 := by
    by_cases htr : t ≤ r
    · exact condExp_multiStochasticExpGen_smul_controlDiscrepancy_eq_one hX hV hts hs1 htr hu_pred
        hκ_nn hu_err 2
    · have hrt : r ≤ t := le_of_not_ge htr
      have h1 := multiStochasticExpGen_smul_controlDiscrepancy_eq_one_of_le hB hcB hrt 2 hH_bi
      exact (condExp_congr_ae h1).trans (EventuallyEq.of_eq (condExp_const (ℱ.le t) (1 : ℝ)))
  have hM_mem_and_bd (r : ℝ≥0) :
      MemLp (M_proc r) 2 P_u ∧
      ∫ ω, (M_proc r ω) ^ 2 ∂P_u ≤
        Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (ξ ω) ^ 2 ∂P_u := by
    let ξ_n (n : ℕ) (ω : Ω) : ℝ := min (ξ ω) (n : ℝ)
    have hξn_sm (n : ℕ) : StronglyMeasurable[ℱ t] (ξ_n n) := by
      let : MeasurableSpace Ω := ℱ t
      exact (Continuous.min continuous_id continuous_const).comp_stronglyMeasurable hξ_sm
    have hξn_nn (n : ℕ) (ω : Ω) : 0 ≤ ξ_n n ω := le_min (Real.exp_pos _).le (Nat.cast_nonneg n)
    have hξn_bdd (n : ℕ) (ω : Ω) : |ξ_n n ω| ≤ (n : ℝ) := by
      rw [abs_of_nonneg (hξn_nn n ω)]; exact min_le_right _ _
    have hξn_le (n : ℕ) (ω : Ω) : ξ_n n ω ≤ ξ ω := min_le_left _ _
    have hE2_int : Integrable (E2 r) P_u := hmart_E2.integrable r
    have hE_sm : StronglyMeasurable (E r) :=
      (stronglyAdapted_multiStochasticExpGen hB (fun k ↦ (hH_loc k).isStronglyPredictable)
        r).mono (ℱ.le r)
    have hE2_sm : StronglyMeasurable (E2 r) := (hmart_E2.stronglyAdapted r).mono (ℱ.le r)
    have hbd_n (n : ℕ) :
        ∫⁻ ω, ENNReal.ofReal ((ξ_n n ω * E r ω) ^ 2) ∂P_u ≤
          ENNReal.ofReal (Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (ξ ω) ^ 2 ∂P_u) := by
      have hsq_int : Integrable (fun ω ↦ (ξ_n n ω * E r ω) ^ 2) P_u := by
        have hmem : MemLp (fun ω ↦ ξ_n n ω * E r ω) 2 P_u :=
          ((hmart_E.2.2.1 r).const_mul (n : ℝ)).mono
            (((hξn_sm n).mono (ℱ.le t)).mul hE_sm).aestronglyMeasurable
            (.of_forall fun ω ↦ by
              simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
              exact mul_le_mul_of_nonneg_right (hξn_bdd n ω) (abs_nonneg _))
        exact hmem.integrable_sq
      have hprod_int : Integrable (fun ω ↦ (ξ_n n ω) ^ 2 * E2 r ω) P_u :=
        (hE2_int.const_mul ((n : ℝ) ^ 2)).mono'
          ((((hξn_sm n).pow 2).mono (ℱ.le t)).mul hE2_sm).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
              abs_of_nonneg (multiStochasticExpGen_nonneg hB _ r ω)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (hξn_nn n ω) (min_le_right _ _) 2)
              (multiStochasticExpGen_nonneg hB _ r ω))
      rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpull_ce := condExp_mul_of_stronglyMeasurable_left ((hξn_sm n).pow 2) hprod_int hE2_int
      have hpull_int : ∫ ω, (ξ_n n ω) ^ 2 * E2 r ω ∂P_u = ∫ ω, (ξ_n n ω) ^ 2 ∂P_u := by
        rw [← integral_condExp (ℱ.le t) (f := fun ω ↦ (ξ_n n ω) ^ 2 * E2 r ω)]
        refine integral_congr_ae ?_
        filter_upwards [hpull_ce, hE2_ce r] with ω h1 h2
        change P_u[ξ_n n ^ 2 * E2 r | ℱ t] ω = (ξ_n n ω) ^ 2
        rw [h1, Pi.mul_apply, Pi.pow_apply, h2, Pi.one_apply, mul_one]
      calc ∫ ω, (ξ_n n ω * E r ω) ^ 2 ∂P_u
          = ∫ ω, (ξ_n n ω) ^ 2 * (E r ω) ^ 2 ∂P_u := by
            congr 1 with ω; ring
        _ ≤ ∫ ω, (ξ_n n ω) ^ 2 * (Real.exp (κ * ((s : ℝ) - (t : ℝ))) * E2 r ω) ∂P_u :=
            integral_mono_ae (by simpa [mul_pow] using hsq_int)
              (by simpa [mul_left_comm] using
                hprod_int.const_mul (Real.exp (κ * ((s : ℝ) - (t : ℝ)))))
              ((hE_sq_le r).mono fun ω hω ↦ mul_le_mul_of_nonneg_left hω (sq_nonneg _))
        _ = Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (ξ_n n ω) ^ 2 * E2 r ω ∂P_u := by
            rw [← integral_const_mul]; congr 1 with ω; ring
        _ = Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (ξ_n n ω) ^ 2 ∂P_u := by rw [hpull_int]
        _ ≤ Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (ξ ω) ^ 2 ∂P_u := by
            refine mul_le_mul_of_nonneg_left (integral_mono
              ((integrable_const ((n : ℝ) ^ 2)).mono'
                (((hξn_sm n).pow 2).mono (ℱ.le t)).aestronglyMeasurable
                (.of_forall fun ω ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                  exact pow_le_pow_left₀ (hξn_nn n ω) (min_le_right _ _) 2))
              hV_L2.integrable_sq fun ω ↦
                pow_le_pow_left₀ (hξn_nn n ω) (hξn_le n ω) 2) (Real.exp_pos _).le
    have hmono : Monotone (fun (n : ℕ) (ω : Ω) ↦ ENNReal.ofReal ((ξ_n n ω * E r ω) ^ 2)) :=
      fun i j hij ω ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (mul_nonneg (hξn_nn i ω) (multiStochasticExpGen_nonneg hB H r ω))
        (mul_le_mul_of_nonneg_right
          (min_le_min_left _ (Nat.cast_le.mpr hij)) (multiStochasticExpGen_nonneg hB H r ω)) 2)
    have hsup (ω : Ω) :
        (⨆ n : ℕ, ENNReal.ofReal ((ξ_n n ω * E r ω) ^ 2)) =
          ENNReal.ofReal ((M_proc r ω) ^ 2) := by
      refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (mul_nonneg (hξn_nn n ω) (multiStochasticExpGen_nonneg hB H r ω))
        (mul_le_mul_of_nonneg_right (hξn_le n ω) (multiStochasticExpGen_nonneg hB H r ω)) 2)) ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (ξ ω)
      have hN_eq : ξ_n N ω = ξ ω := min_eq_left hN
      exact le_iSup_of_le N (by dsimp only [M_proc, E]; rw [hN_eq])
    have haesm_M : AEStronglyMeasurable (M_proc r) P_u :=
      ((hξ_sm.mono (ℱ.le t)).mul hE_sm).aestronglyMeasurable
    have hlint : ∫⁻ ω, ENNReal.ofReal ((M_proc r ω) ^ 2) ∂P_u ≤
        ENNReal.ofReal (Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (ξ ω) ^ 2 ∂P_u) := by
      simp_rw [← hsup]
      have hl := lintegral_iSup (μ := P_u)
        (f := fun (n : ℕ) (ω : Ω) ↦ ENNReal.ofReal ((ξ_n n ω * E r ω) ^ 2))
        (fun n ↦ ENNReal.measurable_ofReal.comp
          ((((hξn_sm n).mono (ℱ.le t)).mul hE_sm).pow 2).measurable) hmono
      rw [hl]
      exact iSup_le hbd_n
    have hsq_M : Integrable (fun ω ↦ (M_proc r ω) ^ 2) P_u := by
      refine ⟨(continuous_pow 2).comp_aestronglyMeasurable haesm_M, ?_⟩
      rw [HasFiniteIntegral]
      refine (lintegral_mono fun ω ↦ ?_).trans_lt (hlint.trans_lt ENNReal.ofReal_lt_top)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    have hmem : MemLp (M_proc r) 2 P_u := (memLp_two_iff_integrable_sq haesm_M).mpr hsq_M
    refine ⟨hmem, ?_⟩
    have hbd_nn : 0 ≤ Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (ξ ω) ^ 2 ∂P_u :=
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_M (.of_forall fun _ ↦ sq_nonneg _)] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff hbd_nn).mp hlint
  refine ⟨hξ_sm, fun r ↦ (hM_mem_and_bd r).1, fun r ↦ (hM_mem_and_bd r).2, fun k ↦ ?_⟩
  let σ_step : ℕ → ℝ≥0 := fun j ↦ if j = 0 then t else s
  have hξ_step : IsStronglyPredictable ℱ
      (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω) τ) := by
    rw [show (fun τ ω ↦ (Set.Ioc t s).indicator (fun _ ↦ ξ ω) τ) =
        simpleHolding σ_step 1 (fun _ ↦ ξ) by ext τ ω; simp [simpleHolding_def, σ_step]]
    exact isStronglyPredictable_simpleHolding fun j hj ↦ by
      obtain rfl := Nat.lt_one_iff.mp hj; simpa [σ_step] using hξ_sm
  have hMH_pred : IsStronglyPredictable ℱ (fun r ω ↦ M_proc r ω * H k r ω) := by
    have heq : (fun r ω ↦ M_proc r ω * H k r ω) = fun r ω ↦
        (Set.Ioc t s).indicator (fun _ ↦ ξ ω) r * (E r ω * H k r ω) := by
      ext r ω
      by_cases h : r ∈ Set.Ioc t s
      · rw [Set.indicator_of_mem h]
        change ξ ω * E r ω * H k r ω = ξ ω * (E r ω * H k r ω)
        ring
      · have h0 : H k r ω = 0 := by
          change (Set.Ioc t s).indicator _ r = 0
          exact Set.indicator_of_notMem h _
        rw [Set.indicator_of_notMem h, h0, mul_zero, zero_mul]
    rw [heq]
    exact hξ_step.mul ((isStronglyPredictable_multiStochasticExpGen hB fun j ↦
      (hH_bi j).isStronglyPredictable).mul (hH_bi k).isStronglyPredictable)
  refine ⟨hMH_pred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have haesm_prod : AEStronglyMeasurable (Function.uncurry fun r ω ↦ M_proc r ω * H k r ω)
      ((timeMeasure T).prod P_u) :=
    (hMH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq haesm_prod).mpr ⟨(continuous_pow 2).comp_aestronglyMeasurable
    haesm_prod, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ ((continuous_pow 2).comp_aestronglyMeasurable
    haesm_prod).aemeasurable.eNorm]
  let B : ℝ := κ * (Real.exp (κ * ((s : ℝ) - (t : ℝ))) * ∫ ω, (ξ ω) ^ 2 ∂P_u)
  have hslice (r : ℝ≥0) :
      ∫⁻ ω, ‖(M_proc r ω * H k r ω) ^ 2‖ₑ ∂P_u ≤ ENNReal.ofReal B := by
    have hsq_r : Integrable (fun ω ↦ (M_proc r ω) ^ 2) P_u := (hM_mem_and_bd r).1.integrable_sq
    calc ∫⁻ ω, ‖(M_proc r ω * H k r ω) ^ 2‖ₑ ∂P_u
        ≤ ∫⁻ ω, ENNReal.ofReal (κ * (M_proc r ω) ^ 2) ∂P_u := lintegral_mono fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hk : (H k r ω) ^ 2 ≤ κ := by
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) (hbdd k r ω) 2).trans_eq (Real.sq_sqrt hκ_nn)
          calc (M_proc r ω * H k r ω) ^ 2 = (H k r ω) ^ 2 * (M_proc r ω) ^ 2 := by ring
            _ ≤ κ * (M_proc r ω) ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = ENNReal.ofReal (∫ ω, κ * (M_proc r ω) ^ 2 ∂P_u) :=
          (ofReal_integral_eq_lintegral_ofReal (hsq_r.const_mul κ)
            (.of_forall fun _ ↦ mul_nonneg hκ_nn (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal B := by
          rw [integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hM_mem_and_bd r).2 hκ_nn)
  have : IsFiniteMeasure (timeMeasure T) := by infer_instance
  exact (lintegral_mono hslice).trans_lt (by simp [lintegral_const, ENNReal.mul_lt_top])

/-- **Step 2b (`condExp_offPolicyPathEstimator_eq`, Unbiasedness)**:
under `MemLp (exp(-V(X_t, t))) 2 P_u` and `‖u* - u‖^2 ≤ κ`, `ℳ(X_{[t, s]})` belongs to `L^2(P_u)`
and is conditionally unbiased given `ℱ t`:
`P_u[offPolicyPathEstimator prob hB V u X t s | ℱ t] =ᵐ[P_u] fun ω ↦ exp(-V(X_t ω, t))`. -/
theorem condExp_offPolicyPathEstimator_eq {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume)
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    P_u[offPolicyPathEstimator prob hB V u X t s | ℱ t] =ᵐ[P_u]
      fun ω ↦ Real.exp (-V (X t ω) (t : ℝ)) := by
  have := hB.isProbabilityMeasure
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX).2.1
  obtain ⟨_, hH_bi, hu_loc, hqv⟩ := controlDiscrepancy_bdd_and_quadVar_le hX hV hts hs1 hu_pred
    hκ_nn hu_err
  obtain ⟨hξ_sm, hM_L2, _, _⟩ := memLp_two_and_brownianIntegrable_offPolicyFactor hX hV hts hs1
    hu_pred hκ_nn hu_err hV_L2
  have hfac := offPolicyPathEstimator_eq_exp_mul_stochasticExp hX hV ht0t hts hs1 hu_loc hf_path
  have hE_int : Integrable (multiStochasticExpGen hB
      (controlDiscrepancyIntegrand prob V u X t s) s) P_u :=
    ((hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hcB
      (fun k ↦ (hH_bi k).locallyBrownianIntegrable) hqv).1).integrable s
  have hE_ce := condExp_multiStochasticExpGen_smul_controlDiscrepancy_eq_one hX hV hts hs1 hts
    hu_pred hκ_nn hu_err 1
  simp only [one_mul] at hE_ce
  have hpull := condExp_mul_of_stronglyMeasurable_left hξ_sm ((hM_L2 s).integrable one_le_two)
    hE_int
  filter_upwards [condExp_congr_ae (m := ℱ t) hfac, hpull, hE_ce] with ω h1 h2 h3
  rw [h1]; change P_u[(fun ω' ↦ Real.exp (-V (X t ω') (t : ℝ))) * _ | ℱ t] ω = _
  rw [h2, Pi.mul_apply, h3, Pi.one_apply, mul_one]

/-- **Step 3a (`condVar_offPolicyPathEstimator_eq_condExp_integral`, `eq:var_integral_bound`)**:
conditional Itô isometry for `offPolicyPathEstimator`:
`Var[ℳ(X_{[t, s]}); P_u | ℱ t] =ᵐ[P_u] P_u[∫_t^s ℳ_{t, r}² ‖u*(X_r, r) - u(X_r, r)‖² dr | ℱ t]`,
where `M_proc r ω = exp(-V(X_t ω, t)) * multiStochasticExpGen hB H r ω` is the continuous
Doléans–Dade version satisfying `offPolicyPathEstimator prob hB V u X t r =ᵐ[P_u] M_proc r` for
every `r ∈ [t, s]`. -/
theorem condVar_offPolicyPathEstimator_eq_condExp_integral {prob : LQOptimalControl d m}
    {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume)
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    let H := controlDiscrepancyIntegrand prob V u X t s
    let M_proc : ℝ≥0 → Ω → ℝ := fun r ω ↦
      Real.exp (-V (X t ω) (t : ℝ)) * multiStochasticExpGen hB H r ω
    (∀ r ∈ Set.Icc t s, offPolicyPathEstimator prob hB V u X t r =ᵐ[P_u] M_proc r) ∧
    (Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] =ᵐ[P_u]
      P_u[fun ω ↦ ∫ r in Set.Ioc t s,
        (M_proc r ω) ^ 2 *
          ‖optimalControl prob.σ V (X r ω) (r : ℝ) - u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume | ℱ t]) := by
  intro H M_proc
  have := hB.isProbabilityMeasure
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX).2.1
  obtain ⟨_, _, hu_loc, _⟩ := controlDiscrepancy_bdd_and_quadVar_le hX hV hts hs1 hu_pred
    hκ_nn hu_err
  obtain ⟨_, _, _, hMH_bi⟩ := memLp_two_and_brownianIntegrable_offPolicyFactor hX hV hts hs1
    hu_pred hκ_nn hu_err hV_L2
  let K : Fin m → ℝ≥0 → Ω → ℝ := fun k r ω ↦ M_proc r ω * H k r ω
  obtain ⟨hM_inter, hM_dyn⟩ := offPolicyPathEstimator_integral_eq hX hV ht0t hts hs1 hu_loc
    hf_path
  have hK_eq : (fun k r ω' ↦ (Set.Ioc t s).indicator
        (fun _ ↦ M_proc r ω' *
          (optimalControl prob.σ V (X r ω') (r : ℝ) - u (X r ω') (r : ℝ)) k) r) = K := by
    ext k r ω'; dsimp only [K, H, controlDiscrepancyIntegrand_apply]
    by_cases h : r ∈ Set.Ioc t s <;> simp [h]
  rw [hK_eq] at hM_dyn
  have hloc_indep : multiLocalItoIntegral hB K s =ᵐ[P_u] indepMultiIto hB K s :=
    (hB.multiLocalItoIntegral_eq_indepMultiIto_indist hcB hMH_bi).ae_eq_eval s
  have hindep_t0 : indepMultiIto hB K t =ᵐ[P_u] 0 := by
    have hk0 (k : Fin m) :
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (K k) t =ᵐ[P_u] 0 := by
      filter_upwards [(hB.coord_isFilteredPreBrownianReal k).itoIntegral_eq_zero_on_event_ae
        (hcB k) (hMH_bi k) t] with ω hω
      exact hω fun τ hτ ↦ by
        change M_proc τ ω * controlDiscrepancyIntegrand prob V u X t s k τ ω = 0
        rw [controlDiscrepancyIntegrand_apply,
          Set.indicator_of_notMem (fun h : τ ∈ Set.Ioc t s ↦ hτ.2.not_gt h.1), mul_zero]
    filter_upwards [ae_all_iff.mpr hk0] with ω hω
    rw [indepMultiIto_apply, Pi.zero_apply]; exact Finset.sum_eq_zero fun k _ ↦ hω k
  have hce := condExp_offPolicyPathEstimator_eq hX hV ht0t hts hs1 hu_pred hf_path hκ_nn hu_err
    hV_L2
  have hdiff_ae :
      (offPolicyPathEstimator prob hB V u X t s -
        P_u[offPolicyPathEstimator prob hB V u X t s | ℱ t]) ^ 2 =ᵐ[P_u]
      fun ω ↦ (indepMultiIto hB K s ω - indepMultiIto hB K t ω) ^ 2 := by
    filter_upwards [hM_dyn, hloc_indep, hindep_t0, hce] with ω h1 h2 h3 h4
    dsimp only [Pi.pow_apply, Pi.sub_apply, Pi.zero_apply] at h3 ⊢
    rw [h1, h2, h3, h4]; ring
  have hiso := hB.condExp_sq_indepMultiIto_sub hcB hMH_bi hts
  have hqv_eq : (fun ω ↦ multiItoQuadVar K s ω - multiItoQuadVar K t ω) =ᵐ[P_u]
      fun ω ↦ ∫ r in Set.Ioc t s,
        (M_proc r ω) ^ 2 *
          ‖optimalControl prob.σ V (X r ω) (r : ℝ) - u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hMH_bi k).locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω hsq
    have hK_t : multiItoQuadVar K t ω = 0 := by
      rw [multiItoQuadVar_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [itoQuadVar_apply]
      refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
      change (M_proc τ ω * controlDiscrepancyIntegrand prob V u X t s k τ ω) ^ 2 = 0
      rw [controlDiscrepancyIntegrand_apply,
        Set.indicator_of_notMem (fun h : τ ∈ Set.Ioc t s ↦ hτ.2.not_gt h.1), mul_zero, sq, mul_zero]
    rw [hK_t, sub_zero, multiItoQuadVar_apply]; simp_rw [itoQuadVar_apply]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hsq k s]
    have hfn : (fun r : ℝ≥0 ↦ ∑ k : Fin m, (K k r ω) ^ 2) =
        (Set.Ioc t s).indicator (fun r ↦ (M_proc r ω) ^ 2 *
          ‖optimalControl prob.σ V (X r ω) (r : ℝ) - u (X r ω) (r : ℝ)‖ ^ 2) := by
      ext r; dsimp only [K, H]
      by_cases hm : r ∈ Set.Ioc t s
      · simp only [controlDiscrepancyIntegrand_apply, Set.indicator_of_mem hm, mul_pow,
          ← Finset.mul_sum]
        congr 1; rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      · simp [controlDiscrepancyIntegrand_apply, Set.indicator_of_notMem hm]
    have hinter : Set.Ioc 0 s ∩ Set.Ioc t s = Set.Ioc t s :=
      Set.inter_eq_right.mpr fun _ h ↦ ⟨bot_le.trans_lt h.1, h.2⟩
    rw [hfn, setIntegral_indicator measurableSet_Ioc, hinter]
  refine ⟨hM_inter, ?_⟩
  rw [condVar]
  exact (condExp_congr_ae hdiff_ae).trans (hiso.trans (condExp_congr_ae hqv_eq))

/-- **Step 3b (`condVar_offPolicyPathEstimator_le_mul_condExp_integral`, `eq:var_integral_bound`)**:
bounding `‖u*(X_r, r) - u(X_r, r)‖² ≤ κ` inside the conditional Itô isometry gives
`Var[ℳ(X_{[t, s]}); P_u | ℱ t] ≤ᵐ[P_u] κ • P_u[∫_t^s ℳ_{t, r}² dr | ℱ t]` and, for every
`ℱ t`-measurable set `A`,
`∫_A Var[ℳ(X_{[t, s]}); P_u | ℱ t] ∂P_u ≤ κ * ∫_t^s (∫_A P_u[ℳ_{t, r}² | ℱ t] ∂P_u) dr`. -/
theorem condVar_offPolicyPathEstimator_le_mul_condExp_integral {prob : LQOptimalControl d m}
    {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume)
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    let H := controlDiscrepancyIntegrand prob V u X t s
    let M_proc : ℝ≥0 → Ω → ℝ := fun r ω ↦
      Real.exp (-V (X t ω) (t : ℝ)) * multiStochasticExpGen hB H r ω
    (Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ≤ᵐ[P_u]
      fun ω ↦ κ * P_u[fun ω' ↦ ∫ r in Set.Ioc t s, (M_proc r ω') ^ 2 ∂nnvolume | ℱ t] ω) ∧
    (∀ A : Set Ω, MeasurableSet[ℱ t] A →
      ∫ ω in A, Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ω ∂P_u ≤
        κ * ∫ r in Set.Ioc t s,
          (∫ ω in A, P_u[fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2 | ℱ t] ω ∂P_u)
          ∂nnvolume) := by
  intro H M_proc
  have := hB.isProbabilityMeasure
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX).2.1
  obtain ⟨_, hH_bi, _, _⟩ := controlDiscrepancy_bdd_and_quadVar_le hX hV hts hs1 hu_pred
    hκ_nn hu_err
  obtain ⟨hξ_sm, hM_L2, hM_bd, hMH_bi⟩ := memLp_two_and_brownianIntegrable_offPolicyFactor hX hV
    hts hs1 hu_pred hκ_nn hu_err hV_L2
  obtain ⟨hM_inter, hiso⟩ := condVar_offPolicyPathEstimator_eq_condExp_integral hX hV ht0t hts hs1
    hu_pred hf_path hκ_nn hu_err hV_L2
  let K : Fin m → ℝ≥0 → Ω → ℝ := fun k r ω ↦ M_proc r ω * H k r ω
  let μ_ts : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc t s)
  have : IsFiniteMeasure μ_ts := isFiniteMeasure_restrict.mpr (by simp [nnvolume_Ioc])
  have hMsq_meas : Measurable (Function.uncurry fun r ω ↦ (M_proc r ω) ^ 2) := by
    have hξ_m : Measurable (fun p : ℝ≥0 × Ω ↦ Real.exp (-V (X t p.2) (t : ℝ))) :=
      (hξ_sm.mono (ℱ.le t)).measurable.comp measurable_snd
    have hE_m : Measurable (Function.uncurry fun r ω ↦ multiStochasticExpGen hB H r ω) :=
      ((isStronglyPredictable_multiStochasticExpGen hB fun k ↦
        (hH_bi k).isStronglyPredictable).mono ℱ.predictable_le_prod).measurable
    exact (hξ_m.mul hE_m).pow_const 2
  have hMsq_prod_int : Integrable (Function.uncurry fun r ω ↦ (M_proc r ω) ^ 2)
      (μ_ts.prod P_u) := by
    refine ⟨hMsq_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hMsq_meas.aemeasurable.eNorm]
    let B : ℝ := Real.exp (κ * ((s : ℝ) - (t : ℝ))) *
      ∫ ω, (Real.exp (-V (X t ω) (t : ℝ))) ^ 2 ∂P_u
    have hslice (r : ℝ≥0) : ∫⁻ ω, ‖(M_proc r ω) ^ 2‖ₑ ∂P_u ≤ ENNReal.ofReal B := by
      calc ∫⁻ ω, ‖(M_proc r ω) ^ 2‖ₑ ∂P_u
          = ENNReal.ofReal (∫ ω, (M_proc r ω) ^ 2 ∂P_u) := by
            rw [ofReal_integral_eq_lintegral_ofReal (hM_L2 r).integrable_sq
              (.of_forall fun _ ↦ sq_nonneg _)]
            refine lintegral_congr fun ω ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
        _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hM_bd r)
    exact (lintegral_mono hslice).trans_lt (by simp [lintegral_const, ENNReal.mul_lt_top])
  have hint_Msq : Integrable (fun ω ↦ ∫ r in Set.Ioc t s, (M_proc r ω) ^ 2 ∂nnvolume) P_u :=
    hMsq_prod_int.integral_prod_right
  have hlhs_int : Integrable (fun ω ↦ ∫ r in Set.Ioc t s, (M_proc r ω) ^ 2 *
      ‖optimalControl prob.σ V (X r ω) (r : ℝ) - u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume) P_u := by
    have hqv_int : Integrable (multiItoQuadVar K s) P_u :=
      hB.integrable_multiItoQuadVar hcB hMH_bi s
    refine hqv_int.congr ?_
    filter_upwards [ae_all_iff.mpr fun k ↦ (hMH_bi k).locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω hsq
    rw [multiItoQuadVar_apply]; simp_rw [itoQuadVar_apply]
    rw [← integral_finsetSum Finset.univ fun k _ ↦ hsq k s]
    have hfn : (fun r : ℝ≥0 ↦ ∑ k : Fin m, (K k r ω) ^ 2) =
        (Set.Ioc t s).indicator (fun r ↦ (M_proc r ω) ^ 2 *
          ‖optimalControl prob.σ V (X r ω) (r : ℝ) - u (X r ω) (r : ℝ)‖ ^ 2) := by
      ext r; dsimp only [K, H]
      by_cases hm : r ∈ Set.Ioc t s
      · simp only [controlDiscrepancyIntegrand_apply, Set.indicator_of_mem hm, mul_pow,
          ← Finset.mul_sum]
        congr 1; rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      · simp [controlDiscrepancyIntegrand_apply, Set.indicator_of_notMem hm]
    have hinter : Set.Ioc 0 s ∩ Set.Ioc t s = Set.Ioc t s :=
      Set.inter_eq_right.mpr fun _ h ↦ ⟨bot_le.trans_lt h.1, h.2⟩
    rw [hfn, setIntegral_indicator measurableSet_Ioc, hinter]
  have hptwise_le :
      (fun ω ↦ ∫ r in Set.Ioc t s, (M_proc r ω) ^ 2 *
        ‖optimalControl prob.σ V (X r ω) (r : ℝ) - u (X r ω) (r : ℝ)‖ ^ 2 ∂nnvolume) ≤ᵐ[P_u]
      fun ω ↦ κ * ∫ r in Set.Ioc t s, (M_proc r ω) ^ 2 ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hMH_bi k).locallyBrownianIntegrable.ae_integrableOn_sq,
      ae_continuous_multiStochasticExpGen hB hcB
        (fun k ↦ (hH_bi k).locallyBrownianIntegrable)] with ω hsq hcE
    have hM_int_on : IntegrableOn (fun r ↦ (M_proc r ω) ^ 2) (Set.Ioc t s) nnvolume :=
      (((continuous_const.mul hcE).pow 2).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    have hlhs_int_on : IntegrableOn (fun r ↦ (M_proc r ω) ^ 2 *
        ‖optimalControl prob.σ V (X r ω) (r : ℝ) - u (X r ω) (r : ℝ)‖ ^ 2)
        (Set.Ioc t s) nnvolume := by
      have hsum := (integrableOn_sum_finset Finset.univ fun k _ ↦ hsq k s).mono_set
        (show Set.Ioc t s ⊆ Set.Ioc 0 s from fun _ h ↦ ⟨bot_le.trans_lt h.1, h.2⟩)
      refine hsum.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      dsimp only [K, H, M_proc]
      simp only [controlDiscrepancyIntegrand_apply, Set.indicator_of_mem hr, mul_pow,
        ← Finset.mul_sum]
      congr 1; rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [← integral_const_mul]
    exact setIntegral_mono_on hlhs_int_on (hM_int_on.const_mul κ) measurableSet_Ioc fun r hr ↦ by
      rw [mul_comm κ]
      exact mul_le_mul_of_nonneg_left
        (hu_err (X r ω) (r : ℝ) ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr (hr.2.trans hs1)⟩)
        (sq_nonneg _)
  have hce_le :
      Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ≤ᵐ[P_u]
      fun ω ↦ κ * P_u[fun ω' ↦ ∫ r in Set.Ioc t s, (M_proc r ω') ^ 2 ∂nnvolume | ℱ t] ω := by
    have hmono := condExp_mono (m := ℱ t) hlhs_int (hint_Msq.const_mul κ) hptwise_le
    have hsmul : P_u[fun ω' ↦ κ * ∫ r in Set.Ioc t s, (M_proc r ω') ^ 2 ∂nnvolume | ℱ t] =ᵐ[P_u]
        fun ω ↦ κ * P_u[fun ω' ↦ ∫ r in Set.Ioc t s, (M_proc r ω') ^ 2 ∂nnvolume | ℱ t] ω :=
      condExp_smul (μ := P_u) κ (fun ω' ↦ ∫ r in Set.Ioc t s, (M_proc r ω') ^ 2 ∂nnvolume) (ℱ t)
    filter_upwards [hiso, hmono, hsmul] with ω h1 h2 h3
    rw [show Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ω = _ from h1]
    exact h2.trans_eq h3
  refine ⟨hce_le, fun A hA ↦ ?_⟩
  have hA_m : MeasurableSet A := ℱ.le t A hA
  have hswap :
      ∫ ω in A, (∫ r in Set.Ioc t s, (M_proc r ω) ^ 2 ∂nnvolume) ∂P_u =
        ∫ r in Set.Ioc t s,
          (∫ ω in A, P_u[fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2 | ℱ t] ω ∂P_u)
          ∂nnvolume := by
    have hres : Integrable (Function.uncurry fun r ω ↦ (M_proc r ω) ^ 2)
        (μ_ts.prod (P_u.restrict A)) :=
      hMsq_prod_int.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hf1 := integral_prod _ hres
    have hf2 := integral_prod_symm _ hres
    dsimp only [Function.uncurry] at hf1 hf2
    change ∫ ω in A, (∫ r, (M_proc r ω) ^ 2 ∂μ_ts) ∂P_u = _
    rw [← hf2, hf1]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hr_Icc : r ∈ Set.Icc t s := ⟨hr.1.le, hr.2⟩
    have hOff_sq_ae : (fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2) =ᵐ[P_u]
        fun ω' ↦ (M_proc r ω') ^ 2 :=
      (hM_inter r hr_Icc).mono fun _ hω ↦ by dsimp only; rw [hω]
    have hOff_int : Integrable (fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2) P_u :=
      (hM_L2 r).integrable_sq.congr hOff_sq_ae.symm
    rw [setIntegral_condExp (ℱ.le t) hOff_int hA]
    exact setIntegral_congr_ae hA_m (hOff_sq_ae.symm.mono fun _ hω _ ↦ hω)
  calc ∫ ω in A, Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ω ∂P_u
      ≤ ∫ ω in A, κ * P_u[fun ω' ↦ ∫ r in Set.Ioc t s, (M_proc r ω') ^ 2 ∂nnvolume | ℱ t] ω ∂P_u :=
        setIntegral_mono_ae_restrict integrable_condVar.integrableOn
          (integrable_condExp.const_mul κ).integrableOn (ae_restrict_of_ae hce_le)
    _ = κ * ∫ ω in A, P_u[fun ω' ↦ ∫ r in Set.Ioc t s, (M_proc r ω') ^ 2 ∂nnvolume | ℱ t] ω ∂P_u :=
        integral_const_mul _ _
    _ = κ * ∫ ω in A, (∫ r in Set.Ioc t s, (M_proc r ω) ^ 2 ∂nnvolume) ∂P_u := by
        rw [setIntegral_condExp (ℱ.le t) hint_Msq hA]
    _ = κ * ∫ r in Set.Ioc t s,
          (∫ ω in A, P_u[fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2 | ℱ t] ω ∂P_u)
          ∂nnvolume := by rw [hswap]


end OffPolicyDynamics
end Papers.arxiv_2608_10777
end
