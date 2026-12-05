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

public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.SpaceTimeNovikov
public import Papers.arxiv_2608_10777.OffPolicyDynamics

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Auxiliary Girsanov Measure and Off-Policy Variance Upper Bound (Theorem 4.3)

This module formalizes Steps 4–5 of Theorem 4.3 (`thrm:var_bound`) and its Appendix C proof for
`arXiv:2608.10777v1` under standard Lean axioms:

* **Step 4**: `varianceTiltedMeasure` (`ℚ^u`), `isProbabilityMeasure_varianceTiltedMeasure`,
  `condExp_sq_offPolicyPathEstimator_eq_tilted_condExp`, and
  `condExp_sq_offPolicyPathEstimator_le`.
* **Step 5**: `condVar_offPolicyPathEstimator_le` (under `MemLp (exp(-V(X_t, t))) 2 P_u`),
  `condVar_offPolicyPathEstimator_le_of_bddBelow` (under `V(x, t) ≥ V_inf`, with zero moment
  assumptions), `condVar_offPolicyPathEstimator_optimalControl_eq_zero` (`κ = 0`), and
  `tendsto_varianceUpperBound_zero` (`κ → 0⁺`).

## Main declarations

* `Papers.arxiv_2608_10777.varianceTiltedMeasure`
* `Papers.arxiv_2608_10777.isProbabilityMeasure_varianceTiltedMeasure`
* `Papers.arxiv_2608_10777.condExp_sq_offPolicyPathEstimator_eq_tilted_condExp`
* `Papers.arxiv_2608_10777.condExp_sq_offPolicyPathEstimator_le`
* `Papers.arxiv_2608_10777.condVar_offPolicyPathEstimator_le`
* `Papers.arxiv_2608_10777.condVar_offPolicyPathEstimator_le_of_bddBelow`
* `Papers.arxiv_2608_10777.condVar_offPolicyPathEstimator_optimalControl_eq_zero`
* `Papers.arxiv_2608_10777.tendsto_varianceUpperBound_zero`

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

section OffPolicyVarianceBound

variable {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P_u : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}

/-! ### Section 3: Auxiliary Girsanov Measure `ℚ^u` & Theorem 4.3 (Steps 4 & 5) -/

/-- Auxiliary tilted Girsanov measure `ℚ^u` on `[t, r]` with Radon–Nikodym derivative
`dℚ^u / dP_u = ℰ(2 · 1_{(t, r]}(u* - u) • B)_r` (Appendix C, L347–354). -/
def varianceTiltedMeasure (prob : LQOptimalControl d m) (hB : IsFilteredIndepPreBrownian ℱ B P_u)
    (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t r : ℝ≥0) : Measure Ω :=
  girsanovMeasure P_u (multiStochasticExpGen hB
    (fun k τ ω ↦ 2 * controlDiscrepancyIntegrand prob V u X t r k τ ω)) r

/-- Function-level unfolding of `varianceTiltedMeasure`. -/
theorem varianceTiltedMeasure_def (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t r : ℝ≥0) :
    varianceTiltedMeasure prob hB V u X t r =
      girsanovMeasure P_u (multiStochasticExpGen hB
        (fun k τ ω ↦ 2 * controlDiscrepancyIntegrand prob V u X t r k τ ω)) r := by rfl

/-- Evaluation of `varianceTiltedMeasure` on a measurable set `A`. -/
@[simp, grind =] theorem varianceTiltedMeasure_apply (prob : LQOptimalControl d m)
    (hB : IsFilteredIndepPreBrownian ℱ B P_u) (V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m))
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t r : ℝ≥0) {A : Set Ω} (hA : MeasurableSet A) :
    varianceTiltedMeasure prob hB V u X t r A =
      ∫⁻ ω in A, ENNReal.ofReal (multiStochasticExpGen hB
        (fun k τ ω' ↦ 2 * controlDiscrepancyIntegrand prob V u X t r k τ ω') r ω) ∂P_u :=
  girsanovMeasure_apply P_u _ r hA

/-- **Step 4a (`isProbabilityMeasure_varianceTiltedMeasure`)**:
under `‖u* - u‖^2 ≤ κ` on `[0, 1]`, `varianceTiltedMeasure prob hB V u X t r` (`t ≤ r ≤ 1`) is a
genuine probability measure that agrees identically with `P_u` on `ℱ t`
(`(varianceTiltedMeasure ...).trim (ℱ.le t) = P_u.trim (ℱ.le t)`). -/
theorem isProbabilityMeasure_varianceTiltedMeasure {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t r : ℝ≥0} (htr : t ≤ r) (hr1 : r ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ) :
    IsProbabilityMeasure (varianceTiltedMeasure prob hB V u X t r) ∧
      (varianceTiltedMeasure prob hB V u X t r).trim (ℱ.le t) = P_u.trim (ℱ.le t) := by
  have := hB.isProbabilityMeasure
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX).2.1
  obtain ⟨_, hH_bi, _, hqv⟩ := controlDiscrepancy_bdd_and_quadVar_le hX hV htr hr1 hu_pred
    hκ_nn hu_err
  let H2 : Fin m → ℝ≥0 → Ω → ℝ :=
    fun k τ ω ↦ 2 * controlDiscrepancyIntegrand prob V u X t r k τ ω
  have hH2_loc (k : Fin m) : LocallyBrownianIntegrable ℱ P_u (H2 k) :=
    ((hH_bi k).const_mul 2).locallyBrownianIntegrable
  have hH2_qv (τ : ℝ≥0) : ∀ᵐ ω ∂P_u, ∑ k : Fin m, itoQuadVar (H2 k) τ ω ≤
      4 * (κ * ((r : ℝ) - (t : ℝ))) := by
    filter_upwards [hqv τ] with ω hω
    have heq : ∑ k : Fin m, itoQuadVar (H2 k) τ ω =
        4 * ∑ k : Fin m, itoQuadVar (controlDiscrepancyIntegrand prob V u X t r k) τ ω := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [congr_fun₂ (itoQuadVar_const_mul 2
          (controlDiscrepancyIntegrand prob V u X t r k)) τ ω]; ring
    linarith
  obtain ⟨hmart, hint1, _, _⟩ := hB.martingale_multiStochasticExpGen_of_itoQuadVar_le hcB
    hH2_loc hH2_qv
  have hprob : IsProbabilityMeasure (varianceTiltedMeasure prob hB V u X t r) :=
    isProbabilityMeasure_girsanovMeasure (hmart.integrable r)
      (.of_forall fun ω ↦ multiStochasticExpGen_nonneg hB H2 r ω) (hint1 r)
  refine ⟨hprob, @Measure.ext Ω (ℱ t) _ _ fun A hA ↦ ?_⟩
  have hA_m : MeasurableSet A := ℱ.le t A hA
  rw [trim_measurableSet_eq (ℱ.le t) hA, trim_measurableSet_eq (ℱ.le t) hA,
    varianceTiltedMeasure_apply prob hB V u X t r hA_m,
    ← ofReal_integral_eq_lintegral_ofReal (hmart.integrable r).integrableOn
      (.of_forall fun ω ↦ multiStochasticExpGen_nonneg hB H2 r ω)]
  have hce2 := condExp_multiStochasticExpGen_smul_controlDiscrepancy_eq_one hX hV htr hr1 htr
    hu_pred hκ_nn hu_err 2
  rw [← setIntegral_condExp (ℱ.le t) (hmart.integrable r) hA,
    setIntegral_congr_ae hA_m (hce2.mono fun _ hω _ ↦ hω)]
  simp only [Pi.one_apply]
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top P_u A)]

/-- **Step 4b (`condExp_sq_offPolicyPathEstimator_eq_tilted_condExp`, Appendix C L350–354)**:
under the auxiliary Girsanov measure `ℚ^u = varianceTiltedMeasure prob hB V u X t r`,
`P_u[ℳ(X_{[t, r]})² | ℱ t] =ᵐ[P_u] ℚ^u[exp(-2 V(X_t, t) + ∫_t^r ‖u - u*‖² dτ) | ℱ t]`. -/
theorem condExp_sq_offPolicyPathEstimator_eq_tilted_condExp {prob : LQOptimalControl d m}
    {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t r : ℝ≥0} (ht0t : t₀ ≤ t) (htr : t ≤ r) (hr1 : r ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t r) nnvolume)
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    let Q_u := varianceTiltedMeasure prob hB V u X t r
    P_u[fun ω ↦ (offPolicyPathEstimator prob hB V u X t r ω) ^ 2 | ℱ t] =ᵐ[P_u]
      Q_u[fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ) +
        ∫ τ in Set.Ioc t r,
          ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume) | ℱ t] := by
  intro Q_u
  have := hB.isProbabilityMeasure
  have hcB := ((isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX).2.1
  obtain ⟨hQ_prob, htrim_eq⟩ := isProbabilityMeasure_varianceTiltedMeasure hX hV htr hr1 hu_pred
    hκ_nn hu_err
  obtain ⟨_, hH_bi, hu_loc, _⟩ := controlDiscrepancy_bdd_and_quadVar_le hX hV htr hr1 hu_pred
    hκ_nn hu_err
  obtain ⟨hξ_sm, hM_L2, _, _⟩ := memLp_two_and_brownianIntegrable_offPolicyFactor hX hV htr hr1
    hu_pred hκ_nn hu_err hV_L2
  let H := controlDiscrepancyIntegrand prob V u X t r
  let H2 : Fin m → ℝ≥0 → Ω → ℝ := fun k τ ω ↦ 2 * H k τ ω
  let Y : Ω → ℝ := fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ) +
    ∫ τ in Set.Ioc t r,
      ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume)
  have hfac := offPolicyPathEstimator_eq_exp_mul_stochasticExp hX hV ht0t htr hr1 hu_loc hf_path
  have hpow := (multiStochasticExpGen_rpow_indist hB hcB
    (fun k ↦ (hH_bi k).locallyBrownianIntegrable) 2).ae_eq_eval r
  have hsq_eq_ZY : (fun ω ↦ (offPolicyPathEstimator prob hB V u X t r ω) ^ 2) =ᵐ[P_u]
      fun ω ↦ multiStochasticExpGen hB H2 r ω * Y ω := by
    filter_upwards [hfac, hpow,
      ae_all_iff.mpr fun k ↦ (hH_bi k).locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω hf hp hsq
    have hV2 : Real.exp (-V (X t ω) (t : ℝ)) ^ 2 = Real.exp (-2 * V (X t ω) (t : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hqv_eq : (2 : ℝ) * ((2 : ℝ) - 1) / 2 * ∑ k : Fin m, itoQuadVar (H k) r ω =
        ∫ τ in Set.Ioc t r,
          ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume := by
      rw [sum_itoQuadVar_controlDiscrepancyIntegrand prob V u X ω fun k ↦ hsq k r, min_self]
      ring
    rw [hf, mul_pow, show (multiStochasticExpGen hB H r ω) ^ 2 =
      (multiStochasticExpGen hB H r ω) ^ (2 : ℝ) from (Real.rpow_two _).symm, hp]
    dsimp only [Y, H2]
    rw [hV2, hqv_eq, Real.exp_add]
    ring
  have hOff_sq_int : Integrable (fun ω ↦ (offPolicyPathEstimator prob hB V u X t r ω) ^ 2) P_u :=
    ((hM_L2 r).integrable_sq).congr (hfac.symm.mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hZY_int : Integrable (fun ω ↦ multiStochasticExpGen hB H2 r ω * Y ω) P_u :=
    hOff_sq_int.congr hsq_eq_ZY
  have hZ2_sm : StronglyMeasurable (multiStochasticExpGen hB H2 r) :=
    (stronglyAdapted_multiStochasticExpGen hB
      (fun k ↦ ((hH_bi k).const_mul 2).isStronglyPredictable) r).mono (ℱ.le r)
  have hY_int_Q : Integrable Y Q_u := by
    dsimp only [Q_u, varianceTiltedMeasure]
    rw [girsanovMeasure_def]
    change Integrable Y (P_u.withDensity fun ω ↦ ENNReal.ofReal (multiStochasticExpGen hB H2 r ω))
    rw [integrable_withDensity_iff (f := fun ω ↦ ENNReal.ofReal (multiStochasticExpGen hB H2 r ω))
      (ENNReal.measurable_ofReal.comp hZ2_sm.measurable) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hZY_int.congr (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (multiStochasticExpGen_nonneg hB H2 r ω), mul_comm]
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) hOff_sq_int
    (fun A hA _ ↦ by
      have hint_trim : Integrable (Q_u[Y | ℱ t]) (Q_u.trim (ℱ.le t)) :=
        integrable_condExp.trim (ℱ.le t) stronglyMeasurable_condExp
      rw [htrim_eq] at hint_trim
      exact (integrable_of_integrable_trim (ℱ.le t) hint_trim).integrableOn)
    (fun A hA _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
  have hA_m : MeasurableSet A := ℱ.le t A hA
  rw [setIntegral_trim (ℱ.le t) stronglyMeasurable_condExp hA, ← htrim_eq,
    ← setIntegral_trim (ℱ.le t) stronglyMeasurable_condExp hA,
    setIntegral_condExp (ℱ.le t) hY_int_Q hA]
  dsimp only [Q_u, varianceTiltedMeasure]
  rw [setIntegral_girsanovMeasure_eq hZ2_sm.aemeasurable
    (.of_forall fun ω ↦ multiStochasticExpGen_nonneg hB H2 r ω) hA_m Y]
  exact setIntegral_congr_ae hA_m (hsq_eq_ZY.symm.mono fun _ hω _ ↦ by
    simpa [smul_eq_mul] using hω)

/-- **Step 4c (`condExp_sq_offPolicyPathEstimator_le`, Appendix C L355)**:
`P_u[ℳ(X_{[t, r]})² | ℱ t] ≤ᵐ[P_u] fun ω ↦ exp(-2 * V(X_t ω, t)) * exp(κ * (r - t))`. -/
theorem condExp_sq_offPolicyPathEstimator_le {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t r : ℝ≥0} (ht0t : t₀ ≤ t) (htr : t ≤ r) (hr1 : r ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t r) nnvolume)
    {κ : ℝ} (hκ_nn : 0 ≤ κ)
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    P_u[fun ω ↦ (offPolicyPathEstimator prob hB V u X t r ω) ^ 2 | ℱ t] ≤ᵐ[P_u]
      fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ)) * Real.exp (κ * ((r : ℝ) - (t : ℝ))) := by
  have := hB.isProbabilityMeasure
  obtain ⟨_, hH_bi, _, hqv⟩ := controlDiscrepancy_bdd_and_quadVar_le hX hV htr hr1 hu_pred
    hκ_nn hu_err
  obtain ⟨hξ_sm, _, _, _⟩ := memLp_two_and_brownianIntegrable_offPolicyFactor hX hV htr hr1
    hu_pred hκ_nn hu_err hV_L2
  obtain ⟨hQ_prob, htrim_eq⟩ := isProbabilityMeasure_varianceTiltedMeasure hX hV htr hr1 hu_pred
    hκ_nn hu_err
  have htilted := condExp_sq_offPolicyPathEstimator_eq_tilted_condExp hX hV ht0t htr hr1 hu_pred
    hf_path hκ_nn hu_err hV_L2
  let Q_u := varianceTiltedMeasure prob hB V u X t r
  let Y : Ω → ℝ := fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ) +
    ∫ τ in Set.Ioc t r,
      ‖u (X τ ω) (τ : ℝ) - optimalControl prob.σ V (X τ ω) (τ : ℝ)‖ ^ 2 ∂nnvolume)
  let B_fn : Ω → ℝ := fun ω ↦
    Real.exp (-2 * V (X t ω) (t : ℝ)) * Real.exp (κ * ((r : ℝ) - (t : ℝ)))
  have hB_sm : StronglyMeasurable[ℱ t] B_fn := by
    have heq : B_fn = fun ω ↦ (Real.exp (-V (X t ω) (t : ℝ))) ^ 2 *
        Real.exp (κ * ((r : ℝ) - (t : ℝ))) := by
      ext ω; dsimp only [B_fn]; rw [← Real.exp_nat_mul]; ring_nf
    rw [heq]; exact (hξ_sm.pow 2).mul_const _
  have hB_int_P : Integrable B_fn P_u := by
    have heq : B_fn = fun ω ↦ (Real.exp (-V (X t ω) (t : ℝ))) ^ 2 *
        Real.exp (κ * ((r : ℝ) - (t : ℝ))) := by
      ext ω; dsimp only [B_fn]; rw [← Real.exp_nat_mul]; ring_nf
    rw [heq]; exact hV_L2.integrable_sq.mul_const _
  have hB_int_Q : Integrable B_fn Q_u := by
    have htr_P : Integrable B_fn (P_u.trim (ℱ.le t)) := hB_int_P.trim (ℱ.le t) hB_sm
    rw [← htrim_eq] at htr_P
    exact integrable_of_integrable_trim (ℱ.le t) htr_P
  have hY_le_P : Y ≤ᵐ[P_u] B_fn := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hH_bi k).locallyBrownianIntegrable.ae_integrableOn_sq,
      hqv r] with ω hsq hqr
    dsimp only [Y, B_fn]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (add_le_add_right ?_ _)
    have heq := sum_itoQuadVar_controlDiscrepancyIntegrand prob V u X ω fun k ↦ hsq k r
    rw [min_self] at heq
    exact heq ▸ hqr
  have hY_le_Q : Y ≤ᵐ[Q_u] B_fn :=
    (girsanovMeasure_absolutelyContinuous P_u _ r).ae_le hY_le_P
  have hZ2_sm : StronglyMeasurable (multiStochasticExpGen hB
      (fun k τ ω ↦ 2 * controlDiscrepancyIntegrand prob V u X t r k τ ω) r) :=
    (stronglyAdapted_multiStochasticExpGen hB
      (fun k ↦ ((hH_bi k).const_mul 2).isStronglyPredictable) r).mono (ℱ.le r)
  have hY_aem_Q : AEStronglyMeasurable Y Q_u := by
    have hY_ae_P : Y =ᵐ[P_u] fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ) +
        ∑ k : Fin m, itoQuadVar (controlDiscrepancyIntegrand prob V u X t r k) r ω) := by
      filter_upwards [ae_all_iff.mpr fun k ↦ (hH_bi k).locallyBrownianIntegrable.ae_integrableOn_sq]
        with ω hsq
      dsimp only [Y]
      rw [sum_itoQuadVar_controlDiscrepancyIntegrand prob V u X ω fun k ↦ hsq k r, min_self]
    have hsm : StronglyMeasurable (fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ) +
        ∑ k : Fin m, itoQuadVar (controlDiscrepancyIntegrand prob V u X t r k) r ω)) := by
      have h1 : StronglyMeasurable (fun ω ↦ -2 * V (X t ω) (t : ℝ)) := by
        have hVt : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ -2 * V y (t : ℝ)) :=
          continuous_const.mul (hV.isSpaceTimeC12.continuous.comp
            ((continuous_const (y := (t : ℝ))).prodMk continuous_id))
        exact (hVt.comp_stronglyMeasurable
          (((isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX).2.2.1.stronglyAdapted t)).mono
            (ℱ.le t)
      have h2 : StronglyMeasurable (fun ω ↦
          ∑ k : Fin m, itoQuadVar (controlDiscrepancyIntegrand prob V u X t r k) r ω) :=
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
          (isStronglyPredictable_itoQuadVar (hH_bi k).isStronglyPredictable).stronglyAdapted r).mono
          (ℱ.le r)
      exact Real.continuous_exp.comp_stronglyMeasurable (h1.add h2)
    exact (hsm.aestronglyMeasurable.mono_ac
      (girsanovMeasure_absolutelyContinuous P_u _ r)).congr
      ((girsanovMeasure_absolutelyContinuous P_u _ r).ae_eq hY_ae_P.symm)
  have hY_int_Q : Integrable Y Q_u :=
    hB_int_Q.mono' hY_aem_Q (hY_le_Q.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hω)
  have hce_Q_le : Q_u[Y | ℱ t] ≤ᵐ[Q_u] B_fn :=
    (condExp_mono (m := ℱ t) hY_int_Q hB_int_Q hY_le_Q).trans_eq
      (condExp_of_stronglyMeasurable (ℱ.le t) hB_sm hB_int_Q).eventuallyEq
  have hP_ac_Q : P_u ≪ Q_u :=
    absolutelyContinuous_girsanovMeasure hZ2_sm.aemeasurable
      (.of_forall fun ω ↦ multiStochasticExpGen_pos hB _ r ω)
  exact htilted.trans_le (hP_ac_Q.ae_le hce_Q_le)

/-- **Theorem 4.3 (`condVar_offPolicyPathEstimator_le`, `thrm:var_bound` & Appendix C L295–365)**:
suppose `IsControlledDiffusionFrom prob t₀ hB u X`, `IsHJBSolution prob V`, `t₀ ≤ t ≤ s ≤ 1`,
`‖u* - u‖² ≤ κ` on `[0, 1]`, and `exp(-V(X_t, t)) ∈ L²(P_u)`. Then
`Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ≤ᵐ[P_u]
  fun ω ↦ exp(-2 * V(X_t ω, t)) * (exp(κ * (s - t)) - 1)`. -/
theorem condVar_offPolicyPathEstimator_le {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume)
    {κ : ℝ}
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ≤ᵐ[P_u]
      fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ)) * (Real.exp (κ * ((s : ℝ) - (t : ℝ))) - 1) := by
  have := hB.isProbabilityMeasure
  have hκ_nn : 0 ≤ κ :=
    (sq_nonneg _).trans (hu_err 0 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨hξ_sm, _, _, _⟩ := memLp_two_and_brownianIntegrable_offPolicyFactor hX hV hts hs1
    hu_pred hκ_nn hu_err hV_L2
  obtain ⟨_, hset_var⟩ := condVar_offPolicyPathEstimator_le_mul_condExp_integral hX hV ht0t hts hs1
    hu_pred hf_path hκ_nn hu_err hV_L2
  let R : Ω → ℝ := fun ω ↦
    Real.exp (-2 * V (X t ω) (t : ℝ)) * (Real.exp (κ * ((s : ℝ) - (t : ℝ))) - 1)
  have hR_sm : StronglyMeasurable[ℱ t] R := by
    have heq : R = fun ω ↦ (Real.exp (-V (X t ω) (t : ℝ))) ^ 2 *
        (Real.exp (κ * ((s : ℝ) - (t : ℝ))) - 1) := by
      ext ω; dsimp only [R]; rw [← Real.exp_nat_mul]; ring_nf
    rw [heq]; exact (hξ_sm.pow 2).mul_const _
  have hR_int : Integrable R P_u := by
    have heq : R = fun ω ↦ (Real.exp (-V (X t ω) (t : ℝ))) ^ 2 *
        (Real.exp (κ * ((s : ℝ) - (t : ℝ))) - 1) := by
      ext ω; dsimp only [R]; rw [← Real.exp_nat_mul]; ring_nf
    rw [heq]; exact hV_L2.integrable_sq.mul_const _
  have hexp_int : κ * (∫ r in Set.Ioc t s, Real.exp (κ * ((r : ℝ) - (t : ℝ))) ∂nnvolume) =
      Real.exp (κ * ((s : ℝ) - (t : ℝ))) - 1 := by
    rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral hts
      (fun u : ℝ ↦ Real.exp (κ * (u - (t : ℝ))))]
    have hftc : ∫ u in (t : ℝ)..(s : ℝ), κ * Real.exp (κ * (u - (t : ℝ))) =
        Real.exp (κ * ((s : ℝ) - (t : ℝ))) - Real.exp (κ * ((t : ℝ) - (t : ℝ))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ Real.exp (κ * (x - (t : ℝ)))) (fun u _ ↦ ?_)
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).intervalIntegrable _ _)
      have hd : HasDerivAt (fun x : ℝ ↦ κ * (x - (t : ℝ))) (κ * 1) u :=
        ((hasDerivAt_id u).sub_const (t : ℝ)).const_mul κ
      simpa [mul_one, mul_comm] using hd.exp
    rw [← intervalIntegral.integral_const_mul, hftc, sub_self, mul_zero, Real.exp_zero]
  have hle_trim : Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ≤ᵐ[P_u.trim (ℱ.le t)]
      R := by
    refine ae_le_of_forall_setIntegral_le
      (integrable_condVar.trim (ℱ.le t) stronglyMeasurable_condVar)
      (hR_int.trim (ℱ.le t) hR_sm) fun A hA _ ↦ ?_
    rw [← setIntegral_trim (ℱ.le t) stronglyMeasurable_condVar hA,
      ← setIntegral_trim (ℱ.le t) hR_sm hA]
    have hV2_int : Integrable (fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ))) P_u := by
      have heq : (fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ))) =
          fun ω ↦ (Real.exp (-V (X t ω) (t : ℝ))) ^ 2 := by
        ext ω; rw [← Real.exp_nat_mul]; ring_nf
      rw [heq]; exact hV_L2.integrable_sq
    have hstep_r : ∀ r ∈ Set.Ioc t s,
        ∫ ω in A, P_u[fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2 | ℱ t] ω ∂P_u ≤
          (∫ ω in A, Real.exp (-2 * V (X t ω) (t : ℝ)) ∂P_u) *
            Real.exp (κ * ((r : ℝ) - (t : ℝ))) := fun r hr ↦ by
      have hle_r := condExp_sq_offPolicyPathEstimator_le hX hV ht0t hr.1.le (hr.2.trans hs1)
        hu_pred (hf_path.mono fun _ hω ↦ hω.mono_set (Set.Ioc_subset_Ioc_right hr.2))
        hκ_nn hu_err hV_L2
      calc ∫ ω in A, P_u[fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2 | ℱ t] ω ∂P_u
          ≤ ∫ ω in A, Real.exp (-2 * V (X t ω) (t : ℝ)) *
              Real.exp (κ * ((r : ℝ) - (t : ℝ))) ∂P_u :=
            setIntegral_mono_ae_restrict integrable_condExp.integrableOn
              (hV2_int.mul_const _).integrableOn (ae_restrict_of_ae hle_r)
        _ = (∫ ω in A, Real.exp (-2 * V (X t ω) (t : ℝ)) ∂P_u) *
              Real.exp (κ * ((r : ℝ) - (t : ℝ))) := integral_mul_const _ _
    have hrhs_cont_int : IntegrableOn
        (fun r : ℝ≥0 ↦ (∫ ω in A, Real.exp (-2 * V (X t ω) (t : ℝ)) ∂P_u) *
          Real.exp (κ * ((r : ℝ) - (t : ℝ)))) (Set.Ioc t s) nnvolume := by
      have hcont : Continuous (fun r : ℝ≥0 ↦ (∫ ω in A, Real.exp (-2 * V (X t ω) (t : ℝ)) ∂P_u) *
          Real.exp (κ * ((r : ℝ) - (t : ℝ)))) :=
        continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (NNReal.continuous_coe.sub continuous_const)))
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    have hlhs_r_int : IntegrableOn
        (fun r : ℝ≥0 ↦
          ∫ ω in A, P_u[fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2 | ℱ t] ω ∂P_u)
        (Set.Ioc t s) nnvolume := by
      obtain ⟨_, hM_L2, hM_bd, _⟩ := memLp_two_and_brownianIntegrable_offPolicyFactor hX hV hts hs1
        hu_pred hκ_nn hu_err hV_L2
      obtain ⟨hM_inter, _⟩ := condVar_offPolicyPathEstimator_eq_condExp_integral hX hV ht0t hts hs1
        hu_pred hf_path hκ_nn hu_err hV_L2
      let H := controlDiscrepancyIntegrand prob V u X t s
      let M_proc : ℝ≥0 → Ω → ℝ := fun r ω ↦
        Real.exp (-V (X t ω) (t : ℝ)) * multiStochasticExpGen hB H r ω
      let μ_ts : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc t s)
      have : IsFiniteMeasure μ_ts := isFiniteMeasure_restrict.mpr (by simp [nnvolume_Ioc])
      have hMsq_meas : Measurable (Function.uncurry fun r ω ↦ (M_proc r ω) ^ 2) :=
        (((hξ_sm.mono (ℱ.le t)).measurable.comp measurable_snd).mul
          ((isStronglyPredictable_multiStochasticExpGen hB fun k ↦
            (locallyBrownianIntegrable_controlDiscrepancyIntegrand hX hV.isSpaceTimeC12 hts
              (controlDiscrepancy_bdd_and_quadVar_le hX hV hts hs1 hu_pred hκ_nn hu_err).2.2.1
              k).isStronglyPredictable).mono ℱ.predictable_le_prod).measurable).pow_const 2
      have hMsq_prod : Integrable (Function.uncurry fun r ω ↦ (M_proc r ω) ^ 2)
          (μ_ts.prod (P_u.restrict A)) := by
        refine ⟨hMsq_meas.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral, lintegral_prod _ hMsq_meas.aemeasurable.eNorm]
        let B : ℝ := Real.exp (κ * ((s : ℝ) - (t : ℝ))) *
          ∫ ω, (Real.exp (-V (X t ω) (t : ℝ))) ^ 2 ∂P_u
        have hslice (r : ℝ≥0) :
            ∫⁻ ω in A, ‖(M_proc r ω) ^ 2‖ₑ ∂P_u ≤ ENNReal.ofReal B := by
          refine (setLIntegral_le_lintegral _ _).trans ?_
          rw [show (∫⁻ ω, ‖(M_proc r ω) ^ 2‖ₑ ∂P_u) =
              ENNReal.ofReal (∫ ω, (M_proc r ω) ^ 2 ∂P_u) by
            rw [ofReal_integral_eq_lintegral_ofReal (hM_L2 r).integrable_sq
              (.of_forall fun _ ↦ sq_nonneg _)]
            exact lintegral_congr fun _ ↦ by
              rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]]
          exact ENNReal.ofReal_le_ofReal (hM_bd r)
        exact (lintegral_mono hslice).trans_lt (by simp [lintegral_const, ENNReal.mul_lt_top])
      have hleft : IntegrableOn (fun r : ℝ≥0 ↦ ∫ ω in A, (M_proc r ω) ^ 2 ∂P_u)
          (Set.Ioc t s) nnvolume :=
        hMsq_prod.integral_prod_left
      refine hleft.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
      have hOff_sq_ae : (fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2) =ᵐ[P_u]
          fun ω' ↦ (M_proc r ω') ^ 2 :=
        (hM_inter r ⟨hr.1.le, hr.2⟩).mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω]
      have hOff_int : Integrable (fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2) P_u :=
        (hM_L2 r).integrable_sq.congr hOff_sq_ae.symm
      rw [setIntegral_condExp (ℱ.le t) hOff_int hA]
      exact setIntegral_congr_ae (ℱ.le t A hA) (hOff_sq_ae.symm.mono fun _ hω _ ↦ hω)
    calc ∫ ω in A, Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ω ∂P_u
        ≤ κ * ∫ r in Set.Ioc t s,
            (∫ ω in A, P_u[fun ω' ↦ (offPolicyPathEstimator prob hB V u X t r ω') ^ 2 | ℱ t] ω ∂P_u)
            ∂nnvolume := hset_var A hA
      _ ≤ κ * ∫ r in Set.Ioc t s,
            (∫ ω in A, Real.exp (-2 * V (X t ω) (t : ℝ)) ∂P_u) *
              Real.exp (κ * ((r : ℝ) - (t : ℝ))) ∂nnvolume :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hlhs_r_int hrhs_cont_int measurableSet_Ioc hstep_r) hκ_nn
      _ = (∫ ω in A, Real.exp (-2 * V (X t ω) (t : ℝ)) ∂P_u) *
            (κ * ∫ r in Set.Ioc t s, Real.exp (κ * ((r : ℝ) - (t : ℝ))) ∂nnvolume) := by
          rw [integral_const_mul]; ring
      _ = ∫ ω in A, R ω ∂P_u := by
          rw [hexp_int, ← integral_mul_const]
  exact ae_le_of_ae_le_trim hle_trim

/-- **Theorem 4.3 under Lower-Bounded Value Function (Assumption A2, Zero Moment Hypotheses)**:
if `∀ x, V_inf ≤ V x t`, then `exp(-V(X_t, t)) ≤ exp(-V_inf)` is bounded on `Ω`, so Theorem 4.3
holds with no `MemLp` hypothesis. -/
theorem condVar_offPolicyPathEstimator_le_of_bddBelow {prob : LQOptimalControl d m} {t₀ : ℝ≥0}
    {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin m)}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsControlledDiffusionFrom prob t₀ hB u X)
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hu_pred : ∀ k : Fin m, IsStronglyPredictable ℱ (fun τ ω ↦ u (X τ ω) (τ : ℝ) k))
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume)
    {κ V_inf : ℝ}
    (hu_err : ∀ x, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ‖optimalControl prob.σ V x τ - u x τ‖ ^ 2 ≤ κ)
    (hV_lb : ∀ x, V_inf ≤ V x (t : ℝ)) :
    Var[offPolicyPathEstimator prob hB V u X t s; P_u | ℱ t] ≤ᵐ[P_u]
      fun ω ↦ Real.exp (-2 * V (X t ω) (t : ℝ)) * (Real.exp (κ * ((s : ℝ) - (t : ℝ))) - 1) := by
  have := hB.isProbabilityMeasure
  have hX_iff := (isControlledDiffusionFrom_iff prob t₀ hB u X).mp hX
  have hξ_sm : StronglyMeasurable (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) :=
    ((Real.continuous_exp.comp (continuous_neg.comp
      (hV.isSpaceTimeC12.continuous.comp
        ((continuous_const (y := (t : ℝ))).prodMk continuous_id)))).comp_stronglyMeasurable
      (hX_iff.2.2.1.stronglyAdapted t)).mono (ℱ.le t)
  have hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u :=
    MemLp.of_bound hξ_sm.aestronglyMeasurable (Real.exp (-V_inf)) (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
      exact hV_lb (X t ω))
  exact condVar_offPolicyPathEstimator_le hX hV ht0t hts hs1 hu_pred hf_path hu_err hV_L2

/-- **Zero-Variance Optimal Importance Sampling (`κ = 0`, `u = optimalControl prob.σ V`)**:
when the sampling policy equals the optimal control `u* = optimalControl prob.σ V`, the conditional
variance of `offPolicyPathEstimator` vanishes `P_u`-almost surely. -/
theorem condVar_offPolicyPathEstimator_optimalControl_eq_zero {prob : LQOptimalControl d m}
    {t₀ : ℝ≥0} {hB : IsFilteredIndepPreBrownian ℱ B P_u}
    {V : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hV : IsHJBSolution prob V)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsControlledDiffusionFrom prob t₀ hB (optimalControl prob.σ V) X)
    {t s : ℝ≥0} (ht0t : t₀ ≤ t) (hts : t ≤ s) (hs1 : s ≤ 1)
    (hf_path : ∀ᵐ ω ∂P_u, IntegrableOn (fun τ ↦ prob.f (X τ ω) (τ : ℝ)) (Set.Ioc t s) nnvolume)
    (hV_L2 : MemLp (fun ω ↦ Real.exp (-V (X t ω) (t : ℝ))) 2 P_u) :
    Var[offPolicyPathEstimator prob hB V (optimalControl prob.σ V) X t s; P_u | ℱ t] =ᵐ[P_u] 0 := by
  have hu_pred (k : Fin m) : IsStronglyPredictable ℱ
      (fun τ ω ↦ optimalControl prob.σ V (X τ ω) (τ : ℝ) k) := by
    have hneg := (locallyBrownianIntegrable_neg_optimalControl_coord hX hV.isSpaceTimeC12
      k).neg.isStronglyPredictable
    have heq : (fun (τ : ℝ≥0) (ω : Ω) ↦ optimalControl prob.σ V (X τ ω) (τ : ℝ) k) =
        -fun (τ : ℝ≥0) (ω : Ω) ↦
          ∑ i : Fin d, spaceTimeGradCoord (fun r y ↦ V y r) i (τ : ℝ) (X τ ω) *
            prob.σ (τ : ℝ) i k := by
      ext τ ω; simp only [Pi.neg_apply, optimalControl_coord]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rwa [heq]
  have hle := condVar_offPolicyPathEstimator_le hX hV ht0t hts hs1 hu_pred hf_path (κ := 0)
    (fun _ _ _ ↦ by simp) hV_L2
  have hnn : 0 ≤ᵐ[P_u]
      Var[offPolicyPathEstimator prob hB V (optimalControl prob.σ V) X t s; P_u | ℱ t] := by
    rw [condVar]; exact condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  filter_upwards [hle, hnn] with ω h1 h2
  simp only [zero_mul, Real.exp_zero, sub_self, mul_zero, Pi.zero_apply] at h1 h2 ⊢
  linarith

/-- **Asymptotic Vanishing of the Variance Bound (`chapters/3_method.tex` L436–437)**:
as the control error bound `κ → 0⁺` (or `κ → 0`), the conditional variance upper bound
`exp(-2 * v) * (exp(κ * (s - t)) - 1)` converges to `0`. -/
theorem tendsto_varianceUpperBound_zero (v : ℝ) (t s : ℝ≥0) :
    Tendsto (fun κ : ℝ ↦ Real.exp (-2 * v) * (Real.exp (κ * ((s : ℝ) - (t : ℝ))) - 1))
      (𝓝[≥] 0) (𝓝 0) := by
  have hcont : Continuous
      (fun κ : ℝ ↦ Real.exp (-2 * v) * (Real.exp (κ * ((s : ℝ) - (t : ℝ))) - 1)) :=
    continuous_const.mul
      ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const)
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds


end OffPolicyVarianceBound
end Papers.arxiv_2608_10777
end
