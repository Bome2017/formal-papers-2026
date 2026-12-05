module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22946.Defs
public import Papers.arxiv_2604_22946.AwarenessDefs
public import Papers.arxiv_2604_22946.AwarenessCharacterization

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Population-Awareness Bang-Bang Vaccination, Value Monotonicity, and Counterexample

Explicit counterexample showing why `[0, 1]` clamping is required for the optimal susceptible
socialization control in the population-awareness FBODE system, strict aggregate positivity under
`ModelRegularity`, at-most-one-jump bang-bang structure of equilibrium vaccination rates under
`IsAwareShortTime` (without requiring `ModelRegularity`), monotonicity of the awareness cost-to-go,
value function, and optimal vaccination rule in the awareness intensity `θ`, and Section 4.1
parameter benchmarks.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Unclamped admissibility counterexample**:
  `ceAwareSIR`, `ceAwareCoeffs`, `modelRegularity_ceAwareSIR`,
  `susceptibleWeight_lt_infectionCost_ceAware`, `isAwareShortTime_ceAware`,
  `ceAwareP`, `ceAwareU`, `ceAware_isAwareFBODESolution`,
  `unclampedOptAlpha_ceAware_zero_lt_zero`, `not_exists_epidemicControl_unclamped_ceAware`.
- **Aggregate positivity and bang-bang vaccination structure**:
  `pos_Z_of_isClampedAwareFBODESolution`, `uI_bound_of_isClampedAwareFBODESolution`,
  `uS_lt_uI_of_isClampedAwareFBODESolution`, `aware_charac_bang_bang`,
  `mfne_of_isClampedAwareFBODESolution_of_bang_bang`.
- **Awareness-intensity monotonicity**:
  `awareCostFrom_nonneg`, `awareCostFrom_mono_theta`, `awareValueFunction_mono_theta`,
  `aware_optVac_mono_theta`.
- **Single-population awareness benchmark**:
  `tableOneAwarenessCoeffs`, `tableOneShortHorizonSIR`,
  `modelRegularity_tableOneShortHorizonSIR`,
  `susceptibleWeight_lt_infectionCost_tableOne_tenth`,
  `susceptibleWeight_lt_infectionCost_tableOne_half`,
  `isAwareShortTime_tableOne_tenth`, `isAwareShortTime_tableOne_half`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Theorem 3.1 (`\label{thm:awareness_full_charac}`, lines 527–556): unclamped counterexample
  (`ceAware_isAwareFBODESolution`, `unclampedOptAlpha_ceAware_zero_lt_zero`,
  `not_exists_epidemicControl_unclamped_ceAware`).
- Theorem 3.2 (`\label{thm:aware_bang_bang}`, lines 559–562 and Appendix lines 1098–1166):
  `pos_Z_of_isClampedAwareFBODESolution`, `uI_bound_of_isClampedAwareFBODESolution`,
  `uS_lt_uI_of_isClampedAwareFBODESolution`, `aware_charac_bang_bang`,
  `mfne_of_isClampedAwareFBODESolution_of_bang_bang`, `awareCostFrom_mono_theta`,
  `awareValueFunction_mono_theta`, `aware_optVac_mono_theta` (unconditional fixed-`(Z, P_I)`
  best-response jump-time comparison proved in `AwarenessBestResponse.lean`).
- Section 4.1 (`\label{tab:param_single_pop_compact}`, lines 611–643):
  `tableOneAwarenessCoeffs`, `tableOneShortHorizonSIR`, `isAwareShortTime_tableOne_tenth`,
  `isAwareShortTime_tableOne_half`.

## Formalization Notes

- Theorem 3.1 (`\label{thm:awareness_full_charac}`, eq. (533)) writes the unclamped optimal
  socialization control `λ_t^{k,S} + β^k Z_t^k (u_t^k(S) - u_t^k(I)) / (2 c_λ^k)`, which becomes
  strictly negative at `t = 0` on `ceAwareSIR` with `ceAwareCoeffs` even though `ModelRegularity`,
  `c_ν < c_I`, `c_p^S < c_I`, and `IsAwareShortTime` all hold
  (`ceAware_isAwareFBODESolution`, `unclampedOptAlpha_ceAware_zero_lt_zero`,
  `not_exists_epidemicControl_unclamped_ceAware`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

/-! ### Private Calculus and Grönwall Helpers -/

section PrivateHelpers

private noncomputable def constEpidemicControl (T : ℝ) : EpidemicControl T :=
  EpidemicControl.ofContinuous (fun _ _ ↦ 1) (fun _ ↦ continuousOn_const)
    (fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ 0) continuousOn_const
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)

private lemma continuousOn_of_ac_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) : ContinuousOn f (Set.Icc (0 : ℝ) T) := by
  simpa only [uIcc_of_le hT] using hf.continuousOn

private lemma min_zero_eq_neg_max_neg (x : ℝ) : min x 0 = -max (-x) 0 := by
  rcases le_total x 0 with hx | hx <;>
    [rw [min_eq_left hx, max_eq_left (neg_nonneg.mpr hx), neg_neg];
     rw [min_eq_right hx, max_eq_right (neg_nonpos.mpr hx), neg_zero]]

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hr] with s hs; simp [max_eq_right hs.le])
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (by simpa only [abs_zero] using ((continuous_abs (G := ℝ)).continuousAt (x := 0)).tendsto :
        Tendsto (fun h : ℝ ↦ |h|) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax_le : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_right h0, abs_zero]; exact abs_nonneg h
      · rw [max_eq_left h0]
    calc |h|⁻¹ * (|max h 0| * |max h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmax_le hmax_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with s hs; simp [max_eq_left hs.le])

private lemma hasDerivAt_comp_sq_max_zero {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (max (f s) 0) ^ 2) (2 * max (f t) 0 * f') t :=
  ((hasDerivAt_sq_max_zero (f t)).comp t hf).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_comp_sq_min_zero {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (min (f s) 0) ^ 2) (2 * min (f t) 0 * f') t := by
  have heq : (fun s : ℝ ↦ (min (f s) 0) ^ 2) = (fun s : ℝ ↦ (max (-f s) 0) ^ 2) := by
    ext s; rw [min_zero_eq_neg_max_neg, neg_sq]
  rw [heq]
  have hcomp : HasDerivAt (fun s : ℝ ↦ (max (-f s) 0) ^ 2) (2 * max (-f t) 0 * (-f')) t :=
    ((hasDerivAt_sq_max_zero (-f t)).comp t hf.neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  exact hcomp.congr_deriv (by rw [min_zero_eq_neg_max_neg]; ring)

private lemma ac_sq_max_zero {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (max (f t) 0) ^ 2) a b := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf.continuousOn
  let M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hlip : LipschitzOnWith (Real.toNNReal (2 * M₀)) (fun s : ℝ ↦ (max s 0) ^ 2)
      (Set.Icc (-M₀) M₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg zero_le_two hM₀),
      show (max x 0) ^ 2 - (max y 0) ^ 2 = (max x 0 + max y 0) * (max x 0 - max y 0) by ring,
      abs_mul]
    have h1 : |max x 0 + max y 0| ≤ 2 * M₀ := by
      rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
      linarith [max_le hx.2 hM₀, max_le hy.2 hM₀]
    have h2 : |max x 0 - max y 0| ≤ |x - y| := abs_sub_le_iff.mpr
      ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_abs_self (x - y), le_max_left y 0])
          (by linarith [abs_nonneg (x - y), le_max_right y 0])),
        sub_le_iff_le_add.mpr (max_le (by linarith [neg_le_abs (x - y), le_max_left x 0])
          (by linarith [abs_nonneg (x - y), le_max_right x 0]))⟩
    exact mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg zero_le_two hM₀)
  refine hlip.comp_absolutelyContinuousOnInterval (fun t ht ↦ abs_le.mp ?_) hf
  simpa only [Real.norm_eq_abs] using (hM t ht).trans (le_max_left M 0)

private lemma ac_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert x s' hx ih =>
    refine ((hf x (Finset.mem_insert_self x s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun t _ ↦ ?_
    change f x t + ∑ i ∈ s', f i t = _; rw [Finset.sum_insert hx]

private lemma eq_zero_on_Icc_of_ae_deriv_le_mul {a b C : ℝ} (hab : a ≤ b)
    {E E' : ℝ → ℝ} (hE_ac : AbsolutelyContinuousOnInterval E a b) (hEa : E a = 0)
    (hEnn : ∀ t ∈ Set.Icc a b, 0 ≤ E t)
    (hE_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasDerivAt E (E' t) t ∧ E' t ≤ C * E t) :
    ∀ t ∈ Set.Icc a b, E t = 0 := by
  have hE'_u : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt E (E' t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hE_deriv] with t ht hmem
    rw [uIoc_of_le hab] at hmem; exact (ht (Ioc_subset_Icc_self hmem)).1
  have hE'_int := hE_ac.intervalIntegrable_of_ae_hasDerivAt hE'_u
  have hgr : ∀ t ∈ Set.Icc a b, E t ≤ 0 + ∫ s in a..t, max C 0 * E s := fun t ht ↦ by
    have hsub := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ ht)
    have hsub_ioc : uIoc a t ⊆ uIoc a b := by
      rw [uIoc_of_le ht.1, uIoc_of_le hab]; exact Set.Ioc_subset_Ioc_right ht.2
    have hftc := (hE_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt
      (by filter_upwards [hE'_u] with s hs hmem; exact hs (hsub_ioc hmem))
    have hle_int : (∫ s in a..t, E' s) ≤ ∫ s in a..t, max C 0 * E s := by
      refine intervalIntegral.integral_mono_ae_restrict ht.1 (hE'_int.mono_set hsub)
        ((continuousOn_const.mul (hE_ac.continuousOn.mono
          (by rw [uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc
          ht.1) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hE_deriv,
        ae_restrict_mem measurableSet_Icc] with s hs_d hs_at
      exact hs_d.2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
        (hEnn s ⟨hs_at.1, hs_at.2.trans ht.2⟩))
    linarith
  have hbound := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (uIcc_of_le hab ▸ hE_ac.continuousOn) (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ le_max_right C 0) hgr
  intro t ht; exact le_antisymm (by simpa only [zero_mul] using hbound t ht) (hEnn t ht)

private lemma integral_sub_of_ac_ae {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc a b), HasDerivAt f (g s) s) :
    ∫ s in c..d, g s = f d - f c := by
  have hsub : uIcc c d ⊆ uIcc a b := by
    rw [uIcc_of_le hcd, uIcc_of_le (hac.trans (hcd.trans hdb))]; exact Set.Icc_subset_Icc hac hdb
  refine (hf.mono hsub).integral_eq_sub_of_ae_hasDerivAt ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hderiv] with s hs hmem
  rw [uIoc_of_le hcd] at hmem; exact hs ⟨hac.trans hmem.1.le, hmem.2.trans hdb⟩

private lemma pI_pos_of_initDist_I_pos {K : ℕ} {G : MultiPopSIR K} {A : AwarenessCoeffs K}
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) {l : Fin K} (hl0 : 0 < G.initDist l .I) :
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 < p l t .I := by
  obtain ⟨hp_simplex, -, -, hZ_bd, -, -, -, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  obtain ⟨-, hp_ac, -, hp0, hp_ode, -⟩ := hsol
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t k
  intro t ht
  let ψ : ℝ → ℝ := fun s ↦ p l s .I * Real.exp (G.recoveryRate l * s)
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 G.horizon :=
    ((EuclideanSpace.proj (𝕜 := ℝ) EpidemicState.I).lipschitzWith
      |>.comp_absolutelyContinuousOnInterval (hp_ac l)).mul
      (((contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval)
  have hsub : uIcc 0 t ⊆ uIcc 0 G.horizon :=
    uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le G.horizon_pos.le ▸ ht)
  have hftc := (hψ_ac.mono hsub).integral_deriv_eq_sub
  have hderiv_nn : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) t), 0 ≤ deriv ψ s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) (hp_ode l),
      ae_restrict_mem measurableSet_Icc] with s hds hs
    have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (G.recoveryRate l * r))
        (G.recoveryRate l * Real.exp (G.recoveryRate l * s)) s := by
      simpa only [mul_comm (Real.exp _) (G.recoveryRate l)] using
        ((hasDerivAt_id' s).const_mul (G.recoveryRate l) |>.congr_deriv (mul_one _)).exp
    have hprod : HasDerivAt ψ ((G.transmissionRate l * clampedOptAlpha G l Z u s * Z l s *
        p l s .S) * Real.exp (G.recoveryRate l * s)) s :=
      (hds.2.1.mul hexp_d).congr_deriv (by ring)
    rw [hprod.deriv]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (G.transmissionRate_pos l).le
      (clampedOptAlpha_mem_Icc G l Z u s).1) (hZ_bd l s hs_T).1) ((hp_simplex l s hs_T).1 .S))
      (Real.exp_pos _).le
  have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, deriv ψ s := by
    simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_ae_restrict
      ht.1 intervalIntegrable_const (hψ_ac.mono hsub).intervalIntegrable_deriv hderiv_nn
  have hψ0 : ψ 0 = G.initDist l .I := by simp [ψ, hp0 l]
  exact pos_of_mul_pos_left (by linarith : 0 < ψ t) (Real.exp_pos _).le

end PrivateHelpers

/-! ### Explicit Counterexample for the Unclamped Population-Awareness Formula -/

section UnclampedCounterexample

/-- Single-population game instance (`T = 1`, `m = 1`, `w = 1`, `β = 1`, `γ = 1`, `κ = 1`,
`c_λ = 1`, `c_ν = 1`, `c_I = 2`, `λ = (2/5, 1, 1)`, `π₀ = (0, 1, 0)`) demonstrating that
`unclampedOptAlpha` can turn strictly negative even under `ModelRegularity`, `c_ν < c_I`,
`c_p^S < c_I`, and `IsAwareShortTime`. -/
@[expose] noncomputable def ceAwareSIR : MultiPopSIR 1 where
  horizon := 1
  horizon_pos := by norm_num
  groupMass := fun _ ↦ 1
  groupMass_pos := fun _ ↦ by norm_num
  groupMass_sum := by simp
  transmissionRate := fun _ ↦ 1
  transmissionRate_pos := fun _ ↦ by norm_num
  vaccineEfficacy := fun _ ↦ 1
  vaccineEfficacy_pos := fun _ ↦ by norm_num
  recoveryRate := fun _ ↦ 1
  recoveryRate_pos := fun _ ↦ by norm_num
  socialCost := fun _ ↦ 1
  socialCost_pos := fun _ ↦ by norm_num
  vaccineCost := fun _ ↦ 1
  vaccineCost_pos := fun _ ↦ by norm_num
  infectionCost := fun _ ↦ 2
  infectionCost_pos := fun _ ↦ by norm_num
  connectivity := fun _ _ ↦ 1
  connectivity_mem_Icc := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  guideline := fun _ e _ ↦ match e with | .S => 2 / 5 | .I => 1 | .R => 1
  guideline_mem_Ioc := fun _ e _ _ ↦ by cases e <;> exact ⟨by norm_num, by norm_num⟩
  guideline_continuousOn := fun _ _ ↦ continuousOn_const
  initDist := fun _ ↦ WithLp.toLp 2 fun | .S => 0 | .I => 1 | .R => 0
  initDist_mem_simplex := fun _ ↦
    ⟨fun e ↦ by cases e <;> norm_num, by simp only [sum_epidemicState]; norm_num⟩

/-- Population-awareness coefficients `c_p^S = c_p^I = 1/100` for the unclamped counterexample. -/
@[expose] noncomputable def ceAwareCoeffs : AwarenessCoeffs 1 where
  susceptibleWeight := fun _ ↦ 1 / 100
  susceptibleWeight_pos := fun _ ↦ by norm_num
  infectedWeight := fun _ ↦ 1 / 100
  infectedWeight_pos := fun _ ↦ by norm_num

/-- `ceAwareSIR` satisfies `ModelRegularity`. -/
theorem modelRegularity_ceAwareSIR : ModelRegularity ceAwareSIR := fun _ ↦
  ⟨0, by norm_num [ceAwareSIR], by norm_num [ceAwareSIR]⟩

/-- `ceAwareCoeffs` satisfies the awareness-cost condition `c_p^S < c_I` on `ceAwareSIR`. -/
theorem susceptibleWeight_lt_infectionCost_ceAware :
    ∀ k, ceAwareCoeffs.susceptibleWeight k < ceAwareSIR.infectionCost k := fun _ ↦ by
  norm_num [ceAwareCoeffs, ceAwareSIR]

/-- `ceAwareSIR` with `ceAwareCoeffs` satisfies the short-time condition `IsAwareShortTime`. -/
theorem isAwareShortTime_ceAware : IsAwareShortTime ceAwareSIR ceAwareCoeffs := by
  intro k
  have h1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]
    exact Real.exp_one_lt_three.le
  rw [awareDelta_def]
  change ((2 : ℝ) + 1 / 100) * (1 - Real.exp (-1 * 1)) < 2 - max (1 / 100 - 1 / 100) 0
  rw [neg_mul, one_mul, sub_self, max_self, sub_zero]
  linarith

private noncomputable def ceAwareUI (s : ℝ) : ℝ :=
  2 * (1 - Real.exp (-s)) + (1 / 200) * (Real.exp (-(1 - s)) - Real.exp (-(1 + s)))

private noncomputable def ceAwareVecField (s y : ℝ) : ℝ :=
  let y₀ : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
  let z : ℝ := Real.exp (-(1 - s))
  (2 / 5) * z * (ceAwareUI s - y₀) - z ^ 2 * (ceAwareUI s - y₀) ^ 2 / 4 + (1 / 100) * z

private lemma ceAwareUI_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ceAwareUI s ∈ Set.Icc (0 : ℝ) (3 / 2) := by
  have h1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
  have h2 : (1 / 3 : ℝ) ≤ Real.exp (-s) := by
    have hinv : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos 1)]; exact Real.exp_one_lt_three.le
    rw [← Real.exp_neg] at hinv; exact hinv.trans (Real.exp_le_exp.mpr (by linarith [hs.2]))
  have h3 : 0 ≤ Real.exp (-(1 - s)) - Real.exp (-(1 + s)) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith [hs.1]))
  have h4 : Real.exp (-(1 - s)) - Real.exp (-(1 + s)) ≤ 1 := by
    have ha := Real.exp_le_one_iff.mpr (by linarith [hs.2] : -(1 - s) ≤ 0)
    have hb := (Real.exp_pos (-(1 + s))).le; linarith
  dsimp only [ceAwareUI]; constructor <;> linarith

private lemma ceAwareUI_continuousOn : ContinuousOn ceAwareUI (Set.Icc (0 : ℝ) 1) :=
  ((continuous_const.mul (continuous_const.sub (Real.continuous_exp.comp continuous_neg))).add
    (continuous_const.mul ((Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).sub
      (Real.continuous_exp.comp (continuous_const.add continuous_id).neg)))).continuousOn

private lemma ceAwareVecField_continuousOn (y : ℝ) :
    ContinuousOn (fun s ↦ ceAwareVecField s y) (Set.Icc (0 : ℝ) 1) := by
  have hz : ContinuousOn (fun s : ℝ ↦ Real.exp (-(1 - s))) (Set.Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn
  exact (((continuousOn_const.mul hz).mul (ceAwareUI_continuousOn.sub continuousOn_const)).sub
    (((hz.pow 2).mul ((ceAwareUI_continuousOn.sub continuousOn_const).pow 2)).div_const _)).add
    (continuousOn_const.mul hz)

private lemma ceAwareVecField_lipschitz {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    LipschitzWith 3 (ceAwareVecField s) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  set a : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y₁ : ℝ)
  set b : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one y₂ : ℝ)
  have ha_mem := (Set.projIcc (0 : ℝ) 1 zero_le_one y₁).2
  have hb_mem := (Set.projIcc (0 : ℝ) 1 zero_le_one y₂).2
  have hab : |a - b| ≤ |y₁ - y₂| := by
    simpa only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] using
      (LipschitzWith.projIcc zero_le_one).dist_le_mul y₁ y₂
  set z := Real.exp (-(1 - s))
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hs.2])⟩
  have hui_mem := ceAwareUI_mem_Icc hs
  have h1 : |(2 / 5) * z * (ceAwareUI s - a) - (2 / 5) * z * (ceAwareUI s - b)| ≤ |a - b| := by
    rw [show (2 / 5) * z * (ceAwareUI s - a) - (2 / 5) * z * (ceAwareUI s - b) =
        ((2 / 5) * z) * (b - a) by ring, abs_mul, abs_sub_comm,
      abs_of_nonneg (mul_nonneg (by norm_num) hz_mem.1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hz_mem.2])
  have h2 : |z ^ 2 * (ceAwareUI s - a) ^ 2 / 4 - z ^ 2 * (ceAwareUI s - b) ^ 2 / 4| ≤ |a - b| := by
    rw [show z ^ 2 * (ceAwareUI s - a) ^ 2 / 4 - z ^ 2 * (ceAwareUI s - b) ^ 2 / 4 =
        (z ^ 2 / 4 * (2 * ceAwareUI s - a - b)) * (b - a) by ring, abs_mul, abs_sub_comm, abs_mul]
    have hzu : |z ^ 2 / 4| ≤ 1 / 4 := by
      rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]; nlinarith [hz_mem.1, hz_mem.2]
    have hmid : |2 * ceAwareUI s - a - b| ≤ 4 :=
      abs_le.mpr ⟨by linarith [hui_mem.1, ha_mem.2, hb_mem.2],
        by linarith [hui_mem.2, ha_mem.1, hb_mem.1]⟩
    calc |z ^ 2 / 4| * |2 * ceAwareUI s - a - b| * |a - b|
      _ ≤ (1 / 4 * 4) * |a - b| := mul_le_mul_of_nonneg_right
          (mul_le_mul hzu hmid (abs_nonneg _) (by norm_num)) (abs_nonneg _)
      _ = |a - b| := by norm_num
  have htri := norm_sub_le ((2 / 5) * z * (ceAwareUI s - a) - (2 / 5) * z * (ceAwareUI s - b))
    (z ^ 2 * (ceAwareUI s - a) ^ 2 / 4 - z ^ 2 * (ceAwareUI s - b) ^ 2 / 4)
  simp only [Real.norm_eq_abs] at htri
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat,
    show ceAwareVecField s y₁ - ceAwareVecField s y₂ =
      ((2 / 5) * z * (ceAwareUI s - a) - (2 / 5) * z * (ceAwareUI s - b)) -
        (z ^ 2 * (ceAwareUI s - a) ^ 2 / 4 - z ^ 2 * (ceAwareUI s - b) ^ 2 / 4) by
      dsimp only [ceAwareVecField, a, b, z]; ring]
  linarith [abs_nonneg (y₁ - y₂)]

private noncomputable def ceAwareYSol : ℝ → ℝ :=
  (ODE.existsUnique_sol_on_Icc_of_lipschitz (E := ℝ) zero_le_one
    ceAwareVecField_continuousOn (fun _ hs ↦ ceAwareVecField_lipschitz hs) 0).choose

private lemma ceAwareYSol_spec :
    ContinuousOn ceAwareYSol (Set.Icc 0 1) ∧ ceAwareYSol 0 = 0 ∧
      (∀ s ∈ Set.Icc 0 1,
        HasDerivWithinAt ceAwareYSol (ceAwareVecField s (ceAwareYSol s)) (Set.Icc 0 1) s) ∧
      (∀ s ∈ Set.Ioo 0 1, HasDerivAt ceAwareYSol (ceAwareVecField s (ceAwareYSol s)) s) ∧
      (∀ s ∈ Set.Icc 0 1, ceAwareYSol s = ODE.picard ceAwareVecField 0 0 ceAwareYSol s) :=
  let h := (ODE.existsUnique_sol_on_Icc_of_lipschitz (E := ℝ) zero_le_one
    ceAwareVecField_continuousOn (fun _ hs ↦ ceAwareVecField_lipschitz hs) 0).choose_spec
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

private lemma ceAwareVecField_comp_continuousOn :
    ContinuousOn (fun s ↦ ceAwareVecField s (ceAwareYSol s)) (Set.Icc (0 : ℝ) 1) := by
  have hz : ContinuousOn (fun s : ℝ ↦ Real.exp (-(1 - s))) (Set.Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn
  have hproj : ContinuousOn (fun s ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one (ceAwareYSol s) : ℝ))
      (Set.Icc (0 : ℝ) 1) :=
    (continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))).comp_continuousOn
      ceAwareYSol_spec.1
  exact (((continuousOn_const.mul hz).mul (ceAwareUI_continuousOn.sub hproj)).sub
    (((hz.pow 2).mul ((ceAwareUI_continuousOn.sub hproj).pow 2)).div_const _)).add
    (continuousOn_const.mul hz)

private lemma ceAwareYSol_mem_Icc :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, ceAwareYSol s ∈ Set.Icc (0 : ℝ) (17 / 100) := by
  have hspec := ceAwareYSol_spec
  have hE1_cont : ContinuousOn (fun s ↦ (min (ceAwareYSol s) 0) ^ 2) (Set.Icc 0 1) :=
    (((continuous_id.min continuous_const).pow 2).comp_continuousOn hspec.1).congr fun _ _ ↦ rfl
  have hE1 := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE1_cont
    (fun s hs ↦ (hasDerivAt_comp_sq_min_zero (hspec.2.2.2.1 s hs)).differentiableAt)
    (by simp [hspec.2.1]) (fun _ _ ↦ sq_nonneg _) (fun s hs ↦ by
      rw [(hasDerivAt_comp_sq_min_zero (hspec.2.2.2.1 s hs)).deriv, zero_mul]
      rcases le_or_gt 0 (ceAwareYSol s) with hge | hlt
      · rw [min_eq_right hge, mul_zero, zero_mul]
      · rw [min_eq_left hlt.le]
        have hz : Real.exp (-(1 - s)) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hs.2])⟩
        have hui := ceAwareUI_mem_Icc (Set.Ioo_subset_Icc_self hs)
        have hvec_nn : 0 ≤ ceAwareVecField s (ceAwareYSol s) := by
          dsimp only [ceAwareVecField]
          simp only [Set.projIcc_of_le_left zero_le_one hlt.le, sub_zero]
          have h1 : 0 ≤ Real.exp (-(1 - s)) * ceAwareUI s *
              (2 / 5 - Real.exp (-(1 - s)) * ceAwareUI s / 4) :=
            mul_nonneg (mul_nonneg hz.1 hui.1)
              (by linarith [(mul_le_of_le_one_left hui.1 hz.2).trans hui.2])
          linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100) hz.1]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two hlt.le)
          hvec_nn)
  intro s hs
  refine ⟨min_eq_right_iff.mp (sq_eq_zero_iff.mp (hE1 hs)), ?_⟩
  have hpic : ceAwareYSol s = 0 + ∫ r in (0 : ℝ)..s, ceAwareVecField r (ceAwareYSol r) :=
    hspec.2.2.2.2 s hs
  have hle_int : (∫ r in (0 : ℝ)..s, ceAwareVecField r (ceAwareYSol r)) ≤
      ∫ _ in (0 : ℝ)..s, (17 / 100 : ℝ) := by
    refine intervalIntegral.integral_mono_on hs.1 ((ceAwareVecField_comp_continuousOn.mono
      (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
      intervalIntegrable_const fun r hr ↦ ?_
    have hz1 : Real.exp (-(1 - r)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.2, hs.2])
    set u := Real.exp (-(1 - r)) *
      (ceAwareUI r - (Set.projIcc (0 : ℝ) 1 zero_le_one (ceAwareYSol r) : ℝ))
    have hquad : (2 / 5) * u - u ^ 2 / 4 ≤ 4 / 25 := by nlinarith [sq_nonneg (u / 2 - 2 / 5)]
    dsimp only [ceAwareVecField]
    linarith [show (2 / 5) * Real.exp (-(1 - r)) * (ceAwareUI r -
        (Set.projIcc 0 1 zero_le_one (ceAwareYSol r) : ℝ)) - Real.exp (-(1 - r)) ^ 2 *
        (ceAwareUI r - (Set.projIcc 0 1 zero_le_one (ceAwareYSol r) : ℝ)) ^ 2 / 4 =
        (2 / 5) * u - u ^ 2 / 4 by dsimp only [u]; ring]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int; linarith [hs.2]

/-- Explicit population distribution `ceAwareP 0 t = (0, exp (-t), 1 - exp (-t))` solving
`IsAwareFBODESolution ceAwareSIR ceAwareCoeffs`. -/
@[expose] noncomputable def ceAwareP : Fin 1 → ℝ → EuclideanSpace ℝ EpidemicState :=
  fun _ t ↦ WithLp.toLp 2 fun | .S => 0 | .I => Real.exp (-t) | .R => 1 - Real.exp (-t)

/-- Explicit value-function curve `ceAwareU` solving
`IsAwareFBODESolution ceAwareSIR ceAwareCoeffs`. -/
noncomputable def ceAwareU : Fin 1 → EpidemicState → ℝ → ℝ := fun _ e t ↦
  match e with | .S => ceAwareYSol (1 - t) | .I => ceAwareUI (1 - t) | .R => 0

private lemma ceAwareP_S (k : Fin 1) (t : ℝ) : ceAwareP k t .S = 0 := rfl
private lemma ceAwareP_I (k : Fin 1) (t : ℝ) : ceAwareP k t .I = Real.exp (-t) := rfl
private lemma ceAwareP_R (k : Fin 1) (t : ℝ) : ceAwareP k t .R = 1 - Real.exp (-t) := rfl

private lemma ceZ_eq (t : ℝ) :
    meanFieldAggregate ceAwareSIR (fun l ↦ ceAwareSIR.guideline l .I) ceAwareP t 0 =
      Real.exp (-t) := by
  change ∑ l : Fin 1, 1 * 1 * (ceAwareP l t .I) * 1 = Real.exp (-t); simp [ceAwareP_I]

private lemma cePI_eq (t : ℝ) : compositeInfected ceAwareSIR ceAwareP t = Real.exp (-t) := by
  change ∑ l : Fin 1, 1 * ceAwareP l t .I = Real.exp (-t); simp [ceAwareP_I]

/-- `(ceAwareU, ceAwareP)` is an exact Carathéodory solution of the unclamped population-awareness
FBODE system `IsAwareFBODESolution ceAwareSIR ceAwareCoeffs`. -/
theorem ceAware_isAwareFBODESolution :
    IsAwareFBODESolution ceAwareSIR ceAwareCoeffs ceAwareU ceAwareP := by
  have hspec := ceAwareYSol_spec; have hmem := ceAwareYSol_mem_Icc
  have hf_rev_int : IntervalIntegrable (fun r ↦ ceAwareVecField (1 - r) (ceAwareYSol (1 - r)))
      volume 0 1 :=
    (ceAwareVecField_comp_continuousOn.comp (continuous_const.sub continuous_id).continuousOn
      fun r hr ↦ show 1 - r ∈ Set.Icc (0 : ℝ) 1 from
        ⟨by linarith [hr.2], by linarith [hr.1]⟩).intervalIntegrable_of_Icc zero_le_one
  have huS_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, ceAwareYSol (1 - t) =
      (∫ r in (0 : ℝ)..1, ceAwareVecField (1 - r) (ceAwareYSol (1 - r))) -
        ∫ r in (0 : ℝ)..t, ceAwareVecField (1 - r) (ceAwareYSol (1 - r)) := fun t ht ↦ by
    have hpic : ceAwareYSol (1 - t) = 0 +
        ∫ s in (0 : ℝ)..(1 - t), ceAwareVecField s (ceAwareYSol s) :=
      hspec.2.2.2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp : (∫ s in (0 : ℝ)..(1 - t), ceAwareVecField s (ceAwareYSol s)) =
        ∫ r in t..1, ceAwareVecField (1 - r) (ceAwareYSol (1 - r)) := by
      simpa only [sub_self] using (intervalIntegral.integral_comp_sub_left
        (fun s ↦ ceAwareVecField s (ceAwareYSol s)) 1 (a := t) (b := 1)).symm
    have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_rev_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc ht_u))
      (hf_rev_int.mono_set (Set.uIcc_subset_uIcc ht_u right_mem_uIcc))
    linarith
  refine ⟨fun k e ↦ ?_, fun k ↦ ?_, fun k e ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · obtain rfl : k = 0 := Fin.eq_zero k
    change AbsolutelyContinuousOnInterval (ceAwareU 0 e) 0 1
    cases e
    · exact (((LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval).sub
        (hf_rev_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
        fun t ht ↦ (huS_eq t (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht)).symm
    · exact (((contDiff_const.mul (contDiff_const.sub (contDiff_const.sub contDiff_id).neg.exp)).add
        (contDiff_const.mul
          (((contDiff_const.sub (contDiff_const.sub contDiff_id)).neg.exp).sub
            ((contDiff_const.add (contDiff_const.sub contDiff_id)).neg.exp))) :
        ContDiff ℝ 1 (ceAwareU 0 .I))).contDiffOn.absolutelyContinuousOnInterval
    · exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · obtain rfl : k = 0 := Fin.eq_zero k
    change AbsolutelyContinuousOnInterval (ceAwareP 0) 0 1
    have hpi : ContDiff ℝ 1 (fun t : ℝ ↦ (fun e : EpidemicState ↦ match e with
        | .S => (0 : ℝ) | .I => Real.exp (-t) | .R => 1 - Real.exp (-t))) := by
      rw [contDiff_pi]; intro e
      cases e <;> [exact contDiff_const; exact contDiff_id.neg.exp;
        exact contDiff_const.sub contDiff_id.neg.exp]
    exact ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : EpidemicState ↦ ℝ)).symm.contDiff.comp hpi).contDiffOn.absolutelyContinuousOnInterval
  · obtain rfl : k = 0 := Fin.eq_zero k; cases e
    · change ceAwareYSol (1 - 1) = 0; rw [sub_self, hspec.2.1]
    · change ceAwareUI (1 - 1) = 0; simp [ceAwareUI]
    · rfl
  · obtain rfl : k = 0 := Fin.eq_zero k; ext e; cases e
    · exact ceAwareP_S 0 0
    · rw [ceAwareP_I]; change Real.exp (-0) = 1; simp
    · rw [ceAwareP_R]; change 1 - Real.exp (-0) = 0; simp
  · obtain rfl : k = 0 := Fin.eq_zero k
    refine (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun t _ ↦ ?_)
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id' t).neg.exp).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
    refine ⟨(hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (ceAwareP_S 0 s).symm) |>.congr_deriv ?_,
      hexp_d.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (ceAwareP_I 0 s).symm) |>.congr_deriv ?_,
      ((hasDerivAt_const t (1 : ℝ)).sub hexp_d).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (ceAwareP_R 0 s).symm) |>.congr_deriv ?_⟩
    · rw [ceAwareP_S]; ring
    · rw [ceAwareP_S, ceAwareP_I]; change -Real.exp (-t) = _ * 0 - 1 * Real.exp (-t); ring
    · rw [ceAwareP_S, ceAwareP_I]; change 0 - -Real.exp (-t) = 1 * Real.exp (-t) + _ * 0; ring
  · obtain rfl : k = 0 := Fin.eq_zero k
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne0, hne1] with t ht0 ht1 ht
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne ht1⟩
    have hs_Icc : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht_Ioo.2], by linarith [ht_Ioo.1]⟩
    have hs_Ioo : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht_Ioo.2], by linarith [ht_Ioo.1]⟩
    have hsub_d : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1) t := by
      simpa only [zero_sub] using (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hysol_mem := hmem (1 - t) hs_Icc
    have hproj_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one (ceAwareYSol (1 - t)) : ℝ) =
        ceAwareYSol (1 - t) := congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨hysol_mem.1, by linarith [hysol_mem.2]⟩)
    have hvac_eq : optVac ceAwareSIR 0 ceAwareU t = 0 := ite_eq_right fun hlt ↦ by
      change (1 : ℝ) < 1 * ceAwareYSol (1 - t) at hlt; linarith [hysol_mem.2]
    have hZ_t := ceZ_eq t; have hPI_t := cePI_eq t
    refine ⟨?_, ?_, hasDerivAt_const t (0 : ℝ)⟩
    · refine ((hspec.2.2.2.1 (1 - t) hs_Ioo).comp t hsub_d).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      change ceAwareVecField (1 - t) (ceAwareYSol (1 - t)) * (-1) = _
      have hα_val : unclampedOptAlpha ceAwareSIR 0 (fun l s ↦ meanFieldAggregate ceAwareSIR
            (fun j ↦ ceAwareSIR.guideline j .I) ceAwareP s l) ceAwareU t =
          2 / 5 + Real.exp (-t) * (ceAwareYSol (1 - t) - ceAwareUI (1 - t)) / 2 := by
        change 2 / 5 + 1 * meanFieldAggregate ceAwareSIR
            (fun j ↦ ceAwareSIR.guideline j .I) ceAwareP t 0 *
            (ceAwareYSol (1 - t) - ceAwareUI (1 - t)) / (2 * 1) = _
        rw [hZ_t]; ring
      dsimp only [ceAwareVecField]
      rw [sub_sub_cancel, hproj_eq, hZ_t, hPI_t, hvac_eq, hα_val, mul_neg_one]
      change -((2 / 5) * Real.exp (-t) * (ceAwareUI (1 - t) - ceAwareYSol (1 - t)) -
          Real.exp (-t) ^ 2 * (ceAwareUI (1 - t) - ceAwareYSol (1 - t)) ^ 2 / 4 +
          (1 / 100) * Real.exp (-t)) =
        1 * (2 / 5 + Real.exp (-t) * (ceAwareYSol (1 - t) - ceAwareUI (1 - t)) / 2) *
          Real.exp (-t) * (ceAwareYSol (1 - t) - ceAwareUI (1 - t)) +
          1 * 0 * (ceAwareYSol (1 - t) - 0) -
          1 * (2 / 5 - (2 / 5 + Real.exp (-t) *
            (ceAwareYSol (1 - t) - ceAwareUI (1 - t)) / 2)) ^ 2 -
          1 * 0 - (1 / 100) * Real.exp (-t)
      ring
    · have hexp1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 - r))) (Real.exp (-(1 - t))) t :=
        hsub_d.neg.exp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          |>.congr_deriv (by simp)
      have hexp2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 - (1 - r)))) (-Real.exp (-t)) t :=
        (hasDerivAt_id' t).neg.exp.congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp only [Pi.neg_apply]; congr 1; ring)
          |>.congr_deriv (by simp)
      have hexp3 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 + (1 - r))))
          (Real.exp (-(1 + (1 - t)))) t :=
        ((hasDerivAt_const t 1).add hsub_d).neg.exp.congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by simp)
      refine (((hexp1.const_sub 1).const_mul 2).add
          ((hexp2.sub hexp3).const_mul (1 / 200))).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by simp [ceAwareU, ceAwareUI]) |>.congr_deriv ?_
      rw [hPI_t]
      change 2 * (-Real.exp (-(1 - t))) +
          1 / 200 * (-Real.exp (-t) - Real.exp (-(1 + (1 - t)))) =
        1 * (ceAwareUI (1 - t) - 0) - 2 - (1 / 100) * Real.exp (-t)
      dsimp only [ceAwareUI]; rw [show -(1 - (1 - t)) = -t by ring]; ring

/-- Along `(ceAwareU, ceAwareP)`, the unclamped optimal susceptible socialization formula turns
strictly negative at `t = 0`. -/
theorem unclampedOptAlpha_ceAware_zero_lt_zero :
    let Z_ce : Fin 1 → ℝ → ℝ := fun k t ↦
      meanFieldAggregate ceAwareSIR (fun l ↦ ceAwareSIR.guideline l .I) ceAwareP t k
    unclampedOptAlpha ceAwareSIR 0 Z_ce ceAwareU 0 < 0 := by
  dsimp only
  have hy1 := (ceAwareYSol_mem_Icc 1 ⟨zero_le_one, le_rfl⟩).2
  have hexp_inv : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hexp2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hui1 : 1 ≤ ceAwareUI 1 := by
    dsimp only [ceAwareUI]; rw [sub_self, neg_zero, Real.exp_zero]; norm_num; linarith
  change 2 / 5 + 1 * meanFieldAggregate ceAwareSIR
      (fun l ↦ ceAwareSIR.guideline l .I) ceAwareP 0 0 *
      (ceAwareYSol (1 - 0) - ceAwareUI (1 - 0)) / (2 * 1) < 0
  rw [ceZ_eq 0, neg_zero, Real.exp_zero, sub_zero]
  linarith

/-- Consequently, no admissible `EpidemicControl 1` can match `unclampedOptAlpha` at `t = 0` on
`ceAwareSIR` with `ceAwareCoeffs`. -/
theorem not_exists_epidemicControl_unclamped_ceAware :
    let Z_ce : Fin 1 → ℝ → ℝ := fun k t ↦
      meanFieldAggregate ceAwareSIR (fun l ↦ ceAwareSIR.guideline l .I) ceAwareP t k
    ¬ ∃ v : EpidemicControl 1,
      v.social .S 0 = unclampedOptAlpha ceAwareSIR 0 Z_ce ceAwareU 0 := by
  intro Z_ce ⟨v, hv⟩
  have h0 : 0 ≤ v.social .S 0 := (v.social_mem_Icc .S 0 ⟨le_rfl, zero_le_one⟩).1
  have hneg := unclampedOptAlpha_ceAware_zero_lt_zero
  dsimp only at hneg; linarith

end UnclampedCounterexample

/-! ### Aggregate Positivity and At-Most-One-Jump Bang-Bang Structure -/

section AwareBangBang

/-- Under `ModelRegularity G`, along any clamped population-awareness FBODE solution `(u, p)`, the
mean-field aggregate `Z k t` is strictly positive for all `k` and `t ∈ [0, G.horizon]`. -/
theorem pos_Z_of_isClampedAwareFBODESolution {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hreg : ModelRegularity G) {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      0 < meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k := by
  obtain ⟨hp_simplex, -, -, -, -, -, -, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  intro k t ht
  obtain ⟨l, hlI, hkl⟩ := hreg k
  exact lt_of_lt_of_le (mul_pos (mul_pos (mul_pos hkl (G.guideline_mem_Ioc l .I t ht).1)
      (pI_pos_of_initDist_I_pos hsol hlI t ht)) (G.groupMass_pos l))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (G.connectivity_mem_Icc k j).1 (G.guideline_mem_Ioc j .I t ht).1.le)
      ((hp_simplex j t ht).1 .I)) (G.groupMass_pos j).le) (Finset.mem_univ l))

/-- Uniform upper and lower bounds on `γ^k * u k .I t` along any clamped population-awareness
FBODE solution: `0 ≤ γ^k * u k .I t ≤ (c_I^k + c_p^{k, I}) * (1 - exp (-γ^k * T))` on
`[0, G.horizon]`. -/
theorem uI_bound_of_isClampedAwareFBODESolution {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      0 ≤ G.recoveryRate k * u k .I t ∧
      G.recoveryRate k * u k .I t ≤
        (G.infectionCost k + A.infectedWeight k) *
          (1 - Real.exp (-G.recoveryRate k * G.horizon)) := by
  obtain ⟨-, -, -, -, hP_cont, hP_bd, -, huI_int⟩ := simplex_of_isClampedAwareFBODESolution hsol
  intro k t ht
  set γ := G.recoveryRate k
  have hγ : 0 < γ := G.recoveryRate_pos k
  rw [huI_int k t ht]
  have hsub : Set.Icc t G.horizon ⊆ Set.Icc (0 : ℝ) G.horizon := Set.Icc_subset_Icc_left ht.1
  have hint_lhs : IntervalIntegrable (fun s ↦ Real.exp (-γ * (s - t)) *
      (G.infectionCost k + A.infectedWeight k * compositeInfected G p s)) volume t G.horizon :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.continuousOn).mul (continuousOn_const.add (continuousOn_const.mul (hP_cont.mono hsub))))
      |>.intervalIntegrable_of_Icc ht.2
  have hint_rhs : IntervalIntegrable (fun s ↦ Real.exp (-γ * (s - t)) *
      (G.infectionCost k + A.infectedWeight k)) volume t G.horizon :=
    (((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      |>.continuousOn).mul continuousOn_const).intervalIntegrable_of_Icc ht.2
  constructor
  · refine mul_nonneg hγ.le (intervalIntegral.integral_nonneg ht.2 fun s hs ↦ ?_)
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg (G.infectionCost_pos k).le
      (mul_nonneg (A.infectedWeight_pos k).le (hP_bd s (hsub hs)).1))
  · have hmono : (∫ s in t..G.horizon, Real.exp (-γ * (s - t)) *
        (G.infectionCost k + A.infectedWeight k * compositeInfected G p s)) ≤
        ∫ s in t..G.horizon, Real.exp (-γ * (s - t)) * (G.infectionCost k + A.infectedWeight k) :=
      intervalIntegral.integral_mono_on ht.2 hint_lhs hint_rhs fun s hs ↦
        mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_of_le_one_right (A.infectedWeight_pos k).le (hP_bd s (hsub hs)).2) _)
          (Real.exp_pos _).le
    have hftc : (∫ s in t..G.horizon, Real.exp (-γ * (s - t))) =
        (1 - Real.exp (-γ * (G.horizon - t))) / γ := by
      have hd : ∀ s ∈ Set.uIcc t G.horizon, HasDerivAt
          (fun r : ℝ ↦ -(Real.exp (-γ * (r - t)) / γ)) (Real.exp (-γ * (s - t))) s := fun s _ ↦ by
        have hlin : HasDerivAt (fun r : ℝ ↦ -γ * (r - t)) (-γ) s := by
          convert ((hasDerivAt_id' s).sub_const t).const_mul (-γ) using 1; ring
        convert (hlin.exp.div_const γ).neg using 1; field_simp [hγ.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const))).continuousOn.intervalIntegrable_of_Icc ht.2),
        sub_self, mul_zero, Real.exp_zero]
      ring
    have heval : (∫ s in t..G.horizon, Real.exp (-γ * (s - t)) *
        (G.infectionCost k + A.infectedWeight k)) =
        (G.infectionCost k + A.infectedWeight k) * ((1 - Real.exp (-γ * (G.horizon - t))) / γ) := by
      rw [intervalIntegral.integral_mul_const, hftc, mul_comm]
    have hmul : γ * (∫ s in t..G.horizon, Real.exp (-γ * (s - t)) *
          (G.infectionCost k + A.infectedWeight k * compositeInfected G p s)) ≤
        (G.infectionCost k + A.infectedWeight k) * (1 - Real.exp (-γ * (G.horizon - t))) :=
      (mul_le_mul_of_nonneg_left hmono hγ.le).trans_eq (by rw [heval]; field_simp [hγ.ne'])
    have hexp_le : Real.exp (-γ * G.horizon) ≤ Real.exp (-γ * (G.horizon - t)) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1, hγ])
    exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith)
      (add_pos (G.infectionCost_pos k) (A.infectedWeight_pos k)).le)

/-- Under `IsAwareShortTime G A`, along any clamped population-awareness FBODE solution `(u, p)`,
the susceptible value function remains strictly below the infected value function on
`[0, G.horizon)`. -/
theorem uS_lt_uI_of_isClampedAwareFBODESolution {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    ∀ k, ∀ t ∈ Set.Ico (0 : ℝ) G.horizon, u k .S t < u k .I t := by
  obtain ⟨-, -, hZ_cont, -, -, hP_bd, huR0, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  have huI_bd := uI_bound_of_isClampedAwareFBODESolution G A hsol
  obtain ⟨hu_ac, -, huT, -, -, hu_ode⟩ := hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
  let P_I : ℝ → ℝ := compositeInfected G p
  intro k t ht
  set ε : ℝ := awareDelta G A k -
    (G.infectionCost k + A.infectedWeight k) * (1 - Real.exp (-G.recoveryRate k * G.horizon))
  have hε : 0 < ε := sub_pos.mpr (hshort k)
  let a : ℝ → ℝ := fun s ↦ G.transmissionRate k * G.guideline k .S s * Z k s
  have ha_cont : ContinuousOn a (Set.Icc (0 : ℝ) G.horizon) :=
    (continuousOn_const.mul (G.guideline_continuousOn k .S)).mul (hZ_cont k)
  have ha_int : IntervalIntegrable a volume 0 G.horizon := ha_cont.intervalIntegrable_of_Icc hT
  let Ia : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, a r
  let ψ : ℝ → ℝ := fun s ↦ (u k .I s - u k .S s) * Real.exp (-Ia s)
  have hIa_ac := ha_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 G.horizon :=
    ((hu_ac k .I).sub (hu_ac k .S)).mul
      (hIa_ac.neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  let g : ℝ → ℝ := fun s ↦ -ε * Real.exp (-Ia s)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) G.horizon) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_of_ac_zero hT hIa_ac).neg)
  have h_ae : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon), deriv ψ s ≤ g s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneT : ∀ᵐ s : ℝ, s ≠ G.horizon := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_ode k), hne0, hneT] with
      s hds hs0 hsT hs_T
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) G.horizon := ⟨hs_T.1.lt_of_ne' hs0, hs_T.2.lt_of_ne hsT⟩
    have hdIa : HasDerivAt Ia (a s) s := intervalIntegral.integral_hasDerivAt_right
      (ha_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ hs_T)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (ha_cont.mono Ioo_subset_Icc_self) s
        hs_oo) (ha_cont.continuousAt (Icc_mem_nhds hs_oo.1 hs_oo.2))
    have hd_expIa : HasDerivAt (fun r ↦ Real.exp (-Ia r)) (-a s * Real.exp (-Ia s)) s :=
      (hdIa.neg.exp).congr_deriv (by simp [mul_comm])
    have hd_uI : HasDerivAt (u k .I)
        (G.recoveryRate k * u k .I s - G.infectionCost k - A.infectedWeight k * P_I s) s := by
      have h1 := (hds hs_T).2.1; rwa [huR0 k s hs_T, sub_zero] at h1
    have hd_uS : HasDerivAt (u k .S)
        (G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
          G.vaccineEfficacy k * optVac G k u s * u k .S s -
          G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
          G.vaccineCost k * optVac G k u s - A.susceptibleWeight k * P_I s) s := by
      have h1 := (hds hs_T).1; rwa [huR0 k s hs_T, sub_zero] at h1
    have hdψ : HasDerivAt ψ (((G.recoveryRate k * u k .I s - G.infectionCost k -
        A.infectedWeight k * P_I s) -
        (G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
          G.vaccineEfficacy k * optVac G k u s * u k .S s -
          G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
          G.vaccineCost k * optVac G k u s - A.susceptibleWeight k * P_I s) -
        a s * (u k .I s - u k .S s)) * Real.exp (-Ia s)) s :=
      ((hd_uI.sub hd_uS).mul hd_expIa).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
    rw [hdψ.deriv]
    have hgap := clampedAware_hamiltonianS_gap_nonneg G k Z u (s := s)
      ⟨(G.guideline_mem_Ioc k .S s hs_T).1.le, (G.guideline_mem_Ioc k .S s hs_T).2⟩
      ⟨le_rfl, zero_le_one⟩
    simp only [sub_self, zero_pow two_ne_zero, mul_zero, zero_add, zero_sub] at hgap
    have hdelta := awareDelta_le_sub_mul G A k (hP_bd s hs_T)
    have huI_s := (huI_bd k s hs_T).2
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-Ia s)).le
    dsimp only [a, ε, P_I] at hdelta ⊢; linarith
  have hsub_t : uIcc t G.horizon ⊆ uIcc 0 G.horizon :=
    uIcc_subset_uIcc (uIcc_of_le hT ▸ ⟨ht.1, ht.2.le⟩) right_mem_uIcc
  have hftc := ((hψ_ac.mono hsub_t).integral_deriv_eq_sub).symm
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht.2.le
    (hψ_ac.mono hsub_t).intervalIntegrable_deriv
    ((hg_cont.mono (Set.Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2.le)
    (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ht.1) h_ae)
  have hg_neg_pos : 0 < ∫ s in t..G.horizon, (-g s) :=
    intervalIntegral.integral_pos ht.2 (hg_cont.neg.mono (Set.Icc_subset_Icc_left ht.1))
      (fun s _ ↦ by
        dsimp only [g]; rw [neg_mul, neg_neg]; exact mul_nonneg hε.le (Real.exp_pos _).le)
      ⟨t, ⟨le_rfl, ht.2.le⟩, by
        dsimp only [g]; rw [neg_mul, neg_neg]; exact mul_pos hε (Real.exp_pos _)⟩
  have hψT : ψ G.horizon = 0 := by simp [ψ, huT k .I, huT k .S]
  rw [intervalIntegral.integral_neg] at hg_neg_pos
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith) (Real.exp_pos (-Ia t)).le)

private lemma hasDerivWithinAt_uS_of_isClampedAware {K : ℕ} (G : MultiPopSIR K)
    (A : AwarenessCoeffs K) {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) (k : Fin K) :
    let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      HasDerivWithinAt (u k .S)
        (G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * (u k .S t - u k .I t) +
          max (G.vaccineEfficacy k * u k .S t - G.vaccineCost k) 0 -
          G.socialCost k * (G.guideline k .S t - clampedOptAlpha G k Z u t) ^ 2 -
          A.susceptibleWeight k * compositeInfected G p t)
        (Set.Icc (0 : ℝ) G.horizon) t := by
  obtain ⟨-, -, hZ_cont, -, hP_cont, -, huR0, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  obtain ⟨hu_ac, -, -, -, -, hu_ode⟩ := hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
  have huS_cont := continuousOn_of_ac_zero hT (hu_ac k .S)
  have huI_cont := continuousOn_of_ac_zero hT (hu_ac k .I)
  have hα_cont : ContinuousOn (clampedOptAlpha G k Z u) (Set.Icc (0 : ℝ) G.horizon) :=
    (continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))).comp_continuousOn
      ((G.guideline_continuousOn k .S).add
        (((continuousOn_const.mul (hZ_cont k)).mul (huS_cont.sub huI_cont)).div_const _))
  let RHS : ℝ → ℝ := fun t ↦
    G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * (u k .S t - u k .I t) +
      max (G.vaccineEfficacy k * u k .S t - G.vaccineCost k) 0 -
      G.socialCost k * (G.guideline k .S t - clampedOptAlpha G k Z u t) ^ 2 -
      A.susceptibleWeight k * compositeInfected G p t
  have hRHS_cont : ContinuousOn RHS (Set.Icc (0 : ℝ) G.horizon) :=
    (((((continuousOn_const.mul hα_cont).mul (hZ_cont k)).mul (huS_cont.sub huI_cont)).add
      ((continuous_id.max continuous_const).comp_continuousOn
        ((continuousOn_const.mul huS_cont).sub continuousOn_const))).sub
      (continuousOn_const.mul (((G.guideline_continuousOn k .S).sub hα_cont).pow 2))).sub
      (continuousOn_const.mul hP_cont)
  have h_ae_u :
      ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon), HasDerivAt (u k .S) (RHS s) s := by
    filter_upwards [hu_ode k, ae_restrict_mem measurableSet_Icc] with s hds hs_T
    refine hds.1.congr_deriv ?_
    have hvac_max : G.vaccineEfficacy k * optVac G k u s * (u k .S s - u k .R s) -
        G.vaccineCost k * optVac G k u s =
        max (G.vaccineEfficacy k * u k .S s - G.vaccineCost k) 0 := by
      rw [huR0 k s hs_T, sub_zero]
      change G.vaccineEfficacy k *
          (if G.vaccineCost k < G.vaccineEfficacy k * u k .S s then 1 else 0) * u k .S s -
          G.vaccineCost k *
            (if G.vaccineCost k < G.vaccineEfficacy k * u k .S s then 1 else 0) = _
      split_ifs with hlt
      · rw [mul_one, mul_one, max_eq_left (sub_pos.mpr hlt).le]
      · rw [mul_zero, zero_mul, mul_zero, sub_self, max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]
    dsimp only [RHS]; linarith
  have huS_int : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .S t = u k .S 0 + ∫ s in (0 : ℝ)..t, RHS s :=
    fun t ht ↦ by linarith [integral_sub_of_ac_ae (hu_ac k .S) le_rfl ht.1 ht.2 h_ae_u]
  dsimp only; intro t ht
  have : Fact (t ∈ Set.Icc (0 : ℝ) G.horizon) := ⟨ht⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc (0 : ℝ) G.horizon)
      ((hRHS_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hRHS_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hRHS_cont t ht)).const_add (u k .S 0)).congr huS_int (huS_int t ht)

private lemma uS_le_threshold_of_le_at_aware {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) (k : Fin K) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon)
    (hle : u k .S t₀ ≤ G.vaccineCost k / G.vaccineEfficacy k) :
    ∀ t ∈ Set.Icc t₀ G.horizon, u k .S t ≤ G.vaccineCost k / G.vaccineEfficacy k := by
  obtain ⟨-, -, -, hZ_bd, -, hP_bd, huR0, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  have huSI := uS_lt_uI_of_isClampedAwareFBODESolution G A hshort hsol
  obtain ⟨hu_ac, -, huT, -, -, hu_ode⟩ := hsol
  set θ : ℝ := G.vaccineCost k / G.vaccineEfficacy k
  let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
  have hsub : uIcc t₀ G.horizon ⊆ uIcc 0 G.horizon := by
    rw [uIcc_of_le ht₀.2, uIcc_of_le G.horizon_pos.le]; exact Set.Icc_subset_Icc_left ht₀.1
  have hE_ac := ac_sq_max_zero (((hu_ac k .S).mono hsub).sub
    ((LipschitzWith.const θ).lipschitzOnWith.absolutelyContinuousOnInterval))
  have hE0 : (max (u k .S t₀ - θ) 0) ^ 2 = 0 := by
    rw [max_eq_right (sub_nonpos.mpr hle), zero_pow two_ne_zero]
  let RHS : ℝ → ℝ := fun s ↦
    G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
      G.vaccineEfficacy k * optVac G k u s * (u k .S s - u k .R s) -
      G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
      G.vaccineCost k * optVac G k u s - A.susceptibleWeight k * compositeInfected G p s
  have hE_d : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ G.horizon),
      HasDerivAt (fun r ↦ (max (u k .S r - θ) 0) ^ 2) (2 * max (u k .S s - θ) 0 * RHS s) s ∧
      2 * max (u k .S s - θ) 0 * RHS s ≤
        (2 * G.vaccineEfficacy k) * (max (u k .S s - θ) 0) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ht₀.1)
      (hu_ode k), ae_restrict_mem measurableSet_Icc] with s hds hs
    have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.1.trans hs.1, hs.2⟩
    refine ⟨hasDerivAt_comp_sq_max_zero (hds.1.sub_const θ), ?_⟩
    rcases le_or_gt (u k .S s) θ with hle_s | hgt_s
    · simp only [max_eq_right (sub_nonpos.mpr hle_s), mul_zero, zero_mul, zero_pow two_ne_zero,
        le_refl]
    · have hs_lt_T : s < G.horizon := lt_of_le_of_ne hs.2 fun h ↦ by
        rw [h, huT k .S] at hgt_s
        linarith [div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)]
      have hopt_one : optVac G k u s = 1 :=
        ite_eq_left ((div_lt_iff₀' (G.vaccineEfficacy_pos k)).mp hgt_s)
      have h1 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le (clampedOptAlpha_mem_Icc G k Z u s).1)
          (hZ_bd k s hs_T).1) (sub_nonpos.mpr (huSI k s ⟨hs_T.1, hs_lt_T⟩).le)
      have h2 := mul_nonneg (G.socialCost_pos k).le
        (sq_nonneg (G.guideline k .S s - clampedOptAlpha G k Z u s))
      have h3 := mul_nonneg (A.susceptibleWeight_pos k).le (hP_bd s hs_T).1
      have hκθ : G.vaccineEfficacy k * θ = G.vaccineCost k :=
        mul_div_cancel₀ _ (G.vaccineEfficacy_pos k).ne'
      dsimp only [RHS]
      rw [hopt_one, huR0 k s hs_T, sub_zero, mul_one, mul_one, max_eq_left (sub_pos.mpr hgt_s).le]
      nlinarith [sub_pos.mpr hgt_s]
  intro t ht
  have hz := eq_zero_on_Icc_of_ae_deriv_le_mul ht₀.2 hE_ac hE0 (fun _ _ ↦ sq_nonneg _) hE_d t ht
  dsimp only [Pi.sub_apply] at hz; linarith [le_max_left (u k .S t - θ) 0, sq_eq_zero_iff.mp hz]

private lemma optVac_threshold_of_isClampedAware {K : ℕ} (G : MultiPopSIR K)
    (A : AwarenessCoeffs K) (hshort : IsAwareShortTime G A)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) (k : Fin K) :
    ∃ t₁ ∈ Set.Ico (0 : ℝ) G.horizon,
      ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        (G.vaccineCost k < G.vaccineEfficacy k * u k .S t ↔ t < t₁) := by
  have hT := G.horizon_pos
  set θ : ℝ := G.vaccineCost k / G.vaccineEfficacy k
  have hθ : 0 < θ := div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)
  have huS_cont := continuousOn_of_ac_zero hT.le (hsol.1 k .S)
  let S_set : Set ℝ := Set.Icc (0 : ℝ) G.horizon ∩ (u k .S) ⁻¹' Set.Iic θ
  have hS_closed : IsClosed S_set :=
    huS_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hT_mem : G.horizon ∈ S_set := ⟨Set.right_mem_Icc.mpr hT.le, by
    rw [Set.mem_preimage, Set.mem_Iic, hsol.2.2.1 k .S]; exact hθ.le⟩
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousWithinAt_iff.mp
    (huS_cont G.horizon (Set.right_mem_Icc.mpr hT.le))) θ hθ
  set t₀ : ℝ := max 0 (G.horizon - δ / 2)
  have ht₀_lt : t₀ < G.horizon := max_lt hT (by linarith)
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) G.horizon := ⟨le_max_left _ _, ht₀_lt.le⟩
  have hval := hclose ht₀_mem (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₀_lt)]
    linarith [le_max_right 0 (G.horizon - δ / 2)])
  rw [Real.dist_eq, hsol.2.2.1 k .S, sub_zero] at hval
  have hS_bdd : BddBelow S_set := ⟨0, fun _ h ↦ h.1.1⟩
  set t₁ : ℝ := sInf S_set
  have ht₁_mem := hS_closed.csInf_mem ⟨G.horizon, hT_mem⟩ hS_bdd
  have ht₁_lt := (csInf_le hS_bdd ⟨ht₀_mem, ((le_abs_self _).trans_lt hval).le⟩).trans_lt ht₀_lt
  refine ⟨t₁, ⟨ht₁_mem.1.1, ht₁_lt⟩, fun t ht ↦ ?_⟩
  rw [← div_lt_iff₀' (G.vaccineEfficacy_pos k)]
  refine ⟨fun hlt ↦ by_contra fun ht_ge ↦ by
      linarith [uS_le_threshold_of_le_at_aware G A hshort hsol k ht₁_mem.1 ht₁_mem.2 t
        ⟨not_lt.mp ht_ge, ht.2⟩],
    fun ht_lt ↦ by_contra fun hle ↦ not_le.mpr ht_lt (csInf_le hS_bdd ⟨ht, not_lt.mp hle⟩)⟩

/-- At-most-one-jump bang-bang characterization for the population-awareness extension: under
`IsAwareShortTime G A` (without requiring `ModelRegularity`), along any clamped awareness FBODE
solution `(u, p)`, each `u k .S` crosses `c_ν^k / κ^k` at most once on `[0, G.horizon]` with
strictly negative derivative within `[0, G.horizon]` at every crossing, and there exists
`t₁ : Fin K → ℝ` in `[0, G.horizon)^K` characterizing `optVac G k u` as `1_{t < t₁ k}`, with
`u k .S (t₁ k) = c_ν^k / κ^k` whenever `c_ν^k / κ^k ≤ u k .S 0` and `t₁ k = 0`, `optVac = 0`
whenever `u k .S 0 < c_ν^k / κ^k`. -/
theorem aware_charac_bang_bang {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hshort : IsAwareShortTime G A) {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    (∀ k, ({t : Set.Icc (0 : ℝ) G.horizon |
        u k .S t.1 = G.vaccineCost k / G.vaccineEfficacy k}).encard ≤ 1) ∧
    (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      u k .S t = G.vaccineCost k / G.vaccineEfficacy k →
        ∃ d < 0, HasDerivWithinAt (u k .S) d (Set.Icc (0 : ℝ) G.horizon) t) ∧
    ∃ t₁ : Fin K → ℝ,
      (∀ k, t₁ k ∈ Set.Ico (0 : ℝ) G.horizon) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, optVac G k u t = if t < t₁ k then 1 else 0) ∧
      (∀ k, G.vaccineCost k / G.vaccineEfficacy k ≤ u k .S 0 →
        u k .S (t₁ k) = G.vaccineCost k / G.vaccineEfficacy k) ∧
      (∀ k, u k .S 0 < G.vaccineCost k / G.vaccineEfficacy k →
        t₁ k = 0 ∧ ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, optVac G k u t = 0) := by
  obtain ⟨hp_simplex, -, -, hZ_bd, -, -, huR0, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  have huSI := uS_lt_uI_of_isClampedAwareFBODESolution G A hshort hsol
  let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
  have hT := G.horizon_pos
  by_cases hinitI : ∃ l : Fin K, 0 < G.initDist l .I
  · obtain ⟨l₀, hl₀⟩ := hinitI
    have hPI_pos : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 < compositeInfected G p t := fun t ht ↦
      lt_of_lt_of_le (mul_pos (G.groupMass_pos l₀) (pI_pos_of_initDist_I_pos hsol hl₀ t ht))
        (Finset.single_le_sum (fun j _ ↦ mul_nonneg (G.groupMass_pos j).le
          ((hp_simplex j t ht).1 .I)) (Finset.mem_univ l₀))
    have hderiv_neg : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        u k .S t = G.vaccineCost k / G.vaccineEfficacy k →
          ∃ d < 0, HasDerivWithinAt (u k .S) d (Set.Icc (0 : ℝ) G.horizon) t := by
      intro k t ht heq
      have hd := hasDerivWithinAt_uS_of_isClampedAware G A hsol k t ht
      have ht_lt : t < G.horizon := lt_of_le_of_ne ht.2 fun h ↦ by
        rw [h, hsol.2.2.1 k .S] at heq
        linarith [div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)]
      have hmax0 : max (G.vaccineEfficacy k * u k .S t - G.vaccineCost k) 0 = 0 := by
        rw [heq, mul_div_cancel₀ _ (G.vaccineEfficacy_pos k).ne', sub_self, max_self]
      rw [hmax0, add_zero] at hd
      have h1 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le (clampedOptAlpha_mem_Icc G k Z u t).1)
          (hZ_bd k t ht).1) (sub_nonpos.mpr (huSI k t ⟨ht.1, ht_lt⟩).le)
      have h2 := mul_nonneg (G.socialCost_pos k).le
        (sq_nonneg (G.guideline k .S t - clampedOptAlpha G k Z u t))
      have h3 := mul_pos (A.susceptibleWeight_pos k) (hPI_pos t ht)
      exact ⟨_, by linarith, hd⟩
    choose t₁ ht₁_mem ht₁_iff using fun k ↦ optVac_threshold_of_isClampedAware G A hshort hsol k
    have henc : ∀ k, ({t : Set.Icc (0 : ℝ) G.horizon |
        u k .S t.1 = G.vaccineCost k / G.vaccineEfficacy k}).encard ≤ 1 := fun k ↦ by
      have h_ord : ∀ a b : Set.Icc (0 : ℝ) G.horizon,
          u k .S a.1 = G.vaccineCost k / G.vaccineEfficacy k →
          u k .S b.1 = G.vaccineCost k / G.vaccineEfficacy k → a.1 < b.1 → False := by
        intro a b ha hb hlt
        have ht₁_le_a : t₁ k ≤ a.1 := not_lt.mp fun h ↦ by
          have ha_gt := (ht₁_iff k a.1 a.2).mpr h
          rw [ha, mul_div_cancel₀ _ (G.vaccineEfficacy_pos k).ne'] at ha_gt; exact lt_irrefl _ ha_gt
        obtain ⟨d, hd, hdb⟩ := hderiv_neg k b.1 b.2 hb
        obtain ⟨η, hη, hslope⟩ := Metric.eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp (hdb.limsup_slope_le hd))
        set s₁ : ℝ := max (max a.1 (b.1 / 2)) (b.1 - η / 2)
        have hs₁_lt : s₁ < b.1 :=
          max_lt (max_lt hlt (half_lt_self (lt_of_le_of_lt a.2.1 hlt))) (by linarith)
        have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) G.horizon :=
          ⟨a.2.1.trans ((le_max_left _ _).trans (le_max_left _ _)), hs₁_lt.le.trans b.2.2⟩
        have hsl := hslope (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
          linarith [le_max_right (max a.1 (b.1 / 2)) (b.1 - η / 2)]) ⟨hs₁_mem, ne_of_lt hs₁_lt⟩
        rw [slope_def_field] at hsl
        have hs₁_gt : u k .S b.1 < u k .S s₁ := by_contra fun hle ↦ by
          linarith [div_nonneg_of_nonpos (sub_nonpos.mpr (not_lt.mp hle)) (sub_neg.mpr hs₁_lt).le]
        exact not_le.mpr ((ht₁_iff k s₁ hs₁_mem).mp
          ((div_lt_iff₀' (G.vaccineEfficacy_pos k)).mp (hb ▸ hs₁_gt)))
          (ht₁_le_a.trans ((le_max_left _ _).trans (le_max_left _ _)))
      refine Set.encard_le_one_iff.mpr fun a b ha hb ↦ ?_
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exact False.elim (h_ord a b ha hb hlt)
      · exact Subtype.ext heq
      · exact False.elim (h_ord b a hb ha hgt)
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) G.horizon := Set.left_mem_Icc.mpr hT.le
    refine ⟨henc, hderiv_neg, t₁, ht₁_mem, fun k t ht ↦ ?_, fun k hge ↦ ?_, fun k hlt ↦ ?_⟩
    · change (if G.vaccineCost k < G.vaccineEfficacy k * u k .S t then 1 else 0) = _
      by_cases hlt : t < t₁ k
      · rw [ite_eq_left hlt, ite_eq_left ((ht₁_iff k t ht).mpr hlt)]
      · rw [ite_eq_right hlt, ite_eq_right (mt (ht₁_iff k t ht).mp hlt)]
    · rcases eq_or_lt_of_le hge with heq | hgt
      · have ht₁0 : t₁ k = 0 := le_antisymm (not_lt.mp fun hpos ↦ by
          have h1 := (ht₁_iff k 0 h0_mem).mpr hpos
          rw [← heq, mul_div_cancel₀ _ (G.vaccineEfficacy_pos k).ne'] at h1; exact lt_irrefl _ h1)
          (ht₁_mem k).1
        rw [ht₁0, heq]
      · have ht₁_pos := (ht₁_iff k 0 h0_mem).mp ((div_lt_iff₀' (G.vaccineEfficacy_pos k)).mp hgt)
        have ht₁_Icc : t₁ k ∈ Set.Icc (0 : ℝ) G.horizon := ⟨(ht₁_mem k).1, (ht₁_mem k).2.le⟩
        have hle_t₁ : u k .S (t₁ k) ≤ G.vaccineCost k / G.vaccineEfficacy k := by_contra fun hlt ↦
          lt_irrefl _ ((ht₁_iff k (t₁ k) ht₁_Icc).mp
            ((div_lt_iff₀' (G.vaccineEfficacy_pos k)).mp (not_le.mp hlt)))
        have hge_t₁ : G.vaccineCost k / G.vaccineEfficacy k ≤ u k .S (t₁ k) := by
          by_contra hlt
          set θ := G.vaccineCost k / G.vaccineEfficacy k
          obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousWithinAt_iff.mp
            (continuousOn_of_ac_zero hT.le (hsol.1 k .S) (t₁ k) ht₁_Icc))
            (θ - u k .S (t₁ k)) (sub_pos.mpr (not_le.mp hlt))
          set s : ℝ := max 0 (t₁ k - δ / 2)
          have hs_lt : s < t₁ k := max_lt ht₁_pos (by linarith)
          have hs_mem : s ∈ Set.Icc (0 : ℝ) G.horizon :=
            ⟨le_max_left _ _, hs_lt.le.trans (ht₁_mem k).2.le⟩
          have hval := hclose hs_mem (by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
            linarith [le_max_right 0 (t₁ k - δ / 2)])
          rw [Real.dist_eq] at hval
          have h1 := (ht₁_iff k s hs_mem).mpr hs_lt
          rw [← div_lt_iff₀' (G.vaccineEfficacy_pos k)] at h1
          linarith [(le_abs_self _).trans_lt hval]
        exact le_antisymm hle_t₁ hge_t₁
    · have ht₁0 : t₁ k = 0 := le_antisymm (not_lt.mp fun hpos ↦ by
        have h1 := (ht₁_iff k 0 h0_mem).mpr hpos
        rw [← div_lt_iff₀' (G.vaccineEfficacy_pos k)] at h1; linarith) (ht₁_mem k).1
      refine ⟨ht₁0, fun t ht ↦ ite_eq_right fun hgt ↦ ?_⟩
      have h2 := (ht₁_iff k t ht).mp hgt; rw [ht₁0] at h2; linarith [ht.1]
  · push Not at hinitI
    obtain ⟨hu_ac, hp_ac, huT, hp0, hp_ode, hu_ode⟩ := hsol
    have hinit0 : ∀ l : Fin K, G.initDist l .I = 0 := fun l ↦
      le_antisymm (hinitI l) ((G.initDist_mem_simplex l).1 .I)
    let SI : ℝ → ℝ := fun t ↦ ∑ l : Fin K, p l t .I
    have hSI_ac : AbsolutelyContinuousOnInterval SI 0 G.horizon :=
      ac_finsetSum Finset.univ fun l _ ↦
        (EuclideanSpace.proj (𝕜 := ℝ) EpidemicState.I).lipschitzWith
          |>.comp_absolutelyContinuousOnInterval (hp_ac l)
    have hSI0 : SI 0 = 0 := Finset.sum_eq_zero fun l _ ↦ by rw [hp0 l, hinit0 l]
    have hSI_nn : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ SI t := fun t ht ↦
      Finset.sum_nonneg fun l _ ↦ (hp_simplex l t ht).1 .I
    let Cβ : ℝ := ∑ l : Fin K, G.transmissionRate l
    have hSI_d : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt SI (∑ l : Fin K, (G.transmissionRate l * clampedOptAlpha G l Z u t *
          Z l t * p l t .S - G.recoveryRate l * p l t .I)) t ∧
        (∑ l : Fin K, (G.transmissionRate l * clampedOptAlpha G l Z u t *
          Z l t * p l t .S - G.recoveryRate l * p l t .I)) ≤ Cβ * SI t := by
      filter_upwards [ae_all_iff.mpr hp_ode, ae_restrict_mem measurableSet_Icc] with t hdt ht
      refine ⟨HasDerivAt.fun_sum fun l _ ↦ (hdt l).2.1, ?_⟩
      have hZ_le_SI (l : Fin K) : Z l t ≤ SI t := Finset.sum_le_sum fun j _ ↦ by
        have hc := G.connectivity_mem_Icc l j; have hg := G.guideline_mem_Ioc j .I t ht
        have hpI := (hp_simplex j t ht).1 .I
        have h1 : G.connectivity l j * G.guideline j .I t ≤ 1 := by
          nlinarith [hc.1, hc.2, hg.1, hg.2]
        have h2 : G.connectivity l j * G.guideline j .I t * p j t .I ≤ p j t .I :=
          mul_le_of_le_one_left hpI h1
        exact (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hc.1 hg.1.le) hpI)
          (G.groupMass_le_one j)).trans h2
      calc ∑ l : Fin K, (G.transmissionRate l * clampedOptAlpha G l Z u t * Z l t * p l t .S -
            G.recoveryRate l * p l t .I)
        _ ≤ ∑ l : Fin K, G.transmissionRate l * SI t := Finset.sum_le_sum fun l _ ↦ by
            have hα := clampedOptAlpha_mem_Icc G l Z u t
            have hprod1 : clampedOptAlpha G l Z u t * Z l t ≤ SI t :=
              (mul_le_of_le_one_left (hZ_bd l t ht).1 hα.2).trans (hZ_le_SI l)
            have hprod2 : G.transmissionRate l * clampedOptAlpha G l Z u t * Z l t * p l t .S ≤
                G.transmissionRate l * SI t := by
              rw [mul_assoc (G.transmissionRate l)]
              exact (mul_le_of_le_one_right (mul_nonneg (G.transmissionRate_pos l).le
                (mul_nonneg hα.1 (hZ_bd l t ht).1))
                (ODE.coord_le_of_mem_massSimplex (hp_simplex l t ht) .S)).trans
                (mul_le_mul_of_nonneg_left hprod1 (G.transmissionRate_pos l).le)
            linarith [mul_nonneg (G.recoveryRate_pos l).le ((hp_simplex l t ht).1 .I)]
        _ = Cβ * SI t := (Finset.sum_mul _ _ _).symm
    have hpI0 : ∀ l, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p l t .I = 0 := fun l t ht ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hp_simplex j t ht).1 .I).mp
        (eq_zero_on_Icc_of_ae_deriv_le_mul hT.le hSI_ac hSI0 hSI_nn hSI_d t ht) l
        (Finset.mem_univ l)
    have hZ0 : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, Z k t = 0 := fun k t ht ↦
      Finset.sum_eq_zero fun l _ ↦ by simp [hpI0 l t ht]
    have hPI0 : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, compositeInfected G p t = 0 := fun t ht ↦
      Finset.sum_eq_zero fun l _ ↦ by simp [hpI0 l t ht]
    have huS_le_zero : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .S t ≤ 0 := fun k t ht ↦ by
      have h_ae_d : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
          HasDerivAt (u k .S) (max (G.vaccineEfficacy k * u k .S s - G.vaccineCost k) 0) s := by
        filter_upwards [hu_ode k, ae_restrict_mem measurableSet_Icc] with s hds hs
        refine hds.1.congr_deriv ?_
        have hZ_s : meanFieldAggregate G (fun j ↦ G.guideline j .I) p s k = 0 := hZ0 k s hs
        have hα_s : clampedOptAlpha G k
            (fun l r ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p r l) u s =
            G.guideline k .S s := by
          have hunc : unclampedOptAlpha G k Z u s = G.guideline k .S s := by
            change G.guideline k .S s + G.transmissionRate k * Z k s * (u k .S s - u k .I s) /
              (2 * G.socialCost k) = _
            rw [hZ0 k s hs]; ring
          have hmem := G.guideline_mem_Ioc k .S s hs
          exact (clampedOptAlpha_eq_unclamped G k (hunc ▸ ⟨hmem.1.le, hmem.2⟩)).trans hunc
        rw [hZ_s, hPI0 s hs, huR0 k s hs, hα_s]
        change G.transmissionRate k * G.guideline k .S s * 0 * (u k .S s - u k .I s) +
            G.vaccineEfficacy k *
              (if G.vaccineCost k < G.vaccineEfficacy k * u k .S s then 1 else 0) * (u k .S s - 0) -
            G.socialCost k * (G.guideline k .S s - G.guideline k .S s) ^ 2 -
            G.vaccineCost k *
              (if G.vaccineCost k < G.vaccineEfficacy k * u k .S s then 1 else 0) -
            A.susceptibleWeight k * 0 = _
        split_ifs with hlt
        · rw [max_eq_left (sub_pos.mpr hlt).le]; ring
        · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]; ring
      have hftc := integral_sub_of_ac_ae (hu_ac k .S) ht.1 ht.2 le_rfl h_ae_d
      rw [huT k .S, zero_sub] at hftc
      have hint_nn : 0 ≤ ∫ s in t..G.horizon,
          max (G.vaccineEfficacy k * u k .S s - G.vaccineCost k) 0 :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ le_max_right _ _
      linarith
    have huS_lt : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        u k .S t < G.vaccineCost k / G.vaccineEfficacy k := fun k t ht ↦
      (huS_le_zero k t ht).trans_lt (div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k))
    refine ⟨fun k ↦ Set.encard_le_one_iff.mpr fun a _ ha _ ↦
        False.elim (ne_of_lt (huS_lt k a.1 a.2) ha),
      fun k t ht heq ↦ False.elim (ne_of_lt (huS_lt k t ht) heq),
      fun _ ↦ 0, fun _ ↦ ⟨le_rfl, hT⟩, fun k t ht ↦ ?_,
      fun k hge ↦ False.elim (not_lt.mpr hge (huS_lt k 0 (Set.left_mem_Icc.mpr hT.le))),
      fun k _ ↦ ⟨rfl, fun t ht ↦ ite_eq_right
        (not_lt.mpr ((le_div_iff₀' (G.vaccineEfficacy_pos k)).mp (huS_lt k t ht).le))⟩⟩
    change (if G.vaccineCost k < G.vaccineEfficacy k * u k .S t then 1 else 0) =
      if t < 0 then 1 else 0
    rw [ite_eq_right (not_lt.mpr ht.1), ite_eq_right]
    exact not_lt.mpr ((le_div_iff₀' (G.vaccineEfficacy_pos k)).mp (huS_lt k t ht).le)

/-- Under `IsAwareShortTime G A`, any clamped population-awareness FBODE solution `(u, p)`
automatically has càdlàg bang-bang optimal vaccination controls and therefore yields an
`IsAwareMFNE G A uHat Z p` without assuming `IsCadlag` separately. -/
theorem mfne_of_isClampedAwareFBODESolution_of_bang_bang {K : ℕ} (G : MultiPopSIR K)
    (A : AwarenessCoeffs K) (hshort : IsAwareShortTime G A)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    ∃ uHat : Fin K → EpidemicControl G.horizon,
      (∀ k, (uHat k).social .S = clampedOptAlpha G k Z u ∧ (uHat k).social .I = G.guideline k .I ∧
        (uHat k).social .R = G.guideline k .R ∧ (uHat k).vaccine = optVac G k u) ∧
      IsAwareMFNE G A uHat Z p ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e : EpidemicState,
        u k e t = awareValueFunction G A k Z (compositeInfected G p) 1 t e) := by
  obtain ⟨-, -, t₁, -, hopt, -, -⟩ := aware_charac_bang_bang G A hshort hsol
  refine mfne_of_isClampedAwareFBODESolution G A hsol fun k ↦ ?_
  have hdom : (Set.Icc (0 : ℝ) G.horizon).domRestrict (optVac G k u) =
      (Set.Icc (0 : ℝ) G.horizon).domRestrict (fun t : ℝ ↦ if t < t₁ k then (1 : ℝ) else 0) := by
    ext t; exact hopt k t.1 t.2
  rw [hdom]
  exact isCadlag_thresholdJump G.horizon (t₁ k)

end AwareBangBang

/-! ### Monotonicity in Awareness Intensity and Jump-Time Comparison -/

section AwarenessMonotonicity

/-- When `θ ≥ 0` and `P_I ≥ 0` on `[0, G.horizon]`, the awareness cost-to-go `awareCostFrom` is
nonnegative for every measurable control `u`, time `t₀ ∈ [0, G.horizon]`, and state `e₀`. -/
theorem awareCostFrom_nonneg {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    {P_I : ℝ → ℝ} (hP_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ P_I s)
    (u : MeasurableControl G.horizon) {θ : ℝ} (hθ : 0 ≤ θ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon) (e₀ : EpidemicState) :
    0 ≤ awareCostFrom G A k Z P_I u θ t₀ e₀ := by
  rw [awareCostFrom_def]
  have ha := isLocallyIntegrableGenerator_agentGenerator G k hZ_int u
  refine intervalIntegral.integral_nonneg ht₀.2 fun s hs ↦ ?_
  have hs0 : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.1.trans hs.1, hs.2⟩
  have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht₀.1 hs.1
  exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (hstoc.nonneg e₀ e)
    (awareRunningCost_nonneg G A k hθ (hP_nn s hs0) e (u.social e s) (u.vaccine_mem_Icc s hs0).1)

/-- For fixed integrable `Z k` and nonnegative integrable `P_I`, `awareCostFrom` is monotone
nondecreasing in the awareness intensity `θ`. -/
theorem awareCostFrom_mono_theta {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    {P_I : ℝ → ℝ} (hP_int : IntegrableOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ P_I s)
    (u : MeasurableControl G.horizon) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon) (e₀ : EpidemicState) :
    awareCostFrom G A k Z P_I u θ₁ t₀ e₀ ≤ awareCostFrom G A k Z P_I u θ₂ t₀ e₀ := by
  rw [awareCostFrom_def, awareCostFrom_def]
  have ha := isLocallyIntegrableGenerator_agentGenerator G k hZ_int u
  have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr
    (integrable_awareCostIntegrand G A k hZ_int hP_int u θ₁ ht₀ e₀)
  have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr
    (integrable_awareCostIntegrand G A k hZ_int hP_int u θ₂ ht₀ e₀)
  refine intervalIntegral.integral_mono_on ht₀.2 hi1 hi2 fun s hs ↦ ?_
  have hs0 : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.1.trans hs.1, hs.2⟩
  have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht₀.1 hs.1
  exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
    (awareRunningCost_mono_theta G A k hθ (hP_nn s hs0) e (u.social e s) (u.vaccine s))
    (hstoc.nonneg e₀ e)

/-- For fixed integrable `Z k` and nonnegative integrable `P_I`, `awareValueFunction` is monotone
nondecreasing in the awareness intensity `θ`. -/
theorem awareValueFunction_mono_theta {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) {Z : Fin K → ℝ → ℝ} (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    {P_I : ℝ → ℝ} (hP_int : IntegrableOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ P_I s)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon)
    (e : EpidemicState) :
    awareValueFunction G A k Z P_I θ₁ t e ≤ awareValueFunction G A k Z P_I θ₂ t e := by
  have hT := G.horizon_pos.le
  have hbdd : BddBelow {c : ℝ | ∃ u : EpidemicControl G.horizon,
      c = awareCostFrom G A k Z P_I (u.toMeasurableControl hT) θ₁ t e} := by
    let M : ℝ := |θ₁| * max (A.susceptibleWeight k) (A.infectedWeight k)
    have hM_nn : 0 ≤ M :=
      mul_nonneg (abs_nonneg _) (le_max_of_le_left (A.susceptibleWeight_pos k).le)
    refine ⟨∫ s in t..G.horizon, -(M * P_I s), ?_⟩
    rintro _ ⟨v, rfl⟩
    rw [awareCostFrom_def]
    have hsub : Set.Icc t G.horizon ⊆ Set.Icc (0 : ℝ) G.horizon := Set.Icc_subset_Icc_left ht.1
    have hint_lhs : IntervalIntegrable (fun s ↦ -(M * P_I s)) volume t G.horizon :=
      (((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hP_int.mono_set hsub)).const_mul M).neg
    have hint_rhs := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (integrable_awareCostIntegrand G A k hZ_int hP_int (v.toMeasurableControl hT) θ₁ ht e)
    refine intervalIntegral.integral_mono_on ht.2 hint_lhs hint_rhs fun s hs ↦ ?_
    have hs0 : s ∈ Set.Icc (0 : ℝ) G.horizon := hsub hs
    have ha := isLocallyIntegrableGenerator_agentGenerator G k hZ_int (v.toMeasurableControl hT)
    have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht.1 hs.1
    have hlow (e' : EpidemicState) : -(M * P_I s) ≤
        awareRunningCost G A k P_I θ₁ s e' (v.social e' s) (v.vaccine s) := by
      rw [awareRunningCost_def]
      have hrun := runningCost_nonneg G k s e' (v.social e' s) (v.vaccine_mem_Icc s hs0).1
      cases e'
      · have h1 : -M ≤ θ₁ * A.susceptibleWeight k := by
          dsimp only [M]
          nlinarith [neg_abs_le θ₁, A.susceptibleWeight_pos k, abs_nonneg θ₁,
            le_max_left (A.susceptibleWeight k) (A.infectedWeight k)]
        nlinarith [hP_nn s hs0]
      · have h1 : -M ≤ θ₁ * A.infectedWeight k := by
          dsimp only [M]
          nlinarith [neg_abs_le θ₁, A.infectedWeight_pos k, abs_nonneg θ₁,
            le_max_right (A.susceptibleWeight k) (A.infectedWeight k)]
        nlinarith [hP_nn s hs0]
      · linarith [mul_nonneg hM_nn (hP_nn s hs0)]
    calc -(M * P_I s)
      _ = ∑ e' : EpidemicState,
            Matrix.markovEvolution (agentGenerator G k (Z k) (v.toMeasurableControl hT)) t s e e' *
              (-(M * P_I s)) := by rw [← Finset.sum_mul, hstoc.row_sum e, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun e' _ ↦
          mul_le_mul_of_nonneg_left (hlow e') (hstoc.nonneg e e')
  rw [awareValueFunction_def, awareValueFunction_def]
  refine le_csInf ⟨_, constEpidemicControl G.horizon, rfl⟩ fun _ ⟨v, hv⟩ ↦ hv ▸
    (csInf_le hbdd ⟨v, rfl⟩).trans
      (awareCostFrom_mono_theta G A k hZ_int hP_int hP_nn (v.toMeasurableControl hT) hθ ht e)

/-- Pointwise monotonicity of the best-response vaccination feedback rule `optVac` in the awareness
intensity `θ`. -/
theorem aware_optVac_mono_theta {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    {P_I : ℝ → ℝ} (hP_int : IntegrableOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_nn : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ P_I s)
    {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    optVac G k (fun j e s ↦ awareValueFunction G A j Z P_I θ₁ s e) t ≤
      optVac G k (fun j e s ↦ awareValueFunction G A j Z P_I θ₂ s e) t := by
  have hu_le := awareValueFunction_mono_theta G A k hZ_int hP_int hP_nn hθ ht .S
  change (if G.vaccineCost k < G.vaccineEfficacy k * awareValueFunction G A k Z P_I θ₁ t .S
      then (1 : ℝ) else 0) ≤
    if G.vaccineCost k < G.vaccineEfficacy k * awareValueFunction G A k Z P_I θ₂ t .S then 1 else 0
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact False.elim (h2 (lt_of_lt_of_le h1
      (mul_le_mul_of_nonneg_left hu_le (G.vaccineEfficacy_pos k).le)))
  · exact zero_le_one
  · exact le_rfl

end AwarenessMonotonicity

/-! ### Single-Population Awareness Benchmarks (Intended-Domain Non-Vacuity) -/

section AwarenessBenchmarks

/-- Symmetric single-population awareness coefficients `(c_p^S, c_p^I) = (c, c)` with `c > 0`,
matching the sensitivity study (`c = 0.1` and `c = 0.5`). -/
@[expose] def tableOneAwarenessCoeffs (c : ℝ) (hc : 0 < c) : AwarenessCoeffs 1 where
  susceptibleWeight := fun _ ↦ c
  susceptibleWeight_pos := fun _ ↦ hc
  infectedWeight := fun _ ↦ c
  infectedWeight_pos := fun _ ↦ hc

/-- Single-population parameter configuration matching `tableOneSinglePopSIR` (`β = 0.4`,
`γ = 1/7`, `κ = 0.005`, `c_λ = 1`, `c_I = 1`, `c_ν = 0.001`, `λ = (0.9, 0.9, 0.9)`,
`π₀ = (0.99, 0.01, 0)`) on an adjustable positive time horizon `T > 0`. -/
@[expose] noncomputable def tableOneShortHorizonSIR (T : ℝ) (hT : 0 < T) : MultiPopSIR 1 :=
  { tableOneSinglePopSIR with
    horizon := T
    horizon_pos := hT
    guideline_mem_Ioc := fun _ _ _ _ ↦ by
      change (9 / 10 : ℝ) ∈ Set.Ioc (0 : ℝ) 1; exact ⟨by norm_num, by norm_num⟩
    guideline_continuousOn := fun _ _ ↦ continuousOn_const }

/-- `tableOneShortHorizonSIR T hT` satisfies `ModelRegularity` for every `T > 0`. -/
theorem modelRegularity_tableOneShortHorizonSIR (T : ℝ) (hT : 0 < T) :
    ModelRegularity (tableOneShortHorizonSIR T hT) :=
  modelRegularity_tableOneSinglePopSIR

/-- The `c = 0.1` awareness benchmark satisfies `c_p^S < c_I` on `tableOneSinglePopSIR`. -/
theorem susceptibleWeight_lt_infectionCost_tableOne_tenth :
    ∀ k, (tableOneAwarenessCoeffs (1 / 10) (by norm_num)).susceptibleWeight k <
      tableOneSinglePopSIR.infectionCost k := fun _ ↦ by
  change (1 / 10 : ℝ) < 1; norm_num

/-- The `c = 0.5` awareness benchmark satisfies `c_p^S < c_I` on `tableOneSinglePopSIR`. -/
theorem susceptibleWeight_lt_infectionCost_tableOne_half :
    ∀ k, (tableOneAwarenessCoeffs (1 / 2) (by norm_num)).susceptibleWeight k <
      tableOneSinglePopSIR.infectionCost k := fun _ ↦ by
  change (1 / 2 : ℝ) < 1; norm_num

/-- On the short horizon `T = 1`, the `c = 0.1` awareness benchmark satisfies
`IsAwareShortTime`. -/
theorem isAwareShortTime_tableOne_tenth :
    IsAwareShortTime (tableOneShortHorizonSIR 1 zero_lt_one)
      (tableOneAwarenessCoeffs (1 / 10) (by norm_num)) := by
  refine isAwareShortTime_of_horizon_le _ _ fun _ ↦ ?_
  rw [awareDelta_def]
  change (1 : ℝ) ≤ (1 - max (1 / 10 - 1 / 10) 0) / ((1 / 7) * (1 + 1 / 10))
  norm_num

/-- On the short horizon `T = 1`, the `c = 0.5` awareness benchmark satisfies
`IsAwareShortTime`. -/
theorem isAwareShortTime_tableOne_half :
    IsAwareShortTime (tableOneShortHorizonSIR 1 zero_lt_one)
      (tableOneAwarenessCoeffs (1 / 2) (by norm_num)) := by
  refine isAwareShortTime_of_horizon_le _ _ fun _ ↦ ?_
  rw [awareDelta_def]
  change (1 : ℝ) ≤ (1 - max (1 / 2 - 1 / 2) 0) / ((1 / 7) * (1 + 1 / 2))
  norm_num

end AwarenessBenchmarks

end Papers.arxiv_2604_22946
