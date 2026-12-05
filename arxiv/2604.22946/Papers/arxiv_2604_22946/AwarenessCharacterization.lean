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

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Population-Awareness FBODE Verification and Mean Field Nash Equilibrium Characterization

A priori simplex invariance, value-function integral representations, HJB verification, continuous
control approximation in `L¹`, and mean-field Nash equilibrium characterization for the clamped
and unclamped population-awareness forward-backward ODE systems.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Hamiltonian optimality and integrability**:
  `clampedAware_hamiltonianS_gap_nonneg`, `integrable_awareCostIntegrand`.
- **A priori bounds and representations**:
  `simplex_of_isClampedAwareFBODESolution`.
- **Value function and MFNE characterization**:
  `awareValueFunction_eq_of_isClampedAwareFBODESolution`,
  `mfne_of_isClampedAwareFBODESolution`,
  `mfne_of_isAwareFBODESolution_of_mem_Icc`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Theorem 3.1 (`\label{thm:awareness_full_charac}`, lines 527–556):
  `simplex_of_isClampedAwareFBODESolution`,
  `awareValueFunction_eq_of_isClampedAwareFBODESolution`,
  `mfne_of_isClampedAwareFBODESolution`,
  `mfne_of_isAwareFBODESolution_of_mem_Icc`.
- Appendix proof of Theorem 3.2 (`\label{thm:aware_bang_bang}`, lines 1104–1110):
  variation-of-constants integral representation for `u k .I` in
  `simplex_of_isClampedAwareFBODESolution`.

## Formalization Notes

- Theorem 3.1 (`\label{thm:awareness_full_charac}`, eq. (533)) writes the unclamped optimal
  socialization control `λ_t^{k,S} + β^k Z_t^k (u_t^k(S) - u_t^k(I)) / (2 c_λ^k)`, which can turn
  strictly negative outside `[0, 1]` (counterexample in `AwarenessBangBang.lean`). Clamping onto
  `[0, 1]` (`clampedOptAlpha`) restores exact `[0, 1]` Hamiltonian optimality.
- Under `IsClampedAwareFBODESolution`, `u k e t = awareValueFunction G A k Z P_I 1 t e` holds
  unconditionally, and yields an `IsAwareMFNE` whenever `optVac G k u` is càdlàg on `[0, T]`
  (in particular under the short-time bang-bang regime proved in `AwarenessBangBang.lean`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

/-! ### Private Regularity and Grönwall Helpers -/

section PrivateHelpers

private noncomputable def constEpidemicControl (T : ℝ) : EpidemicControl T :=
  EpidemicControl.ofContinuous (fun _ _ ↦ 1) (fun _ ↦ continuousOn_const)
    (fun _ _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ 0) continuousOn_const
    (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)

private lemma continuousOn_of_ac_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : AbsolutelyContinuousOnInterval f 0 T) : ContinuousOn f (Set.Icc (0 : ℝ) T) := by
  simpa only [uIcc_of_le hT] using hf.continuousOn

private lemma ac_eq_zero_of_terminal_of_ae_deriv_zero {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf_ac : AbsolutelyContinuousOnInterval f 0 T) (hfT : f T = 0)
    (hf_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T), HasDerivAt f 0 t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, f t = 0 := by
  obtain ⟨C, hC⟩ := hf_ac.const_of_ae_hasDerivAt_zero (by
    rw [uIcc_of_le hT]; exact (ae_restrict_iff' measurableSet_Icc).mp hf_deriv)
  exact fun t ht ↦ (hC t (uIcc_of_le hT ▸ ht)).trans ((hC T right_mem_uIcc).symm.trans hfT)

private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_abs_self (x - y), le_max_left y 0])
        (by linarith [abs_nonneg (x - y), le_max_right y 0])),
      sub_le_iff_le_add.mpr (max_le (by linarith [neg_le_abs (x - y), le_max_left x 0])
        (by linarith [abs_nonneg (x - y), le_max_right x 0]))⟩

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
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 0) (𝓝 |0|) := continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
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
    exact mul_le_mul h1 (abs_max_zero_sub_le x y) (abs_nonneg _) (mul_nonneg zero_le_two hM₀)
  refine hlip.comp_absolutelyContinuousOnInterval (fun t ht ↦ abs_le.mp ?_) hf
  simpa only [Real.norm_eq_abs] using (hM t ht).trans (le_max_left M 0)

private lemma ac_sq_min_zero {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (min (f t) 0) ^ 2) a b := by
  have heq : (fun t ↦ (min (f t) 0) ^ 2) = (fun t ↦ (max (-f t) 0) ^ 2) := by
    ext t; rw [min_zero_eq_neg_max_neg, neg_sq]
  rw [heq]; exact ac_sq_max_zero hf.neg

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

end PrivateHelpers

/-! ### Pointwise Hamiltonian Optimality and A Priori Simplex Bounds -/

section HamiltonianAndSimplex

/-- Pointwise `[0, 1]`-constrained Hamiltonian optimality gap in state `S`: for any admissible
`(α_S, ν) ∈ [0, 1]²`, the susceptible Hamiltonian gap relative to `(clampedOptAlpha, optVac)` is
nonnegative. -/
theorem clampedAware_hamiltonianS_gap_nonneg {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (Z : Fin K → ℝ → ℝ) (u : Fin K → EpidemicState → ℝ → ℝ) {s α_S ν : ℝ}
    (hα : α_S ∈ Set.Icc (0 : ℝ) 1) (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (G.socialCost k * (G.guideline k .S s - α_S) ^ 2 +
          G.transmissionRate k * α_S * Z k s * (u k .I s - u k .S s)) -
        (G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 +
          G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .I s - u k .S s)) +
      (G.vaccineCost k - G.vaccineEfficacy k * u k .S s) * (ν - optVac G k u s) := by
  let α_star := unclampedOptAlpha G k Z u s
  let α_hat := clampedOptAlpha G k Z u s
  have hα_quad : (G.socialCost k * (G.guideline k .S s - α_S) ^ 2 +
        G.transmissionRate k * α_S * Z k s * (u k .I s - u k .S s)) -
        (G.socialCost k * (G.guideline k .S s - α_hat) ^ 2 +
        G.transmissionRate k * α_hat * Z k s * (u k .I s - u k .S s)) =
      G.socialCost k * ((α_S - α_star) ^ 2 - (α_hat - α_star) ^ 2) := by
    have hc0 := (G.socialCost_pos k).ne'
    have hstar : α_star = G.guideline k .S s +
        G.transmissionRate k * Z k s * (u k .S s - u k .I s) / (2 * G.socialCost k) := rfl
    rw [hstar]; field_simp; ring
  have h_proj_min : (α_hat - α_star) ^ 2 ≤ (α_S - α_star) ^ 2 := by
    change ((Set.projIcc 0 1 zero_le_one α_star : ℝ) - α_star) ^ 2 ≤ (α_S - α_star) ^ 2
    rcases le_total α_star 0 with h0 | h0
    · rw [Set.projIcc_of_le_left zero_le_one h0]
      change (0 - α_star) ^ 2 ≤ (α_S - α_star) ^ 2
      rw [zero_sub, neg_sq]
      exact sq_le_sq' (by linarith [hα.1]) (by linarith [hα.1])
    · rcases le_total α_star 1 with h1 | h1
      · rw [Set.projIcc_of_mem zero_le_one ⟨h0, h1⟩]
        change (α_star - α_star) ^ 2 ≤ (α_S - α_star) ^ 2
        rw [sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
      · rw [Set.projIcc_of_right_le zero_le_one h1]
        change (1 - α_star) ^ 2 ≤ (α_S - α_star) ^ 2
        nlinarith [hα.2, h1]
  have h1 := mul_nonneg (G.socialCost_pos k).le (sub_nonneg.mpr h_proj_min)
  have h2 : 0 ≤ (G.vaccineCost k - G.vaccineEfficacy k * u k .S s) * (ν - optVac G k u s) := by
    change 0 ≤ (G.vaccineCost k - G.vaccineEfficacy k * u k .S s) *
      (ν - if G.vaccineCost k < G.vaccineEfficacy k * u k .S s then 1 else 0)
    split_ifs with hlt
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hν.2)
    · exact mul_nonneg (sub_nonneg.mpr (not_lt.mp hlt)) (sub_nonneg.mpr hν.1)
  linarith

/-- Along any clamped population-awareness FBODE solution `(u, p)`, the state flows remain in
`epidemicSimplex`, `p`, `Z`, and `compositeInfected G p` are continuous on `[0, G.horizon]` with
`0 ≤ Z k t ≤ G.maxAggregateBound` and `0 ≤ compositeInfected G p t ≤ 1`, the recovered value
function vanishes identically (`u k .R t = 0`), and the infected value function satisfies the
variation-of-constants integral identity
`u k .I t = ∫ s in t..G.horizon, exp (-γ^k (s - t)) * (c_I^k + c_p^{k, I} * P_s(I))`. -/
theorem simplex_of_isClampedAwareFBODESolution {K : ℕ} {G : MultiPopSIR K}
    {A : AwarenessCoeffs K} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t ∈ epidemicSimplex) ∧
    (∀ k, ContinuousOn (p k) (Set.Icc (0 : ℝ) G.horizon)) ∧
    (∀ k, ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon)) ∧
    (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k t ∧ Z k t ≤ G.maxAggregateBound) ∧
    ContinuousOn (compositeInfected G p) (Set.Icc (0 : ℝ) G.horizon) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      0 ≤ compositeInfected G p t ∧ compositeInfected G p t ≤ 1) ∧
    (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .R t = 0) ∧
    (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      u k .I t = ∫ s in t..G.horizon,
        Real.exp (-G.recoveryRate k * (s - t)) *
          (G.infectionCost k + A.infectedWeight k * compositeInfected G p s)) := by
  obtain ⟨hu_ac, hp_ac, huT, hp0, hp_ode, hu_ode⟩ := hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  have hp_cont : ∀ k, ContinuousOn (p k) (Set.Icc (0 : ℝ) G.horizon) :=
    fun k ↦ by simpa only [uIcc_of_le hT] using (hp_ac k).continuousOn
  have hZ_cont : ∀ k, ContinuousOn (Z k) (Set.Icc (0 : ℝ) G.horizon) := fun k ↦
    continuousOn_finsetSum _ fun l _ ↦
      ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul
        ((PiLp.continuous_apply 2 (fun _ : EpidemicState ↦ ℝ) .I).comp_continuousOn
          (hp_cont l))).mul continuousOn_const
  have hp_coord_ac (k : Fin K) (e : EpidemicState) :=
    (EuclideanSpace.proj (𝕜 := ℝ) e).lipschitzWith.comp_absolutelyContinuousOnInterval (hp_ac k)
  have hS_nn : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .S := by
    intro k
    obtain ⟨MZ, hMZ⟩ := isCompact_Icc.exists_bound_of_continuousOn (hZ_cont k)
    let C : ℝ := 2 * (G.transmissionRate k * max MZ 0 + G.vaccineEfficacy k)
    have hE_d : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt (fun s ↦ (min (p k s .S) 0) ^ 2) (2 * min (p k t .S) 0 *
          (-(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * p k t .S) -
            G.vaccineEfficacy k * optVac G k u t * p k t .S)) t ∧
        2 * min (p k t .S) 0 *
          (-(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * p k t .S) -
            G.vaccineEfficacy k * optVac G k u t * p k t .S) ≤ C * (min (p k t .S) 0) ^ 2 := by
      filter_upwards [hp_ode k, ae_restrict_mem measurableSet_Icc] with t hdt ht
      refine ⟨hasDerivAt_comp_sq_min_zero hdt.1, ?_⟩
      rcases le_total (p k t .S) 0 with hpt | hpt
      · rw [min_eq_left hpt]
        have hα := clampedOptAlpha_mem_Icc G k Z u t
        have h1 : |clampedOptAlpha G k Z u t * Z k t| ≤ max MZ 0 := by
          rw [abs_mul, abs_of_nonneg hα.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans
            ((hMZ t ht).trans (le_max_left MZ 0))
        have h2 : -(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t) ≤
            G.transmissionRate k * max MZ 0 := by
          calc -(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t)
            _ ≤ |G.transmissionRate k * (clampedOptAlpha G k Z u t * Z k t)| := by
                rw [mul_assoc]; exact neg_le_abs _
            _ ≤ G.transmissionRate k * max MZ 0 := by
                rw [abs_mul, abs_of_pos (G.transmissionRate_pos k)]
                exact mul_le_mul_of_nonneg_left h1 (G.transmissionRate_pos k).le
        have hrate : -(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t +
            G.vaccineEfficacy k * optVac G k u t) ≤
            G.transmissionRate k * max MZ 0 + G.vaccineEfficacy k := by
          linarith [mul_nonneg (G.vaccineEfficacy_pos k).le (optVac_mem_Icc G k u t).1,
            (G.vaccineEfficacy_pos k).le]
        rw [show 2 * p k t .S * (-(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t *
              p k t .S) - G.vaccineEfficacy k * optVac G k u t * p k t .S) =
            2 * (-(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t +
              G.vaccineEfficacy k * optVac G k u t)) * (p k t .S) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg _)
      · rw [min_eq_right hpt]; simp
    have h0 : (min (p k 0 .S) 0) ^ 2 = 0 := by
      rw [hp0 k, min_eq_right ((G.initDist_mem_simplex k).1 .S), zero_pow two_ne_zero]
    exact fun t ht ↦ min_eq_right_iff.mp (sq_eq_zero_iff.mp (eq_zero_on_Icc_of_ae_deriv_le_mul hT
      (ac_sq_min_zero (hp_coord_ac k .S)) h0 (fun _ _ ↦ sq_nonneg _) hE_d t ht))
  have hI_nn : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .I := by
    choose MS hMS using fun k ↦ isCompact_Icc.exists_bound_of_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) EpidemicState.S).continuous.comp_continuousOn (hp_cont k))
    have hMS_nn (k : Fin K) : 0 ≤ MS k := (abs_nonneg _).trans (hMS k 0 (Set.left_mem_Icc.mpr hT))
    let E (t : ℝ) : ℝ := ∑ k : Fin K, (min (p k t .I) 0) ^ 2
    let M₀ : ℝ := ∑ k : Fin K, ∑ l : Fin K, G.transmissionRate k * MS k * G.groupMass l
    have hE_d : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon), HasDerivAt E
        (∑ k : Fin K, 2 * min (p k t .I) 0 * (G.transmissionRate k *
          clampedOptAlpha G k Z u t * Z k t * p k t .S - G.recoveryRate k * p k t .I)) t ∧
        (∑ k : Fin K, 2 * min (p k t .I) 0 * (G.transmissionRate k *
          clampedOptAlpha G k Z u t * Z k t * p k t .S - G.recoveryRate k * p k t .I)) ≤
        (2 * M₀) * E t := by
      filter_upwards [ae_all_iff.mpr hp_ode, ae_restrict_mem measurableSet_Icc] with t hdt ht
      refine ⟨HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_comp_sq_min_zero (hdt k).2.1, ?_⟩
      let y (l : Fin K) : ℝ := -min (p l t .I) 0
      have hy_nn (l : Fin K) : 0 ≤ y l := neg_nonneg.mpr (min_le_right _ _)
      have hZ_lower (k : Fin K) : -Z k t ≤ ∑ l : Fin K, G.groupMass l * y l := by
        have hsum : ∑ l : Fin K, -(G.groupMass l * y l) ≤
            ∑ l : Fin K, G.connectivity k l * G.guideline l .I t * p l t .I * G.groupMass l := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          have hc1 := G.connectivity_mem_Icc k l; have hg1 := G.guideline_mem_Ioc l .I t ht
          have hcoef : G.connectivity k l * G.guideline l .I t ≤ 1 := by
            nlinarith [hc1.1, hc1.2, hg1.1, hg1.2]
          rcases le_total (p l t .I) 0 with hpl | hpl
          · rw [show y l = -p l t .I by dsimp only [y]; rw [min_eq_left hpl]]
            nlinarith [mul_nonneg (G.groupMass_pos l).le (neg_nonneg.mpr hpl)]
          · rw [show y l = 0 by dsimp only [y]; rw [min_eq_right hpl, neg_zero]]
            nlinarith [mul_nonneg (mul_nonneg hc1.1 hg1.1.le)
              (mul_nonneg hpl (G.groupMass_pos l).le)]
        change -Z k t ≤ ∑ l : Fin K, G.groupMass l * y l
        rw [← neg_le, ← Finset.sum_neg_distrib]; exact hsum
      have hterm_le (k : Fin K) : 2 * min (p k t .I) 0 *
          (G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * p k t .S -
            G.recoveryRate k * p k t .I) ≤
          2 * y k * (G.transmissionRate k * MS k) * ∑ l : Fin K, G.groupMass l * y l := by
        have hα := clampedOptAlpha_mem_Icc G k Z u t
        have hsum_nn : 0 ≤ ∑ l : Fin K, G.groupMass l * y l :=
          Finset.sum_nonneg fun l _ ↦ mul_nonneg (G.groupMass_pos l).le (hy_nn l)
        have hαZ : clampedOptAlpha G k Z u t * (-Z k t) ≤ ∑ l : Fin K, G.groupMass l * y l := by
          rcases le_total 0 (-Z k t) with hneg | hneg
          · exact (mul_le_of_le_one_left hneg hα.2).trans (hZ_lower k)
          · exact (mul_nonpos_of_nonneg_of_nonpos hα.1 hneg).trans hsum_nn
        have h1 : 2 * min (p k t .I) 0 * (G.transmissionRate k * clampedOptAlpha G k Z u t *
            Z k t * p k t .S) ≤
            2 * y k * (G.transmissionRate k * MS k) * ∑ l : Fin K, G.groupMass l * y l := by
          rw [show 2 * min (p k t .I) 0 * (G.transmissionRate k * clampedOptAlpha G k Z u t *
              Z k t * p k t .S) = (2 * y k * (G.transmissionRate k * p k t .S)) *
              (clampedOptAlpha G k Z u t * (-Z k t)) by dsimp only [y]; ring]
          have hf_nn := mul_nonneg (mul_nonneg zero_le_two (hy_nn k))
            (mul_nonneg (G.transmissionRate_pos k).le (hS_nn k t ht))
          refine (mul_le_mul_of_nonneg_left hαZ hf_nn).trans (mul_le_mul_of_nonneg_right ?_ hsum_nn)
          have hSk : p k t .S ≤ MS k := (le_abs_self _).trans (hMS k t ht)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSk (G.transmissionRate_pos k).le)
            (mul_nonneg zero_le_two (hy_nn k))
        have hrec := mul_nonneg (mul_nonneg zero_le_two (G.recoveryRate_pos k).le)
          (sq_nonneg (min (p k t .I) 0))
        have hrec_eq : 2 * min (p k t .I) 0 * (G.transmissionRate k * clampedOptAlpha G k Z u t *
            Z k t * p k t .S - G.recoveryRate k * p k t .I) =
            2 * min (p k t .I) 0 * (G.transmissionRate k * clampedOptAlpha G k Z u t *
              Z k t * p k t .S) - 2 * G.recoveryRate k * (min (p k t .I) 0) ^ 2 := by
          rcases le_total (p k t .I) 0 with hpt | hpt
          · rw [min_eq_left hpt]; ring
          · rw [min_eq_right hpt]; ring
        linarith
      have hquad : ∑ k : Fin K, 2 * y k * (G.transmissionRate k * MS k) *
          ∑ l : Fin K, G.groupMass l * y l ≤ (2 * M₀) * E t := by
        calc _ = ∑ k : Fin K, ∑ l : Fin K,
              (G.transmissionRate k * MS k * G.groupMass l) * (2 * y k * y l) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ ≤ ∑ k : Fin K, ∑ l : Fin K,
              (G.transmissionRate k * MS k * G.groupMass l) * (E t + E t) := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
            have hc := mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le (hMS_nn k))
              (G.groupMass_pos l).le
            have hk_le : y k ^ 2 ≤ E t := (Finset.single_le_sum (fun j _ ↦ sq_nonneg _)
              (Finset.mem_univ k)).trans_eq' (by dsimp only [y]; ring)
            have hl_le : y l ^ 2 ≤ E t := (Finset.single_le_sum (fun j _ ↦ sq_nonneg _)
              (Finset.mem_univ l)).trans_eq' (by dsimp only [y]; ring)
            exact mul_le_mul_of_nonneg_left
              ((show 2 * y k * y l ≤ y k ^ 2 + y l ^ 2 by nlinarith [sq_nonneg (y k - y l)]).trans
                (add_le_add hk_le hl_le)) hc
          _ = (2 * M₀) * E t := by
            have hm : ∑ k : Fin K, ∑ l : Fin K,
                (G.transmissionRate k * MS k * G.groupMass l) * (E t + E t) =
                M₀ * (E t + E t) := by
              dsimp only [M₀]; rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ ↦ by
                rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
            rw [hm]; ring
      exact (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans hquad
    have hE0 : E 0 = 0 := Finset.sum_eq_zero fun k _ ↦ by
      rw [hp0 k, min_eq_right ((G.initDist_mem_simplex k).1 .I), zero_pow two_ne_zero]
    intro k t ht
    have hz := eq_zero_on_Icc_of_ae_deriv_le_mul hT
      (ac_finsetSum Finset.univ fun k _ ↦ ac_sq_min_zero (hp_coord_ac k .I)) hE0
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_d t ht
    exact min_eq_right_iff.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hz k (Finset.mem_univ k)))
  have hR_nn : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .R := fun k t ht ↦ by
    have hsub : uIcc 0 t ⊆ uIcc 0 G.horizon := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ ht)
    have hsub_ioc : uIoc 0 t ⊆ uIoc 0 G.horizon := by
      rw [uIoc_of_le ht.1, uIoc_of_le hT]; exact Set.Ioc_subset_Ioc_right ht.2
    have h_u : ∀ᵐ s, s ∈ uIoc 0 t → HasDerivAt (fun r ↦ p k r .R)
        (G.recoveryRate k * p k s .I + G.vaccineEfficacy k * optVac G k u s * p k s .S) s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hp_ode k)] with s hs hmem
      have hm := hsub_ioc hmem; rw [uIoc_of_le hT] at hm; exact (hs (Ioc_subset_Icc_self hm)).2.2
    have hftc := ((hp_coord_ac k .R).mono hsub).integral_eq_sub_of_ae_hasDerivAt h_u
    change ∫ s in (0 : ℝ)..t, _ = p k t .R - p k 0 .R at hftc
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
        (G.recoveryRate k * p k s .I + G.vaccineEfficacy k * optVac G k u s * p k s .S) :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        have hsT : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
        add_nonneg (mul_nonneg (G.recoveryRate_pos k).le (hI_nn k s hsT))
          (mul_nonneg (mul_nonneg (G.vaccineEfficacy_pos k).le (optVac_mem_Icc G k u s).1)
            (hS_nn k s hsT))
    have hp0R : 0 ≤ p k 0 .R := hp0 k ▸ (G.initDist_mem_simplex k).1 .R
    linarith
  have hsum_one : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∑ e : EpidemicState, p k t e = 1 := by
    intro k
    let S_fun : ℝ → ℝ := fun t ↦ ∑ e : EpidemicState, p k t e
    have hS_ac : AbsolutelyContinuousOnInterval S_fun 0 G.horizon :=
      (((hp_coord_ac k .S).add (hp_coord_ac k .I)).add (hp_coord_ac k .R)).congr fun t _ ↦ by
        simp only [S_fun, sum_epidemicState]; rfl
    obtain ⟨C, hC⟩ := hS_ac.const_of_ae_hasDerivAt_zero (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hp_ode k)] with t hdt ht
      have ht' := hdt (uIcc_of_le hT ▸ ht)
      exact ((ht'.1.add ht'.2.1).add ht'.2.2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp only [S_fun, sum_epidemicState]; rfl)
        |>.congr_deriv (by ring))
    intro t ht
    have h0 : S_fun 0 = 1 := by dsimp only [S_fun]; rw [hp0 k]; exact (G.initDist_mem_simplex k).2
    exact (hC t (uIcc_of_le hT ▸ ht)).trans ((hC 0 left_mem_uIcc).symm.trans h0)
  have hp_simplex : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t ∈ epidemicSimplex := fun k t ht ↦
    ⟨fun e ↦ by cases e <;> [exact hS_nn k t ht; exact hI_nn k t ht; exact hR_nn k t ht],
      hsum_one k t ht⟩
  have hZ_bd : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k t ∧ Z k t ≤ G.maxAggregateBound :=
    fun k t ht ↦
      ⟨meanFieldAggregate_nonneg G (fun l ↦ (G.guideline_mem_Ioc l .I t ht).1.le)
          (fun l ↦ (hp_simplex l t ht).1 .I) k,
        meanFieldAggregate_le_maxAggregateBound G
          (fun l ↦ ⟨(G.guideline_mem_Ioc l .I t ht).1.le, (G.guideline_mem_Ioc l .I t ht).2⟩)
          (fun l ↦ ⟨(hp_simplex l t ht).1 .I,
            ODE.coord_le_of_mem_massSimplex (hp_simplex l t ht) .I⟩) k⟩
  have huR0 : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .R t = 0 := fun k t ht ↦
    ac_eq_zero_of_terminal_of_ae_deriv_zero hT (hu_ac k .R) (huT k .R)
      (by filter_upwards [hu_ode k] with s hs; exact hs.2.2) t ht
  have huI_int : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      u k .I t = ∫ s in t..G.horizon,
        Real.exp (-G.recoveryRate k * (s - t)) *
          (G.infectionCost k + A.infectedWeight k * compositeInfected G p s) := by
    intro k t ht
    set γ := G.recoveryRate k
    let φ : ℝ → ℝ := fun s ↦ u k .I s * Real.exp (-γ * s)
    have hφ_ac : AbsolutelyContinuousOnInterval φ 0 G.horizon :=
      (hu_ac k .I).mul
        (((contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval)
    have hsub : uIcc t G.horizon ⊆ uIcc 0 G.horizon :=
      uIcc_subset_uIcc (uIcc_of_le hT ▸ ht) right_mem_uIcc
    have hφ_d : ∀ᵐ s, s ∈ uIoc t G.horizon → HasDerivAt φ
        (-(Real.exp (-γ * s) *
          (G.infectionCost k + A.infectedWeight k * compositeInfected G p s))) s := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_ode k)] with s hs hmem
      have hsIcc : s ∈ Set.Icc (0 : ℝ) G.horizon :=
        Set.Icc_subset_Icc_left ht.1 (Ioc_subset_Icc_self (uIoc_of_le ht.2 ▸ hmem))
      have hd_uI : HasDerivAt (u k .I)
          (γ * u k .I s - G.infectionCost k - A.infectedWeight k * compositeInfected G p s) s := by
        have h1 := (hs hsIcc).2.1; rwa [huR0 k s hsIcc, sub_zero] at h1
      have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (-γ * r)) (-γ * Real.exp (-γ * s)) s := by
        simpa only [mul_comm (Real.exp (-γ * s)) (-γ)] using
          ((hasDerivAt_id' s).const_mul (-γ) |>.congr_deriv (mul_one _)).exp
      exact (hd_uI.mul hd_exp).congr_deriv (by ring)
    have hftc := (hφ_ac.mono hsub).integral_eq_sub_of_ae_hasDerivAt hφ_d
    rw [intervalIntegral.integral_neg] at hftc
    have hφT : φ G.horizon = 0 := by simp [φ, huT k .I]
    rw [hφT, zero_sub] at hftc
    have hmul_eq : u k .I t * Real.exp (-γ * t) = ∫ s in t..G.horizon,
        Real.exp (-γ * s) * (G.infectionCost k + A.infectedWeight k * compositeInfected G p s) := by
      dsimp only [φ] at hftc; linarith
    calc u k .I t
      _ = Real.exp (γ * t) * (u k .I t * Real.exp (-γ * t)) := by
          rw [show Real.exp (γ * t) * (u k .I t * Real.exp (-γ * t)) =
              u k .I t * (Real.exp (γ * t) * Real.exp (-γ * t)) by ring,
            ← Real.exp_add, show γ * t + -γ * t = 0 by ring, Real.exp_zero, mul_one]
      _ = Real.exp (γ * t) * ∫ s in t..G.horizon,
            Real.exp (-γ * s) *
              (G.infectionCost k + A.infectedWeight k * compositeInfected G p s) := by rw [hmul_eq]
      _ = ∫ s in t..G.horizon, Real.exp (γ * t) *
            (Real.exp (-γ * s) *
              (G.infectionCost k + A.infectedWeight k * compositeInfected G p s)) :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ s in t..G.horizon, Real.exp (-γ * (s - t)) *
            (G.infectionCost k + A.infectedWeight k * compositeInfected G p s) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          rw [← mul_assoc, ← Real.exp_add, show γ * t + -γ * s = -γ * (s - t) by ring]
  exact ⟨hp_simplex, hp_cont, hZ_cont, hZ_bd, continuousOn_compositeInfected G hp_cont,
    fun t ht ↦ ⟨compositeInfected_nonneg G (fun l ↦ hp_simplex l t ht),
      compositeInfected_le_one G (fun l ↦ hp_simplex l t ht)⟩, huR0, huI_int⟩

end HamiltonianAndSimplex

/-! ### Measurable Control Synthesis, Flow Consistency, and HJB Verification -/

section VerificationAndStability

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def entryMatCLM (e₀ e : EpidemicState) : Matrix EpidemicState EpidemicState ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M e₀ e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply e₀ e }

private lemma measurableControl_of_isClampedAware {K : ℕ} {G : MultiPopSIR K}
    {A : AwarenessCoeffs K} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    ∃ u_m : Fin K → MeasurableControl G.horizon,
      (∀ k t, (u_m k).social .S t = clampedOptAlpha G k Z u t ∧
        (u_m k).social .I t = G.guideline k .I t ∧
        (u_m k).social .R t = G.guideline k .R t ∧
        (u_m k).vaccine t = optVac G k u t) ∧
      (∀ k, ContinuousOn ((u_m k).social .S) (Set.Icc (0 : ℝ) G.horizon)) := by
  obtain ⟨-, _, hZ_cont, -, -, -, -, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  obtain ⟨hu_ac, -, -, -, -, -⟩ := hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  have hα_cont :
      ∀ k, ContinuousOn (clampedOptAlpha G k Z u) (Set.Icc (0 : ℝ) G.horizon) := fun k ↦ by
    have h_unc : ContinuousOn (unclampedOptAlpha G k Z u) (Set.Icc (0 : ℝ) G.horizon) := by
      have huS := continuousOn_of_ac_zero hT (hu_ac k .S)
      have huI := continuousOn_of_ac_zero hT (hu_ac k .I)
      have heq : unclampedOptAlpha G k Z u = fun t ↦ G.guideline k .S t +
          G.transmissionRate k * Z k t * (u k .S t - u k .I t) / (2 * G.socialCost k) := rfl
      rw [heq]; exact (G.guideline_continuousOn k .S).add
        (((continuousOn_const.mul (hZ_cont k)).mul (huS.sub huI)).div_const _)
    have hcl : clampedOptAlpha G k Z u =
        fun t ↦ (Set.projIcc 0 1 zero_le_one (unclampedOptAlpha G k Z u t) : ℝ) := rfl
    rw [hcl]
    exact (continuous_subtype_val.comp
      (continuous_projIcc (a := (0 : ℝ)) (b := 1))).comp_continuousOn h_unc
  have hν_meas : ∀ k, AEStronglyMeasurable (optVac G k u)
      (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) := fun k ↦ by
    have huS_m : AEStronglyMeasurable (u k .S) (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) :=
      (continuousOn_of_ac_zero hT (hu_ac k .S)).aestronglyMeasurable measurableSet_Icc
    let g : ℝ → ℝ := fun t ↦
      if G.vaccineCost k < G.vaccineEfficacy k * huS_m.mk (u k .S) t then 1 else 0
    have hg_m : Measurable g := Measurable.ite
      (measurableSet_lt measurable_const
        (measurable_const.mul huS_m.stronglyMeasurable_mk.measurable))
      measurable_const measurable_const
    refine hg_m.aestronglyMeasurable.congr ?_
    filter_upwards [huS_m.ae_eq_mk] with t ht
    change (if G.vaccineCost k < G.vaccineEfficacy k * huS_m.mk (u k .S) t then 1 else 0) =
      if G.vaccineCost k < G.vaccineEfficacy k * u k .S t then 1 else 0
    rw [← ht]
  refine ⟨fun k ↦
    { social := fun e t ↦ match e with
        | .S => clampedOptAlpha G k Z u t
        | .I => G.guideline k .I t
        | .R => G.guideline k .R t
      social_measurable := fun e ↦ by
        cases e
        · exact (hα_cont k).aestronglyMeasurable measurableSet_Icc
        · exact (G.guideline_continuousOn k .I).aestronglyMeasurable measurableSet_Icc
        · exact (G.guideline_continuousOn k .R).aestronglyMeasurable measurableSet_Icc
      social_mem_Icc := fun e t ht ↦ by
        cases e
        · exact clampedOptAlpha_mem_Icc G k Z u t
        · exact ⟨(G.guideline_mem_Ioc k .I t ht).1.le, (G.guideline_mem_Ioc k .I t ht).2⟩
        · exact ⟨(G.guideline_mem_Ioc k .R t ht).1.le, (G.guideline_mem_Ioc k .R t ht).2⟩
      vaccine := optVac G k u
      vaccine_measurable := hν_meas k
      vaccine_mem_Icc := fun t _ ↦ optVac_mem_Icc G k u t },
    fun k t ↦ ⟨rfl, rfl, rfl, rfl⟩, hα_cont⟩

private lemma stateFlow_eq_of_isClampedAware {K : ℕ} {G : MultiPopSIR K}
    {A : AwarenessCoeffs K} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) {u_m : Fin K → MeasurableControl G.horizon}
    (hu_m : ∀ k t, (u_m k).social .S t =
        clampedOptAlpha G k (fun j s ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p s j) u t ∧
      (u_m k).social .I t = G.guideline k .I t ∧
      (u_m k).social .R t = G.guideline k .R t ∧ (u_m k).vaccine t = optVac G k u t) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      p k t = controlledStateFlow G k
        (fun s ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p s k)
        (u_m k) (G.initDist k) t := by
  obtain ⟨-, _, hZ_cont, hZ_bd, -, -, -, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  obtain ⟨-, hp_ac, -, hp0, hp_ode, -⟩ := hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  intro k t ht
  have hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon) := (hZ_cont k).integrableOn_Icc
  have ha := isLocallyIntegrableGenerator_agentGenerator G k hZ_int (u_m k)
  have ha_ae := agentGenerator_ae_eq G k hZ_int.aestronglyMeasurable
    (fun s hs ↦ (hZ_bd k s hs).1) (u_m k)
  have hp_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
      HasDerivAt (p k) (WithLp.toLp 2 fun i ↦
        ∑ j, p k s j * agentGenerator G k (Z k) (u_m k) s j i) s := by
    filter_upwards [hp_ode k, ha_ae] with s hps ha_s
    have hcomb : HasDerivAt (fun r (e : EpidemicState) ↦ p k r e)
        (fun e : EpidemicState ↦ match e with
          | .S => -(G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * p k s .S) -
              G.vaccineEfficacy k * optVac G k u s * p k s .S
          | .I => G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * p k s .S -
              G.recoveryRate k * p k s .I
          | .R => G.recoveryRate k * p k s .I +
              G.vaccineEfficacy k * optVac G k u s * p k s .S) s := by
      rw [hasDerivAt_pi]; intro e; cases e <;> [exact hps.1; exact hps.2.1; exact hps.2.2]
    refine ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : EpidemicState ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s hcomb).congr_deriv ?_
    ext e
    change (match e with
      | .S => -(G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * p k s .S) -
          G.vaccineEfficacy k * optVac G k u s * p k s .S
      | .I => G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * p k s .S -
          G.recoveryRate k * p k s .I
      | .R => G.recoveryRate k * p k s .I + G.vaccineEfficacy k * optVac G k u s * p k s .S) =
      ∑ j : EpidemicState, p k s j * agentGenerator G k (Z k) (u_m k) s j e
    rw [sum_epidemicState, ha_s, (hu_m k s).1, (hu_m k s).2.2.2]
    cases e <;> simp only [epidemicMatrix_SS, epidemicMatrix_IS, epidemicMatrix_RS,
      epidemicMatrix_SI, epidemicMatrix_II, epidemicMatrix_RI,
      epidemicMatrix_SR, epidemicMatrix_IR, epidemicMatrix_RR] <;> ring
  exact Matrix.eqOn_markovFlow_of_ac ha hT (hp_ac k) (hp0 k) hp_deriv ht

private lemma optVac_continuousWithinAt_horizon {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {u : Fin K → EpidemicState → ℝ → ℝ}
    (hu_cont : ContinuousOn (u k .S) (Set.Icc (0 : ℝ) G.horizon)) (huT : u k .S G.horizon = 0) :
    ContinuousWithinAt (optVac G k u) (Set.Icc (0 : ℝ) G.horizon) G.horizon := by
  have hlt : G.vaccineEfficacy k * u k .S G.horizon < G.vaccineCost k := by
    rw [huT, mul_zero]; exact G.vaccineCost_pos k
  have hmul : ContinuousWithinAt (fun t ↦ G.vaccineEfficacy k * u k .S t)
      (Set.Icc (0 : ℝ) G.horizon) G.horizon :=
    continuousWithinAt_const.mul (hu_cont G.horizon (Set.right_mem_Icc.mpr G.horizon_pos.le))
  rw [ContinuousWithinAt, show optVac G k u G.horizon = 0 from ite_eq_right (not_lt.mpr hlt.le)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hmul.eventually (Iio_mem_nhds hlt)] with t ht
  exact (ite_eq_right (not_lt.mpr ht.le)).symm

/-- Integrability of the population-awareness expected running-cost integrand on `[t₀, G.horizon]`
for any integrable mean-field aggregate `Z k`, integrable composite infected path `P_I`, measurable
control `v`, and awareness intensity `θ`. -/
theorem integrable_awareCostIntegrand {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) {Z : Fin K → ℝ → ℝ} (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    {P_I : ℝ → ℝ} (hP_int : IntegrableOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (v : MeasurableControl G.horizon) (θ : ℝ) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon)
    (e₀ : EpidemicState) :
    IntegrableOn (fun s ↦ ∑ e : EpidemicState,
        Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ s e₀ e *
          awareRunningCost G A k P_I θ s e (v.social e s) (v.vaccine s))
      (Set.Icc t₀ G.horizon) := by
  have ha := isLocallyIntegrableGenerator_agentGenerator G k hZ_int v
  have hP_cont : ∀ e, ContinuousOn (fun s ↦
      Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ s e₀ e) (Set.Icc t₀ G.horizon) :=
    fun e ↦ (entryMatCLM e₀ e).continuous.comp_continuousOn
      (Matrix.continuousOn_markovEvolution ha ht₀.1 ht₀.2)
  have hsub : Set.Icc t₀ G.horizon ⊆ Set.Icc (0 : ℝ) G.horizon := Set.Icc_subset_Icc_left ht₀.1
  refine integrable_finsetSum _ fun e _ ↦ ?_
  have hrun_meas : AEStronglyMeasurable
      (fun s ↦ awareRunningCost G A k P_I θ s e (v.social e s) (v.vaccine s))
      (volume.restrict (Set.Icc t₀ G.horizon)) := by
    have hs_meas := (v.social_measurable e).mono_set hsub
    have hv_meas := v.vaccine_measurable.mono_set hsub
    have hP_meas := hP_int.aestronglyMeasurable.mono_set hsub
    have hg_meas := ((G.guideline_continuousOn k e).aestronglyMeasurable (μ := volume)
      measurableSet_Icc).mono_set hsub
    cases e
    · simp only [awareRunningCost_S]
      exact (((hg_meas.sub hs_meas).pow 2).const_mul _ |>.add (hv_meas.const_mul _)).add
        (hP_meas.const_mul _)
    · simp only [awareRunningCost_I]
      exact (((hg_meas.sub hs_meas).pow 2).add aestronglyMeasurable_const).add
        (hP_meas.const_mul _)
    · simp only [awareRunningCost_R]
      exact (hg_meas.sub hs_meas).pow 2
  have hdom : IntegrableOn (fun s ↦ G.runningCostBound +
      |θ| * max (A.susceptibleWeight k) (A.infectedWeight k) * |P_I s|)
      (Set.Icc t₀ G.horizon) :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
      ((hP_int.mono_set hsub).norm.const_mul _)
  refine hdom.mono' (((hP_cont e).aestronglyMeasurable measurableSet_Icc).mul hrun_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht₀.1 hs.1
  have hP01 : Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ s e₀ e ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hstoc.nonneg e₀ e, (hstoc.row_sum e₀) ▸
      Finset.single_le_sum (fun j _ ↦ hstoc.nonneg e₀ j) (Finset.mem_univ e)⟩
  have hs0T : s ∈ Set.Icc (0 : ℝ) G.horizon := hsub hs
  have haw_bd : |awareRunningCost G A k P_I θ s e (v.social e s) (v.vaccine s)| ≤
      G.runningCostBound + |θ| * max (A.susceptibleWeight k) (A.infectedWeight k) * |P_I s| := by
    rw [awareRunningCost_def]
    refine (abs_add_le _ _).trans (add_le_add (runningCost_bound G k hs0T e
      (v.social_mem_Icc e s hs0T) (v.vaccine_mem_Icc s hs0T)) ?_)
    have hmax_nn : 0 ≤ max (A.susceptibleWeight k) (A.infectedWeight k) :=
      le_max_of_le_left (A.susceptibleWeight_pos k).le
    cases e
    · rw [abs_mul, abs_mul, abs_of_pos (A.susceptibleWeight_pos k)]; gcongr; exact le_max_left _ _
    · rw [abs_mul, abs_mul, abs_of_pos (A.infectedWeight_pos k)]; gcongr; exact le_max_right _ _
    · rw [abs_zero]; exact mul_nonneg (mul_nonneg (abs_nonneg _) hmax_nn) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP01.1]
  exact (mul_le_mul hP01.2 haw_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private lemma verification_of_isClampedAware {K : ℕ} {G : MultiPopSIR K}
    {A : AwarenessCoeffs K} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    let P_I : ℝ → ℝ := compositeInfected G p
    (∀ k, ∀ t₀ ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e₀ : EpidemicState,
      ∀ v : MeasurableControl G.horizon, u k e₀ t₀ ≤ awareCostFrom G A k Z P_I v 1 t₀ e₀) ∧
    (∀ k, ∀ t₀ ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e₀ : EpidemicState,
      ∀ u_m : MeasurableControl G.horizon,
        (∀ s, u_m.social .S s = clampedOptAlpha G k Z u s ∧ u_m.social .I s = G.guideline k .I s ∧
          u_m.social .R s = G.guideline k .R s ∧ u_m.vaccine s = optVac G k u s) →
        awareCostFrom G A k Z P_I u_m 1 t₀ e₀ = u k e₀ t₀) := by
  obtain ⟨-, -, hZ_cont, hZ_bd, hP_cont, -, huR0, -⟩ := simplex_of_isClampedAwareFBODESolution hsol
  obtain ⟨hu_ac, -, huT, -, -, hu_ode⟩ := hsol
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let P_I : ℝ → ℝ := compositeInfected G p
  have hT := G.horizon_pos.le
  let gap (k : Fin K) (v : MeasurableControl G.horizon) (s : ℝ) (e' : EpidemicState) : ℝ :=
    match e' with
    | .S => (G.socialCost k * (G.guideline k .S s - v.social .S s) ^ 2 +
          G.transmissionRate k * v.social .S s * Z k s * (u k .I s - u k .S s)) -
          (G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 +
          G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .I s - u k .S s)) +
        (G.vaccineCost k - G.vaccineEfficacy k * u k .S s) * (v.vaccine s - optVac G k u s)
    | .I => (G.guideline k .I s - v.social .I s) ^ 2
    | .R => (G.guideline k .R s - v.social .R s) ^ 2
  have h_identity : ∀ (k : Fin K) (t₀ : ℝ), t₀ ∈ Set.Icc (0 : ℝ) G.horizon →
      ∀ (e₀ : EpidemicState) (v : MeasurableControl G.horizon),
      awareCostFrom G A k Z P_I v 1 t₀ e₀ - u k e₀ t₀ =
        ∫ s in t₀..G.horizon, ∑ e' : EpidemicState,
          Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ s e₀ e' * gap k v s e' := by
    intro k t₀ ht₀ e₀ v
    have hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon) := (hZ_cont k).integrableOn_Icc
    have hP_int : IntegrableOn P_I (Set.Icc (0 : ℝ) G.horizon) := hP_cont.integrableOn_Icc
    have ha := isLocallyIntegrableGenerator_agentGenerator G k hZ_int v
    let P := Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀
    let Φ : ℝ → ℝ := fun s ↦ ∑ e : EpidemicState, P s e₀ e * u k e s
    have hP_ac := Matrix.absolutelyContinuousOnInterval_markovEvolution ha ht₀.1 ht₀.2
    have hP_entry_ac (e : EpidemicState) :
        AbsolutelyContinuousOnInterval (fun s ↦ P s e₀ e) t₀ G.horizon :=
      (entryMatCLM e₀ e).lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac
    have hsub_uIcc : uIcc t₀ G.horizon ⊆ uIcc 0 G.horizon := by
      rw [uIcc_of_le ht₀.2, uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht₀.1
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ t₀ G.horizon :=
      (((hP_entry_ac .S).mul ((hu_ac k .S).mono hsub_uIcc)).add
        ((hP_entry_ac .I).mul ((hu_ac k .I).mono hsub_uIcc))).add
        ((hP_entry_ac .R).mul ((hu_ac k .R).mono hsub_uIcc)) |>.congr fun s _ ↦ by
        simp only [Φ, sum_epidemicState]; rfl
    have hΦ_t0 : Φ t₀ = u k e₀ t₀ := by
      simp only [Φ, P, Matrix.markovEvolution_self]; cases e₀ <;> simp [sum_epidemicState]
    have hΦ_T : Φ G.horizon = 0 := by simp only [Φ, huT k, mul_zero, Finset.sum_const_zero]
    let Φ' : ℝ → ℝ := fun s ↦
      ∑ e : EpidemicState, ((P s * agentGenerator G k (Z k) v s) e₀ e * u k e s) +
      P s e₀ .S * (G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s *
          (u k .S s - u k .I s) +
        G.vaccineEfficacy k * optVac G k u s * (u k .S s - u k .R s) -
        G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
        G.vaccineCost k * optVac G k u s - A.susceptibleWeight k * P_I s) +
      P s e₀ .I * (G.recoveryRate k * (u k .I s - u k .R s) - G.infectionCost k -
        A.infectedWeight k * P_I s)
    have hΦ_deriv : ∀ᵐ s, s ∈ uIoc t₀ G.horizon → HasDerivAt Φ (Φ' s) s := by
      have h1 := (ae_restrict_iff' measurableSet_Icc).mp
        (Matrix.ae_hasDerivAt_markovEvolution ha ht₀.1 ht₀.2)
      have h2 := (ae_restrict_iff' measurableSet_Icc).mp (hu_ode k)
      filter_upwards [h1, h2] with s hdsP hdsu hs_mem
      have hsIcc : s ∈ Set.Icc t₀ G.horizon := Ioc_subset_Icc_self (uIoc_of_le ht₀.2 ▸ hs_mem)
      have hdP := hdsP hsIcc
      have hdu := hdsu (Set.Icc_subset_Icc_left ht₀.1 hsIcc)
      have hP_entry_d (e : EpidemicState) :
          HasDerivAt (fun r ↦ P r e₀ e) ((P s * agentGenerator G k (Z k) v s) e₀ e) s :=
        (entryMatCLM e₀ e).hasFDerivAt.comp_hasDerivAt s hdP
      refine (((hP_entry_d .S).mul hdu.1).add ((hP_entry_d .I).mul hdu.2.1)).add
        ((hP_entry_d .R).mul hdu.2.2) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp only [Φ, sum_epidemicState]; rfl)
        |>.congr_deriv (by simp only [Φ', sum_epidemicState]; ring)
    have h_ftc : ∫ s in t₀..G.horizon, Φ' s = -u k e₀ t₀ := by
      have h := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hΦ_deriv
      rw [hΦ_T, hΦ_t0, zero_sub] at h; exact h
    have hint_cost := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr
      (integrable_awareCostIntegrand G A k hZ_int hP_int v 1 ht₀ e₀)
    have h_sub_int : awareCostFrom G A k Z P_I v 1 t₀ e₀ - u k e₀ t₀ =
        ∫ s in t₀..G.horizon, ((∑ e : EpidemicState,
          P s e₀ e * awareRunningCost G A k P_I 1 s e (v.social e s) (v.vaccine s)) + Φ' s) := by
      rw [awareCostFrom_def, show (∫ s in t₀..G.horizon, ∑ e : EpidemicState,
            P s e₀ e * awareRunningCost G A k P_I 1 s e (v.social e s) (v.vaccine s)) - u k e₀ t₀ =
          (∫ s in t₀..G.horizon, ∑ e : EpidemicState,
            P s e₀ e * awareRunningCost G A k P_I 1 s e (v.social e s) (v.vaccine s)) +
          ∫ s in t₀..G.horizon, Φ' s by rw [h_ftc]; ring]
      exact (intervalIntegral.integral_add hint_cost
        (hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hΦ_deriv)).symm
    rw [h_sub_int]; refine intervalIntegral.integral_congr_ae ?_
    have ha_ae := (ae_restrict_iff' measurableSet_Icc).mp
      (agentGenerator_ae_eq G k hZ_int.aestronglyMeasurable (fun s hs ↦ (hZ_bd k s hs).1) v)
    filter_upwards [ha_ae] with s ha_s hs_mem
    have hs0T : s ∈ Set.Icc (0 : ℝ) G.horizon :=
      Set.Icc_subset_Icc_left ht₀.1 (Ioc_subset_Icc_self (uIoc_of_le ht₀.2 ▸ hs_mem))
    dsimp only [Φ', gap]; rw [ha_s hs0T]
    simp only [sum_epidemicState, awareRunningCost_S, awareRunningCost_I, awareRunningCost_R,
      one_mul, Matrix.mul_apply, epidemicMatrix_SS, epidemicMatrix_IS, epidemicMatrix_RS,
      epidemicMatrix_SI, epidemicMatrix_II, epidemicMatrix_RI, epidemicMatrix_SR,
      epidemicMatrix_IR, epidemicMatrix_RR, huR0 k s hs0T]
    ring
  refine ⟨fun k t₀ ht₀ e₀ v ↦ ?_, fun k t₀ ht₀ e₀ u_m hu_m ↦ ?_⟩
  · have h_nn : 0 ≤ awareCostFrom G A k Z P_I v 1 t₀ e₀ - u k e₀ t₀ := by
      rw [h_identity k t₀ ht₀ e₀ v]
      refine intervalIntegral.integral_nonneg ht₀.2 fun s hs ↦ ?_
      have hstoc := Matrix.isStochasticMatrix_markovEvolution
        (isLocallyIntegrableGenerator_agentGenerator G k (hZ_cont k).integrableOn_Icc v) ht₀.1 hs.1
      have hs0T := Set.Icc_subset_Icc_left ht₀.1 hs
      refine Finset.sum_nonneg fun e' _ ↦ mul_nonneg (hstoc.nonneg e₀ e') ?_
      cases e'
      · exact clampedAware_hamiltonianS_gap_nonneg G k Z u (v.social_mem_Icc .S s hs0T)
          (v.vaccine_mem_Icc s hs0T)
      · exact sq_nonneg _
      · exact sq_nonneg _
    linarith
  · have h_z : awareCostFrom G A k Z P_I u_m 1 t₀ e₀ - u k e₀ t₀ = 0 := by
      rw [h_identity k t₀ ht₀ e₀ u_m, ← intervalIntegral.integral_zero (a := t₀) (b := G.horizon)]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hs := hu_m s
      simp only [gap, sum_epidemicState]
      rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]; ring
    linarith

private lemma intervalIntegrable_markovEvolution_mul_entry {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    {Z : Fin K → ℝ → ℝ} (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k t)
    {Z_bar : ℝ} (hZ_le : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, Z k t ≤ Z_bar)
    (v : MeasurableControl G.horizon) {t₀ s : ℝ} (ht₀ : 0 ≤ t₀) (hts : t₀ ≤ s)
    (hsT : s ≤ G.horizon) (e₀ e : EpidemicState) :
    IntervalIntegrable (fun r ↦
      (Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ r *
        agentGenerator G k (Z k) v r) e₀ e) volume t₀ s := by
  have ha := isLocallyIntegrableGenerator_agentGenerator G k hZ_int v
  have hP := Matrix.continuousOn_markovEvolution ha ht₀ hts
  have hm : AEStronglyMeasurable
      (fun r ↦ (Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ r *
        agentGenerator G k (Z k) v r) e₀ e)
      (volume.restrict (Set.Icc t₀ s)) := by
    simp_rw [Matrix.mul_apply]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ ?_
    have hPj : AEStronglyMeasurable
        (fun r ↦ Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ r e₀ j)
        (volume.restrict (Set.Icc t₀ s)) :=
      ((entryMatCLM e₀ j).continuous.comp_continuousOn hP).aestronglyMeasurable measurableSet_Icc
    have haj : AEStronglyMeasurable (fun r ↦ agentGenerator G k (Z k) v r j e)
        (volume.restrict (Set.Icc t₀ s)) :=
      (measurable_agentGenerator G k (Z k) v).eval_matrix.aestronglyMeasurable
    exact hPj.mul haj
  let L₀ : ℝ := G.transmissionRate k * Z_bar + G.vaccineEfficacy k + G.recoveryRate k
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hts).mpr
    ((integrableOn_const (C := L₀) (hs := measure_Icc_lt_top.ne)).mono' hm ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc ht₀ hsT)
    (agentGenerator_ae_eq G k hZ_int.aestronglyMeasurable hZ_nn v),
    ae_restrict_mem measurableSet_Icc] with r ha_r hr
  have hr0 : r ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.trans hr.1, hr.2.trans hsT⟩
  have hstoc := Matrix.isStochasticMatrix_markovEvolution ha ht₀ hr.1
  have ha_bd : ∀ j : EpidemicState, |agentGenerator G k (Z k) v r j e| ≤ L₀ := fun j ↦ by
    rw [ha_r]
    have hα := v.social_mem_Icc .S r hr0; have hν := v.vaccine_mem_Icc r hr0
    have hβZ : G.transmissionRate k * v.social .S r * Z k r ≤ G.transmissionRate k * Z_bar := by
      calc G.transmissionRate k * v.social .S r * Z k r
        _ ≤ G.transmissionRate k * 1 * Z_bar := mul_le_mul
            (mul_le_mul_of_nonneg_left hα.2 (G.transmissionRate_pos k).le)
            (hZ_le r hr0) (hZ_nn r hr0) (mul_nonneg (G.transmissionRate_pos k).le zero_le_one)
        _ = G.transmissionRate k * Z_bar := by ring
    have hβZ_nn := mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le hα.1) (hZ_nn r hr0)
    have hκν_nn := mul_nonneg (G.vaccineEfficacy_pos k).le hν.1
    have hκν_le := mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le hν.2
    have hγ := (G.recoveryRate_pos k).le
    cases j <;> cases e <;> simp only [epidemicMatrix_SS, epidemicMatrix_SI, epidemicMatrix_SR,
      epidemicMatrix_IS, epidemicMatrix_II, epidemicMatrix_IR, epidemicMatrix_RS,
      epidemicMatrix_RI, epidemicMatrix_RR, abs_neg, abs_zero] <;>
      first | (rw [abs_of_nonneg (add_nonneg hβZ_nn hκν_nn)]; linarith) |
        (rw [abs_of_nonneg hβZ_nn]; linarith) | (rw [abs_of_nonneg hκν_nn]; linarith) |
        (rw [abs_of_nonneg hγ]; linarith) | linarith
  rw [Real.norm_eq_abs, Matrix.mul_apply]
  calc |∑ j : EpidemicState, Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ r e₀ j *
        agentGenerator G k (Z k) v r j e|
    _ ≤ ∑ j : EpidemicState, |Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ r e₀ j *
        agentGenerator G k (Z k) v r j e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : EpidemicState,
        Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀ r e₀ j * L₀ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hstoc.nonneg e₀ j)]
        exact mul_le_mul_of_nonneg_left (ha_bd j) (hstoc.nonneg e₀ j)
    _ = L₀ := by rw [← Finset.sum_mul, hstoc.row_sum e₀, one_mul]

private lemma awareCostFrom_sub_abs_le_vaccine {K : ℕ} (G : MultiPopSIR K)
    (A : AwarenessCoeffs K) (k : Fin K) {Z : Fin K → ℝ → ℝ}
    (hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon))
    (hZ_nn : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ Z k t)
    {Z_bar : ℝ} (hZ_le : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, Z k t ≤ Z_bar)
    {P_I : ℝ → ℝ} (hP_int : IntegrableOn P_I (Set.Icc (0 : ℝ) G.horizon))
    (hP_nn : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ P_I t)
    {P_bar : ℝ} (hP_le : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, P_I t ≤ P_bar) :
    ∃ C ≥ 0, ∀ (v₁ v₂ : MeasurableControl G.horizon), v₁.social = v₂.social →
      ∀ t₀ ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e₀ : EpidemicState,
        |awareCostFrom G A k Z P_I v₁ 1 t₀ e₀ - awareCostFrom G A k Z P_I v₂ 1 t₀ e₀| ≤
          C * ∫ r in (0 : ℝ)..G.horizon, |v₁.vaccine r - v₂.vaccine r| := by
  have hZ_bar_nn := (hZ_nn 0 (Set.left_mem_Icc.mpr G.horizon_pos.le)).trans
    (hZ_le 0 (Set.left_mem_Icc.mpr G.horizon_pos.le))
  have hP_bar_nn := (hP_nn 0 (Set.left_mem_Icc.mpr G.horizon_pos.le)).trans
    (hP_le 0 (Set.left_mem_Icc.mpr G.horizon_pos.le))
  let L_a : ℝ := 2 * (G.transmissionRate k * Z_bar + G.vaccineEfficacy k + G.recoveryRate k)
  let M_f : ℝ := G.runningCostBound +
    max (A.susceptibleWeight k) (A.infectedWeight k) * P_bar
  let C : ℝ := G.horizon * M_f * (2 * G.vaccineEfficacy k * Real.exp (L_a * G.horizon)) +
    G.vaccineCost k
  have hMf_nn : 0 ≤ M_f := add_nonneg G.runningCostBound_pos.le
    (mul_nonneg (le_max_of_le_left (A.susceptibleWeight_pos k).le) hP_bar_nn)
  have hC_nn : 0 ≤ C := by
    have := G.horizon_pos.le; have := (G.vaccineEfficacy_pos k).le
    have := (G.vaccineCost_pos k).le; dsimp only [C]; positivity
  have hL_nn : 0 ≤ L_a := by
    have := (G.transmissionRate_pos k).le; have := (G.vaccineEfficacy_pos k).le
    have := (G.recoveryRate_pos k).le; dsimp only [L_a]; positivity
  refine ⟨C, hC_nn, fun v₁ v₂ hsoc t₀ ht₀ e₀ ↦ ?_⟩
  have ha₁ := isLocallyIntegrableGenerator_agentGenerator G k hZ_int v₁
  have ha₂ := isLocallyIntegrableGenerator_agentGenerator G k hZ_int v₂
  let a₁ := agentGenerator G k (Z k) v₁
  let a₂ := agentGenerator G k (Z k) v₂
  let P₁ := Matrix.markovEvolution a₁ t₀
  let P₂ := Matrix.markovEvolution a₂ t₀
  have hP1_cont := Matrix.continuousOn_markovEvolution ha₁ ht₀.1 ht₀.2
  have hP2_cont := Matrix.continuousOn_markovEvolution ha₂ ht₀.1 ht₀.2
  have hν_int : IntervalIntegrable (fun r ↦ |v₁.vaccine r - v₂.vaccine r|) volume 0 G.horizon :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le G.horizon_pos.le).mpr
      ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (v₁.vaccine_measurable.sub v₂.vaccine_measurable).norm (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
          have h1 := v₁.vaccine_mem_Icc r hr; have h2 := v₂.vaccine_mem_Icc r hr
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩))
  let E (s : ℝ) : ℝ := ∑ e : EpidemicState, |P₁ s e₀ e - P₂ s e₀ e|
  have hE_cont : ContinuousOn E (Set.Icc t₀ G.horizon) :=
    continuousOn_finsetSum _ fun e _ ↦
      (((entryMatCLM e₀ e).continuous.comp_continuousOn hP1_cont).sub
        ((entryMatCLM e₀ e).continuous.comp_continuousOn hP2_cont)).abs
  have hE_gr : ∀ s ∈ Set.Icc t₀ G.horizon,
      E s ≤ (2 * G.vaccineEfficacy k * ∫ r in (0 : ℝ)..G.horizon, |v₁.vaccine r - v₂.vaccine r|) +
        ∫ r in t₀..s, L_a * E r := fun s hs ↦ by
    have hi1 (e : EpidemicState) := intervalIntegrable_markovEvolution_mul_entry G k hZ_int hZ_nn
      hZ_le v₁ ht₀.1 hs.1 hs.2 e₀ e
    have hi2 (e : EpidemicState) := intervalIntegrable_markovEvolution_mul_entry G k hZ_int hZ_nn
      hZ_le v₂ ht₀.1 hs.1 hs.2 e₀ e
    have hcoord (e : EpidemicState) : |P₁ s e₀ e - P₂ s e₀ e| ≤
        ∫ r in t₀..s, |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e| := by
      have h1 := Matrix.markovEvolution_apply_eq_one_add_integral ha₁ ht₀.1 hs.1 e₀ e
      have h2 := Matrix.markovEvolution_apply_eq_one_add_integral ha₂ ht₀.1 hs.1 e₀ e
      have hdiff : P₁ s e₀ e - P₂ s e₀ e =
          ∫ r in t₀..s, ((P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e) := by
        change Matrix.markovEvolution (agentGenerator G k (Z k) v₁) t₀ s e₀ e -
            Matrix.markovEvolution (agentGenerator G k (Z k) v₂) t₀ s e₀ e = _
        rw [h1, h2, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi1 e) (hi2 e)]
      rw [hdiff, ← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
        (f := fun r ↦ (P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e) hs.1
    have hsum_int : E s ≤ ∫ r in t₀..s, ∑ e : EpidemicState,
        |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e| := by
      have h1 : E s ≤ ∑ e : EpidemicState,
          ∫ r in t₀..s, |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e| :=
        Finset.sum_le_sum fun e _ ↦ hcoord e
      have hi_abs (e : EpidemicState) :
          IntervalIntegrable (fun r ↦ |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e|) volume t₀ s := by
        simpa only [Real.norm_eq_abs] using ((hi1 e).sub (hi2 e)).norm
      have h2 : (∑ e : EpidemicState, ∫ r in t₀..s, |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e|) =
          ∫ r in t₀..s, ∑ e : EpidemicState, |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e| := by
        simp only [sum_epidemicState]
        rw [← intervalIntegral.integral_add (hi_abs .S) (hi_abs .I),
          ← intervalIntegral.integral_add ((hi_abs .S).add (hi_abs .I)) (hi_abs .R)]
      exact h1.trans_eq h2
    have hE_int : IntervalIntegrable (fun r ↦ L_a * E r) volume t₀ s :=
      ((continuousOn_const.mul hE_cont).mono
        (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hν_ts : IntervalIntegrable
        (fun r ↦ 2 * G.vaccineEfficacy k * |v₁.vaccine r - v₂.vaccine r|) volume t₀ s :=
      (hν_int.mono_set (Set.uIcc_subset_uIcc (Set.uIcc_of_le G.horizon_pos.le ▸ ht₀)
        (Set.uIcc_of_le G.horizon_pos.le ▸ ⟨ht₀.1.trans hs.1, hs.2⟩))).const_mul _
    have hint_sum : IntervalIntegrable (fun r ↦ ∑ e : EpidemicState,
        |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e|) volume t₀ s :=
      IntervalIntegrable.sum Finset.univ fun e _ ↦ ((hi1 e).sub (hi2 e)).norm
    have hmono : (∫ r in t₀..s, ∑ e : EpidemicState,
          |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e|) ≤
        ∫ r in t₀..s, (L_a * E r + 2 * G.vaccineEfficacy k * |v₁.vaccine r - v₂.vaccine r|) := by
      refine intervalIntegral.integral_mono_ae_restrict hs.1 hint_sum (hE_int.add hν_ts) ?_
      have hsub0T := Set.Icc_subset_Icc ht₀.1 hs.2
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub0T
          (agentGenerator_ae_eq G k hZ_int.aestronglyMeasurable hZ_nn v₁),
        ae_restrict_of_ae_restrict_of_subset hsub0T
          (agentGenerator_ae_eq G k hZ_int.aestronglyMeasurable hZ_nn v₂),
        ae_restrict_mem measurableSet_Icc] with r hr₁ hr₂ hr
      have hr0 : r ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.1.trans hr.1, hr.2.trans hs.2⟩
      have hstoc₂ := Matrix.isStochasticMatrix_markovEvolution ha₂ ht₀.1 hr.1
      have ha₁_row : ∀ j : EpidemicState, ∑ e : EpidemicState, |a₁ r j e| ≤ L_a := fun j ↦ by
        change ∑ e : EpidemicState, |agentGenerator G k (Z k) v₁ r j e| ≤ L_a; rw [hr₁]
        have hα := v₁.social_mem_Icc .S r hr0; have hν := v₁.vaccine_mem_Icc r hr0
        have hβZ : G.transmissionRate k * v₁.social .S r * Z k r ≤ G.transmissionRate k * Z_bar :=
          (mul_le_mul (mul_le_mul_of_nonneg_left hα.2 (G.transmissionRate_pos k).le)
            (hZ_le r hr0) (hZ_nn r hr0)
            (mul_nonneg (G.transmissionRate_pos k).le zero_le_one)).trans_eq (by ring)
        have hβZ_nn := mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le hα.1) (hZ_nn r hr0)
        have hκν_nn := mul_nonneg (G.vaccineEfficacy_pos k).le hν.1
        have hκν_le := mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le hν.2
        cases j <;> simp only [sum_epidemicState, epidemicMatrix_SS, epidemicMatrix_SI,
          epidemicMatrix_SR, epidemicMatrix_IS, epidemicMatrix_II, epidemicMatrix_IR,
          epidemicMatrix_RS, epidemicMatrix_RI, epidemicMatrix_RR, abs_neg, abs_zero]
        · rw [abs_of_nonneg (add_nonneg hβZ_nn hκν_nn), abs_of_nonneg hβZ_nn, abs_of_nonneg hκν_nn]
          dsimp only [L_a]; linarith [(G.recoveryRate_pos k).le]
        · rw [abs_of_nonneg (G.recoveryRate_pos k).le]
          dsimp only [L_a]; linarith [(G.transmissionRate_pos k).le, hZ_bar_nn,
            (G.vaccineEfficacy_pos k).le]
        · simpa only [add_zero] using hL_nn
      have hdiff_row : ∀ j : EpidemicState,
          ∑ e : EpidemicState, |a₁ r j e - a₂ r j e| ≤
            2 * G.vaccineEfficacy k * |v₁.vaccine r - v₂.vaccine r| := fun j ↦ by
        change ∑ e : EpidemicState,
            |agentGenerator G k (Z k) v₁ r j e - agentGenerator G k (Z k) v₂ r j e| ≤ _
        rw [hr₁, hr₂, hsoc]
        have hκ_nn : 0 ≤ G.vaccineEfficacy k := (G.vaccineEfficacy_pos k).le
        cases j <;> simp only [sum_epidemicState, epidemicMatrix_SS, epidemicMatrix_SI,
          epidemicMatrix_SR, epidemicMatrix_IS, epidemicMatrix_II, epidemicMatrix_IR,
          epidemicMatrix_RS, epidemicMatrix_RI, epidemicMatrix_RR, sub_self, abs_zero, add_zero]
        · rw [show -(G.transmissionRate k * v₂.social .S r * Z k r +
                G.vaccineEfficacy k * v₁.vaccine r) -
              -(G.transmissionRate k * v₂.social .S r * Z k r +
                G.vaccineEfficacy k * v₂.vaccine r) =
              -(G.vaccineEfficacy k * (v₁.vaccine r - v₂.vaccine r)) by ring,
            show G.vaccineEfficacy k * v₁.vaccine r - G.vaccineEfficacy k * v₂.vaccine r =
              G.vaccineEfficacy k * (v₁.vaccine r - v₂.vaccine r) by ring,
            abs_neg, abs_mul, abs_of_pos (G.vaccineEfficacy_pos k)]
          linarith
        · positivity
        · positivity
      have hsplit_e (e : EpidemicState) : |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e| ≤
          (∑ j : EpidemicState, |P₁ r e₀ j - P₂ r e₀ j| * |a₁ r j e|) +
            ∑ j : EpidemicState, P₂ r e₀ j * |a₁ r j e - a₂ r j e| := by
        have heq : (P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e =
            (∑ j : EpidemicState, (P₁ r e₀ j - P₂ r e₀ j) * a₁ r j e) +
              ∑ j : EpidemicState, P₂ r e₀ j * (a₁ r j e - a₂ r j e) := by
          simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq]
        refine (abs_add_le _ _).trans (add_le_add
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul]))
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (hstoc₂.nonneg e₀ j)])))
      calc ∑ e : EpidemicState, |(P₁ r * a₁ r) e₀ e - (P₂ r * a₂ r) e₀ e|
        _ ≤ ∑ e : EpidemicState, ((∑ j : EpidemicState, |P₁ r e₀ j - P₂ r e₀ j| * |a₁ r j e|) +
              ∑ j : EpidemicState, P₂ r e₀ j * |a₁ r j e - a₂ r j e|) :=
            Finset.sum_le_sum fun e _ ↦ hsplit_e e
        _ = (∑ j : EpidemicState, |P₁ r e₀ j - P₂ r e₀ j| * ∑ e : EpidemicState, |a₁ r j e|) +
              ∑ j : EpidemicState, P₂ r e₀ j * ∑ e : EpidemicState, |a₁ r j e - a₂ r j e| := by
            rw [Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
            · rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
        _ ≤ (∑ j : EpidemicState, |P₁ r e₀ j - P₂ r e₀ j| * L_a) +
              ∑ j : EpidemicState, P₂ r e₀ j *
                (2 * G.vaccineEfficacy k * |v₁.vaccine r - v₂.vaccine r|) :=
            add_le_add
              (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ha₁_row j) (abs_nonneg _))
              (Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_left (hdiff_row j) (hstoc₂.nonneg e₀ j))
        _ = L_a * E r + 2 * G.vaccineEfficacy k * |v₁.vaccine r - v₂.vaccine r| := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, hstoc₂.row_sum e₀, one_mul, mul_comm (E r)]
    rw [intervalIntegral.integral_add hE_int hν_ts,
      intervalIntegral.integral_const_mul (2 * G.vaccineEfficacy k)] at hmono
    have hsub_le := intervalIntegral.integral_mono_interval ht₀.1 hs.1 hs.2
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hν_int
    have hκ2 := mul_nonneg zero_le_two (G.vaccineEfficacy_pos k).le
    have hmul_sub := mul_le_mul_of_nonneg_left hsub_le hκ2
    exact hsum_int.trans (hmono.trans (by linarith))
  have hP_diff_le : ∀ s ∈ Set.Icc t₀ G.horizon, E s ≤
      2 * G.vaccineEfficacy k * Real.exp (L_a * G.horizon) *
        ∫ r in (0 : ℝ)..G.horizon, |v₁.vaccine r - v₂.vaccine r| := fun s hs ↦ by
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hE_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hL_nn) hE_gr s hs
    have hexp_le : Real.exp (∫ r in t₀..s, L_a) ≤ Real.exp (L_a * G.horizon) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (s - t₀)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht₀.1, hs.2]) hL_nn)
    have hconst_nn : 0 ≤ 2 * G.vaccineEfficacy k *
        ∫ r in (0 : ℝ)..G.horizon, |v₁.vaccine r - v₂.vaccine r| :=
      mul_nonneg (mul_nonneg zero_le_two (G.vaccineEfficacy_pos k).le)
        (intervalIntegral.integral_nonneg G.horizon_pos.le fun _ _ ↦ abs_nonneg _)
    exact hgr.trans ((mul_le_mul_of_nonneg_left hexp_le hconst_nn).trans_eq (by ring))
  have hint1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr
    (integrable_awareCostIntegrand G A k hZ_int hP_int v₁ 1 ht₀ e₀)
  have hint2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr
    (integrable_awareCostIntegrand G A k hZ_int hP_int v₂ 1 ht₀ e₀)
  rw [awareCostFrom_def, awareCostFrom_def, ← intervalIntegral.integral_sub hint1 hint2,
    ← Real.norm_eq_abs]
  let B : ℝ := M_f * (2 * G.vaccineEfficacy k * Real.exp (L_a * G.horizon)) *
    ∫ r in (0 : ℝ)..G.horizon, |v₁.vaccine r - v₂.vaccine r|
  have hi_rhs : IntervalIntegrable (fun s ↦ B + G.vaccineCost k * |v₁.vaccine s - v₂.vaccine s|)
      volume t₀ G.horizon :=
    intervalIntegrable_const.add ((hν_int.mono_set (Set.uIcc_subset_uIcc
      (Set.uIcc_of_le G.horizon_pos.le ▸ ht₀) right_mem_uIcc)).const_mul (G.vaccineCost k))
  have hnorm_le : ‖∫ s in t₀..G.horizon, (∑ e : EpidemicState,
        P₁ s e₀ e * awareRunningCost G A k P_I 1 s e (v₁.social e s) (v₁.vaccine s) -
        ∑ e : EpidemicState,
        P₂ s e₀ e * awareRunningCost G A k P_I 1 s e (v₂.social e s) (v₂.vaccine s))‖ ≤
      ∫ s in t₀..G.horizon, (B + G.vaccineCost k * |v₁.vaccine s - v₂.vaccine s|) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht₀.2 (Eventually.of_forall fun s hs ↦ ?_)
      hi_rhs
    have hs0T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.1.trans hs.1.le, hs.2⟩
    have hs_Icc : s ∈ Set.Icc t₀ G.horizon := ⟨hs.1.le, hs.2⟩
    have hstoc₂ := Matrix.isStochasticMatrix_markovEvolution ha₂ ht₀.1 hs.1.le
    rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    have hsplit : ∑ e : EpidemicState,
        (P₁ s e₀ e * awareRunningCost G A k P_I 1 s e (v₁.social e s) (v₁.vaccine s) -
          P₂ s e₀ e * awareRunningCost G A k P_I 1 s e (v₂.social e s) (v₂.vaccine s)) =
        (∑ e : EpidemicState, (P₁ s e₀ e - P₂ s e₀ e) *
          awareRunningCost G A k P_I 1 s e (v₁.social e s) (v₁.vaccine s)) +
        P₂ s e₀ .S * (G.vaccineCost k * (v₁.vaccine s - v₂.vaccine s)) := by
      have hdiff_I : awareRunningCost G A k P_I 1 s .I (v₂.social .I s) (v₂.vaccine s) =
          awareRunningCost G A k P_I 1 s .I (v₁.social .I s) (v₁.vaccine s) := by
        simp only [awareRunningCost_I, hsoc]
      have hdiff_R : awareRunningCost G A k P_I 1 s .R (v₂.social .R s) (v₂.vaccine s) =
          awareRunningCost G A k P_I 1 s .R (v₁.social .R s) (v₁.vaccine s) := by
        simp only [awareRunningCost_R, hsoc]
      have hdiff_S : awareRunningCost G A k P_I 1 s .S (v₂.social .S s) (v₂.vaccine s) =
          awareRunningCost G A k P_I 1 s .S (v₁.social .S s) (v₁.vaccine s) -
            G.vaccineCost k * (v₁.vaccine s - v₂.vaccine s) := by
        simp only [awareRunningCost_S, hsoc]; ring
      simp only [sum_epidemicState]
      rw [hdiff_I, hdiff_R, hdiff_S]; ring
    rw [hsplit]
    have hf1_bd (e : EpidemicState) :
        |awareRunningCost G A k P_I 1 s e (v₁.social e s) (v₁.vaccine s)| ≤ M_f := by
      rw [awareRunningCost_def]
      refine (abs_add_le _ _).trans (add_le_add (runningCost_bound G k hs0T e
        (v₁.social_mem_Icc e s hs0T) (v₁.vaccine_mem_Icc s hs0T)) ?_)
      cases e
      · simp only [one_mul, abs_mul, abs_of_pos (A.susceptibleWeight_pos k),
          abs_of_nonneg (hP_nn s hs0T)]
        exact mul_le_mul (le_max_left _ _) (hP_le s hs0T) (hP_nn s hs0T)
          (le_max_of_le_left (A.susceptibleWeight_pos k).le)
      · simp only [one_mul, abs_mul, abs_of_pos (A.infectedWeight_pos k),
          abs_of_nonneg (hP_nn s hs0T)]
        exact mul_le_mul (le_max_right _ _) (hP_le s hs0T) (hP_nn s hs0T)
          (le_max_of_le_left (A.susceptibleWeight_pos k).le)
      · rw [abs_zero]
        exact mul_nonneg (le_max_of_le_left (A.susceptibleWeight_pos k).le) hP_bar_nn
    have hterm1 : |∑ e : EpidemicState, (P₁ s e₀ e - P₂ s e₀ e) *
        awareRunningCost G A k P_I 1 s e (v₁.social e s) (v₁.vaccine s)| ≤ B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ e : EpidemicState, |(P₁ s e₀ e - P₂ s e₀ e) *
            awareRunningCost G A k P_I 1 s e (v₁.social e s) (v₁.vaccine s)|
        _ ≤ ∑ e : EpidemicState, |P₁ s e₀ e - P₂ s e₀ e| * M_f :=
            Finset.sum_le_sum fun e _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf1_bd e) (abs_nonneg _)
        _ = E s * M_f := (Finset.sum_mul _ _ _).symm
        _ ≤ B := (mul_le_mul_of_nonneg_right (hP_diff_le s hs_Icc) hMf_nn).trans_eq
            (by dsimp only [B]; ring)
    have hP2S_le : P₂ s e₀ .S ≤ 1 := (hstoc₂.row_sum e₀) ▸
      Finset.single_le_sum (fun j _ ↦ hstoc₂.nonneg e₀ j) (Finset.mem_univ EpidemicState.S)
    have hterm2 : |P₂ s e₀ .S * (G.vaccineCost k * (v₁.vaccine s - v₂.vaccine s))| ≤
        G.vaccineCost k * |v₁.vaccine s - v₂.vaccine s| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hstoc₂.nonneg e₀ .S), abs_of_pos (G.vaccineCost_pos k)]
      exact mul_le_of_le_one_left (mul_nonneg (G.vaccineCost_pos k).le (abs_nonneg _)) hP2S_le
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  calc ‖∫ s in t₀..G.horizon, (∑ e : EpidemicState,
        P₁ s e₀ e * awareRunningCost G A k P_I 1 s e (v₁.social e s) (v₁.vaccine s) -
        ∑ e : EpidemicState,
        P₂ s e₀ e * awareRunningCost G A k P_I 1 s e (v₂.social e s) (v₂.vaccine s))‖
    _ ≤ ∫ s in t₀..G.horizon, (B + G.vaccineCost k * |v₁.vaccine s - v₂.vaccine s|) := hnorm_le
    _ = (G.horizon - t₀) * B + G.vaccineCost k *
          ∫ s in t₀..G.horizon, |v₁.vaccine s - v₂.vaccine s| := by
        rw [intervalIntegral.integral_add intervalIntegrable_const ((hν_int.mono_set
          (Set.uIcc_subset_uIcc (Set.uIcc_of_le G.horizon_pos.le ▸ ht₀)
            right_mem_uIcc)).const_mul _),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    _ ≤ G.horizon * B + G.vaccineCost k *
          ∫ r in (0 : ℝ)..G.horizon, |v₁.vaccine r - v₂.vaccine r| := by
        have hB_nn : 0 ≤ B := mul_nonneg
          (mul_nonneg hMf_nn (mul_nonneg (mul_nonneg zero_le_two (G.vaccineEfficacy_pos k).le)
            (Real.exp_pos _).le))
          (intervalIntegral.integral_nonneg G.horizon_pos.le fun _ _ ↦ abs_nonneg _)
        have hsub_le := intervalIntegral.integral_mono_interval ht₀.1 ht₀.2 le_rfl
          (Eventually.of_forall fun _ ↦ abs_nonneg _) hν_int
        exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ ht₀.1) hB_nn)
          (mul_le_mul_of_nonneg_left hsub_le (G.vaccineCost_pos k).le)
    _ = C * ∫ r in (0 : ℝ)..G.horizon, |v₁.vaccine r - v₂.vaccine r| := by
        dsimp only [B, C]; ring

end VerificationAndStability

/-! ### Value Function and Mean Field Nash Equilibrium Characterization -/

section Characterization

/-- Unconditional value-function equality along any clamped population-awareness FBODE solution:
`u k e t = awareValueFunction G A k Z (compositeInfected G p) 1 t e` holds everywhere on
`[0, G.horizon]` without requiring `optVac G k u` to be càdlàg. -/
theorem awareValueFunction_eq_of_isClampedAwareFBODESolution {K : ℕ} (G : MultiPopSIR K)
    (A : AwarenessCoeffs K) {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e : EpidemicState,
      u k e t = awareValueFunction G A k Z (compositeInfected G p) 1 t e := by
  dsimp only
  obtain ⟨-, -, hZ_cont, hZ_bd, hP_cont, hP_bd, -, -⟩ :=
    simplex_of_isClampedAwareFBODESolution hsol
  obtain ⟨u_m, hu_m, hα_cont⟩ := measurableControl_of_isClampedAware hsol
  obtain ⟨h_ver_le, h_ver_eq⟩ := verification_of_isClampedAware hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let P_I : ℝ → ℝ := compositeInfected G p
  intro k t ht e
  have h_le : u k e t ≤ awareValueFunction G A k Z P_I 1 t e := by
    rw [awareValueFunction_def]
    refine le_csInf ⟨_, constEpidemicControl G.horizon, rfl⟩ ?_
    rintro _ ⟨v, rfl⟩
    exact h_ver_le k t ht e (v.toMeasurableControl hT)
  have h_ge : awareValueFunction G A k Z P_I 1 t e ≤ u k e t := by
    rw [← h_ver_eq k t ht e (u_m k) (hu_m k)]
    have hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon) := (hZ_cont k).integrableOn_Icc
    have hP_int : IntegrableOn P_I (Set.Icc (0 : ℝ) G.horizon) := hP_cont.integrableOn_Icc
    obtain ⟨C, hC_nn, hdiff⟩ := awareCostFrom_sub_abs_le_vaccine G A k hZ_int
      (fun s hs ↦ (hZ_bd k s hs).1) (fun s hs ↦ (hZ_bd k s hs).2) hP_int
      (fun s hs ↦ (hP_bd s hs).1) (fun s hs ↦ (hP_bd s hs).2)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := ε / (C + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have h_int : Integrable (u_m k).vaccine (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (u_m k).vaccine_measurable (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          have hmem := (u_m k).vaccine_mem_Icc s hs
          rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2)
    have : (volume.restrict (Set.Icc (0 : ℝ) G.horizon)).WeaklyRegular :=
      Measure.WeaklyRegular.restrict_of_measure_ne_top measure_Icc_lt_top.ne
    obtain ⟨g, hg_int, -⟩ := h_int.exists_boundedContinuous_integral_sub_le hδ
    let νg : ℝ → ℝ := fun s ↦ (Set.projIcc 0 1 zero_le_one (g s) : ℝ)
    have hνg_cont : ContinuousOn νg (Set.Icc (0 : ℝ) G.horizon) :=
      ((continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))).comp
        g.continuous).continuousOn
    let v_g : EpidemicControl G.horizon :=
      EpidemicControl.ofContinuous (u_m k).social
        (fun e' ↦ by
          cases e'
          · exact hα_cont k
          · rw [show (u_m k).social .I = G.guideline k .I from funext fun s ↦ (hu_m k s).2.1]
            exact G.guideline_continuousOn k .I
          · rw [show (u_m k).social .R = G.guideline k .R from funext fun s ↦ (hu_m k s).2.2.1]
            exact G.guideline_continuousOn k .R)
        (u_m k).social_mem_Icc νg hνg_cont fun s _ ↦ (Set.projIcc 0 1 zero_le_one (g s)).2
    have hval_le : awareValueFunction G A k Z P_I 1 t e ≤
        awareCostFrom G A k Z P_I (v_g.toMeasurableControl hT) 1 t e := by
      rw [awareValueFunction_def]
      exact csInf_le ⟨u k e t, fun _ ⟨w, hw⟩ ↦ hw ▸ h_ver_le k t ht e (w.toMeasurableControl hT)⟩
        ⟨v_g, rfl⟩
    have h_l1_le : ∫ s in (0 : ℝ)..G.horizon, |νg s - (u_m k).vaccine s| ≤ δ := by
      have h_pt : ∀ s ∈ Set.Icc (0 : ℝ) G.horizon, |νg s - (u_m k).vaccine s| ≤
          ‖(u_m k).vaccine s - g s‖ := fun s hs ↦ by
        have hmem := (u_m k).vaccine_mem_Icc s hs
        rw [Real.norm_eq_abs, abs_sub_comm ((u_m k).vaccine s)]
        simpa only [νg, Set.projIcc_of_mem zero_le_one hmem, Subtype.dist_eq, Real.dist_eq,
          NNReal.coe_one, one_mul] using (LipschitzWith.projIcc zero_le_one).dist_le_mul
            (g s) ((u_m k).vaccine s)
      have h_int_ν : IntegrableOn (fun s ↦ |νg s - (u_m k).vaccine s|) (Set.Icc 0 G.horizon) :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
          ((hνg_cont.aestronglyMeasurable measurableSet_Icc).sub (u_m k).vaccine_measurable).norm
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              have h1 := (Set.projIcc 0 1 zero_le_one (g s)).2
              have h2 := (u_m k).vaccine_mem_Icc s hs
              rw [Real.norm_eq_abs, abs_abs]
              exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
      have h_int_g : Integrable (fun s ↦ ‖(u_m k).vaccine s - g s‖)
          (volume.restrict (Set.Icc 0 G.horizon)) :=
        (h_int.sub (g.continuous.continuousOn.integrableOn_Icc)).norm
      calc ∫ s in (0 : ℝ)..G.horizon, |νg s - (u_m k).vaccine s|
        _ = ∫ s in Set.Ioc 0 G.horizon, |νg s - (u_m k).vaccine s| :=
            intervalIntegral.integral_of_le hT
        _ = ∫ s in Set.Icc 0 G.horizon, |νg s - (u_m k).vaccine s| := by
            rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
        _ ≤ ∫ s in Set.Icc 0 G.horizon, ‖(u_m k).vaccine s - g s‖ :=
            integral_mono_ae h_int_ν h_int_g ((ae_restrict_iff' measurableSet_Icc).mpr
              (Eventually.of_forall h_pt))
        _ ≤ δ := hg_int
    have hdiff_v := hdiff (v_g.toMeasurableControl hT) (u_m k) rfl t ht e
    have hbound : awareCostFrom G A k Z P_I (v_g.toMeasurableControl hT) 1 t e -
        awareCostFrom G A k Z P_I (u_m k) 1 t e ≤
        C * ∫ r in (0 : ℝ)..G.horizon, |νg r - (u_m k).vaccine r| :=
      (le_abs_self _).trans hdiff_v
    have hC_mul := mul_le_mul_of_nonneg_left h_l1_le hC_nn
    have hCδ : C * δ ≤ ε := by
      have hdiv_le : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc C * δ = (C / (C + 1)) * ε := by dsimp only [δ]; ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hdiv_le hε.le
        _ = ε := one_mul ε
    change awareValueFunction G A k Z P_I 1 t e ≤ awareCostFrom G A k Z P_I (u_m k) 1 t e + ε
    linarith
  exact le_antisymm h_le h_ge

/-- Clamped population-awareness FBODE characterization of mean-field Nash equilibria: any
solution `(u, p)` of `IsClampedAwareFBODESolution G A u p` whose feedback vaccination rule
`optVac G k u` is càdlàg on `[0, G.horizon]` induces an admissible `EpidemicControl G.horizon`
profile `uHat` forming an `IsAwareMFNE G A uHat Z p`, with
`u k e t = awareValueFunction G A k Z (compositeInfected G p) 1 t e` everywhere on
`[0, G.horizon]`. -/
theorem mfne_of_isClampedAwareFBODESolution {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedAwareFBODESolution G A u p)
    (hcad : ∀ k, IsCadlag ((Set.Icc (0 : ℝ) G.horizon).domRestrict (optVac G k u))) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    ∃ uHat : Fin K → EpidemicControl G.horizon,
      (∀ k, (uHat k).social .S = clampedOptAlpha G k Z u ∧ (uHat k).social .I = G.guideline k .I ∧
        (uHat k).social .R = G.guideline k .R ∧ (uHat k).vaccine = optVac G k u) ∧
      IsAwareMFNE G A uHat Z p ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e : EpidemicState,
        u k e t = awareValueFunction G A k Z (compositeInfected G p) 1 t e) := by
  obtain ⟨u_m, hu_m, hα_cont⟩ := measurableControl_of_isClampedAware hsol
  obtain ⟨h_ver_le, h_ver_eq⟩ := verification_of_isClampedAware hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let uHat : Fin K → EpidemicControl G.horizon := fun k ↦
    { social := (u_m k).social
      social_continuousOn := fun e ↦ by
        cases e
        · exact hα_cont k
        · rw [show (u_m k).social .I = G.guideline k .I from funext fun s ↦ (hu_m k s).2.1]
          exact G.guideline_continuousOn k .I
        · rw [show (u_m k).social .R = G.guideline k .R from funext fun s ↦ (hu_m k s).2.2.1]
          exact G.guideline_continuousOn k .R
      social_mem_Icc := (u_m k).social_mem_Icc
      vaccine := optVac G k u
      vaccine_cadlag := hcad k
      vaccine_cont_right := optVac_continuousWithinAt_horizon G k
        (continuousOn_of_ac_zero hT (hsol.1 k .S)) (hsol.2.2.1 k .S)
      vaccine_mem_Icc := fun t _ ↦ optVac_mem_Icc G k u t }
  have hp_flow : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      p k t = controlledStateFlow G k (Z k) ((uHat k).toMeasurableControl hT) (G.initDist k) t :=
    stateFlow_eq_of_isClampedAware hsol fun k t ↦
      ⟨(hu_m k t).1, (hu_m k t).2.1, (hu_m k t).2.2.1, rfl⟩
  have hZ_eq : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      Z k t = meanFieldAggregate G (fun l ↦ (uHat l).social .I) p t k := fun k t _ ↦ by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change G.connectivity k l * G.guideline l .I t * p l t .I * G.groupMass l =
      G.connectivity k l * (u_m l).social .I t * p l t .I * G.groupMass l
    rw [(hu_m l t).2.1]
  have h_opt : ∀ k, ∀ v : EpidemicControl G.horizon,
      awareTotalCost G A k Z (compositeInfected G p) ((uHat k).toMeasurableControl hT) 1 ≤
        awareTotalCost G A k Z (compositeInfected G p) (v.toMeasurableControl hT) 1 := by
    intro k v
    simp only [awareTotalCost_def]
    refine Finset.sum_le_sum fun e₀ _ ↦ mul_le_mul_of_nonneg_left ?_
      ((G.initDist_mem_simplex k).1 e₀)
    have h0 := Set.left_mem_Icc.mpr hT
    rw [h_ver_eq k 0 h0 e₀ ((uHat k).toMeasurableControl hT) fun s ↦
      ⟨(hu_m k s).1, (hu_m k s).2.1, (hu_m k s).2.2.1, rfl⟩]
    exact h_ver_le k 0 h0 e₀ (v.toMeasurableControl hT)
  refine ⟨uHat, fun k ↦ ⟨funext fun s ↦ (hu_m k s).1, funext fun s ↦ (hu_m k s).2.1,
    funext fun s ↦ (hu_m k s).2.2.1, rfl⟩, ⟨hp_flow, hZ_eq, h_opt⟩,
    awareValueFunction_eq_of_isClampedAwareFBODESolution G A hsol⟩

/-- Unclamped population-awareness FBODE characterization when optimal susceptible socialization
controls remain inside `[0, 1]` on `[0, G.horizon]` and `optVac G k u` is càdlàg. -/
theorem mfne_of_isAwareFBODESolution_of_mem_Icc {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsAwareFBODESolution G A u p)
    (hmem : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      unclampedOptAlpha G k (fun j s ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p s j)
        u t ∈ Set.Icc (0 : ℝ) 1)
    (hcad : ∀ k, IsCadlag ((Set.Icc (0 : ℝ) G.horizon).domRestrict (optVac G k u))) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    ∃ uHat : Fin K → EpidemicControl G.horizon,
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, (uHat k).social .S t = unclampedOptAlpha G k Z u t) ∧
      (∀ k, (uHat k).social .I = G.guideline k .I ∧ (uHat k).social .R = G.guideline k .R ∧
        (uHat k).vaccine = optVac G k u) ∧
      IsAwareMFNE G A uHat Z p ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e : EpidemicState,
        u k e t = awareValueFunction G A k Z (compositeInfected G p) 1 t e) := by
  obtain ⟨uHat, huHat_eq, hmfne, hval⟩ := mfne_of_isClampedAwareFBODESolution G A
    (isClampedAwareFBODESolution_of_isAwareFBODESolution hsol hmem) hcad
  refine ⟨uHat, fun k t ht ↦ ?_,
    fun k ↦ ⟨(huHat_eq k).2.1, (huHat_eq k).2.2.1, (huHat_eq k).2.2.2⟩, hmfne, hval⟩
  rw [(huHat_eq k).1]; exact clampedOptAlpha_eq_unclamped G k (hmem k t ht)

end Characterization

end Papers.arxiv_2604_22946
