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
public import Papers.arxiv_2604_22946.ValueRegularity

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Clamped FBODE Characterization, Short-Time Unclamped Equivalence, and Bang-Bang Structure

Qualitative properties of clamped FBODE solutions (`IsClampedFBODESolution`), HJB verification
and mean-field Nash equilibrium characterization (`mfne_of_isClampedFBODESolution`), short-time
equivalence with the unclamped FBODE (`IsFBODESolution`) below `shortTimeThreshold`, strict
positivity of the mean-field aggregate under `ModelRegularity`, and the at-most one-jump
bang-bang vaccination characterization (`charac_bang_bang`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Qualitative clamped FBODE structure**: `simplex_of_isClampedFBODESolution`,
  `uR_eq_zero_of_isClampedFBODESolution`, `uI_eq_explicit_of_isClampedFBODESolution`,
  `uS_lt_uI_of_isClampedFBODESolution`, `optVac_threshold_of_isClampedFBODESolution`.
- **HJB verification & Theorem 2.2**: `hjb_verification_clamped`,
  `mfne_of_isClampedFBODESolution`, `mfne_of_isFBODESolution_of_mem_Icc`, `shortTimeThreshold`,
  `shortTimeThreshold_def`, `shortTimeThreshold_le`, `shortTimeThreshold_pos`,
  `isFBODESolution_of_isClampedFBODESolution_shortTime`.
- **Lemma 2.4 & Theorem 2.5**: `pos_Z_of_isClampedFBODESolution`, `charac_bang_bang`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Theorem 2.2 (`\label{thm:full_characterization}`, lines 305–350):
  `hjb_verification_clamped`, `mfne_of_isClampedFBODESolution`,
  `mfne_of_isFBODESolution_of_mem_Icc`, `isFBODESolution_of_isClampedFBODESolution_shortTime`.
- Assumption 2.3 & Lemma 2.4 (`\label{assu:model_regularity}`,
  lines 353–381): `pos_Z_of_isClampedFBODESolution`.
- Theorem 2.5 (`\label{thm:charac_bang_bang}`, lines 383–418): `charac_bang_bang`.

## Formalization Notes

Statement discrepancy in Theorem 2.2 (`\label{thm:full_characterization}`, eq. (311) of
`arXiv:2604.22946`): the unclamped socialization formula
`λ_t^{k,S} + β^k Z_t^k (u_t^k(S) - u_t^k(I)) / (2 c_λ^k)` can become negative outside `[0, 1]`
over a sufficiently long horizon (verified in `UnclampedCounterexample.lean`). Clamping onto
`[0, 1]` recovers the sharp equivalence (`mfne_of_isClampedFBODESolution`), while short-time
containment holds below `shortTimeThreshold`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

/-! ### Clamped FBODE Analysis, HJB Verification, and Theorem 2.2 -/

section ClampedFBODECharacterization

private lemma sum_mul_matrix_mul_eq {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (v : ι → ℝ)
    (i : ι) : ∑ j, (A * B) i j * v j = ∑ k, A i k * ∑ j, B k j * v j := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm

private lemma continuousOn_ac {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} {T : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 T) (hT : 0 ≤ T) : ContinuousOn f (Set.Icc 0 T) := by
  simpa only [Set.uIcc_of_le hT] using hf.continuousOn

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
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      (by simpa only [abs_zero] using continuous_abs.continuousAt.tendsto (x := (0 : ℝ)) :
        Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax_le : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0 <;> [rw [max_eq_right h0, abs_zero]; rw [max_eq_left h0]]
      exact abs_nonneg h
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hmax_le hmax_le (abs_nonneg _) (abs_nonneg _))
      (inv_nonneg.mpr (abs_nonneg h))).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul])
  · rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hr] with s hs; simp [max_eq_left hs.le])

private lemma hasDerivAt_comp_sq_max_zero {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (max (f s) 0) ^ 2) (2 * max (f t) 0 * f') t :=
  (hasDerivAt_sq_max_zero (f t)).comp t hf

private lemma hasDerivAt_comp_sq_min_zero {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (min (f s) 0) ^ 2) (2 * min (f t) 0 * f') t := by
  have heq : (fun s : ℝ ↦ (min (f s) 0) ^ 2) = (fun s : ℝ ↦ (max (-f s) 0) ^ 2) := by
    ext s; rw [min_zero_eq_neg_max_neg, neg_sq]
  exact heq ▸ (hasDerivAt_comp_sq_max_zero hf.neg).congr_deriv
    (by dsimp only [Pi.neg_apply]; rw [min_zero_eq_neg_max_neg]; ring)

private lemma absContinuousOnInterval_sq_max_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (max (f t) 0) ^ 2) a b := by
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf.continuousOn
  let M₀ : ℝ := max M 0
  have hlip : LipschitzOnWith (Real.toNNReal (2 * M₀)) (fun s : ℝ ↦ (max s 0) ^ 2)
      (Set.Icc (-M₀) M₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg zero_le_two (le_max_right M 0)),
      show (max x 0) ^ 2 - (max y 0) ^ 2 = (max x 0 + max y 0) * (max x 0 - max y 0) by ring,
      abs_mul]
    have h1 : |max x 0 + max y 0| ≤ 2 * M₀ := by
      rw [abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
      linarith [max_le hx.2 (le_max_right M 0), max_le hy.2 (le_max_right M 0)]
    exact mul_le_mul h1 (abs_max_zero_sub_le x y) (abs_nonneg _)
      (mul_nonneg zero_le_two (le_max_right M 0))
  exact hlip.comp_absolutelyContinuousOnInterval (fun t ht ↦
    abs_le.mp (by simpa only [Real.norm_eq_abs] using (hM t ht).trans (le_max_left M 0))) hf

private lemma absContinuousOnInterval_sq_min_zero {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (min (f t) 0) ^ 2) a b := by
  have heq : (fun t ↦ (min (f t) 0) ^ 2) = (fun t ↦ (max (-f t) 0) ^ 2) := by
    ext t; rw [min_zero_eq_neg_max_neg, neg_sq]
  exact heq ▸ absContinuousOnInterval_sq_max_zero hf.neg

private lemma integral_sub_of_ac_ae {a b t : ℝ} {f f' : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hat : a ≤ t) (htb : t ≤ b)
    (hd : ∀ᵐ s ∂volume.restrict (Set.Icc a b), HasDerivAt f (f' s) s) :
    ∫ s in a..t, f' s = f t - f a := by
  have hsub : uIcc a t ⊆ uIcc a b :=
    uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le (hat.trans htb) ▸ ⟨hat, htb⟩)
  refine (hf.mono hsub).integral_eq_sub_of_ae_hasDerivAt ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with s hs hm
  rw [uIoc_of_le hat] at hm; exact hs ⟨hm.1.le, hm.2.trans htb⟩

private lemma eq_zero_on_Icc_of_ae_deriv_le_mul {a b C : ℝ} (hab : a ≤ b)
    {E E' : ℝ → ℝ} (hE_ac : AbsolutelyContinuousOnInterval E a b)
    (hEa : E a = 0) (hEnn : ∀ t ∈ Set.Icc a b, 0 ≤ E t)
    (hE_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc a b), HasDerivAt E (E' t) t ∧ E' t ≤ C * E t) :
    ∀ t ∈ Set.Icc a b, E t = 0 := by
  have hE'_u : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt E (E' t) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hE_deriv] with t ht hmem
    rw [uIoc_of_le hab] at hmem; exact (ht (Ioc_subset_Icc_self hmem)).1
  have hE'_int := hE_ac.intervalIntegrable_of_ae_hasDerivAt hE'_u
  have hgr : ∀ t ∈ Set.Icc a b, E t ≤ 0 + ∫ s in a..t, max C 0 * E s := fun t ht ↦ by
    have hftc := integral_sub_of_ac_ae hE_ac ht.1 ht.2 (hE_deriv.mono fun _ h ↦ h.1)
    have hsub : uIcc a t ⊆ uIcc a b := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hab ▸ ht)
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

private lemma hasDerivAt_p_vec {p : ℝ → EuclideanSpace ℝ EpidemicState}
    {vS vI vR t : ℝ} (hS : HasDerivAt (fun s ↦ p s .S) vS t)
    (hI : HasDerivAt (fun s ↦ p s .I) vI t) (hR : HasDerivAt (fun s ↦ p s .R) vR t) :
    HasDerivAt p (WithLp.toLp 2 (fun e : EpidemicState ↦ match e with
      | .S => vS | .I => vI | .R => vR)) t := by
  have hpi : HasDerivAt (fun s (e : EpidemicState) ↦ p s e)
      (fun e : EpidemicState ↦ match e with | .S => vS | .I => vI | .R => vR) t := by
    rw [hasDerivAt_pi]; intro e; cases e <;> assumption
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : EpidemicState ↦ ℝ)).symm.hasFDerivAt
    |>.comp_hasDerivAt t hpi

private lemma continuousOn_Z_of_ac {K : ℕ} (G : MultiPopSIR K)
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hp : ∀ l, AbsolutelyContinuousOnInterval (p l) 0 G.horizon) (k : Fin K) :
    ContinuousOn (fun t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k)
      (Set.Icc (0 : ℝ) G.horizon) :=
  continuousOn_finsetSum _ fun l _ ↦
    ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul
      ((PiLp.continuous_apply 2 (fun _ : EpidemicState ↦ ℝ) .I).comp_continuousOn
        (continuousOn_ac (hp l) G.horizon_pos.le))).mul continuousOn_const

private lemma continuousOn_clampedOptAlpha {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) (k : Fin K) :
    ContinuousOn (clampedOptAlpha G k
      (fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l) u)
      (Set.Icc (0 : ℝ) G.horizon) :=
  (continuous_subtype_val.comp (continuous_projIcc (a := (0 : ℝ)) (b := 1))).comp_continuousOn
    ((G.guideline_continuousOn k .S).add
      (((continuousOn_const.mul (continuousOn_Z_of_ac G hsol.2.1 k)).mul
        ((continuousOn_ac (hsol.1 k .S) G.horizon_pos.le).sub
          (continuousOn_ac (hsol.1 k .I) G.horizon_pos.le))).div_const _))

private lemma pS_nonneg_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .S := by
  rcases hsol with ⟨_, hp_ac, _, hp0, hp_deriv, _⟩
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  intro k
  obtain ⟨MZ, hMZ⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_Z_of_ac G hp_ac k)
  let C : ℝ := 2 * (G.transmissionRate k * max MZ 0 + G.vaccineEfficacy k)
  have hE_d : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
      HasDerivAt (fun s ↦ (min (p k s .S) 0) ^ 2) (2 * min (p k t .S) 0 *
        (-(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * p k t .S) -
          G.vaccineEfficacy k * optVac G k u t * p k t .S)) t ∧
      2 * min (p k t .S) 0 *
        (-(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * p k t .S) -
          G.vaccineEfficacy k * optVac G k u t * p k t .S) ≤ C * (min (p k t .S) 0) ^ 2 := by
    filter_upwards [hp_deriv k, ae_restrict_mem measurableSet_Icc] with t hdt ht
    refine ⟨hasDerivAt_comp_sq_min_zero hdt.1, ?_⟩
    rcases le_total (p k t .S) 0 with hpt | hpt
    · rw [min_eq_left hpt]
      have hα := clampedOptAlpha_mem_Icc G k Z u t
      have h1 : |clampedOptAlpha G k Z u t * Z k t| ≤ max MZ 0 := by
        rw [abs_mul, abs_of_nonneg hα.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hα.2).trans ((hMZ t ht).trans (le_max_left _ 0))
      have h2 : -(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t) ≤
          G.transmissionRate k * max MZ 0 := by
        rw [mul_assoc]
        exact (neg_le_abs _).trans ((abs_mul _ _).trans_le <| by
          rw [abs_of_pos (G.transmissionRate_pos k)]
          exact mul_le_mul_of_nonneg_left h1 (G.transmissionRate_pos k).le)
      have hrate : -(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t +
          G.vaccineEfficacy k * optVac G k u t) ≤
          G.transmissionRate k * max MZ 0 + G.vaccineEfficacy k := by
        linarith [mul_nonneg (G.vaccineEfficacy_pos k).le (optVac_mem_Icc G k u t).1,
          (G.vaccineEfficacy_pos k).le]
      rw [show 2 * p k t .S * (-(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t *
            p k t .S) - G.vaccineEfficacy k * optVac G k u t * p k t .S) =
          2 * (-(G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t +
            G.vaccineEfficacy k * optVac G k u t)) * (p k t .S) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrate zero_le_two) (sq_nonneg _)
    · simp only [min_eq_right hpt, mul_zero, zero_mul, zero_pow two_ne_zero, le_refl]
  have hE0 : (min (p k 0 .S) 0) ^ 2 = 0 := by
    rw [hp0 k, min_eq_right ((G.initDist_mem_simplex k).1 .S), zero_pow two_ne_zero]
  have hpS_ac := (EuclideanSpace.proj (𝕜 := ℝ) EpidemicState.S).lipschitzWith
    |>.comp_absolutelyContinuousOnInterval (hp_ac k)
  exact fun t ht ↦ min_eq_right_iff.mp (sq_eq_zero_iff.mp (eq_zero_on_Icc_of_ae_deriv_le_mul
    G.horizon_pos.le (absContinuousOnInterval_sq_min_zero hpS_ac) hE0
    (fun _ _ ↦ sq_nonneg _) hE_d t ht))

private lemma pI_nonneg_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p)
    (hS_nn : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .S) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .I := by
  rcases hsol with ⟨_, hp_ac, _, hp0, hp_deriv, _⟩
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  have hT := G.horizon_pos.le
  have hpI_ac (k : Fin K) := (EuclideanSpace.proj (𝕜 := ℝ) EpidemicState.I).lipschitzWith
    |>.comp_absolutelyContinuousOnInterval (hp_ac k)
  have hS_bdd : ∃ MS, 0 ≤ MS ∧ ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t .S ≤ MS := by
    have hp1 (k : Fin K) : ∃ M, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t .S ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((PiLp.continuous_apply 2 (fun _ : EpidemicState ↦ ℝ) .S).comp_continuousOn
          (continuousOn_ac (hp_ac k) hT))
      exact ⟨M, fun t ht ↦ (le_abs_self _).trans <| by
        have hMt := hM t ht; dsimp only [Function.comp_apply] at hMt; rwa [Real.norm_eq_abs] at hMt⟩
    choose Mk hMk using hp1
    let _ : Nonempty (Fin K) := G.nonempty_groups
    exact ⟨max (Finset.univ.sup' Finset.univ_nonempty Mk) 0, le_max_right _ _, fun k t ht ↦
      (hMk k t ht).trans ((Finset.le_sup' Mk (Finset.mem_univ k)).trans (le_max_left _ _))⟩
  obtain ⟨MS, hMS_nn, hMS⟩ := hS_bdd
  let M₀ : ℝ := G.maxTransmissionRate * MS * (1 + K)
  let E : ℝ → ℝ := fun t ↦ ∑ k : Fin K, (min (p k t .I) 0) ^ 2
  have hE_ac : AbsolutelyContinuousOnInterval E 0 G.horizon := by
    change AbsolutelyContinuousOnInterval
      (fun t ↦ ∑ j ∈ (Finset.univ : Finset (Fin K)), (min (p j t .I) 0) ^ 2) 0 G.horizon
    induction (Finset.univ : Finset (Fin K)) using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using
        (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
    | @insert k s hk ih =>
      refine ((absContinuousOnInterval_sq_min_zero (hpI_ac k)).add ih).congr fun t _ ↦ ?_
      simp only [Pi.add_apply, Finset.sum_insert hk]; rfl
  have h_ae_all : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon), ∀ k,
      HasDerivAt (fun s ↦ p k s .I) (G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t *
        p k t .S - G.recoveryRate k * p k t .I) t :=
    ae_all_iff.mpr fun k ↦ (hp_deriv k).mono fun _ h ↦ h.2.1
  let E' : ℝ → ℝ := fun t ↦ ∑ k : Fin K, 2 * min (p k t .I) 0 *
    (G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * p k t .S -
      G.recoveryRate k * p k t .I)
  have hE_d : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
      HasDerivAt E (E' t) t ∧ E' t ≤ M₀ * E t := by
    filter_upwards [h_ae_all, ae_restrict_mem measurableSet_Icc] with t hdt ht
    refine ⟨HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_comp_sq_min_zero (hdt k), ?_⟩
    let y : Fin K → ℝ := fun l ↦ -min (p l t .I) 0
    have hy_nn : ∀ l, 0 ≤ y l := fun l ↦ neg_nonneg.mpr (min_le_right _ _)
    have hZ_lower (k : Fin K) : -Z k t ≤ ∑ l : Fin K, G.groupMass l * y l := by
      have hsum : ∑ l : Fin K, G.groupMass l * min (p l t .I) 0 ≤ Z k t :=
        Finset.sum_le_sum fun l _ ↦ by
          have hc1 := G.connectivity_mem_Icc k l; have hg1 := G.guideline_mem_Ioc l .I t ht
          have hcoef_le := (mul_le_of_le_one_right hc1.1 hg1.2).trans hc1.2
          rcases le_total (p l t .I) 0 with hpl | hpl
          · rw [min_eq_left hpl]
            linarith [mul_le_mul_of_nonpos_right hcoef_le
              (mul_nonpos_of_nonneg_of_nonpos (G.groupMass_pos l).le hpl)]
          · rw [min_eq_right hpl, mul_zero]
            exact mul_nonneg (mul_nonneg (mul_nonneg hc1.1 hg1.1.le) hpl) (G.groupMass_pos l).le
      exact (neg_le_neg hsum).trans_eq (by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring)
    have hterm_le (k : Fin K) : 2 * min (p k t .I) 0 *
        (G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * p k t .S -
          G.recoveryRate k * p k t .I) ≤
        (G.maxTransmissionRate * MS) * ∑ l : Fin K, G.groupMass l * (2 * y k * y l) := by
      set α := clampedOptAlpha G k Z u t
      have hα := clampedOptAlpha_mem_Icc G k Z u t
      have hsum_nn : 0 ≤ ∑ l : Fin K, G.groupMass l * y l :=
        Finset.sum_nonneg fun l _ ↦ mul_nonneg (G.groupMass_pos l).le (hy_nn l)
      have hαZ : α * (-Z k t) ≤ ∑ l : Fin K, G.groupMass l * y l := by
        by_cases hneg : 0 ≤ -Z k t
        · exact (mul_le_of_le_one_left hneg hα.2).trans (hZ_lower k)
        · exact (mul_nonpos_of_nonneg_of_nonpos hα.1 (not_le.mp hneg).le).trans hsum_nn
      have hfront_nn := mul_nonneg (mul_nonneg zero_le_two (hy_nn k))
        (mul_nonneg (G.transmissionRate_pos k).le (hS_nn k t ht))
      have hβS := mul_le_mul (G.transmissionRate_le_max k) (hMS k t ht) (hS_nn k t ht)
        G.maxTransmissionRate_pos.le
      have h1 : 2 * min (p k t .I) 0 * (G.transmissionRate k * α * Z k t * p k t .S) ≤
          (G.maxTransmissionRate * MS) * ∑ l : Fin K, G.groupMass l * (2 * y k * y l) := by
        have hs2 := (mul_le_mul_of_nonneg_left hαZ hfront_nn).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hβS (mul_nonneg zero_le_two (hy_nn k))) hsum_nn)
        rw [show 2 * min (p k t .I) 0 * (G.transmissionRate k * α * Z k t * p k t .S) =
          (2 * y k * (G.transmissionRate k * p k t .S)) * (α * (-Z k t)) by dsimp only [y]; ring]
        refine hs2.trans_eq ?_
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hrec := mul_nonneg (mul_nonneg zero_le_two (G.recoveryRate_pos k).le)
        (sq_nonneg (min (p k t .I) 0))
      have hrec_eq : 2 * min (p k t .I) 0 * (G.transmissionRate k * α * Z k t * p k t .S -
            G.recoveryRate k * p k t .I) =
          2 * min (p k t .I) 0 * (G.transmissionRate k * α * Z k t * p k t .S) -
            2 * G.recoveryRate k * (min (p k t .I) 0) ^ 2 := by
        rcases le_total (p k t .I) 0 with hpt | hpt <;>
          [rw [min_eq_left hpt]; rw [min_eq_right hpt]] <;> ring
      linarith
    have hE_eq : ∑ l : Fin K, y l ^ 2 = E t := by
      exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [y]; ring
    have hsum_y_le : ∑ l : Fin K, G.groupMass l * y l ^ 2 ≤ E t :=
      hE_eq ▸ Finset.sum_le_sum fun l _ ↦ mul_le_of_le_one_left (sq_nonneg _) (G.groupMass_le_one l)
    have hquad : ∑ k : Fin K, (G.maxTransmissionRate * MS) *
        ∑ l : Fin K, G.groupMass l * (2 * y k * y l) ≤ M₀ * E t := by
      have hmMS := mul_nonneg G.maxTransmissionRate_pos.le hMS_nn
      have h1 : (∑ k : Fin K, (G.maxTransmissionRate * MS) *
            ∑ l : Fin K, G.groupMass l * (2 * y k * y l)) ≤
          (G.maxTransmissionRate * MS) *
            ∑ k : Fin K, ∑ l : Fin K, G.groupMass l * (y k ^ 2 + y l ^ 2) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y k - y l)])
            (G.groupMass_pos l).le) hmMS
      have hsep : (∑ k : Fin K, ∑ l : Fin K, G.groupMass l * (y k ^ 2 + y l ^ 2)) =
          (∑ l : Fin K, G.groupMass l) * (∑ k : Fin K, y k ^ 2) +
          (K : ℝ) * ∑ l : Fin K, G.groupMass l * y l ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsep, G.groupMass_sum, one_mul, hE_eq] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsum_y_le (Nat.cast_nonneg K))) hmMS)).trans_eq
        (by dsimp only [M₀]; ring)
    exact (Finset.sum_le_sum fun k _ ↦ hterm_le k).trans hquad
  intro k t ht
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun k _ ↦ by
    rw [hp0 k, min_eq_right ((G.initDist_mem_simplex k).1 .I), zero_pow two_ne_zero]
  have hz := eq_zero_on_Icc_of_ae_deriv_le_mul hT hE_ac hE0
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_d t ht
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hz k (Finset.mem_univ k)))

/-- Along any clamped FBODE solution `(u, p)`, every group state distribution `p k t` remains in
`epidemicSimplex` for all `t ∈ [0, G.horizon]`, and consequently the mean-field aggregate `Z k t`
lies in `[0, G.maxAggregateBound]`. -/
theorem simplex_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
    (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t ∈ epidemicSimplex) ∧
    (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k ∈
        Set.Icc (0 : ℝ) G.maxAggregateBound) := by
  have hS_nn := pS_nonneg_of_isClampedFBODESolution G hsol
  have hI_nn := pI_nonneg_of_isClampedFBODESolution G hsol hS_nn
  rcases hsol with ⟨_, hp_ac, _, hp0, hp_deriv, _⟩
  have hT := G.horizon_pos.le
  have hp_coord_ac (k : Fin K) (e : EpidemicState) :=
    (EuclideanSpace.proj (𝕜 := ℝ) e).lipschitzWith.comp_absolutelyContinuousOnInterval (hp_ac k)
  have hR_nn : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ p k t .R := fun k t ht ↦ by
    have hftc :=
      integral_sub_of_ac_ae (hp_coord_ac k .R) ht.1 ht.2 ((hp_deriv k).mono fun _ h ↦ h.2.2)
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
        (G.recoveryRate k * p k s .I + G.vaccineEfficacy k * optVac G k u s * p k s .S) :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
        add_nonneg (mul_nonneg (G.recoveryRate_pos k).le (hI_nn k s hs_T))
          (mul_nonneg (mul_nonneg (G.vaccineEfficacy_pos k).le (optVac_mem_Icc G k u s).1)
            (hS_nn k s hs_T))
    change ∫ s in (0 : ℝ)..t, _ = p k t .R - p k 0 .R at hftc
    linarith [show 0 ≤ p k 0 .R from hp0 k ▸ (G.initDist_mem_simplex k).1 .R]
  have hsum_one : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∑ e : EpidemicState, p k t e = 1 := by
    intro k
    let S_fun : ℝ → ℝ := fun t ↦ ∑ e : EpidemicState, p k t e
    have hS_ac : AbsolutelyContinuousOnInterval S_fun 0 G.horizon :=
      (((hp_coord_ac k .S).add (hp_coord_ac k .I)).add (hp_coord_ac k .R)).congr fun t _ ↦ by
        simp only [S_fun, sum_epidemicState]; rfl
    obtain ⟨C, hC⟩ := hS_ac.const_of_ae_hasDerivAt_zero (by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hp_deriv k)] with t hdt ht
      have ht' := hdt (uIcc_of_le hT ▸ ht)
      exact ((ht'.1.add ht'.2.1).add ht'.2.2).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp only [S_fun, sum_epidemicState]; rfl)
        |>.congr_deriv (by ring))
    intro t ht
    have h0 : S_fun 0 = 1 := by dsimp only [S_fun]; rw [hp0 k]; exact (G.initDist_mem_simplex k).2
    exact (hC t (uIcc_of_le hT ▸ ht)).trans ((hC 0 left_mem_uIcc).symm.trans h0)
  have hsimp : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, p k t ∈ epidemicSimplex := fun k t ht ↦
    ⟨fun e ↦ by cases e <;> [exact hS_nn k t ht; exact hI_nn k t ht; exact hR_nn k t ht],
      hsum_one k t ht⟩
  exact ⟨hsimp, fun k t ht ↦
    ⟨meanFieldAggregate_nonneg G (fun l ↦ (G.guideline_mem_Ioc l .I t ht).1.le)
        (fun l ↦ (hsimp l t ht).1 .I) k,
      meanFieldAggregate_le_maxAggregateBound G
        (fun l ↦ ⟨(G.guideline_mem_Ioc l .I t ht).1.le, (G.guideline_mem_Ioc l .I t ht).2⟩)
        (fun l ↦ ⟨(hsimp l t ht).1 .I, ODE.coord_le_of_mem_massSimplex (hsimp l t ht) .I⟩) k⟩⟩

/-- Along any clamped FBODE solution `(u, p)`, the recovered value function `u k .R` vanishes
identically on `[0, G.horizon]`. -/
theorem uR_eq_zero_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .R t = 0 := by
  rcases hsol with ⟨hu_ac, _, huT, _, _, hu_deriv⟩
  intro k t ht
  obtain ⟨C, hC⟩ := (hu_ac k .R).const_of_ae_hasDerivAt_zero (by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_deriv k)] with s hs hmem
    exact (hs (uIcc_of_le G.horizon_pos.le ▸ hmem)).2.2)
  exact (hC t (uIcc_of_le G.horizon_pos.le ▸ ht)).trans
    ((hC G.horizon right_mem_uIcc).symm.trans (huT k .R))

/-- Along any clamped FBODE solution `(u, p)`, the infected value function `u k .I` has the exact
closed form `(c_I^k / γ^k) * (1 - exp (-γ^k * (G.horizon - t)))` on `[0, G.horizon]`. -/
theorem uI_eq_explicit_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      u k .I t = (G.infectionCost k / G.recoveryRate k) *
        (1 - Real.exp (-G.recoveryRate k * (G.horizon - t))) := by
  have huR := uR_eq_zero_of_isClampedFBODESolution G hsol
  rcases hsol with ⟨hu_ac, _, huT, _, _, hu_deriv⟩
  have hT := G.horizon_pos.le
  intro k t ht
  set γ := G.recoveryRate k; set cI := G.infectionCost k
  have hγ : γ ≠ 0 := (G.recoveryRate_pos k).ne'
  let φ : ℝ → ℝ := fun s ↦ (cI / γ) * (1 - Real.exp (-γ * (G.horizon - s)))
  have hφ_d (s : ℝ) : HasDerivAt φ (γ * φ s - cI) s := by
    have hsub : HasDerivAt (fun r : ℝ ↦ G.horizon - r) (-1) s := by
      simpa only [zero_sub] using (hasDerivAt_id' s).const_sub G.horizon
    have hlin : HasDerivAt (fun r : ℝ ↦ -γ * (G.horizon - r)) γ s := by
      convert hsub.const_mul (-γ) using 1; ring
    convert ((hasDerivAt_const s (1 : ℝ)).sub hlin.exp).const_mul (cI / γ) using 1
    dsimp only [φ]; field_simp [hγ]; ring
  let d : ℝ → ℝ := fun s ↦ (u k .I s - φ s) * Real.exp (-γ * s)
  have hd_ac : AbsolutelyContinuousOnInterval d 0 G.horizon :=
    ((hu_ac k .I).sub ((contDiff_const.mul (contDiff_const.sub ((contDiff_const.mul
      (contDiff_const.sub contDiff_id)).exp))).contDiffOn.absolutelyContinuousOnInterval)).mul
      (((contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval)
  obtain ⟨C, hC⟩ := hd_ac.const_of_ae_hasDerivAt_zero (by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_deriv k)] with s hs hmem
    have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := uIcc_of_le hT ▸ hmem
    have hd_uI : HasDerivAt (u k .I) (γ * u k .I s - cI) s := by
      have h0 := (hs hs_T).2.1; rwa [huR k s hs_T, sub_zero] at h0
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-γ * r)) (-γ * Real.exp (-γ * s)) s := by
      simpa only [mul_comm (Real.exp (-γ * s)) (-γ)] using
        ((hasDerivAt_id' s).const_mul (-γ) |>.congr_deriv (mul_one _)).exp
    exact ((hd_uI.sub (hφ_d s)).mul hexp_d).congr_deriv (by dsimp only [Pi.sub_apply]; ring))
  have hdT : d G.horizon = 0 := by simp [d, φ, huT k .I]
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((hC t (uIcc_of_le hT ▸ ht)).trans
    ((hC G.horizon right_mem_uIcc).symm.trans hdT))).resolve_right (Real.exp_pos _).ne')

/-- Along any clamped FBODE solution `(u, p)`, the susceptible value function stays strictly below
the infected value function on `[0, G.horizon)` without requiring `ModelRegularity`. -/
theorem uS_lt_uI_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
    ∀ k, ∀ t ∈ Set.Ico (0 : ℝ) G.horizon, u k .S t < u k .I t := by
  have huR := uR_eq_zero_of_isClampedFBODESolution G hsol
  have huI := uI_eq_explicit_of_isClampedFBODESolution G hsol
  rcases hsol with ⟨hu_ac, hp_ac, huT, _, _, hu_deriv⟩
  have hT := G.horizon_pos.le
  intro k t ht
  let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
  let a : ℝ → ℝ := fun s ↦ G.transmissionRate k * G.guideline k .S s * Z k s
  have ha_cont : ContinuousOn a (Set.Icc (0 : ℝ) G.horizon) :=
    (continuousOn_const.mul (G.guideline_continuousOn k .S)).mul (continuousOn_Z_of_ac G hp_ac k)
  have ha_int : IntervalIntegrable a volume 0 G.horizon := ha_cont.intervalIntegrable_of_Icc hT
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, a r
  let ψ : ℝ → ℝ := fun s ↦ (u k .I s - u k .S s) * Real.exp (-A s)
  have hA_ac := ha_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 G.horizon :=
    ((hu_ac k .I).sub (hu_ac k .S)).mul
      (hA_ac.neg.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  let g : ℝ → ℝ := fun s ↦
    -(G.infectionCost k * Real.exp (-G.recoveryRate k * (G.horizon - s)) * Real.exp (-A s))
  have hexp1 : ContinuousOn (fun s ↦ Real.exp (-G.recoveryRate k * (G.horizon - s)))
      (Set.Icc (0 : ℝ) G.horizon) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
      |>.continuousOn
  have hexp2 : ContinuousOn (fun s ↦ Real.exp (-A s)) (Set.Icc (0 : ℝ) G.horizon) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_ac hA_ac hT).neg
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) G.horizon) :=
    ((continuousOn_const (c := -G.infectionCost k)).mul (hexp1.mul hexp2)).congr
      fun s _ ↦ by simp only [g, Pi.mul_apply]; ring
  have h_ae : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon), deriv ψ s ≤ g s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneT : ∀ᵐ s : ℝ, s ≠ G.horizon := by simp [ae_iff, measure_singleton]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hu_deriv k), hne0, hneT] with
      s hds hs0 hsT hs_T
    have hs_oo : s ∈ Set.Ioo (0 : ℝ) G.horizon := ⟨hs_T.1.lt_of_ne' hs0, hs_T.2.lt_of_ne hsT⟩
    have hdA : HasDerivAt A (a s) s := intervalIntegral.integral_hasDerivAt_right
      (ha_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT ▸ hs_T)))
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (ha_cont.mono Ioo_subset_Icc_self) s
        hs_oo) (ha_cont.continuousAt (Icc_mem_nhds hs_oo.1 hs_oo.2))
    have hd_expA : HasDerivAt (fun r ↦ Real.exp (-A r)) (-a s * Real.exp (-A s)) s :=
      (hdA.neg.exp).congr_deriv (by simp [mul_comm])
    set α := clampedOptAlpha G k Z u s; set ν := optVac G k u s
    have hd_uI : HasDerivAt (u k .I) (G.recoveryRate k * u k .I s - G.infectionCost k) s := by
      have h1 := (hds hs_T).2.1; rwa [huR k s hs_T, sub_zero] at h1
    have hd_uS : HasDerivAt (u k .S) (-hamiltonian G k s .S (Z k s) α ν (fun e ↦ u k e s)) s := by
      convert (hds hs_T).1 using 1; simp only [hamiltonian_S]; ring
    have hdψ : HasDerivAt ψ ((G.recoveryRate k * u k .I s - G.infectionCost k +
        hamiltonian G k s .S (Z k s) α ν (fun e ↦ u k e s) - a s * (u k .I s - u k .S s)) *
          Real.exp (-A s)) s :=
      ((hd_uI.sub hd_uS).mul hd_expA).congr_deriv (by dsimp only [Pi.sub_apply]; ring)
    rw [hdψ.deriv]
    have hopt := hamiltonian_S_opt_le G k s (Z k s) (fun e ↦ u k e s)
      ⟨(G.guideline_mem_Ioc k .S s hs_T).1.le, (G.guideline_mem_Ioc k .S s hs_T).2⟩
      ⟨le_rfl, zero_le_one⟩
    have hvac_eq : ν =
        if G.vaccineCost k < G.vaccineEfficacy k * (u k .S s - u k .R s) then 1 else 0 := by
      rw [huR k s hs_T, sub_zero]; rfl
    have hα_eq : α = (Set.projIcc (0 : ℝ) 1 zero_le_one (G.guideline k .S s +
        G.transmissionRate k * Z k s * (u k .S s - u k .I s) / (2 * G.socialCost k)) : ℝ) := rfl
    rw [← hvac_eq, ← hα_eq] at hopt
    have hham_eval : hamiltonian G k s .S (Z k s) (G.guideline k .S s) 0 (fun e ↦ u k e s) =
        a s * (u k .I s - u k .S s) := by
      simp only [hamiltonian_S, sub_self, zero_pow two_ne_zero, mul_zero, add_zero, zero_mul, a]
    have huI_s : G.recoveryRate k * u k .I s - G.infectionCost k =
        -(G.infectionCost k * Real.exp (-G.recoveryRate k * (G.horizon - s))) := by
      rw [huI k s hs_T, ← mul_assoc, mul_div_cancel₀ _ (G.recoveryRate_pos k).ne']; ring
    have hg_eq : g s = (-(G.infectionCost k * Real.exp (-G.recoveryRate k * (G.horizon - s)))) *
        Real.exp (-A s) := by dsimp only [g]; ring
    rw [hg_eq]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos (-A s)).le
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
        simp only [g, neg_neg]
        exact mul_nonneg (mul_nonneg (G.infectionCost_pos k).le (Real.exp_pos _).le)
          (Real.exp_pos _).le)
      ⟨t, ⟨le_rfl, ht.2.le⟩, by
        simp only [g, neg_neg]
        exact mul_pos (mul_pos (G.infectionCost_pos k) (Real.exp_pos _)) (Real.exp_pos _)⟩
  have hψT : ψ G.horizon = 0 := by simp [ψ, huT k .I, huT k .S]
  rw [intervalIntegral.integral_neg] at hg_neg_pos
  exact sub_pos.mp (pos_of_mul_pos_left (by linarith) (Real.exp_pos (-A t)).le)

private lemma uS_le_threshold_of_le_at {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) (k : Fin K) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon)
    (hle : u k .S t₀ ≤ G.vaccineCost k / G.vaccineEfficacy k) :
    ∀ t ∈ Set.Icc t₀ G.horizon, u k .S t ≤ G.vaccineCost k / G.vaccineEfficacy k := by
  have hsimp := simplex_of_isClampedFBODESolution G hsol
  have huR := uR_eq_zero_of_isClampedFBODESolution G hsol
  have huSI := uS_lt_uI_of_isClampedFBODESolution G hsol
  rcases hsol with ⟨hu_ac, _, huT, _, _, hu_deriv⟩
  set θ : ℝ := G.vaccineCost k / G.vaccineEfficacy k
  let Z : Fin K → ℝ → ℝ := fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l
  have hsub : uIcc t₀ G.horizon ⊆ uIcc 0 G.horizon := by
    rw [uIcc_of_le ht₀.2, uIcc_of_le G.horizon_pos.le]; exact Set.Icc_subset_Icc_left ht₀.1
  have hE_ac := absContinuousOnInterval_sq_max_zero (((hu_ac k .S).mono hsub).sub
    ((LipschitzWith.const θ).lipschitzOnWith.absolutelyContinuousOnInterval))
  have hE0 : (max (u k .S t₀ - θ) 0) ^ 2 = 0 := by
    rw [max_eq_right (sub_nonpos.mpr hle), zero_pow two_ne_zero]
  let RHS : ℝ → ℝ := fun s ↦
    G.transmissionRate k * clampedOptAlpha G k Z u s * Z k s * (u k .S s - u k .I s) +
      G.vaccineEfficacy k * optVac G k u s * (u k .S s - u k .R s) -
      G.socialCost k * (G.guideline k .S s - clampedOptAlpha G k Z u s) ^ 2 -
      G.vaccineCost k * optVac G k u s
  have hE_d : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ G.horizon),
      HasDerivAt (fun r ↦ (max (u k .S r - θ) 0) ^ 2) (2 * max (u k .S s - θ) 0 * RHS s) s ∧
      2 * max (u k .S s - θ) 0 * RHS s ≤
        (2 * G.vaccineEfficacy k) * (max (u k .S s - θ) 0) ^ 2 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ht₀.1)
      (hu_deriv k), ae_restrict_mem measurableSet_Icc] with s hds hs
    have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.1.trans hs.1, hs.2⟩
    refine ⟨hasDerivAt_comp_sq_max_zero (hds.1.sub_const θ), ?_⟩
    rcases le_or_gt (u k .S s) θ with hle_s | hgt_s
    · simp only [max_eq_right (sub_nonpos.mpr hle_s), mul_zero, zero_mul, zero_pow two_ne_zero,
        le_refl]
    · have hs_lt_T : s < G.horizon := lt_of_le_of_ne hs.2 fun h ↦ by
        rw [h, huT k .S] at hgt_s
        linarith [div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)]
      have hopt_one : optVac G k u s = 1 := by
        change (if G.vaccineCost k < G.vaccineEfficacy k * u k .S s then 1 else 0) = 1
        exact ite_eq_left ((div_lt_iff₀' (G.vaccineEfficacy_pos k)).mp hgt_s)
      have h1 := mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le (clampedOptAlpha_mem_Icc G k Z u s).1)
          (hsimp.2 k s hs_T).1) (sub_nonpos.mpr (huSI k s ⟨hs_T.1, hs_lt_T⟩).le)
      have h2 := mul_nonneg (G.socialCost_pos k).le
        (sq_nonneg (G.guideline k .S s - clampedOptAlpha G k Z u s))
      have hκθ : G.vaccineEfficacy k * θ = G.vaccineCost k :=
        mul_div_cancel₀ _ (G.vaccineEfficacy_pos k).ne'
      dsimp only [RHS]
      rw [hopt_one, huR k s hs_T, sub_zero, mul_one, mul_one, max_eq_left (sub_pos.mpr hgt_s).le]
      nlinarith [sub_pos.mpr hgt_s]
  intro t ht
  have hz := eq_zero_on_Icc_of_ae_deriv_le_mul ht₀.2 hE_ac hE0 (fun _ _ ↦ sq_nonneg _) hE_d t ht
  dsimp only [Pi.sub_apply] at hz; linarith [le_max_left (u k .S t - θ) 0, sq_eq_zero_iff.mp hz]

/-- Along any clamped FBODE solution `(u, p)`, without requiring `ModelRegularity`, there exists
a switching time `t₁ ∈ [0, G.horizon)` such that `c_ν^k < κ^k * u k .S t ↔ t < t₁` on
`[0, G.horizon]`. -/
theorem optVac_threshold_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) (k : Fin K) :
    ∃ t₁ ∈ Set.Ico (0 : ℝ) G.horizon,
      ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        (G.vaccineCost k < G.vaccineEfficacy k * u k .S t ↔ t < t₁) := by
  have hT := G.horizon_pos
  set θ : ℝ := G.vaccineCost k / G.vaccineEfficacy k
  have hθ : 0 < θ := div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)
  have huS_cont := continuousOn_ac (hsol.1 k .S) hT.le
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
      linarith [uS_le_threshold_of_le_at G hsol k ht₁_mem.1 ht₁_mem.2 t ⟨not_lt.mp ht_ge, ht.2⟩],
    fun ht_lt ↦ by_contra fun hle ↦ not_le.mpr ht_lt (csInf_le hS_bdd ⟨ht, not_lt.mp hle⟩)⟩

private noncomputable def clampedFeedbackControl {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) (k : Fin K) : EpidemicControl G.horizon :=
  let Z : Fin K → ℝ → ℝ := fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l
  let α : EpidemicState → ℝ → ℝ := fun e t ↦ match e with
    | .S => clampedOptAlpha G k Z u t | .I => G.guideline k .I t | .R => G.guideline k .R t
  let hex := optVac_threshold_of_isClampedFBODESolution G hsol k
  EpidemicControl.ofContinuousUpperCut α
    (fun e ↦ by cases e <;> [exact continuousOn_clampedOptAlpha G hsol k;
      exact G.guideline_continuousOn k .I; exact G.guideline_continuousOn k .R])
    (fun e t ht ↦ by cases e <;> [exact clampedOptAlpha_mem_Icc G k Z u t;
      exact ⟨(G.guideline_mem_Ioc k .I t ht).1.le, (G.guideline_mem_Ioc k .I t ht).2⟩;
      exact ⟨(G.guideline_mem_Ioc k .R t ht).1.le, (G.guideline_mem_Ioc k .R t ht).2⟩])
    (fun t ↦ G.vaccineEfficacy k * u k .S t) (G.vaccineCost k) hex.choose_spec.1.2 hex.choose_spec.2

section HJBVerification
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def entryMatCLM (e₀ e : EpidemicState) : Matrix EpidemicState EpidemicState ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M e₀ e, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_apply_apply e₀ e }

private lemma hjb_verification_aux {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) (k : Fin K)
    (v : MeasurableControl G.horizon) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) G.horizon)
    (e₀ : EpidemicState) :
    u k e₀ t₀ ≤ costFrom G k (fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l)
      v t₀ e₀ ∧
    (v.social .S = clampedOptAlpha G k
        (fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l) u →
      v.social .I = G.guideline k .I → v.social .R = G.guideline k .R →
      v.vaccine = optVac G k u →
      u k e₀ t₀ = costFrom G k (fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l)
        v t₀ e₀) := by
  have hsimp := simplex_of_isClampedFBODESolution G hsol
  have huR := uR_eq_zero_of_isClampedFBODESolution G hsol
  rcases hsol with ⟨hu_ac, hp_ac, huT, _, _, hu_deriv⟩
  let Z : Fin K → ℝ → ℝ := fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l
  have hT := G.horizon_pos.le
  have hZ_cont := continuousOn_Z_of_ac G hp_ac k
  have hZ_int : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon) := hZ_cont.integrableOn_Icc
  have ha_gen := isLocallyIntegrableGenerator_agentGenerator G k hZ_int v
  let P := Matrix.markovEvolution (agentGenerator G k (Z k) v) t₀
  let Φ : ℝ → ℝ := fun s ↦ ∑ e : EpidemicState, P s e₀ e * u k e s
  have hP_ac := Matrix.absolutelyContinuousOnInterval_markovEvolution ha_gen ht₀.1 ht₀.2
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ t₀ G.horizon := by
    have hsub : uIcc t₀ G.horizon ⊆ uIcc 0 G.horizon := by
      rw [uIcc_of_le ht₀.2, uIcc_of_le hT]; exact Set.Icc_subset_Icc_left ht₀.1
    have ht (e : EpidemicState) :=
      ((entryMatCLM e₀ e).lipschitzWith.comp_absolutelyContinuousOnInterval hP_ac).mul
        ((hu_ac k e).mono hsub)
    exact ((ht .S).add (ht .I)).add (ht .R) |>.congr fun s _ ↦ by
      simp only [Φ, entryMatCLM, sum_epidemicState]; rfl
  let alphaHat : EpidemicState → ℝ → ℝ := fun e s ↦ match e with
    | .S => clampedOptAlpha G k Z u s | .I => G.guideline k .I s | .R => G.guideline k .R s
  let D : ℝ → ℝ := fun s ↦ ∑ e' : EpidemicState, P s e₀ e' *
    (hamiltonian G k s e' (Z k s) (v.social e' s) (v.vaccine s) (fun e ↦ u k e s) -
      hamiltonian G k s e' (Z k s) (alphaHat e' s) (optVac G k u s) (fun e ↦ u k e s) -
      runningCost G k s e' (v.social e' s) (v.vaccine s))
  have hΦ_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ G.horizon), HasDerivAt Φ (D s) s := by
    have hsub : Set.Icc t₀ G.horizon ⊆ Set.Icc (0 : ℝ) G.horizon := Set.Icc_subset_Icc_left ht₀.1
    filter_upwards [Matrix.ae_hasDerivAt_markovEvolution ha_gen ht₀.1 ht₀.2,
      ae_restrict_of_ae_restrict_of_subset hsub (hu_deriv k),
      ae_restrict_of_ae_restrict_of_subset hsub (agentGenerator_ae_eq G k
        (hZ_cont.aestronglyMeasurable measurableSet_Icc) (fun s hs ↦ (hsimp.2 k s hs).1) v),
      ae_restrict_mem measurableSet_Icc] with s hdsP hdsu hs_gen _
    have hdu_e (e : EpidemicState) : HasDerivAt (u k e)
        (-hamiltonian G k s e (Z k s) (alphaHat e s) (optVac G k u s) (fun e' ↦ u k e' s)) s := by
      cases e
      · convert hdsu.1 using 1; simp only [alphaHat, hamiltonian_S]; ring
      · convert hdsu.2.1 using 1; simp only [alphaHat, hamiltonian_I]; ring
      · convert hdsu.2.2 using 1
        simp only [alphaHat, hamiltonian_R, sub_self, zero_pow two_ne_zero, neg_zero]
    refine (HasDerivAt.fun_sum fun e _ ↦
      (((entryMatCLM e₀ e).hasFDerivAt.comp_hasDerivAt s hdsP).mul (hdu_e e))).congr_deriv ?_
    have hham (e' : EpidemicState) :
        (∑ e : EpidemicState, agentGenerator G k (Z k) v s e' e * u k e s) +
          runningCost G k s e' (v.social e' s) (v.vaccine s) =
        hamiltonian G k s e' (Z k s) (v.social e' s) (v.vaccine s) (fun e ↦ u k e s) := by
      rw [hs_gen]
      cases e' <;> simp only [hamiltonian_S, hamiltonian_I, hamiltonian_R, sum_epidemicState,
        epidemicMatrix_SS, epidemicMatrix_SI, epidemicMatrix_SR, epidemicMatrix_IS,
        epidemicMatrix_II, epidemicMatrix_IR, epidemicMatrix_RS, epidemicMatrix_RI,
        epidemicMatrix_RR, runningCost_S, runningCost_I, runningCost_R] <;> ring
    change (∑ e : EpidemicState, ((P s * agentGenerator G k (Z k) v s) e₀ e * u k e s +
      P s e₀ e * (-hamiltonian G k s e (Z k s) (alphaHat e s) (optVac G k u s)
        (fun e' ↦ u k e' s)))) = D s
    rw [Finset.sum_add_distrib, sum_mul_matrix_mul_eq (P s) _ _ e₀, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e' _ ↦ by rw [← mul_add]; congr 1; linarith [hham e']
  have hD_u : ∀ᵐ s, s ∈ uIoc t₀ G.horizon → HasDerivAt Φ (D s) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΦ_deriv] with s hs hm
    rw [uIoc_of_le ht₀.2] at hm; exact hs (Ioc_subset_Icc_self hm)
  have hftc := hΦ_ac.integral_eq_sub_of_ae_hasDerivAt hD_u
  have hΦ0 : Φ t₀ = u k e₀ t₀ := by
    cases e₀ <;> simp [Φ, P, Matrix.markovEvolution_self, sum_epidemicState]
  have hΦT : Φ G.horizon = 0 := Finset.sum_eq_zero fun e _ ↦ by simp [huT k e]
  have hc_int := intervalIntegrable_costIntegrand G k hZ_int v ht₀.1 le_rfl ht₀.2 le_rfl e₀
  constructor
  · have h_ge_neg : (∫ s in t₀..G.horizon, -(∑ e : EpidemicState,
        P s e₀ e * runningCost G k s e (v.social e s) (v.vaccine s))) ≤
        ∫ s in t₀..G.horizon, D s := by
      refine intervalIntegral.integral_mono_ae_restrict ht₀.2 hc_int.neg
        (hΦ_ac.intervalIntegrable_of_ae_hasDerivAt hD_u) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht₀.1.trans hs.1, hs.2⟩
      have hstoc := Matrix.isStochasticMatrix_markovEvolution ha_gen ht₀.1 hs.1
      change -(∑ e' : EpidemicState,
        P s e₀ e' * runningCost G k s e' (v.social e' s) (v.vaccine s)) ≤ D s
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun e' _ ↦ ?_
      have hdiff_nn :
          hamiltonian G k s e' (Z k s) (alphaHat e' s) (optVac G k u s) (fun e ↦ u k e s) ≤
          hamiltonian G k s e' (Z k s) (v.social e' s) (v.vaccine s) (fun e ↦ u k e s) := by
        cases e'
        · have hopt := hamiltonian_S_opt_le G k s (Z k s) (fun e ↦ u k e s)
            (v.social_mem_Icc .S s hs_T) (v.vaccine_mem_Icc s hs_T)
          have hvac_eq : optVac G k u s =
              if G.vaccineCost k < G.vaccineEfficacy k * (u k .S s - u k .R s) then 1 else 0 := by
            rw [huR k s hs_T, sub_zero]; rfl
          have hα_eq : alphaHat .S s = (Set.projIcc (0 : ℝ) 1 zero_le_one (G.guideline k .S s +
              G.transmissionRate k * Z k s * (u k .S s - u k .I s) /
                (2 * G.socialCost k)) : ℝ) := rfl
          rwa [← hvac_eq, ← hα_eq] at hopt
        · simpa [alphaHat] using hamiltonian_I_opt_le G k s (Z k s) (fun e ↦ u k e s)
            (v.social .I s) (v.vaccine s)
        · simpa [alphaHat] using hamiltonian_R_opt_le G k s (Z k s) (fun e ↦ u k e s)
            (v.social .R s) (v.vaccine s)
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) (hstoc.nonneg e₀ e')
    rw [intervalIntegral.integral_neg] at h_ge_neg
    change u k e₀ t₀ ≤ ∫ s in t₀..G.horizon, ∑ e : EpidemicState,
      P s e₀ e * runningCost G k s e (v.social e s) (v.vaccine s)
    linarith
  · intro hS hI hR hν
    have heq_int : (∫ s in t₀..G.horizon, D s) = ∫ s in t₀..G.horizon,
        -(∑ e : EpidemicState, P s e₀ e * runningCost G k s e (v.social e s) (v.vaccine s)) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e' _ ↦ ?_
      have hham_zero :
          hamiltonian G k s e' (Z k s) (v.social e' s) (v.vaccine s) (fun e ↦ u k e s) -
          hamiltonian G k s e' (Z k s) (alphaHat e' s) (optVac G k u s) (fun e ↦ u k e s) = 0 := by
        cases e'
        · rw [show v.social .S s = alphaHat .S s by rw [hS],
            show v.vaccine s = optVac G k u s by rw [hν], sub_self]
        · rw [show v.social .I s = alphaHat .I s by rw [hI]]; simp [alphaHat, hamiltonian_I]
        · rw [show v.social .R s = alphaHat .R s by rw [hR]]; simp [alphaHat, hamiltonian_R]
      rw [hham_zero, zero_sub, mul_neg]
    rw [heq_int, intervalIntegral.integral_neg] at hftc
    change u k e₀ t₀ = ∫ s in t₀..G.horizon, ∑ e : EpidemicState,
      P s e₀ e * runningCost G k s e (v.social e s) (v.vaccine s)
    linarith

end HJBVerification

/-- **HJB verification theorem for clamped FBODE solutions**: along any `IsClampedFBODESolution`,
`u k e₀ t₀ ≤ costFrom G k Z v t₀ e₀` holds for every measurable control `v`, with equality at the
admissible `EpidemicControl G.horizon` synthesized from `(clampedOptAlpha, λ_I, λ_R, optVac)`. -/
theorem hjb_verification_clamped {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) (k : Fin K) :
    let Z : Fin K → ℝ → ℝ := fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l
    (∀ v : MeasurableControl G.horizon, ∀ t₀ ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e₀ : EpidemicState,
      u k e₀ t₀ ≤ costFrom G k Z v t₀ e₀) ∧
    ∃ uHat : EpidemicControl G.horizon,
      (uHat.social .S = clampedOptAlpha G k Z u ∧ uHat.social .I = G.guideline k .I ∧
        uHat.social .R = G.guideline k .R ∧ uHat.vaccine = optVac G k u) ∧
      (∀ t₀ ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e₀ : EpidemicState,
        u k e₀ t₀ = costFrom G k Z (uHat.toMeasurableControl G.horizon_pos.le) t₀ e₀) :=
  ⟨fun v _ ht₀ e₀ ↦ (hjb_verification_aux G hsol k v ht₀ e₀).1,
    clampedFeedbackControl G hsol k, ⟨rfl, rfl, rfl, rfl⟩, fun _ ht₀ e₀ ↦
      (hjb_verification_aux G hsol k
        ((clampedFeedbackControl G hsol k).toMeasurableControl G.horizon_pos.le) ht₀ e₀).2
        rfl rfl rfl rfl⟩

/-- **Mean-field Nash equilibrium characterization from clamped FBODEs**: any solution `(u, p)` of
`IsClampedFBODESolution G u p` induces an admissible `EpidemicControl G.horizon` profile `uHat`
satisfying `IsMFNE G uHat Z p`, with `u k e t = valueFunction G k Z t e` on `[0, G.horizon]`. -/
theorem mfne_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    ∃ uHat : Fin K → EpidemicControl G.horizon,
      (∀ k, (uHat k).social .S = clampedOptAlpha G k Z u ∧ (uHat k).social .I = G.guideline k .I ∧
        (uHat k).social .R = G.guideline k .R ∧ (uHat k).vaccine = optVac G k u) ∧
      IsMFNE G uHat Z p ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e : EpidemicState,
        u k e t = valueFunction G k Z t e) := by
  have hsimp := simplex_of_isClampedFBODESolution G hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let uHat : Fin K → EpidemicControl G.horizon := fun k ↦ clampedFeedbackControl G hsol k
  have hZ_cont (k : Fin K) := continuousOn_Z_of_ac G hsol.2.1 k
  have hZ_int (k : Fin K) : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon) :=
    (hZ_cont k).integrableOn_Icc
  have hp_flow : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      p k t = controlledStateFlow G k (Z k) ((uHat k).toMeasurableControl hT) (G.initDist k) t := by
    intro k t ht
    have ha_gen := isLocallyIntegrableGenerator_agentGenerator G k (hZ_int k)
      ((uHat k).toMeasurableControl hT)
    have h_ae := agentGenerator_ae_eq G k ((hZ_cont k).aestronglyMeasurable measurableSet_Icc)
      (fun s hs ↦ (hsimp.2 k s hs).1) ((uHat k).toMeasurableControl hT)
    have hp_d : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon), HasDerivAt (p k)
        (WithLp.toLp 2 (fun i ↦ ∑ j, p k s j * agentGenerator G k (Z k)
          ((uHat k).toMeasurableControl hT) s j i)) s := by
      filter_upwards [hsol.2.2.2.2.1 k, h_ae] with s hds hs_gen
      refine (hasDerivAt_p_vec hds.1 hds.2.1 hds.2.2).congr_deriv ?_
      ext i
      rw [hs_gen,
        show ((uHat k).toMeasurableControl hT).social .S s = clampedOptAlpha G k Z u s from rfl,
        show ((uHat k).toMeasurableControl hT).vaccine s = optVac G k u s from rfl]
      cases i <;> simp only [sum_epidemicState, epidemicMatrix_SS, epidemicMatrix_SI,
        epidemicMatrix_SR, epidemicMatrix_IS, epidemicMatrix_II, epidemicMatrix_IR,
        epidemicMatrix_RS, epidemicMatrix_RI, epidemicMatrix_RR] <;> ring
    exact Matrix.eqOn_markovFlow_of_ac ha_gen hT (hsol.2.1 k) (hsol.2.2.2.1 k) hp_d ht
  have h_ver := fun k ↦ hjb_verification_clamped G hsol k
  have h_opt : ∀ k, ∀ v : EpidemicControl G.horizon,
      totalCost G k Z ((uHat k).toMeasurableControl hT) ≤
        totalCost G k Z (v.toMeasurableControl hT) := fun k v ↦
    Finset.sum_le_sum fun e₀ _ ↦ mul_le_mul_of_nonneg_left (by
      have h0 := Set.left_mem_Icc.mpr hT
      rw [← (hjb_verification_aux G hsol k ((uHat k).toMeasurableControl hT) h0 e₀).2 rfl rfl rfl
        rfl]
      exact (h_ver k).1 (v.toMeasurableControl hT) 0 h0 e₀) ((G.initDist_mem_simplex k).1 e₀)
  refine ⟨uHat, fun k ↦ ⟨rfl, rfl, rfl, rfl⟩, ⟨hp_flow, fun _ _ _ ↦ rfl, h_opt⟩,
    fun k t ht e ↦ ?_⟩
  have hle_val : u k e t ≤ valueFunction G k Z t e :=
    le_csInf ⟨_, uHat k, rfl⟩ fun _ ⟨v, hv⟩ ↦
      hv ▸ (h_ver k).1 (v.toMeasurableControl hT) t ht e
  have hval_le : valueFunction G k Z t e ≤ u k e t := by
    rw [(hjb_verification_aux G hsol k ((uHat k).toMeasurableControl hT) ht e).2 rfl rfl rfl rfl]
    exact valueFunction_le_costFrom G k (hZ_int k) ht (uHat k) e
  exact le_antisymm hle_val hval_le

/-- **Unclamped FBODE characterization when optimal controls stay in `[0, 1]`**: if `(u, p)` solves
the unclamped FBODE `IsFBODESolution G u p` and `unclampedOptAlpha` remains inside `[0, 1]` on
`[0, G.horizon]`, then `(u, p)` yields a mean-field Nash equilibrium with value function `u`. -/
theorem mfne_of_isFBODESolution_of_mem_Icc {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsFBODESolution G u p)
    (hmem : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      unclampedOptAlpha G k (fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l)
        u t ∈ Set.Icc (0 : ℝ) 1) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    ∃ uHat : Fin K → EpidemicControl G.horizon,
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        (uHat k).social .S t = unclampedOptAlpha G k Z u t) ∧
      (∀ k, (uHat k).social .I = G.guideline k .I ∧ (uHat k).social .R = G.guideline k .R ∧
        (uHat k).vaccine = optVac G k u) ∧
      IsMFNE G uHat Z p ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, ∀ e : EpidemicState,
        u k e t = valueFunction G k Z t e) := by
  have hclamp : IsClampedFBODESolution G u p := by
    rcases hsol with ⟨hu_ac, hp_ac, huT, hp0, hp_deriv, hu_deriv⟩
    refine ⟨hu_ac, hp_ac, huT, hp0, fun k ↦ ?_, fun k ↦ ?_⟩
    · filter_upwards [hp_deriv k, ae_restrict_mem measurableSet_Icc] with t hdt ht
      simpa only [clampedOptAlpha_eq_unclamped G k (hmem k t ht)] using hdt
    · filter_upwards [hu_deriv k, ae_restrict_mem measurableSet_Icc] with t hdt ht
      simpa only [clampedOptAlpha_eq_unclamped G k (hmem k t ht)] using hdt
  obtain ⟨uHat, huHat_eq, hmfne, hval⟩ := mfne_of_isClampedFBODESolution G hclamp
  refine ⟨uHat, fun k t ht ↦ ?_, fun k ↦ ⟨(huHat_eq k).2.1, (huHat_eq k).2.2.1, (huHat_eq k).2.2.2⟩,
    hmfne, hval⟩
  rw [(huHat_eq k).1]; exact clampedOptAlpha_eq_unclamped G k (hmem k t ht)

/-- Explicit positive short-time horizon threshold depending on `min_{t ∈ [0, T]} λ_t^{k, S}`
under which `unclampedOptAlpha` automatically remains inside `[0, 1]` along any clamped FBODE
solution. -/
@[expose] noncomputable def shortTimeThreshold {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let _ : Nonempty (Fin K) := G.nonempty_groups
  Finset.univ.inf' Finset.univ_nonempty fun k ↦
    2 * G.socialCost k * sInf (G.guideline k .S '' Set.Icc (0 : ℝ) G.horizon) /
      (G.transmissionRate k * (G.maxAggregateBound + 1) * G.infectionCost k)

/-- Definitional expansion of `shortTimeThreshold G`. -/
theorem shortTimeThreshold_def {K : ℕ} (G : MultiPopSIR K) :
    shortTimeThreshold G =
      let _ : Nonempty (Fin K) := G.nonempty_groups
      Finset.univ.inf' Finset.univ_nonempty fun k ↦
        2 * G.socialCost k * sInf (G.guideline k .S '' Set.Icc (0 : ℝ) G.horizon) /
          (G.transmissionRate k * (G.maxAggregateBound + 1) * G.infectionCost k) := rfl

/-- For every group `k`, `shortTimeThreshold G` is bounded above by the group-`k` threshold ratio
`2 c_λ^k (inf_{t ∈ [0, T]} λ_t^{k, S}) / (β^k (Z̄ + 1) c_I^k)`. -/
theorem shortTimeThreshold_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    shortTimeThreshold G ≤
      2 * G.socialCost k * sInf (G.guideline k .S '' Set.Icc (0 : ℝ) G.horizon) /
        (G.transmissionRate k * (G.maxAggregateBound + 1) * G.infectionCost k) := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- The threshold `shortTimeThreshold G` is strictly positive for every `MultiPopSIR K`. -/
theorem shortTimeThreshold_pos {K : ℕ} (G : MultiPopSIR K) : 0 < shortTimeThreshold G := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  rw [shortTimeThreshold_def, Finset.lt_inf'_iff]
  intro k _
  obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, Set.left_mem_Icc.mpr G.horizon_pos.le⟩ (G.guideline_continuousOn k .S)
  have h_sInf : sInf (G.guideline k .S '' Set.Icc (0 : ℝ) G.horizon) = G.guideline k .S tmin :=
    le_antisymm (csInf_le ⟨0, fun _ ⟨t, ht, hteq⟩ ↦ hteq ▸ (G.guideline_mem_Ioc k .S t ht).1.le⟩
        ⟨tmin, htmin_mem, rfl⟩)
      (le_csInf ⟨_, tmin, htmin_mem, rfl⟩ fun _ ⟨_, ht, hteq⟩ ↦ hteq ▸ htmin ht)
  have hlam : 0 < sInf (G.guideline k .S '' Set.Icc (0 : ℝ) G.horizon) := by
    rw [h_sInf]; exact (G.guideline_mem_Ioc k .S tmin htmin_mem).1
  have h1 : (0 : ℝ) < G.maxAggregateBound + 1 := by linarith [G.maxAggregateBound_nonneg]
  exact div_pos (mul_pos (mul_pos two_pos (G.socialCost_pos k)) hlam)
    (mul_pos (mul_pos (G.transmissionRate_pos k) h1) (G.infectionCost_pos k))

/-- **Short-time unclamped equivalence**: if `G.horizon ≤ shortTimeThreshold G`, then along any
clamped FBODE solution `(u, p)`, `unclampedOptAlpha` automatically remains in `[0, 1]` on
`[0, G.horizon]`, so `(u, p)` is also a solution of the unclamped FBODE `IsFBODESolution G u p`. -/
theorem isFBODESolution_of_isClampedFBODESolution_shortTime {K : ℕ} (G : MultiPopSIR K)
    (hshort : G.horizon ≤ shortTimeThreshold G)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
    let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
    (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, unclampedOptAlpha G k Z u t ∈ Set.Icc (0 : ℝ) 1) ∧
    IsFBODESolution G u p := by
  have hsimp := simplex_of_isClampedFBODESolution G hsol
  have huI := uI_eq_explicit_of_isClampedFBODESolution G hsol
  have huSI := uS_lt_uI_of_isClampedFBODESolution G hsol
  have h_ver := fun k ↦ hjb_verification_clamped G hsol k
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  have hZ_int (k : Fin K) : IntegrableOn (Z k) (Set.Icc (0 : ℝ) G.horizon) :=
    (continuousOn_Z_of_ac G hsol.2.1 k).integrableOn_Icc
  have hmem : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      unclampedOptAlpha G k Z u t ∈ Set.Icc (0 : ℝ) 1 := by
    intro k t ht
    have hdiff_nonpos : u k .S t - u k .I t ≤ 0 := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [hsol.2.2.1 k .S, hsol.2.2.1 k .I, sub_self]
      · exact sub_nonpos.mpr (huSI k t ⟨ht.1, hlt⟩).le
    have huS_nn : 0 ≤ u k .S t := by
      rw [(h_ver k).2.choose_spec.2 t ht .S]; exact costFrom_nonneg G k (hZ_int k) _ ht .S
    have huI_le : u k .I t ≤ G.infectionCost k * G.horizon := by
      rw [huI k t ht]
      have h1 : 1 - Real.exp (-G.recoveryRate k * (G.horizon - t)) ≤
          G.recoveryRate k * (G.horizon - t) := by
        linarith [Real.add_one_le_exp (-G.recoveryRate k * (G.horizon - t))]
      have h2 := (mul_le_mul_of_nonneg_left h1
        (div_pos (G.infectionCost_pos k) (G.recoveryRate_pos k)).le).trans_eq
        (by field_simp [(G.recoveryRate_pos k).ne'] :
          (G.infectionCost k / G.recoveryRate k) * (G.recoveryRate k * (G.horizon - t)) =
            G.infectionCost k * (G.horizon - t))
      exact h2.trans (mul_le_mul_of_nonneg_left (sub_le_self G.horizon ht.1)
        (G.infectionCost_pos k).le)
    have h_ub : unclampedOptAlpha G k Z u t ≤ 1 := by
      change G.guideline k .S t +
        G.transmissionRate k * Z k t * (u k .S t - u k .I t) / (2 * G.socialCost k) ≤ 1
      linarith [(G.guideline_mem_Ioc k .S t ht).2, div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (G.transmissionRate_pos k).le
          (hsimp.2 k t ht).1) hdiff_nonpos) (mul_pos two_pos (G.socialCost_pos k)).le]
    have h_lb : 0 ≤ unclampedOptAlpha G k Z u t := by
      have h1_pos : (0 : ℝ) < G.maxAggregateBound + 1 := by linarith [G.maxAggregateBound_nonneg]
      have hden_pos := mul_pos (mul_pos (G.transmissionRate_pos k) h1_pos) (G.infectionCost_pos k)
      have hmul_le := (le_div_iff₀ hden_pos).mp (hshort.trans (shortTimeThreshold_le G k))
      have h_bdd : BddBelow (G.guideline k .S '' Set.Icc (0 : ℝ) G.horizon) :=
        ⟨0, fun _ ⟨s, hs, hseq⟩ ↦ hseq ▸ (G.guideline_mem_Ioc k .S s hs).1.le⟩
      have hsInf_le := csInf_le h_bdd ⟨t, ht, rfl⟩
      have hnum_le : G.transmissionRate k * Z k t * (u k .I t - u k .S t) ≤
          G.horizon * (G.transmissionRate k * (G.maxAggregateBound + 1) * G.infectionCost k) := by
        have h1 : G.transmissionRate k * Z k t ≤ G.transmissionRate k * (G.maxAggregateBound + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [(hsimp.2 k t ht).2]) (G.transmissionRate_pos k).le
        have h2 := mul_le_mul h1 (by linarith : u k .I t - u k .S t ≤ G.infectionCost k * G.horizon)
          (sub_nonneg.mpr (by linarith)) (mul_nonneg (G.transmissionRate_pos k).le h1_pos.le)
        linarith
      have hdiv_le : G.transmissionRate k * Z k t * (u k .I t - u k .S t) / (2 * G.socialCost k) ≤
          G.guideline k .S t :=
        (div_le_iff₀ (mul_pos two_pos (G.socialCost_pos k))).mpr (by
          linarith [mul_le_mul_of_nonneg_left hsInf_le (mul_pos two_pos (G.socialCost_pos k)).le])
      change 0 ≤ G.guideline k .S t +
        G.transmissionRate k * Z k t * (u k .S t - u k .I t) / (2 * G.socialCost k)
      linarith [show G.transmissionRate k * Z k t * (u k .S t - u k .I t) / (2 * G.socialCost k) =
        -(G.transmissionRate k * Z k t * (u k .I t - u k .S t) / (2 * G.socialCost k)) by ring]
    exact ⟨h_lb, h_ub⟩
  refine ⟨hmem, ?_⟩
  rcases hsol with ⟨hu_ac, hp_ac, huT, hp0, hp_deriv, hu_deriv⟩
  refine ⟨hu_ac, hp_ac, huT, hp0, fun k ↦ ?_, fun k ↦ ?_⟩
  · filter_upwards [hp_deriv k, ae_restrict_mem measurableSet_Icc] with t hdt ht
    have hcl := clampedOptAlpha_eq_unclamped G k (hmem k t ht); dsimp only [Z] at hcl
    simpa only [hcl] using hdt
  · filter_upwards [hu_deriv k, ae_restrict_mem measurableSet_Icc] with t hdt ht
    have hcl := clampedOptAlpha_eq_unclamped G k (hmem k t ht); dsimp only [Z] at hcl
    simpa only [hcl] using hdt

end ClampedFBODECharacterization

/-! ### Aggregate Positivity and At-Most One-Jump Bang-Bang Characterization -/

section PositivityAndBangBang

/-- Under `ModelRegularity G`, along any clamped FBODE solution `(u, p)`, the mean-field
aggregate `Z k t` is strictly positive for all `k` and `t ∈ [0, G.horizon]`. -/
theorem pos_Z_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
    ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      0 < meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k := by
  have hsimp := simplex_of_isClampedFBODESolution G hsol
  rcases hsol with ⟨_, hp_ac, _, hp0, hp_deriv, _⟩
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  have hT := G.horizon_pos.le
  have hpI_pos : ∀ l, 0 < G.initDist l .I → ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 < p l t .I := by
    intro l hl0 t ht
    let ψ : ℝ → ℝ := fun s ↦ p l s .I * Real.exp (G.recoveryRate l * s)
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 G.horizon :=
      ((EuclideanSpace.proj (𝕜 := ℝ) EpidemicState.I).lipschitzWith
        |>.comp_absolutelyContinuousOnInterval (hp_ac l)).mul
        (((contDiff_const.mul contDiff_id).exp).contDiffOn.absolutelyContinuousOnInterval)
    have hsub : uIcc 0 t ⊆ uIcc 0 G.horizon := uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT ▸ ht)
    have hftc := (hψ_ac.mono hsub).integral_deriv_eq_sub
    have hderiv_nn : ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) t), 0 ≤ deriv ψ s := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2)
        (hp_deriv l), ae_restrict_mem measurableSet_Icc] with s hds hs
      have hs_T : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨hs.1, hs.2.trans ht.2⟩
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (G.recoveryRate l * r))
          (G.recoveryRate l * Real.exp (G.recoveryRate l * s)) s := by
        simpa only [mul_comm (Real.exp (G.recoveryRate l * s)) (G.recoveryRate l)] using
          ((hasDerivAt_id' s).const_mul (G.recoveryRate l) |>.congr_deriv (mul_one _)).exp
      have hprod : HasDerivAt ψ ((G.transmissionRate l * clampedOptAlpha G l Z u s * Z l s *
          p l s .S) * Real.exp (G.recoveryRate l * s)) s :=
        (hds.2.1.mul hexp_d).congr_deriv (by ring)
      rw [hprod.deriv]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (G.transmissionRate_pos l).le
        (clampedOptAlpha_mem_Icc G l Z u s).1) (hsimp.2 l s hs_T).1) ((hsimp.1 l s hs_T).1 .S))
        (Real.exp_pos _).le
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, deriv ψ s := by
      simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_ae_restrict
        ht.1 intervalIntegrable_const (hψ_ac.mono hsub).intervalIntegrable_deriv hderiv_nn
    have hψ0 : ψ 0 = G.initDist l .I := by simp [ψ, hp0 l]
    exact pos_of_mul_pos_left (by linarith : 0 < ψ t) (Real.exp_pos _).le
  intro k t ht
  obtain ⟨l, hlI, hkl⟩ := hreg k
  exact lt_of_lt_of_le (mul_pos (mul_pos (mul_pos hkl (G.guideline_mem_Ioc l .I t ht).1)
      (hpI_pos l hlI t ht)) (G.groupMass_pos l))
    (Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (G.connectivity_mem_Icc k j).1 (G.guideline_mem_Ioc j .I t ht).1.le)
      ((hsimp.1 j t ht).1 .I)) (G.groupMass_pos j).le) (Finset.mem_univ l))

private lemma hasDerivWithinAt_uS_of_isClampedFBODESolution {K : ℕ} (G : MultiPopSIR K)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) (k : Fin K) :
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      HasDerivWithinAt (u k .S)
        (G.transmissionRate k * clampedOptAlpha G k
            (fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l) u t *
            meanFieldAggregate G (fun j ↦ G.guideline j .I) p t k * (u k .S t - u k .I t) +
          max (G.vaccineEfficacy k * u k .S t - G.vaccineCost k) 0 -
          G.socialCost k * (G.guideline k .S t - clampedOptAlpha G k
            (fun l s ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p s l) u t) ^ 2)
        (Set.Icc (0 : ℝ) G.horizon) t := by
  have huR := uR_eq_zero_of_isClampedFBODESolution G hsol
  have hT := G.horizon_pos.le
  let Z : Fin K → ℝ → ℝ := fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l
  let RHS : ℝ → ℝ := fun t ↦
    G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * (u k .S t - u k .I t) +
      max (G.vaccineEfficacy k * u k .S t - G.vaccineCost k) 0 -
      G.socialCost k * (G.guideline k .S t - clampedOptAlpha G k Z u t) ^ 2
  have hα_cont := continuousOn_clampedOptAlpha G hsol k
  have huS_cont := continuousOn_ac (hsol.1 k .S) hT
  have hRHS_cont : ContinuousOn RHS (Set.Icc (0 : ℝ) G.horizon) :=
    ((((continuousOn_const.mul hα_cont).mul (continuousOn_Z_of_ac G hsol.2.1 k)).mul
      (huS_cont.sub (continuousOn_ac (hsol.1 k .I) hT))).add
      ((continuous_id.max continuous_const).comp_continuousOn
        ((continuousOn_const.mul huS_cont).sub continuousOn_const))).sub
      (continuousOn_const.mul (((G.guideline_continuousOn k .S).sub hα_cont).pow 2))
  have h_ae_u :
      ∀ᵐ s ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon), HasDerivAt (u k .S) (RHS s) s := by
    filter_upwards [hsol.2.2.2.2.2 k, ae_restrict_mem measurableSet_Icc] with s hds hs_T
    refine hds.1.congr_deriv ?_
    have hvac_max : G.vaccineEfficacy k * optVac G k u s * (u k .S s - u k .R s) -
        G.vaccineCost k * optVac G k u s =
        max (G.vaccineEfficacy k * u k .S s - G.vaccineCost k) 0 := by
      rw [huR k s hs_T, sub_zero]
      change G.vaccineEfficacy k *
          (if G.vaccineCost k < G.vaccineEfficacy k * u k .S s then 1 else 0) * u k .S s -
          G.vaccineCost k *
            (if G.vaccineCost k < G.vaccineEfficacy k * u k .S s then 1 else 0) = _
      split_ifs with hlt
      · rw [mul_one, mul_one, max_eq_left (sub_pos.mpr hlt).le]
      · rw [mul_zero, zero_mul, mul_zero, sub_self, max_eq_right (sub_nonpos.mpr (not_lt.mp hlt))]
    dsimp only [RHS]; linarith
  have huS_int : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, u k .S t = u k .S 0 + ∫ s in (0 : ℝ)..t, RHS s :=
    fun t ht ↦ by linarith [integral_sub_of_ac_ae (hsol.1 k .S) ht.1 ht.2 h_ae_u]
  intro t ht
  have : Fact (t ∈ Set.Icc (0 : ℝ) G.horizon) := ⟨ht⟩
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Set.Icc (0 : ℝ) G.horizon)
      ((hRHS_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
      (hRHS_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hRHS_cont t ht)).const_add (u k .S 0)).congr huS_int (huS_int t ht)

/-- Under `ModelRegularity G`, along any clamped FBODE solution `(u, p)`, each `u k .S` crosses
`c_ν^k / κ^k` at most once on `[0, G.horizon]` with strictly negative derivative within
`[0, G.horizon]` at every crossing, and there exists `t₁ : Fin K → ℝ` in `[0, G.horizon)^K`
characterizing `optVac G k u` as `1_{t < t₁ k}` with `u k .S (t₁ k) = c_ν^k / κ^k` whenever
`c_ν^k / κ^k ≤ u k .S 0` and `t₁ k = 0`, `optVac = 0` whenever `u k .S 0 < c_ν^k / κ^k`. -/
theorem charac_bang_bang {K : ℕ} (G : MultiPopSIR K) (hreg : ModelRegularity G)
    {u : Fin K → EpidemicState → ℝ → ℝ} {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsClampedFBODESolution G u p) :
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
  have hposZ := pos_Z_of_isClampedFBODESolution G hreg hsol
  have huSI := uS_lt_uI_of_isClampedFBODESolution G hsol
  let Z : Fin K → ℝ → ℝ := fun l t ↦ meanFieldAggregate G (fun j ↦ G.guideline j .I) p t l
  have hderiv_neg : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      u k .S t = G.vaccineCost k / G.vaccineEfficacy k →
        ∃ d < 0, HasDerivWithinAt (u k .S) d (Set.Icc (0 : ℝ) G.horizon) t := by
    intro k t ht heq
    have hd := hasDerivWithinAt_uS_of_isClampedFBODESolution G hsol k t ht
    have ht_lt : t < G.horizon := lt_of_le_of_ne ht.2 fun h ↦ by
      rw [h, hsol.2.2.1 k .S] at heq
      linarith [div_pos (G.vaccineCost_pos k) (G.vaccineEfficacy_pos k)]
    have hmax0 : max (G.vaccineEfficacy k * u k .S t - G.vaccineCost k) 0 = 0 := by
      rw [heq, mul_div_cancel₀ _ (G.vaccineEfficacy_pos k).ne', sub_self, max_self]
    rw [hmax0, add_zero] at hd
    have hd_neg : G.transmissionRate k * clampedOptAlpha G k Z u t * Z k t * (u k .S t - u k .I t) -
        G.socialCost k * (G.guideline k .S t - clampedOptAlpha G k Z u t) ^ 2 < 0 := by
      rcases eq_or_lt_of_le (clampedOptAlpha_mem_Icc G k Z u t).1 with hα0 | hα_pos
      · rw [← hα0, mul_zero, zero_mul, zero_mul, zero_sub, sub_zero]
        exact neg_lt_zero.mpr (mul_pos (G.socialCost_pos k)
          (sq_pos_of_pos (G.guideline_mem_Ioc k .S t ht).1))
      · linarith [mul_neg_of_pos_of_neg (mul_pos (mul_pos (G.transmissionRate_pos k) hα_pos)
            (hposZ k t ht)) (sub_neg.mpr (huSI k t ⟨ht.1, ht_lt⟩)),
          mul_nonneg (G.socialCost_pos k).le
            (sq_nonneg (G.guideline k .S t - clampedOptAlpha G k Z u t))]
    exact ⟨_, hd_neg, hd⟩
  choose t₁ ht₁_mem ht₁_iff using fun k ↦ optVac_threshold_of_isClampedFBODESolution G hsol k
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
      have hev := hdb.limsup_slope_le hd
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨η, hη, hslope⟩ := hev
      set s₁ : ℝ := max (max a.1 (b.1 / 2)) (b.1 - η / 2)
      have hs₁_lt : s₁ < b.1 :=
        max_lt (max_lt hlt (half_lt_self (lt_of_le_of_lt a.2.1 hlt))) (by linarith)
      have hs₁_mem : s₁ ∈ Set.Icc (0 : ℝ) G.horizon :=
        ⟨a.2.1.trans ((le_max_left _ _).trans (le_max_left _ _)), hs₁_lt.le.trans b.2.2⟩
      have hsl := hslope (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_lt)]
        linarith [le_max_right (max a.1 (b.1 / 2)) (b.1 - η / 2)]) ⟨hs₁_mem, ne_of_lt hs₁_lt⟩
      rw [slope_def_field] at hsl
      have hs₁_gt : u k .S b.1 < u k .S s₁ := by_contra fun hle ↦
        by linarith [div_nonneg_of_nonpos (sub_nonpos.mpr (not_lt.mp hle)) (sub_neg.mpr hs₁_lt).le]
      have hs₁_lt_t₁ := (ht₁_iff k s₁ hs₁_mem).mp
        ((div_lt_iff₀' (G.vaccineEfficacy_pos k)).mp (hb ▸ hs₁_gt))
      exact not_le.mpr hs₁_lt_t₁ (ht₁_le_a.trans ((le_max_left _ _).trans (le_max_left _ _)))
    refine Set.encard_le_one_iff.mpr fun a b ha hb ↦ ?_
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact False.elim (h_ord a b ha hb hlt)
    · exact Subtype.ext heq
    · exact False.elim (h_ord b a hb ha hgt)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) G.horizon := Set.left_mem_Icc.mpr G.horizon_pos.le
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
      have huS_cont := continuousOn_ac (hsol.1 k .S) G.horizon_pos.le
      have hge_t₁ : G.vaccineCost k / G.vaccineEfficacy k ≤ u k .S (t₁ k) := by_contra fun hlt ↦ by
        set θ := G.vaccineCost k / G.vaccineEfficacy k
        obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousWithinAt_iff.mp (huS_cont (t₁ k) ht₁_Icc))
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
    refine ⟨ht₁0, fun t ht ↦ ?_⟩
    change (if G.vaccineCost k < G.vaccineEfficacy k * u k .S t then 1 else 0) = 0
    refine ite_eq_right fun hgt ↦ ?_
    have h2 := (ht₁_iff k t ht).mp hgt; rw [ht₁0] at h2; linarith [ht.1]

end PositivityAndBangBang

end Papers.arxiv_2604_22946
