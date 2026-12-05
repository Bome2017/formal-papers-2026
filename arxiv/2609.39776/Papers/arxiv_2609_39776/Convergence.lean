module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarui Zhang, Wei Feng, Chao Dong, Ning Ge,
   Qihui Wu, "Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation
   for Coordinating Heterogeneous Aircraft Swarms", arXiv:2609.39776 (v1),
   https://arxiv.org/abs/2609.39776. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39776.Algorithm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Global Linear Convergence and Termination of Algorithm 1

Step-length structural bounds, 1-step contraction, global linear primal suboptimality and stopping
duality-gap decay, limits, and unconditional finite-step `δ`-termination of `pdsdIter` from
Section I and Section III (Proposition 1 and Algorithm 1) of Jiarui Zhang,
Wei Feng, Chao Dong, Ning Ge, and Qihui Wu, *"Mission Efficiency Optimization in Low-Altitude
Economy: Adaptive Power Allocation for Coordinating Heterogeneous Aircraft Swarms"*
(`arXiv:2609.39776v1`), proved under standard Lean axioms.

## Main declarations

- **Step-length structural bounds and 1-step contraction**:
  `Papers.arxiv_2609_39776.hasDerivAt_subchannelRateDerivP_optimalAuxP4`,
  `Papers.arxiv_2609_39776.one_le_tildeSigma`,
  `Papers.arxiv_2609_39776.pdsdStepLength_eq_inv_two_tildeSigma`,
  `Papers.arxiv_2609_39776.pdsdStepLength_le_half`,
  `Papers.arxiv_2609_39776.optimalValueP4_hatP_sub_ge`,
  `Papers.arxiv_2609_39776.optimalRateP2_sub_optimalValueP4_nextP_le`.
- **Global linear decay, limits, and finite-step `δ`-termination**:
  `Papers.arxiv_2609_39776.optimalRateP2_sub_optimalValueP4_pdsdIter_le`,
  `Papers.arxiv_2609_39776.pdsdGap_pdsdIter_le_inv_step_mul_subopt`,
  `Papers.arxiv_2609_39776.pdsdGap_pdsdIter_le_linear`,
  `Papers.arxiv_2609_39776.tendsto_pdsdGap_zero`,
  `Papers.arxiv_2609_39776.exists_pdsdIter_gap_le`,
  `Papers.arxiv_2609_39776.exists_pdsdIter_certified_delta_optimal`,
  `Papers.arxiv_2609_39776.tendsto_optimalValueP4_pdsdIter`,
  `Papers.arxiv_2609_39776.tendsto_min_optimalValueP3_pdsdIter`.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2609.39776v1`), lines 65
(guaranteed convergence), 170–172 & 197 (Proposition 1 global linear convergence), and 246–272
(Algorithm 1 `\label{suanfa}` termination criterion).
-/

public section

namespace Papers.arxiv_2609_39776

open Filter Real Set
open scoped BigOperators Topology

section ReducedDerivativesAndAscent

private lemma reduced_root_bounds {K : Type*} (C : SwarmDownlink K) (k : K) {x : ℝ}
    (hx : 0 ≤ x) :
    let a : ℝ := (C.l k) ^ 2 / C.σSq
    let s : ℝ := Real.sqrt (1 + 4 * x * a)
    let r : ℝ := (1 + s) / 2
    1 ≤ s ∧ 1 ≤ r ∧ r ≤ s ∧ s ≤ 1 + 4 * x * a := by
  have ha_nn : 0 ≤ (C.l k) ^ 2 / C.σSq := div_nonneg (sq_nonneg _) C.hσSq_pos.le
  have h4xa : 0 ≤ 4 * x * ((C.l k) ^ 2 / C.σSq) := by positivity
  have hs_ge : 1 ≤ Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq)) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 4 * x * ((C.l k) ^ 2 / C.σSq))
  have hr_ge : 1 ≤ (1 + Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq))) / 2 := by linarith
  have hr_le : (1 + Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq))) / 2 ≤
      Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq)) := by linarith
  have hs_le : Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq)) ≤
      1 + 4 * x * ((C.l k) ^ 2 / C.σSq) := by
    calc Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq))
        = Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq)) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq)) *
            Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq)) :=
          mul_le_mul_of_nonneg_left hs_ge (Real.sqrt_nonneg _)
      _ = 1 + 4 * x * ((C.l k) ^ 2 / C.σSq) := by rw [← sq, Real.sq_sqrt (by linarith)]
  exact ⟨hs_ge, hr_ge, hr_le, hs_le⟩

/-- Second derivative of the reduced single-channel rate `p ↦ R_k(G_k(p), p)` for `x ≥ 0`. -/
theorem hasDerivAt_subchannelRateDerivP_optimalAuxP4 {K : Type*} (C : SwarmDownlink K)
    (k : K) {x : ℝ} (hx : 0 ≤ x) :
    let a : ℝ := (C.l k) ^ 2 / C.σSq
    let s : ℝ := Real.sqrt (1 + 4 * x * a)
    let r : ℝ := (1 + s) / 2
    HasDerivAt (fun y : ℝ ↦ subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ y) k) y)
      (-2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s)) x := by
  obtain ⟨_, hr_ge, _, _⟩ := reduced_root_bounds C k hx
  have hneg : -C.σSq / (4 * (C.l k) ^ 2) < x := by
    rw [neg_div]
    exact (neg_lt_zero.mpr (div_pos C.hσSq_pos
      (mul_pos (by norm_num) (sq_pos_of_pos (C.hl_pos k))))).trans_le hx
  let a : ℝ := (C.l k) ^ 2 / C.σSq
  let r : ℝ → ℝ := fun y ↦ (1 + Real.sqrt (1 + 4 * y * a)) / 2
  have hdisc_pos : 0 < 1 + 4 * x * a := by
    have ha_nn : 0 ≤ a := div_nonneg (sq_nonneg _) C.hσSq_pos.le
    positivity
  have hs_pos : 0 < Real.sqrt (1 + 4 * x * a) := Real.sqrt_pos.mpr hdisc_pos
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 + 4 * y * a) (4 * a) x := by
    have h := ((hasDerivAt_id x).const_mul (4 * a)).const_add 1
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [id]; ring)).congr_deriv (by ring)
  have hs_d : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 + 4 * y * a))
      (2 * a / Real.sqrt (1 + 4 * x * a)) x :=
    ((Real.hasDerivAt_sqrt hdisc_pos.ne').comp x hlin).congr_deriv
      (by field_simp [hs_pos.ne']; ring)
  have hr_d : HasDerivAt r (a / Real.sqrt (1 + 4 * x * a)) x :=
    ((hs_d.const_add 1).div_const 2).congr_deriv (by field_simp [hs_pos.ne'])
  have hr2_d : HasDerivAt (fun y ↦ (r y) ^ 2) (2 * r x * (a / Real.sqrt (1 + 4 * x * a))) x :=
    (hr_d.pow 2).congr_deriv (by ring)
  have hinv_d :
      HasDerivAt (fun y ↦ (C.B k * C.T / Real.log 2) * (a / (r y) ^ 2))
        (-2 * (C.B k * C.T / Real.log 2) * a ^ 2 /
          ((r x) ^ 3 * Real.sqrt (1 + 4 * x * a))) x := by
    have hq := (hr2_d.inv (pow_ne_zero 2 (lt_of_lt_of_le zero_lt_one hr_ge).ne')).const_mul
      ((C.B k * C.T / Real.log 2) * a)
    refine (hq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [Pi.inv_apply, div_eq_mul_inv, mul_assoc])).congr_deriv ?_
    have hr_ne : r x ≠ 0 := (lt_of_lt_of_le zero_lt_one hr_ge).ne'
    field_simp [hr_ne, hs_pos.ne']
  refine hinv_d.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hneg] with y hy
  have hdisc_y : 0 < 1 + 4 * y * a := by
    rw [Set.mem_Ioi, neg_div] at hy
    have h4l : 0 < 4 * (C.l k) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (C.hl_pos k))
    have hm := mul_lt_mul_of_pos_right (by linarith : 0 < y + C.σSq / (4 * (C.l k) ^ 2))
      (div_pos h4l C.hσSq_pos)
    have hs : (y + C.σSq / (4 * (C.l k) ^ 2)) * (4 * (C.l k) ^ 2 / C.σSq) = 1 + 4 * y * a := by
      dsimp only [a]; field_simp [C.hσSq_pos.ne', (C.hl_pos k).ne']; ring
    linarith
  have hry_pos : 0 < r y := by
    dsimp only [r]; linarith [Real.sqrt_pos.mpr hdisc_y]
  have hexp_y : Real.exp (optimalAuxP4 C (fun _ ↦ y) k) = r y := by
    rw [optimalAuxP4_apply]; dsimp only [r, a]
    rw [show 4 * y * (C.l k) ^ 2 / C.σSq = 4 * y * ((C.l k) ^ 2 / C.σSq) by ring]
    exact Real.exp_log hry_pos
  have hry_sq : (r y) ^ 2 - r y = y * a := by
    dsimp only [r]
    calc ((1 + Real.sqrt (1 + 4 * y * a)) / 2) ^ 2 - (1 + Real.sqrt (1 + 4 * y * a)) / 2
        = (Real.sqrt (1 + 4 * y * a) ^ 2 - 1) / 4 := by ring
      _ = y * a := by rw [Real.sq_sqrt hdisc_y.le]; ring
  have hexp_neg_y : Real.exp (-optimalAuxP4 C (fun _ ↦ y) k) = (r y)⁻¹ := by
    rw [Real.exp_neg, hexp_y]
  have hins_y : 1 + y * a * (r y)⁻¹ = r y := by
    rw [show y * a * (r y)⁻¹ = (y * a) / r y by ring, ← hry_sq]
    field_simp [hry_pos.ne']; ring
  rw [subchannelRateDerivP_def, hexp_neg_y]
  change C.B k * C.T * (C.l k) ^ 2 * (r y)⁻¹ * Real.logb 2 (Real.exp 1) /
      (C.σSq * (1 + y * a * (r y)⁻¹)) =
    (C.B k * C.T / Real.log 2) * (a / (r y) ^ 2)
  rw [hins_y, Real.logb, Real.log_exp]
  dsimp only [a]
  field_simp [C.hσSq_pos.ne', hry_pos.ne', (Real.log_pos one_lt_two).ne']

private lemma lambdaWP_le_coeff {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K)
    (k : K) :
    lambdaWP C ≤ C.B k * C.T / Real.log 2 := by
  have hle := (lambdaWP_le_of_isFeasibleP2 C (isFeasibleP2_zero_zero C)).trans
    (Finset.inf'_le (fun j ↦ subchannelRateHessWW C j ((0 : K → ℝ) j) ((0 : K → ℝ) j))
      (Finset.mem_univ k))
  have h0 : subchannelRateHessWW C k ((0 : K → ℝ) k) ((0 : K → ℝ) k) =
      C.B k * C.T / Real.log 2 := by
    rw [subchannelRateHessWW_def]
    simp [Real.logb, Real.log_exp, div_eq_mul_inv]
  rwa [← h0]

private lemma lambdaPW_le_coeff_sq {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K)
    (k : K) :
    lambdaPW C ≤ (C.B k * C.T / Real.log 2) * ((C.l k) ^ 2 / C.σSq) ^ 2 := by
  have hle := (lambdaPW_le_of_isFeasibleP2 C (isFeasibleP2_zero_zero C)).trans
    (Finset.inf'_le (fun j ↦ -subchannelRateHessPP C j ((0 : K → ℝ) j) ((0 : K → ℝ) j))
      (Finset.mem_univ k))
  have h0 : -subchannelRateHessPP C k ((0 : K → ℝ) k) ((0 : K → ℝ) k) =
      (C.B k * C.T / Real.log 2) * ((C.l k) ^ 2 / C.σSq) ^ 2 := by
    rw [subchannelRateHessPP_def, Real.logb, Real.log_exp]
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, zero_mul, add_zero, one_pow, mul_one]
    field_simp [C.hσSq_pos.ne', (Real.log_pos one_lt_two).ne']
  rwa [← h0]

/-- Universal lower bound `1 ≤ tildeSigma C` on the primal-dual coupling ratio
`\tilde{\sigma} = M_{\mathbf{w},\mathbf{p}}^2 / (\lambda_{\mathbf{w},\mathbf{p}}
\lambda_{\mathbf{p},\mathbf{w}})`. -/
theorem one_le_tildeSigma {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    1 ≤ tildeSigma C := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have h1 := lambdaWP_le_coeff C k₀
  have h2 := lambdaPW_le_coeff_sq C k₀
  have h3 : subchannelMixedBound C k₀ ≤ mixedNormBoundM C := by
    rw [mixedNormBoundM_eq_sup_bound]
    exact Finset.le_sup' (subchannelMixedBound C) (Finset.mem_univ k₀)
  have hwp_pos := lambdaWP_pos C
  have hpw_pos := lambdaPW_pos C
  have hprod_pos : 0 < lambdaWP C * lambdaPW C := mul_pos hwp_pos hpw_pos
  have hprod_le : lambdaWP C * lambdaPW C ≤ (mixedNormBoundM C) ^ 2 := by
    calc lambdaWP C * lambdaPW C
        ≤ (C.B k₀ * C.T / Real.log 2) *
            ((C.B k₀ * C.T / Real.log 2) * ((C.l k₀) ^ 2 / C.σSq) ^ 2) :=
          mul_le_mul h1 h2 hpw_pos.le
            (div_nonneg (mul_pos (C.hB_pos k₀) C.hT_pos).le (Real.log_pos one_lt_two).le)
      _ = (subchannelMixedBound C k₀) ^ 2 := by
          rw [subchannelMixedBound_def]; ring
      _ ≤ (mixedNormBoundM C) ^ 2 :=
          pow_le_pow_left₀ (subchannelMixedBound_pos C k₀).le h3 2
  rw [tildeSigma_def, one_le_div hprod_pos]
  exact hprod_le

/-- Exact formula `pdsdStepLength C = 1 / (2 * tildeSigma C)`. -/
theorem pdsdStepLength_eq_inv_two_tildeSigma {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) :
    pdsdStepLength C = 1 / (2 * tildeSigma C) := by
  rw [pdsdStepLength_def, min_eq_right]
  exact div_le_one_of_le₀ (by linarith [one_le_tildeSigma C])
    (mul_pos two_pos (tildeSigma_pos C)).le

/-- Upper bound `pdsdStepLength C ≤ 1 / 2` for the primal-dual step length. -/
theorem pdsdStepLength_le_half {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    pdsdStepLength C ≤ 1 / 2 := by
  rw [pdsdStepLength_eq_inv_two_tildeSigma]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_tildeSigma C])

private lemma reduced_smoothness_const_ge {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (k : K) :
    2 * (C.B k * C.T / Real.log 2) * ((C.l k) ^ 2 / C.σSq) ^ 2 ≤
      2 * tildeSigma C * lambdaPW C := by
  have hwp_pos := lambdaWP_pos C
  have hwp_le := lambdaWP_le_coeff C k
  have hM_ge : subchannelMixedBound C k ≤ mixedNormBoundM C := by
    rw [mixedNormBoundM_eq_sup_bound]
    exact Finset.le_sup' (subchannelMixedBound C) (Finset.mem_univ k)
  have hcoeff_pos : 0 < C.B k * C.T / Real.log 2 :=
    div_pos (mul_pos (C.hB_pos k) C.hT_pos) (Real.log_pos one_lt_two)
  have hsig_eq : tildeSigma C * lambdaPW C = (mixedNormBoundM C) ^ 2 / lambdaWP C := by
    rw [tildeSigma_def]
    field_simp [hwp_pos.ne', (lambdaPW_pos C).ne']
  have hrhs : (2 : ℝ) * tildeSigma C * lambdaPW C = 2 * ((mixedNormBoundM C) ^ 2 / lambdaWP C) := by
    rw [mul_assoc (2 : ℝ), hsig_eq]
  have h1 : (C.B k * C.T / Real.log 2) * ((C.l k) ^ 2 / C.σSq) ^ 2 =
      (subchannelMixedBound C k) ^ 2 / (C.B k * C.T / Real.log 2) := by
    rw [subchannelMixedBound_def]
    field_simp [(Real.log_pos one_lt_two).ne', C.hσSq_pos.ne']
  have h2 : (subchannelMixedBound C k) ^ 2 / (C.B k * C.T / Real.log 2) ≤
      (mixedNormBoundM C) ^ 2 / lambdaWP C :=
    div_le_div₀ (sq_nonneg _)
      (pow_le_pow_left₀ (subchannelMixedBound_pos C k).le hM_ge 2) hwp_pos hwp_le
  linarith

private lemma tangent_le_convex_hasDerivAt {S : Set ℝ} (_hS : Convex ℝ S) {f : ℝ → ℝ} {f' : ℝ}
    (hf : ConvexOn ℝ S f) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hf' : HasDerivAt f f' x) :
    f' * (y - x) ≤ f y - f x := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hsl := hf.le_slope_of_hasDerivAt hx hy hlt hf'
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsl
    exact hsl
  · simp
  · have hsl := hf.slope_le_of_hasDerivAt hy hx hgt hf'
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

private lemma subchannelRate_optimalAuxP4_convex_quadratic {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (k : K) :
    ConvexOn ℝ (Ici 0) (fun x : ℝ ↦
      subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x +
        (2 * tildeSigma C * lambdaPW C) / 2 * x ^ 2) := by
  let L : ℝ := 2 * tildeSigma C * lambdaPW C
  let g1 : ℝ → ℝ := fun x ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x
  let h : ℝ → ℝ := fun x ↦ g1 x + L / 2 * x ^ 2
  have h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt h
      (subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ x) k) x + L * x) x := fun x hx ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ y) k) y)
        (subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ x) k) x) x := by
      simpa [optimalAuxP4_apply] using hasDerivAt_subchannelRate_optimalAuxP4 C (fun _ ↦ x) k hx
    have hdq : HasDerivAt (fun y : ℝ ↦ L / 2 * y ^ 2) (L * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (L / 2)).congr_deriv (by ring)
    exact hd1.add hdq
  have h2 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (deriv h)
        (-2 * (C.B k * C.T / Real.log 2) * ((C.l k) ^ 2 / C.σSq) ^ 2 /
          (((1 + Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq))) / 2) ^ 3 *
            Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq))) + L) x := fun x hx ↦ by
    have hd2 := hasDerivAt_subchannelRateDerivP_optimalAuxP4 C k hx.le
    have hdl : HasDerivAt (fun y : ℝ ↦ L * y) L x := by simpa using (hasDerivAt_id x).const_mul L
    have hev : deriv h =ᶠ[𝓝 x]
        fun y ↦ subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ y) k) y + L * y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using (h1 y hy.le).deriv
    exact (hd2.add hdl).congr_of_eventuallyEq hev
  change ConvexOn ℝ (Ici 0) h
  refine convexOn_of_deriv2_nonneg (convex_Ici 0)
    (fun x hx ↦ (h1 x hx).continuousAt.continuousWithinAt) ?_ ?_ fun x hx ↦ ?_
  · rw [interior_Ici]
    exact fun x hx ↦ (h1 x hx.le).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact fun x hx ↦ (h2 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    rw [Function.iterate_succ_apply', Function.iterate_one, (h2 x hx).deriv]
    obtain ⟨hs_ge, hr_ge, _, _⟩ := reduced_root_bounds C k hx.le
    let a : ℝ := (C.l k) ^ 2 / C.σSq
    let s : ℝ := Real.sqrt (1 + 4 * x * a)
    let r : ℝ := (1 + s) / 2
    have hden_ge : 1 ≤ r ^ 3 * s :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr_ge) hs_ge
    have hnum_nn : 0 ≤ 2 * (C.B k * C.T / Real.log 2) * a ^ 2 := by
      have hBT : 0 ≤ C.B k * C.T / Real.log 2 :=
        div_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (Real.log_pos one_lt_two).le
      positivity
    have hdiv_le : 2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s) ≤ L :=
      (div_le_self hnum_nn hden_ge).trans (reduced_smoothness_const_ge C k)
    change -2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s) + L ≥ 0
    linarith [show -2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s) =
      -(2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s)) by ring]

private lemma segment_isFeasibleP2_of_optimalPowerP3 {K : Type*} [Fintype K] (C : SwarmDownlink K)
    {p : K → ℝ} (hp : IsFeasibleP2 C (optimalAuxP4 C p) p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsFeasibleP2 C (optimalAuxP4 C p)
      ((1 - t) • p + t • optimalPowerP3 C (optimalAuxP4 C p)) := by
  have hp_iff := isFeasibleP2_iff.mp hp
  have hq_feas := isFeasibleP2_optimalPowerP3_of_isFeasibleP2 C hp
  have hq_iff := isFeasibleP2_iff.mp hq_feas
  let q : K → ℝ := optimalPowerP3 C (optimalAuxP4 C p)
  have hcomb_nn : ∀ k, 0 ≤ ((1 - t) • p + t • q) k := fun k ↦
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp_iff.2.2.1 k))
      (mul_nonneg ht.1 (hq_iff.2.2.1 k))
  have hcomb_sum : ∑ k, ((1 - t) • p + t • q) k ≤ C.Pmax := by
    calc ∑ k, ((1 - t) • p + t • q) k
        = (1 - t) * ∑ k, p k + t * ∑ k, q k := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 - t) * C.Pmax + t * C.Pmax :=
          add_le_add (mul_le_mul_of_nonneg_left hp_iff.2.1 (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left hq_iff.2.1 ht.1)
      _ = C.Pmax := by ring
  have hcomb_oce : ∀ k, subchannelRate C k (optimalAuxP4 C p k) (((1 - t) • p + t • q) k) ≤ C.E k :=
    fun k ↦ by
      have hmax_nn : 0 ≤ max (p k) (q k) := (hp_iff.2.2.1 k).trans (le_max_left _ _)
      have hcomb_le : ((1 - t) • p + t • q) k ≤ max (p k) (q k) := by
        calc (1 - t) * p k + t * q k
            ≤ (1 - t) * max (p k) (q k) + t * max (p k) (q k) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht.2))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
          _ = max (p k) (q k) := by ring
      refine ((strictMonoOn_subchannelRate_p C k (optimalAuxP4 C p k)).monotoneOn
        (hcomb_nn k) hmax_nn hcomb_le).trans ?_
      rcases max_choice (p k) (q k) with hxy | hxy <;> rw [hxy]
      · exact hp_iff.1 k
      · exact hq_iff.1 k
  exact isFeasibleP2_iff.mpr ⟨hcomb_oce, hcomb_sum, hcomb_nn, hp_iff.2.2.2⟩

private lemma neg_subchannelRate_convex_segment {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {p : K → ℝ} (hp : IsFeasibleP2 C (optimalAuxP4 C p) p) (k : K) :
    let w : K → ℝ := optimalAuxP4 C p
    let q : K → ℝ := optimalPowerP3 C w
    ConvexOn ℝ (Icc (min (p k) (q k)) (max (p k) (q k)))
      (fun x : ℝ ↦ -subchannelRate C k (w k) x - (lambdaPW C / 2) * x ^ 2) := by
  let w : K → ℝ := optimalAuxP4 C p
  let q : K → ℝ := optimalPowerP3 C w
  let a : ℝ := min (p k) (q k)
  let b : ℝ := max (p k) (q k)
  have hq_feas := isFeasibleP2_optimalPowerP3_of_isFeasibleP2 C hp
  have hp0 : 0 ≤ p k := (isFeasibleP2_iff.mp hp).2.2.1 k
  have hq0 : 0 ≤ q k := (isFeasibleP2_iff.mp hq_feas).2.2.1 k
  have ha0 : 0 ≤ a := le_min hp0 hq0
  have hlt : ∀ {x : ℝ}, a ≤ x → -C.σSq * Real.exp (w k) / (C.l k) ^ 2 < x := fun {x} hx ↦ by
    rw [neg_mul, neg_div]
    exact (neg_lt_zero.mpr (div_pos (mul_pos C.hσSq_pos (Real.exp_pos _))
      (sq_pos_of_pos (C.hl_pos k)))).trans_le (ha0.trans hx)
  let f : ℝ → ℝ := fun x ↦ -subchannelRate C k (w k) x - (lambdaPW C / 2) * x ^ 2
  have h1 : ∀ x ∈ Icc a b, HasDerivAt f (-subchannelRateDerivP C k (w k) x - lambdaPW C * x) x :=
    fun x hx ↦ by
      have hd1 := (hasDerivAt_subchannelRate_p C k (hlt hx.1)).neg
      have hdq : HasDerivAt (fun y : ℝ ↦ (lambdaPW C / 2) * y ^ 2) (lambdaPW C * x) x :=
        ((hasDerivAt_pow 2 x).const_mul (lambdaPW C / 2)).congr_deriv (by ring)
      exact hd1.sub hdq
  have h2 : ∀ x ∈ Ioo a b,
      HasDerivAt (deriv f) (-subchannelRateHessPP C k (w k) x - lambdaPW C) x := fun x hx ↦ by
    have hd2 := (hasDerivAt_subchannelRateDerivP C k (hlt hx.1.le)).neg
    have hdl : HasDerivAt (fun y : ℝ ↦ lambdaPW C * y) (lambdaPW C) x := by
      simpa using (hasDerivAt_id x).const_mul (lambdaPW C)
    have hev : deriv f =ᶠ[𝓝 x] fun y ↦ -subchannelRateDerivP C k (w k) y - lambdaPW C * y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using
        (h1 y (Ioo_subset_Icc_self hy)).deriv
    exact (hd2.sub hdl).congr_of_eventuallyEq hev
  change ConvexOn ℝ (Icc a b) f
  refine convexOn_of_deriv2_nonneg (convex_Icc a b)
    (fun x hx ↦ (h1 x hx).continuousAt.continuousWithinAt) ?_ ?_ fun x hx ↦ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (h1 x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x hx ↦ (h2 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [Function.iterate_succ_apply', Function.iterate_one, (h2 x hx).deriv]
    have hab_lt : a < b := hx.1.trans hx.2
    have hpq_ne : p k ≠ q k := fun heq ↦ by
      dsimp only [a, b] at hab_lt
      rw [heq, min_self, max_self] at hab_lt
      exact lt_irrefl _ hab_lt
    have ht_mem : ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) * p k + t * q k = x := by
      by_cases hpq : p k < q k
      · have ha_eq : a = p k := min_eq_left hpq.le
        have hb_eq : b = q k := max_eq_right hpq.le
        rw [ha_eq, hb_eq] at hx
        let t : ℝ := (x - p k) / (q k - p k)
        have hden : 0 < q k - p k := sub_pos.mpr hpq
        refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hx.1.le) hden.le,
          (div_le_one hden).mpr (by linarith [hx.2])⟩, ?_⟩
        dsimp only [t]; field_simp [hden.ne']; ring
      · have hqp : q k < p k := lt_of_le_of_ne (le_of_not_gt hpq) hpq_ne.symm
        have ha_eq : a = q k := min_eq_right hqp.le
        have hb_eq : b = p k := max_eq_left hqp.le
        rw [ha_eq, hb_eq] at hx
        let t : ℝ := (p k - x) / (p k - q k)
        have hden : 0 < p k - q k := sub_pos.mpr hqp
        refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr hx.2.le) hden.le,
          (div_le_one hden).mpr (by linarith [hx.1])⟩, ?_⟩
        dsimp only [t]; field_simp [hden.ne']; ring
    obtain ⟨t, ht, htx⟩ := ht_mem
    have hfeas_t := segment_isFeasibleP2_of_optimalPowerP3 C hp ht
    have hpw := (lambdaPW_le_of_isFeasibleP2 C hfeas_t).trans
      (Finset.inf'_le (fun j ↦ -subchannelRateHessPP C j (w j)
        (((1 - t) • p + t • q) j)) (Finset.mem_univ k))
    have heq_coord : ((1 - t) • p + t • q) k = x := by simpa [smul_eq_mul] using htx
    rw [heq_coord] at hpw
    linarith

/-- One-step ascent inequality for `hatP`: for every `p` with `IsFeasibleP2 C (optimalAuxP4 C p) p`
and `β = pdsdStepLength C`, `g(hatP C β p) - g(p) ≥ β * (f(G(p)) - g(p))`. -/
theorem optimalValueP4_hatP_sub_ge {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K)
    {p : K → ℝ} (hp : IsFeasibleP2 C (optimalAuxP4 C p) p) :
    optimalValueP4 C (hatP C (pdsdStepLength C) p) - optimalValueP4 C p ≥
      pdsdStepLength C * (optimalValueP3 C (optimalAuxP4 C p) - optimalValueP4 C p) := by
  let β : ℝ := pdsdStepLength C
  let L : ℝ := 2 * tildeSigma C * lambdaPW C
  let w : K → ℝ := optimalAuxP4 C p
  let q : K → ℝ := optimalPowerP3 C w
  have hβ_pos : 0 < β := pdsdStepLength_pos C
  have hβ_le : β ≤ 1 := pdsdStepLength_le_one C
  have hβ_eq : β = 1 / (2 * tildeSigma C) := pdsdStepLength_eq_inv_two_tildeSigma C
  have hLβ : L * β = lambdaPW C := by
    dsimp only [L]; rw [hβ_eq]
    field_simp [(tildeSigma_pos C).ne']
  have hq_feas := isFeasibleP2_optimalPowerP3_of_isFeasibleP2 C hp
  have hp0 : ∀ k, 0 ≤ p k := (isFeasibleP2_iff.mp hp).2.2.1
  have hq0 : ∀ k, 0 ≤ q k := (isFeasibleP2_iff.mp hq_feas).2.2.1
  have hcoord_g : ∀ k : K,
      subchannelRate C k (optimalAuxP4 C (hatP C β p) k) (hatP C β p k) -
          subchannelRate C k (w k) (p k) ≥
        β * subchannelRateDerivP C k (w k) (p k) * (q k - p k) -
          (L / 2) * β ^ 2 * (q k - p k) ^ 2 := fun k ↦ by
    have hhat_mem : hatP C β p k ∈ Ici (0 : ℝ) := by
      rw [hatP_apply]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hβ_le) (hp0 k)) (mul_nonneg hβ_pos.le (hq0 k))
    have hconv := subchannelRate_optimalAuxP4_convex_quadratic C k
    have hd : HasDerivAt (fun y : ℝ ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ y) k) y)
        (subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ p k) k) (p k)) (p k) := by
      simpa [optimalAuxP4_apply] using hasDerivAt_subchannelRate_optimalAuxP4 C (fun _ ↦ p k) k
        (hp0 k)
    have hdq : HasDerivAt (fun y : ℝ ↦ L / 2 * y ^ 2) (L * p k) (p k) :=
      ((hasDerivAt_pow 2 (p k)).const_mul (L / 2)).congr_deriv (by ring)
    have htan := tangent_le_convex_hasDerivAt (convex_Ici 0) hconv (hp0 k) hhat_mem (hd.add hdq)
    have heq_hat : optimalAuxP4 C (fun _ ↦ hatP C β p k) k = optimalAuxP4 C (hatP C β p) k := by
      simp [optimalAuxP4_apply]
    have heq_p : optimalAuxP4 C (fun _ ↦ p k) k = w k := by
      dsimp only [w]; simp [optimalAuxP4_apply]
    have hdiff_x : hatP C β p k - p k = β * (q k - p k) := by
      rw [hatP_apply]; dsimp only [q, w]; ring
    have hL_eq : (2 * tildeSigma C * lambdaPW C) / 2 = L / 2 := rfl
    rw [heq_hat, heq_p, hL_eq] at htan
    have hquad_id : (subchannelRateDerivP C k (w k) (p k) + L * p k) * (hatP C β p k - p k) -
        (L / 2 * hatP C β p k ^ 2 - L / 2 * p k ^ 2) =
        β * subchannelRateDerivP C k (w k) (p k) * (q k - p k) -
          (L / 2) * β ^ 2 * (q k - p k) ^ 2 := by
      rw [hdiff_x]
      have hhat_eq : hatP C β p k = p k + β * (q k - p k) := by linarith
      rw [hhat_eq]
      ring
    linarith
  have hcoord_f : ∀ k : K,
      subchannelRate C k (w k) (q k) - subchannelRate C k (w k) (p k) ≤
        subchannelRateDerivP C k (w k) (p k) * (q k - p k) -
          (lambdaPW C / 2) * (q k - p k) ^ 2 := fun k ↦ by
    have hconv := neg_subchannelRate_convex_segment C hp k
    have hlt_p : -C.σSq * Real.exp (w k) / (C.l k) ^ 2 < p k := by
      rw [neg_mul, neg_div]
      exact (neg_lt_zero.mpr (div_pos (mul_pos C.hσSq_pos (Real.exp_pos _))
        (sq_pos_of_pos (C.hl_pos k)))).trans_le (hp0 k)
    have hd := (hasDerivAt_subchannelRate_p C k hlt_p).neg
    have hdq : HasDerivAt (fun y : ℝ ↦ (lambdaPW C / 2) * y ^ 2) (lambdaPW C * p k) (p k) :=
      ((hasDerivAt_pow 2 (p k)).const_mul (lambdaPW C / 2)).congr_deriv (by ring)
    have hp_mem : p k ∈ Icc (min (p k) (q k)) (max (p k) (q k)) :=
      ⟨min_le_left _ _, le_max_left _ _⟩
    have hq_mem : q k ∈ Icc (min (p k) (q k)) (max (p k) (q k)) :=
      ⟨min_le_right _ _, le_max_right _ _⟩
    have htan := tangent_le_convex_hasDerivAt (convex_Icc _ _) hconv hp_mem hq_mem (hd.sub hdq)
    nlinarith [htan]
  have hcoord_comb : ∀ k : K,
      β * (subchannelRate C k (w k) (q k) - subchannelRate C k (w k) (p k)) ≤
        subchannelRate C k (optimalAuxP4 C (hatP C β p) k) (hatP C β p k) -
          subchannelRate C k (w k) (p k) := fun k ↦ by
    have h1 := hcoord_g k
    have h2 := mul_le_mul_of_nonneg_left (hcoord_f k) hβ_pos.le
    have hquad : β * (lambdaPW C / 2) = (L / 2) * β ^ 2 := by
      calc β * (lambdaPW C / 2) = β * ((L * β) / 2) := by rw [hLβ]
        _ = (L / 2) * β ^ 2 := by ring
    nlinarith [h1, h2, hquad]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hcoord_comb k
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
  rw [ge_iff_le]
  rw [optimalValueP4_apply, optimalValueP4_apply, optimalValueP3_apply,
    totalSubchannelRate_def, totalSubchannelRate_def, totalSubchannelRate_def]
  exact hsum

/-- One-step geometric primal contraction for `nextP`: for every feasible iterate `(w, p)` along
`pdsdIter`, `R^* - g(nextP C β w p) ≤ (1 - β) * (R^* - g(p))` with `β = pdsdStepLength C`. -/
theorem optimalRateP2_sub_optimalValueP4_nextP_le {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {w p : K → ℝ} (hp : IsFeasibleP2 C (optimalAuxP4 C p) p) :
    optimalRateP2 C - optimalValueP4 C (nextP C (pdsdStepLength C) w p) ≤
      (1 - pdsdStepLength C) * (optimalRateP2 C - optimalValueP4 C p) := by
  have hβ_pos : 0 < pdsdStepLength C := pdsdStepLength_pos C
  have hp_iff := isFeasibleP2_iff.mp hp
  have hw_p : ∀ k, subchannelRate C k (optimalAuxP4 C p k) 0 ≤ C.E k := fun k ↦
    (subchannelRate_zero_le_of_nonneg C k _ (hp_iff.2.2.1 k)).trans (hp_iff.1 k)
  have hweak : optimalRateP2 C ≤ optimalValueP3 C (optimalAuxP4 C p) := by
    have hfp := optimalP2_fixedPoint_and_zeroGap C
    have hpStar_feas : IsFeasibleP2 C (optimalAuxP4 C (optimalPowerP2 C)) (optimalPowerP2 C) := by
      have hpStar := (optimalPowerP2_spec C).1
      rwa [← hfp.2.1] at hpStar
    rw [← hfp.2.2.1]
    exact optimalValueP4_le_optimalValueP3 C hpStar_feas hw_p
  have hascent := optimalValueP4_hatP_sub_ge C hp
  have hnext : optimalValueP4 C (hatP C (pdsdStepLength C) p) ≤
      optimalValueP4 C (nextP C (pdsdStepLength C) w p) := by
    rw [optimalValueP4_nextP]; exact le_max_left _ _
  nlinarith [mul_le_mul_of_nonneg_left hweak hβ_pos.le, hascent, hnext]

end ReducedDerivativesAndAscent

section LinearDecayAndTermination

/-- Global linear convergence of the primal suboptimality along `pdsdIter`:
`R^* - g(p^s) ≤ (1 - β)^s * (R^* - g(p^0))` for all `s : ℕ`. -/
theorem optimalRateP2_sub_optimalValueP4_pdsdIter_le {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (s : ℕ) :
    optimalRateP2 C - optimalValueP4 C (pdsdIter C s).2 ≤
      (1 - pdsdStepLength C) ^ s * (optimalRateP2 C - optimalValueP4 C (initP C)) := by
  have h1β : 0 ≤ 1 - pdsdStepLength C := sub_nonneg.mpr (pdsdStepLength_le_one C)
  induction s with
  | zero => simp [pdsdIter_zero]
  | succ s ih =>
    rw [pdsdIter_succ, pow_succ', mul_assoc]
    have hp_s : IsFeasibleP2 C (optimalAuxP4 C (pdsdIter C s).2) (pdsdIter C s).2 :=
      (pdsdIter_feasible_invariant C s).2.2
    exact (optimalRateP2_sub_optimalValueP4_nextP_le C hp_s).trans
      (mul_le_mul_of_nonneg_left ih h1β)

/-- Exact bound `pdsdGap C w^s p^s ≤ f(G(p^s)) - g(p^s) ≤ (1 / β) * (R^* - g(p^s))`. -/
theorem pdsdGap_pdsdIter_le_inv_step_mul_subopt {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (s : ℕ) :
    pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤
      (1 / pdsdStepLength C) * (optimalRateP2 C - optimalValueP4 C (pdsdIter C s).2) := by
  have hβ_pos : 0 < pdsdStepLength C := pdsdStepLength_pos C
  have hp_s : IsFeasibleP2 C (optimalAuxP4 C (pdsdIter C s).2) (pdsdIter C s).2 :=
    (pdsdIter_feasible_invariant C s).2.2
  have hascent := optimalValueP4_hatP_sub_ge C hp_s
  have hnext : optimalValueP4 C (hatP C (pdsdStepLength C) (pdsdIter C s).2) ≤
      optimalValueP4 C (pdsdIter C (s + 1)).2 := by
    rw [pdsdIter_succ, optimalValueP4_nextP]; exact le_max_left _ _
  have hup_next : optimalValueP4 C (pdsdIter C (s + 1)).2 ≤ optimalRateP2 C :=
    (pdsdIter_primalDual_bracket C (s + 1)).1.trans' (le_max_left _ _)
  have hfg : pdsdStepLength C *
        (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2) -
          optimalValueP4 C (pdsdIter C s).2) ≤
      optimalRateP2 C - optimalValueP4 C (pdsdIter C s).2 := by
    linarith
  have hdiv : optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2) -
        optimalValueP4 C (pdsdIter C s).2 ≤
      (1 / pdsdStepLength C) * (optimalRateP2 C - optimalValueP4 C (pdsdIter C s).2) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hβ_pos]; linarith
  have hgap : pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤
      optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2) -
        optimalValueP4 C (pdsdIter C s).2 := by
    rw [pdsdGap_pdsdIter_eq_sub]
    exact sub_le_sub (min_le_right _ _) (le_max_left _ _)
  exact hgap.trans hdiv

/-- Global linear convergence of the Algorithm 1 stopping duality gap:
`pdsdGap C w^s p^s ≤ (1 / β) * (1 - β)^s * (R^* - g(p^0))` for all `s : ℕ`. -/
theorem pdsdGap_pdsdIter_le_linear {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (s : ℕ) :
    pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤
      (1 / pdsdStepLength C) * (1 - pdsdStepLength C) ^ s *
        (optimalRateP2 C - optimalValueP4 C (initP C)) := by
  have hinv_nn : 0 ≤ 1 / pdsdStepLength C := one_div_nonneg.mpr (pdsdStepLength_pos C).le
  refine (pdsdGap_pdsdIter_le_inv_step_mul_subopt C s).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (optimalRateP2_sub_optimalValueP4_pdsdIter_le C s) hinv_nn

/-- Asymptotic convergence `pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 → 0` as `s → ∞`. -/
theorem tendsto_pdsdGap_zero {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    Tendsto (fun s ↦ pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2) atTop (𝓝 0) := by
  have hr0 : 0 ≤ 1 - pdsdStepLength C := sub_nonneg.mpr (pdsdStepLength_le_one C)
  have hr1 : 1 - pdsdStepLength C < 1 := sub_lt_self 1 (pdsdStepLength_pos C)
  have ht_pow := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have ht_rhs :
      Tendsto (fun s ↦ (1 / pdsdStepLength C) * (1 - pdsdStepLength C) ^ s *
        (optimalRateP2 C - optimalValueP4 C (initP C))) atTop (𝓝 0) := by
    have h0 := (ht_pow.const_mul (1 / pdsdStepLength C)).mul_const
      (optimalRateP2 C - optimalValueP4 C (initP C))
    simpa using h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
    (fun s ↦ by rw [pdsdGap_def]; exact abs_nonneg _)
    (fun s ↦ pdsdGap_pdsdIter_le_linear C s)

/-- Unconditional finite-step termination of Algorithm 1: for every positive
threshold `δ > 0`, there exists `s : ℕ` with `pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤ δ`. -/
theorem exists_pdsdIter_gap_le {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℕ, pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤ δ := by
  have hev := (tendsto_pdsdGap_zero C).eventually (Iic_mem_nhds hδ)
  rw [eventually_atTop] at hev
  obtain ⟨s, hs⟩ := hev
  exact ⟨s, hs s le_rfl⟩

/-- Combined unconditional finite-step `δ`-optimality theorem: for every
`δ > 0`, Algorithm 1 terminates at some finite step `s : ℕ` where both primal and dual candidate
values lie within `δ` of `optimalRateP2 C`. -/
theorem exists_pdsdIter_certified_delta_optimal {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℕ,
      pdsdGap C (pdsdIter C s).1 (pdsdIter C s).2 ≤ δ ∧
      0 ≤ min (optimalValueP3 C (pdsdIter C s).1)
            (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2)) - optimalRateP2 C ∧
      min (optimalValueP3 C (pdsdIter C s).1)
          (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2)) - optimalRateP2 C ≤ δ ∧
      0 ≤ optimalRateP2 C - max (optimalValueP4 C (pdsdIter C s).2)
        (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) ∧
      optimalRateP2 C - max (optimalValueP4 C (pdsdIter C s).2)
        (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) ≤ δ := by
  obtain ⟨s, hstop⟩ := exists_pdsdIter_gap_le C hδ
  exact ⟨s, hstop, pdsdIter_certified_delta_optimal C hstop⟩

/-- Convergence of the reduced primal value `g(p^s) → R^*` as `s → ∞`. -/
theorem tendsto_optimalValueP4_pdsdIter {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) :
    Tendsto (fun s ↦ optimalValueP4 C (pdsdIter C s).2) atTop (𝓝 (optimalRateP2 C)) := by
  have hr0 : 0 ≤ 1 - pdsdStepLength C := sub_nonneg.mpr (pdsdStepLength_le_one C)
  have hr1 : 1 - pdsdStepLength C < 1 := sub_lt_self 1 (pdsdStepLength_pos C)
  have hsub_zero :
      Tendsto (fun s ↦ optimalRateP2 C - optimalValueP4 C (pdsdIter C s).2) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const
      (optimalRateP2 C - optimalValueP4 C (initP C))
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 (by simpa using ht) (fun s ↦ ?_)
      (fun s ↦ optimalRateP2_sub_optimalValueP4_pdsdIter_le C s)
    exact sub_nonneg.mpr ((pdsdIter_primalDual_bracket C s).1.trans' (le_max_left _ _))
  have heq : (fun s ↦ optimalValueP4 C (pdsdIter C s).2) =
      fun s ↦ optimalRateP2 C - (optimalRateP2 C - optimalValueP4 C (pdsdIter C s).2) := by
    ext s; ring
  rw [heq]
  have hsub' := tendsto_const_nhds (x := optimalRateP2 C) |>.sub hsub_zero
  simpa only [sub_zero] using hsub'

/-- Convergence of the dual upper-candidate value `min(f(w^s), f(G(p^s))) → R^*` as `s → ∞`. -/
theorem tendsto_min_optimalValueP3_pdsdIter {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) :
    Tendsto (fun s ↦ min (optimalValueP3 C (pdsdIter C s).1)
      (optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2))) atTop (𝓝 (optimalRateP2 C)) := by
  have hr0 : 0 ≤ 1 - pdsdStepLength C := sub_nonneg.mpr (pdsdStepLength_le_one C)
  have hr1 : 1 - pdsdStepLength C < 1 := sub_lt_self 1 (pdsdStepLength_pos C)
  have ht_rhs :
      Tendsto (fun s ↦ optimalRateP2 C + (1 / pdsdStepLength C) * (1 - pdsdStepLength C) ^ s *
        (optimalRateP2 C - optimalValueP4 C (initP C))) atTop (𝓝 (optimalRateP2 C)) := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (1 / pdsdStepLength C)).mul_const (optimalRateP2 C - optimalValueP4 C (initP C))
    simpa using tendsto_const_nhds.add ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
    (fun s ↦ (pdsdIter_primalDual_bracket C s).2) fun s ↦ ?_
  have h1 := pdsdGap_pdsdIter_le_linear C s
  rw [pdsdGap_pdsdIter_eq_sub] at h1
  have hlow : optimalValueP4 C (pdsdIter C s).2 ≤
      max (optimalValueP4 C (pdsdIter C s).2)
        (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) := le_max_left _ _
  have hlow2 : max (optimalValueP4 C (pdsdIter C s).2)
        (optimalValueP4 C (optimalPowerP3 C (pdsdIter C s).1)) ≤ optimalRateP2 C :=
    (pdsdIter_primalDual_bracket C s).1
  linarith

end LinearDecayAndTermination

end Papers.arxiv_2609_39776
