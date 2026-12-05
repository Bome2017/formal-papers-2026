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

public import Papers.arxiv_2609_39776.Convergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences

/-!
# Global Strong Concavity and Iterate Convergence of Algorithm 1

Strong concavity of the reduced objective `g(p) = optimalValueP4 C p` on the feasible power box,
quadratic error bounds, global linear squared-norm convergence
`(pdsdIter C s).2 → optimalPowerP2 C`, and convergence of the auxiliary sequence
`(pdsdIter C s).1 → optimalAuxP2 C` in both OCE-saturated and power-limited regimes for Jiarui
Zhang, Wei Feng, Chao Dong, Ning Ge, and Qihui Wu,
*"Mission Efficiency Optimization in Low-Altitude Economy: Adaptive Power Allocation for
Coordinating Heterogeneous Aircraft Swarms"* (`arXiv:2609.39776v1`), proved under standard Lean
axioms.

## Main declarations

- **Reduced strong concavity and transmit-power iterate convergence**:
  `Papers.arxiv_2609_39776.reducedStrongConcaveModulus`,
  `Papers.arxiv_2609_39776.reducedStrongConcaveModulus_pos`,
  `Papers.arxiv_2609_39776.strongConcaveOn_optimalValueP4_box`,
  `Papers.arxiv_2609_39776.sum_sq_sub_optimalPowerP2_le`,
  `Papers.arxiv_2609_39776.sum_sq_sub_optimalPowerP2_pdsdIter_le`,
  `Papers.arxiv_2609_39776.tendsto_pdsdIter_power`.
- **Auxiliary dual iterate convergence (`G(p^s) → w^*`, `w^s → w^*`)**:
  `Papers.arxiv_2609_39776.tendsto_optimalAuxP4_pdsdIter`,
  `Papers.arxiv_2609_39776.pdsdIter_aux_saturated_linear_decay`,
  `Papers.arxiv_2609_39776.tendsto_pdsdIter_aux`.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2609.39776v1`), lines 65
(guaranteed convergence), 170–172 & 197 (Proposition 1 global linear convergence), and 246–272
(Algorithm 1 `\label{suanfa}` convergence to `(w^*, p^*)`).
-/

public section

namespace Papers.arxiv_2609_39776

open Filter Real Set
open scoped BigOperators Topology

section ReducedStrongConcavityAndPowerLimit

private lemma reduced_root_bounds_ic {K : Type*} (C : SwarmDownlink K) (k : K) {x : ℝ}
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

/-- Uniform strong-concavity modulus `μ_g > 0` for the reduced objective `g(p) = optimalValueP4 C p`
on the power box `{p : EuclideanSpace ℝ K | ∀ k, p k ∈ Icc 0 C.Pmax}` (`P_{\max} ≥ 0`). -/
noncomputable def reducedStrongConcaveModulus {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦
    2 * (C.B k * C.T / Real.log 2) * ((C.l k) ^ 2 / C.σSq) ^ 2 /
      (1 + 4 * C.Pmax * ((C.l k) ^ 2 / C.σSq)) ^ 4

/-- Strict positivity `0 < reducedStrongConcaveModulus C`. -/
theorem reducedStrongConcaveModulus_pos {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) : 0 < reducedStrongConcaveModulus C := by
  rw [reducedStrongConcaveModulus, Finset.lt_inf'_iff]
  intro k _
  have hBT : 0 < C.B k * C.T / Real.log 2 :=
    div_pos (mul_pos (C.hB_pos k) C.hT_pos) (Real.log_pos one_lt_two)
  have ha : 0 < (C.l k) ^ 2 / C.σSq := div_pos (sq_pos_of_pos (C.hl_pos k)) C.hσSq_pos
  have hbase : 0 < 1 + 4 * C.Pmax * ((C.l k) ^ 2 / C.σSq) := by
    have h4 : 0 ≤ 4 * C.Pmax * ((C.l k) ^ 2 / C.σSq) :=
      mul_nonneg (mul_nonneg (by norm_num) C.hPmax_nonneg) ha.le
    linarith
  exact div_pos (mul_pos (mul_pos two_pos hBT) (sq_pos_of_pos ha)) (pow_pos hbase 4)

private lemma strongConcaveOn_reduced_coord {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (k : K) :
    StrongConcaveOn (Icc 0 C.Pmax) (reducedStrongConcaveModulus C)
      (fun x : ℝ ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x) := by
  rw [strongConcaveOn_iff_convex]
  let m : ℝ := reducedStrongConcaveModulus C
  let g1 : ℝ → ℝ := fun x ↦ subchannelRate C k (optimalAuxP4 C (fun _ ↦ x) k) x
  let h : ℝ → ℝ := fun x ↦ g1 x + m / 2 * ‖x‖ ^ 2
  have hh_eq : h = fun x : ℝ ↦ g1 x + m / 2 * x ^ 2 := by
    ext x; dsimp only [h]; rw [Real.norm_eq_abs, sq_abs]
  rw [show (fun x ↦ g1 x + m / 2 * ‖x‖ ^ 2) = h from rfl, hh_eq]
  let h' : ℝ → ℝ := fun x ↦ g1 x + m / 2 * x ^ 2
  have h1 : ∀ x ∈ Icc 0 C.Pmax, HasDerivAt h'
      (subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ x) k) x + m * x) x := fun x hx ↦ by
    have hd1 : HasDerivAt g1 (subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ x) k) x) x := by
      simpa [g1, optimalAuxP4_apply] using hasDerivAt_subchannelRate_optimalAuxP4 C (fun _ ↦ x) k
        hx.1
    have hdq : HasDerivAt (fun y : ℝ ↦ m / 2 * y ^ 2) (m * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (m / 2)).congr_deriv (by ring)
    exact hd1.add hdq
  have h2 : ∀ x ∈ Ioo 0 C.Pmax,
      HasDerivAt (deriv h')
        (-2 * (C.B k * C.T / Real.log 2) * ((C.l k) ^ 2 / C.σSq) ^ 2 /
          (((1 + Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq))) / 2) ^ 3 *
            Real.sqrt (1 + 4 * x * ((C.l k) ^ 2 / C.σSq))) + m) x := fun x hx ↦ by
    have hd2 := hasDerivAt_subchannelRateDerivP_optimalAuxP4 C k hx.1.le
    have hdl : HasDerivAt (fun y : ℝ ↦ m * y) m x := by simpa using (hasDerivAt_id x).const_mul m
    have hev : deriv h' =ᶠ[𝓝 x]
        fun y ↦ subchannelRateDerivP C k (optimalAuxP4 C (fun _ ↦ y) k) y + m * y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (h1 y (Ioo_subset_Icc_self hy)).deriv
    exact (hd2.add hdl).congr_of_eventuallyEq hev
  change ConcaveOn ℝ (Icc 0 C.Pmax) h'
  refine concaveOn_of_deriv2_nonpos (convex_Icc 0 C.Pmax)
    (fun x hx ↦ (h1 x hx).continuousAt.continuousWithinAt) ?_ ?_ fun x hx ↦ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (h1 x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun x hx ↦ (h2 x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [Function.iterate_succ_apply', Function.iterate_one, (h2 x hx).deriv]
    obtain ⟨hs_ge, hr_ge, hr_le, hs_le⟩ := reduced_root_bounds_ic C k hx.1.le
    let a : ℝ := (C.l k) ^ 2 / C.σSq
    let s : ℝ := Real.sqrt (1 + 4 * x * a)
    let r : ℝ := (1 + s) / 2
    have ha_nn : 0 ≤ a := div_nonneg (sq_nonneg _) C.hσSq_pos.le
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr_ge
    have h1_le_P : 1 + 4 * x * a ≤ 1 + 4 * C.Pmax * a := by
      have hle := hx.2.le; nlinarith [ha_nn]
    have hs_bound : s ≤ 1 + 4 * C.Pmax * a := hs_le.trans h1_le_P
    have hmax_nn : 0 ≤ 1 + 4 * C.Pmax * a :=
      add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) C.hPmax_nonneg) ha_nn)
    have hden_le : r ^ 3 * s ≤ (1 + 4 * C.Pmax * a) ^ 4 := by
      have hr_bound : r ≤ 1 + 4 * C.Pmax * a := hr_le.trans hs_bound
      calc r ^ 3 * s ≤ (1 + 4 * C.Pmax * a) ^ 3 * (1 + 4 * C.Pmax * a) :=
            mul_le_mul (pow_le_pow_left₀ hr_pos.le hr_bound 3) hs_bound hs_pos.le
              (pow_nonneg hmax_nn 3)
        _ = (1 + 4 * C.Pmax * a) ^ 4 := by ring
    have hnum_nn : 0 ≤ 2 * (C.B k * C.T / Real.log 2) * a ^ 2 := by
      have hBT : 0 ≤ C.B k * C.T / Real.log 2 :=
        div_nonneg (mul_pos (C.hB_pos k) C.hT_pos).le (Real.log_pos one_lt_two).le
      positivity
    have hdiv_ge : m ≤ 2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s) := by
      have hm_le : m ≤ 2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (1 + 4 * C.Pmax * a) ^ 4 :=
        Finset.inf'_le _ (Finset.mem_univ k)
      exact hm_le.trans (div_le_div_of_nonneg_left hnum_nn
        (mul_pos (pow_pos hr_pos 3) hs_pos) hden_le)
    change -2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s) + m ≤ 0
    linarith [show -2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s) =
      -(2 * (C.B k * C.T / Real.log 2) * a ^ 2 / (r ^ 3 * s)) by ring]

/-- Uniform strong concavity of `optimalValueP4 C` on the Euclidean power box
`{p : EuclideanSpace ℝ K | ∀ k, p k ∈ Icc 0 C.Pmax}` (`P_{\max} ≥ 0`). -/
theorem strongConcaveOn_optimalValueP4_box {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) :
    StrongConcaveOn {p : EuclideanSpace ℝ K | ∀ k, p k ∈ Icc 0 C.Pmax}
      (reducedStrongConcaveModulus C)
      (fun p ↦ optimalValueP4 C (EuclideanSpace.equiv K ℝ p)) := by
  let S : Set (EuclideanSpace ℝ K) := {p | ∀ k, p k ∈ Icc 0 C.Pmax}
  have hS : Convex ℝ S := fun _ hx _ hy _ _ ha hb hab k ↦
    (convex_Icc 0 C.Pmax) (hx k) (hy k) ha hb hab
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hsum : ∑ k : K, (a * subchannelRate C k (optimalAuxP4 C (fun _ ↦ x k) k) (x k) +
        b * subchannelRate C k (optimalAuxP4 C (fun _ ↦ y k) k) (y k) +
        a * b * (reducedStrongConcaveModulus C / 2 * (x k - y k) ^ 2)) ≤
      ∑ k : K, subchannelRate C k (optimalAuxP4 C (fun _ ↦ a * x k + b * y k) k)
        (a * x k + b * y k) :=
    Finset.sum_le_sum fun k _ ↦ by
      simpa [smul_eq_mul, Real.norm_eq_abs, sq_abs] using
        (strongConcaveOn_reduced_coord C k).2 (hx k) (hy k) ha hb hab
  have heq_f : ∀ z : EuclideanSpace ℝ K,
      (∑ k : K, subchannelRate C k (optimalAuxP4 C (fun _ ↦ z k) k) (z k)) =
        optimalValueP4 C (EuclideanSpace.equiv K ℝ z) := fun z ↦ by
    rw [optimalValueP4_apply, totalSubchannelRate_def]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [optimalAuxP4_apply]
  have hcomb : (∑ k : K, subchannelRate C k (optimalAuxP4 C (fun _ ↦ a * x k + b * y k) k)
        (a * x k + b * y k)) =
      optimalValueP4 C (EuclideanSpace.equiv K ℝ (a • x + b • y)) := by
    rw [← heq_f (a • x + b • y)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hcomb] at hsum
  have hlhs :
      (∑ k : K, (a * subchannelRate C k (optimalAuxP4 C (fun _ ↦ x k) k) (x k) +
          b * subchannelRate C k (optimalAuxP4 C (fun _ ↦ y k) k) (y k) +
          a * b * (reducedStrongConcaveModulus C / 2 * (x k - y k) ^ 2))) =
        a • optimalValueP4 C (EuclideanSpace.equiv K ℝ x) +
          b • optimalValueP4 C (EuclideanSpace.equiv K ℝ y) +
          a * b * (reducedStrongConcaveModulus C / 2 * ‖x - y‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq (x - y), ← heq_f x, ← heq_f y]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  exact hlhs.symm.trans_le hsum

/-- Quadratic error bound for every reduced-feasible power vector `p`:
`∑ k, (p k - optimalPowerP2 C k)^2 ≤ (4 / reducedStrongConcaveModulus C) * (R^* - g(p))`. -/
theorem sum_sq_sub_optimalPowerP2_le {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K)
    {p : K → ℝ} (hp : IsFeasibleP2 C (optimalAuxP4 C p) p) :
    ∑ k, (p k - optimalPowerP2 C k) ^ 2 ≤
      (4 / reducedStrongConcaveModulus C) * (optimalRateP2 C - optimalValueP4 C p) := by
  let S : Set (EuclideanSpace ℝ K) := {q | ∀ k, q k ∈ Icc 0 C.Pmax}
  let pE : EuclideanSpace ℝ K := (EuclideanSpace.equiv K ℝ).symm p
  let pStarE : EuclideanSpace ℝ K := (EuclideanSpace.equiv K ℝ).symm (optimalPowerP2 C)
  have hpStar := (optimalPowerP2_spec C).1
  have hpE_mem : pE ∈ S := fun k ↦ isFeasibleP2_power_bounds hp k
  have hpStarE_mem : pStarE ∈ S := fun k ↦ isFeasibleP2_power_bounds hpStar k
  have hmid_feas :
      IsFeasibleP2 C (optimalAuxP4 C ((1 / 2 : ℝ) • optimalPowerP2 C + (1 / 2 : ℝ) • p))
        ((1 / 2 : ℝ) • optimalPowerP2 C + (1 / 2 : ℝ) • p) := by
    refine (convex_reducedFeasibleP2 C) ?_ hp (by norm_num) (by norm_num) (by norm_num)
    simpa [optimalAuxP2_def] using hpStar
  have hmid_le :
      optimalValueP4 C (EuclideanSpace.equiv K ℝ ((1 / 2 : ℝ) • pStarE + (1 / 2 : ℝ) • pE)) ≤
        optimalRateP2 C := by
    have heq : EuclideanSpace.equiv K ℝ ((1 / 2 : ℝ) • pStarE + (1 / 2 : ℝ) • pE) =
        (1 / 2 : ℝ) • optimalPowerP2 C + (1 / 2 : ℝ) • p := by
      ext k; simp [pStarE, pE]
    rw [heq, ← (optimalP2_fixedPoint_and_zeroGap C).2.2.1]
    exact (optimalPowerP2_spec C).2 hmid_feas
  have hsc := (strongConcaveOn_optimalValueP4_box C).2 hpStarE_mem hpE_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq_p : EuclideanSpace.equiv K ℝ pE = p := by ext k; rfl
  have heq_s : EuclideanSpace.equiv K ℝ pStarE = optimalPowerP2 C := by ext k; rfl
  have hval_s : optimalValueP4 C (EuclideanSpace.equiv K ℝ pStarE) = optimalRateP2 C := by
    rw [heq_s]; exact (optimalP2_fixedPoint_and_zeroGap C).2.2.1
  have hnorm : ‖pStarE - pE‖ ^ 2 = ∑ k, (p k - optimalPowerP2 C k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PiLp.sub_apply]
    change ‖optimalPowerP2 C k - p k‖ ^ 2 = (p k - optimalPowerP2 C k) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    ring
  dsimp only at hsc
  rw [heq_p, hval_s, hnorm, smul_eq_mul, smul_eq_mul] at hsc
  have hμ := reducedStrongConcaveModulus_pos C
  have hbound : reducedStrongConcaveModulus C / 4 * ∑ k, (p k - optimalPowerP2 C k) ^ 2 ≤
      optimalRateP2 C - optimalValueP4 C p := by linarith
  have hpos4 : 0 ≤ 4 / reducedStrongConcaveModulus C := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbound hpos4
  have hcancel : 4 / reducedStrongConcaveModulus C * (reducedStrongConcaveModulus C / 4) = 1 := by
    field_simp [hμ.ne']
  nlinarith [hmul, hcancel]

/-- Global linear squared-norm convergence of the transmit-power iterate:
`∑ k, ((pdsdIter C s).2 k - optimalPowerP2 C k)^2 ≤
(4 / μ_g) * (1 - β)^s * (R^* - g(initP C))`. -/
theorem sum_sq_sub_optimalPowerP2_pdsdIter_le {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (s : ℕ) :
    ∑ k, ((pdsdIter C s).2 k - optimalPowerP2 C k) ^ 2 ≤
      (4 / reducedStrongConcaveModulus C) * (1 - pdsdStepLength C) ^ s *
        (optimalRateP2 C - optimalValueP4 C (initP C)) := by
  have hpos : 0 ≤ 4 / reducedStrongConcaveModulus C :=
    div_nonneg (by norm_num) (reducedStrongConcaveModulus_pos C).le
  refine (sum_sq_sub_optimalPowerP2_le C (pdsdIter_feasible_invariant C s).2.2).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (optimalRateP2_sub_optimalValueP4_pdsdIter_le C s) hpos

/-- Coordinatewise and vector convergence `(pdsdIter C s).2 → optimalPowerP2 C` as `s → ∞`. -/
theorem tendsto_pdsdIter_power {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    Tendsto (fun s ↦ (pdsdIter C s).2) atTop (𝓝 (optimalPowerP2 C)) := by
  rw [tendsto_pi_nhds]
  intro k
  have hr0 : 0 ≤ 1 - pdsdStepLength C := sub_nonneg.mpr (pdsdStepLength_le_one C)
  have hr1 : 1 - pdsdStepLength C < 1 := sub_lt_self 1 (pdsdStepLength_pos C)
  have ht_rhs :
      Tendsto (fun s ↦ (4 / reducedStrongConcaveModulus C) * (1 - pdsdStepLength C) ^ s *
        (optimalRateP2 C - optimalValueP4 C (initP C))) atTop (𝓝 0) := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (4 / reducedStrongConcaveModulus C)).mul_const
      (optimalRateP2 C - optimalValueP4 C (initP C))
    simpa using ht
  have ht_sq : Tendsto (fun s ↦ ((pdsdIter C s).2 k - optimalPowerP2 C k) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs (fun _ ↦ sq_nonneg _)
      fun s ↦ (Finset.single_le_sum (fun j _ ↦ sq_nonneg ((pdsdIter C s).2 j - optimalPowerP2 C j))
        (Finset.mem_univ k)).trans (sum_sq_sub_optimalPowerP2_pdsdIter_le C s)
  have ht_abs : Tendsto (fun s ↦ |(pdsdIter C s).2 k - optimalPowerP2 C k|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp ht_sq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using ht_abs

end ReducedStrongConcavityAndPowerLimit

section AuxiliaryIterateLimit

private lemma continuousOn_optimalAuxP4 {K : Type*} (C : SwarmDownlink K) :
    ContinuousOn (optimalAuxP4 C) {p : K → ℝ | ∀ k, 0 ≤ p k} := by
  rw [continuousOn_pi]
  intro k
  have h1 : ContinuousOn
      (fun x : ℝ ↦ Real.log ((1 + Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)) / 2))
      (Ici 0) := fun x hx ↦ by
    have hpos : 0 < (1 + Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq)) / 2 := by
      have hs : 0 ≤ Real.sqrt (1 + 4 * x * (C.l k) ^ 2 / C.σSq) := Real.sqrt_nonneg _
      linarith
    have hc_in :
        Continuous (fun y : ℝ ↦ (1 + Real.sqrt (1 + 4 * y * (C.l k) ^ 2 / C.σSq)) / 2) :=
      ((continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add
        (((continuous_const.mul continuous_id).mul continuous_const).div_const C.σSq)))).div_const
        2)
    exact ((hc_in.continuousAt).log hpos.ne').continuousWithinAt
  exact (h1.comp (continuous_apply k).continuousOn
    (fun p (hp : p ∈ {q : K → ℝ | ∀ j, 0 ≤ q j}) ↦ hp k)).congr
    fun p _ ↦ by simp [optimalAuxP4_apply]

/-- Convergence of the closed-form auxiliary dual candidate `G(p^s) → w^*` as `s → ∞`. -/
theorem tendsto_optimalAuxP4_pdsdIter {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) :
    Tendsto (fun s ↦ optimalAuxP4 C (pdsdIter C s).2) atTop (𝓝 (optimalAuxP2 C)) := by
  have hp_mem : ∀ s, (pdsdIter C s).2 ∈ {p : K → ℝ | ∀ k, 0 ≤ p k} := fun s k ↦
    (isFeasibleP2_iff.mp (pdsdIter_feasible_invariant C s).2.2).2.2.1 k
  have hpStar_mem : optimalPowerP2 C ∈ {p : K → ℝ | ∀ k, 0 ≤ p k} := fun k ↦
    (isFeasibleP2_iff.mp (optimalPowerP2_spec C).1).2.2.1 k
  have hcw := (continuousOn_optimalAuxP4 C (optimalPowerP2 C) hpStar_mem)
  have hev : Tendsto (fun s ↦ (pdsdIter C s).2) atTop
      (𝓝[{p : K → ℝ | ∀ k, 0 ≤ p k}] (optimalPowerP2 C)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_pdsdIter_power C)
      (Filter.Eventually.of_forall hp_mem)
  have hcomp : Tendsto (optimalAuxP4 C ∘ fun s ↦ (pdsdIter C s).2) atTop
      (𝓝 (optimalAuxP4 C (optimalPowerP2 C))) := hcw.tendsto.comp hev
  rw [optimalAuxP2_def]
  exact hcomp

private lemma zero_oce_feasible_aux_compact {K : Type*} (C : SwarmDownlink K) :
    IsCompact {w : K → ℝ | ∀ k, 0 ≤ w k ∧ subchannelRate C k (w k) 0 ≤ C.E k} := by
  have hclosed_coord : ∀ k, IsClosed {x : ℝ | 0 ≤ x ∧ subchannelRate C k x 0 ≤ C.E k} := fun k ↦ by
    have hc : Continuous fun x : ℝ ↦ subchannelRate C k x 0 := by
      simp_rw [subchannelRate_zero_power]
      exact continuous_const.mul ((continuous_id.add (Real.continuous_exp.comp continuous_neg)).sub
        continuous_const)
    exact isClosed_Ici.inter (isClosed_le hc continuous_const)
  have hsub_coord : ∀ k,
      {x : ℝ | 0 ≤ x ∧ subchannelRate C k x 0 ≤ C.E k} ⊆ Icc 0 (auxUpperBound C k) :=
    fun k x hx ↦ ⟨hx.1, le_auxUpperBound_of_subchannelRate_le C k le_rfl hx.2⟩
  have hcpt_coord : ∀ k, IsCompact {x : ℝ | 0 ≤ x ∧ subchannelRate C k x 0 ≤ C.E k} := fun k ↦
    isCompact_Icc.of_isClosed_subset (hclosed_coord k) (hsub_coord k)
  have heq : {w : K → ℝ | ∀ k, 0 ≤ w k ∧ subchannelRate C k (w k) 0 ≤ C.E k} =
      Set.pi Set.univ fun k ↦ {x : ℝ | 0 ≤ x ∧ subchannelRate C k x 0 ≤ C.E k} := by
    ext w; simp
  rw [heq]
  exact isCompact_univ_pi hcpt_coord

private lemma continuous_powerUpperCap {K : Type*} (C : SwarmDownlink K) (k : K) :
    Continuous (fun w : K → ℝ ↦ powerUpperCap C w k) := by
  simp_rw [powerUpperCap_apply]
  have hc : Continuous fun x : ℝ ↦
      (C.σSq * Real.exp x / (C.l k) ^ 2) *
        (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - x - Real.exp (-x) + 1) - 1) :=
    ((continuous_const.mul Real.continuous_exp).div_const _).mul
      ((Real.continuous_exp.comp (((continuous_const.sub continuous_id).sub
        (Real.continuous_exp.comp continuous_neg)).add continuous_const)).sub continuous_const)
  exact hc.comp (continuous_apply k : Continuous fun w : K → ℝ ↦ w k)

private lemma proj_rate_sub_lt {K : Type*} [Fintype K] (C : SwarmDownlink K)
    (hK : (Finset.univ : Finset K).Nonempty) {ε : ℝ}
    {η : K → ℝ} {ηmin : ℝ} (hηmin : ∀ k, ηmin ≤ η k)
    (hR : ∀ k, ∀ z₁ ∈ Icc 0 (auxUpperBound C k) ×ˢ Icc 0 C.Pmax,
      ∀ z₂ ∈ Icc 0 (auxUpperBound C k) ×ˢ Icc 0 C.Pmax,
        dist z₁ z₂ < η k →
          |subchannelRate C k z₁.1 z₁.2 - subchannelRate C k z₂.1 z₂.2| <
            ε / (2 * (Fintype.card K : ℝ)))
    {u v : K → ℝ}
    (hu : ∀ k, 0 ≤ u k ∧ subchannelRate C k (u k) 0 ≤ C.E k)
    (hv : ∀ k, 0 ≤ v k ∧ subchannelRate C k (v k) 0 ≤ C.E k)
    (hduv : ∀ k, dist (u k) (v k) < η k)
    (hdcap : ∀ k, |powerUpperCap C v k - powerUpperCap C u k| < ηmin) :
    optimalValueP3 C u - optimalValueP3 C v < ε := by
  let Kcard : ℝ := (Fintype.card K : ℝ)
  have hKcard : 0 < Kcard := Nat.cast_pos.mpr hK.card_pos
  let q := optimalPowerP3 C u
  have hq_mem := (optimalPowerP3_mem_and_isMaxOn C fun k ↦ (hu k).2).1
  have hq_box := (mem_feasibleSetP3_iff_box C u q).mp hq_mem
  let qtilde : K → ℝ := fun k ↦ min (q k) (powerUpperCap C v k)
  have hcap_v_nn : ∀ k, 0 ≤ powerUpperCap C v k :=
    fun k ↦ (powerUpperCap_nonneg_iff C v k).mpr (hv k).2
  have hqt_mem : qtilde ∈ feasibleSetP3 C v := by
    rw [mem_feasibleSetP3_iff_box]
    refine ⟨fun k ↦ ⟨le_min (hq_box.1 k).1 (hcap_v_nn k), min_le_right _ _⟩, ?_⟩
    exact (Finset.sum_le_sum fun k _ ↦ min_le_left (q k) (powerUpperCap C v k)).trans hq_box.2
  have hfv_ge : totalSubchannelRate C v qtilde ≤ optimalValueP3 C v :=
    totalSubchannelRate_le_optimalValueP3 C hqt_mem
  have hdiff_coord : ∀ k,
      subchannelRate C k (u k) (q k) - subchannelRate C k (v k) (qtilde k) < ε / Kcard := by
    intro k
    have huk : u k ∈ Icc 0 (auxUpperBound C k) :=
      ⟨(hu k).1, le_auxUpperBound_of_subchannelRate_le C k le_rfl (hu k).2⟩
    have hvk : v k ∈ Icc 0 (auxUpperBound C k) :=
      ⟨(hv k).1, le_auxUpperBound_of_subchannelRate_le C k le_rfl (hv k).2⟩
    have hqk : q k ∈ Icc 0 C.Pmax := ⟨(hq_box.1 k).1,
      (Finset.single_le_sum (fun j _ ↦ (hq_box.1 j).1) (Finset.mem_univ k)).trans hq_box.2⟩
    have hqtk : qtilde k ∈ Icc 0 C.Pmax := by
      have hmem := mem_feasibleSetP3_iff.mp hqt_mem
      exact ⟨hmem.2.1 k,
        (Finset.single_le_sum (fun j _ ↦ hmem.2.1 j) (Finset.mem_univ k)).trans hmem.1⟩
    have hdqt : dist (q k) (qtilde k) < η k := by
      have hgap : |q k - qtilde k| ≤ |powerUpperCap C v k - powerUpperCap C u k| := by
        have hle1 : qtilde k ≤ q k := min_le_left _ _
        have hle2 : q k ≤ powerUpperCap C u k := (hq_box.1 k).2
        rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
        by_cases hc : q k ≤ powerUpperCap C v k
        · rw [show qtilde k = q k from min_eq_left hc, sub_self]; exact abs_nonneg _
        · push Not at hc
          rw [show qtilde k = powerUpperCap C v k from min_eq_right hc.le]
          have hsub : q k - powerUpperCap C v k ≤ powerUpperCap C u k - powerUpperCap C v k := by
            linarith
          exact hsub.trans (by rw [abs_sub_comm]; exact le_abs_self _)
      rw [Real.dist_eq]
      exact hgap.trans_lt ((hdcap k).trans_le (hηmin k))
    have h1 : |subchannelRate C k (u k) (q k) - subchannelRate C k (v k) (q k)| <
        ε / (2 * Kcard) := by
      refine hR k (u k, q k) ⟨huk, hqk⟩ (v k, q k) ⟨hvk, hqk⟩ ?_
      simpa [Prod.dist_eq, max_eq_left (dist_nonneg : 0 ≤ dist (u k) (v k))] using hduv k
    have h2 : |subchannelRate C k (v k) (q k) - subchannelRate C k (v k) (qtilde k)| <
        ε / (2 * Kcard) := by
      refine hR k (v k, q k) ⟨hvk, hqk⟩ (v k, qtilde k) ⟨hvk, hqtk⟩ ?_
      simpa [Prod.dist_eq, max_eq_right (dist_nonneg : 0 ≤ dist (q k) (qtilde k))] using hdqt
    have htri := (abs_sub_lt_iff.mp h1).1
    have htri2 := (abs_sub_lt_iff.mp h2).1
    linarith [show ε / (2 * Kcard) + ε / (2 * Kcard) = ε / Kcard by ring]
  have hsum_lt : optimalValueP3 C u - totalSubchannelRate C v qtilde < ε := by
    rw [optimalValueP3_apply, totalSubchannelRate_def, totalSubchannelRate_def,
      ← Finset.sum_sub_distrib]
    calc ∑ k, (subchannelRate C k (u k) (q k) - subchannelRate C k (v k) (qtilde k))
        < ∑ _k : K, (ε / Kcard) := Finset.sum_lt_sum_of_nonempty hK fun k _ ↦ hdiff_coord k
      _ = Fintype.card K • (ε / Kcard) := Finset.sum_const _
      _ = ε := by rw [nsmul_eq_mul]; change Kcard * (ε / Kcard) = ε; field_simp [hKcard.ne']
  linarith

private lemma continuousOn_optimalValueP3 {K : Type*} [Fintype K] (C : SwarmDownlink K) :
    ContinuousOn (optimalValueP3 C)
      {w : K → ℝ | ∀ k, 0 ≤ w k ∧ subchannelRate C k (w k) 0 ≤ C.E k} := by
  rw [Metric.continuousOn_iff]
  intro w hw ε hε
  by_cases hK : (Finset.univ : Finset K).Nonempty
  · have hR_uc : ∀ k : K,
        UniformContinuousOn (fun z : ℝ × ℝ ↦ subchannelRate C k z.1 z.2)
          (Icc 0 (auxUpperBound C k) ×ˢ Icc 0 C.Pmax) := fun k ↦ by
      refine (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous ?_
      have hc1 : Continuous (fun z : ℝ × ℝ ↦ 1 + z.2 * (C.l k) ^ 2 / (Real.exp z.1 * C.σSq)) :=
        continuous_const.add <| (continuous_snd.mul continuous_const).div
          ((Real.continuous_exp.comp continuous_fst).mul continuous_const)
          fun z ↦ (mul_pos (Real.exp_pos _) C.hσSq_pos).ne'
      have hlog : ContinuousOn
          (fun z : ℝ × ℝ ↦ Real.log (1 + z.2 * (C.l k) ^ 2 / (Real.exp z.1 * C.σSq)))
          (Icc 0 (auxUpperBound C k) ×ˢ Icc 0 C.Pmax) := by
        refine hc1.continuousOn.log fun z hz ↦ ?_
        have hf : 0 ≤ z.2 * (C.l k) ^ 2 / (Real.exp z.1 * C.σSq) :=
          div_nonneg (mul_nonneg hz.2.1 (sq_nonneg _)) (mul_pos (Real.exp_pos _) C.hσSq_pos).le
        linarith
      have hrem : Continuous (fun z : ℝ × ℝ ↦ z.1 + Real.exp (-z.1) - 1) :=
        (continuous_fst.add (Real.continuous_exp.comp continuous_fst.neg)).sub continuous_const
      exact ((continuousOn_const (c := C.B k * C.T / Real.log 2)).mul
        (hlog.add hrem.continuousOn)).congr fun z _ ↦ by simp [subchannelRate_def]
    let Kcard : ℝ := (Fintype.card K : ℝ)
    have hKcard : 0 < Kcard := Nat.cast_pos.mpr hK.card_pos
    have hcoord_δ : ∀ k : K, ∃ η > 0, ∀ z₁ ∈ Icc 0 (auxUpperBound C k) ×ˢ Icc 0 C.Pmax,
        ∀ z₂ ∈ Icc 0 (auxUpperBound C k) ×ˢ Icc 0 C.Pmax,
          dist z₁ z₂ < η →
            |subchannelRate C k z₁.1 z₁.2 - subchannelRate C k z₂.1 z₂.2| < ε / (2 * Kcard) :=
      fun k ↦ Metric.uniformContinuousOn_iff.mp (hR_uc k) (ε / (2 * Kcard)) (by positivity)
    choose η hη_pos hη_spec using hcoord_δ
    let ηmin : ℝ := Finset.univ.inf' hK η
    have hηmin_pos : 0 < ηmin := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hη_pos k
    have hpu_cont : ∀ k : K, ∃ δk > 0, ∀ v : K → ℝ, dist v w < δk →
        |powerUpperCap C v k - powerUpperCap C w k| < ηmin := fun k ↦
      Metric.continuousAt_iff.mp ((continuous_powerUpperCap C k).continuousAt) ηmin hηmin_pos
    choose δpu hδpu_pos hδpu_spec using hpu_cont
    let δ : ℝ := min ηmin (Finset.univ.inf' hK δpu)
    have hδ_pos : 0 < δ := lt_min hηmin_pos ((Finset.lt_inf'_iff _).mpr fun k _ ↦ hδpu_pos k)
    refine ⟨δ, hδ_pos, fun v hv hdist ↦ ?_⟩
    have hηmin : ∀ k, ηmin ≤ η k := fun k ↦ Finset.inf'_le η (Finset.mem_univ k)
    have hdwv : ∀ k, dist (w k) (v k) < η k := fun k ↦ by
      have h1 : dist (w k) (v k) ≤ dist w v := dist_le_pi_dist w v k
      rw [dist_comm v w] at hdist
      exact h1.trans_lt (hdist.trans_le ((min_le_left _ _).trans (hηmin k)))
    have hdvw : ∀ k, dist (v k) (w k) < η k := fun k ↦ by rw [dist_comm]; exact hdwv k
    have hdcap1 : ∀ k, |powerUpperCap C v k - powerUpperCap C w k| < ηmin := fun k ↦
      hδpu_spec k v (hdist.trans_le
        ((min_le_right _ _).trans (Finset.inf'_le δpu (Finset.mem_univ k))))
    have hdcap2 : ∀ k, |powerUpperCap C w k - powerUpperCap C v k| < ηmin := fun k ↦ by
      rw [abs_sub_comm]; exact hdcap1 k
    have hupper := proj_rate_sub_lt C hK hηmin hη_spec hw hv hdwv hdcap1
    have hlower := proj_rate_sub_lt C hK hηmin hη_spec hv hw hdvw hdcap2
    rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨hlower, hupper⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hK
    have hem : IsEmpty K := ⟨fun k ↦ by simpa [hK] using Finset.mem_univ k⟩
    refine ⟨1, one_pos, fun v _ _ ↦ ?_⟩
    simp [optimalValueP3_apply, totalSubchannelRate_def, hε]

private lemma optimalValueP3_eq_optimalRateP2_iff_of_lt {K : Type*} [Fintype K]
    (C : SwarmDownlink K) (hunsat : C.Pmax < ∑ k, powerUpperCap C (optimalAuxP2 C) k)
    {w : K → ℝ} (hw : ∀ k, 0 ≤ w k ∧ subchannelRate C k (w k) 0 ≤ C.E k)
    (hval : optimalValueP3 C w = optimalRateP2 C) :
    w = optimalAuxP2 C := by
  have hfp := optimalP2_fixedPoint_and_zeroGap C
  let pStar : K → ℝ := optimalPowerP2 C
  let wStar : K → ℝ := optimalAuxP2 C
  have hpStar_mem : pStar ∈ feasibleSetP3 C wStar := by
    have hp := isFeasibleP2_iff.mp (optimalPowerP2_spec C).1
    exact mem_feasibleSetP3_iff.mpr ⟨hp.2.1, hp.2.2.1, hp.1⟩
  have hp0 : ∀ k, 0 ≤ pStar k := (isFeasibleP2_iff.mp (optimalPowerP2_spec C).1).2.2.1
  have hoce0 : ∀ k, subchannelRate C k (wStar k) 0 ≤ C.E k := fun k ↦
    (subchannelRate_zero_le_of_nonneg C k _ (hp0 k)).trans
      ((isFeasibleP2_iff.mp (optimalPowerP2_spec C).1).1 k)
  have hw_oce_pStar : ∀ k, subchannelRate C k (w k) (pStar k) ≤ C.E k := by
    have hbox := (mem_feasibleSetP3_iff_box C wStar pStar).mp hpStar_mem
    let q : K → ℝ := fun k ↦ min (pStar k) (powerUpperCap C w k)
    have hsum_le : ∑ k, q k ≤ C.Pmax :=
      (Finset.sum_le_sum fun k _ ↦ min_le_left (pStar k) _).trans hbox.2
    have hcap_nn : ∀ k, 0 ≤ powerUpperCap C w k :=
      fun k ↦ (powerUpperCap_nonneg_iff C w k).mpr (hw k).2
    have hq_mem : q ∈ feasibleSetP3 C w :=
      (mem_feasibleSetP3_iff_box C w q).mpr
        ⟨fun k ↦ ⟨le_min (hp0 k) (hcap_nn k), min_le_right _ _⟩, hsum_le⟩
    have hq_max : IsMaxOn (totalSubchannelRate C w) (feasibleSetP3 C w) q := by
      intro p hp
      have h1 : totalSubchannelRate C w p ≤ optimalValueP3 C w :=
        totalSubchannelRate_le_optimalValueP3 C hp
      have h2 : optimalRateP2 C ≤ totalSubchannelRate C w q := by
        rw [← hfp.2.2.1, optimalValueP4_apply, totalSubchannelRate_def, totalSubchannelRate_def]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hle : pStar k ≤ powerUpperCap C w k
        · rw [show q k = pStar k from min_eq_left hle]
          exact isMinOn_subchannelRate_optimalAuxP4 C (hp0 k) (hw k).1
        · push Not at hle
          rw [show q k = powerUpperCap C w k from min_eq_right hle.le, subchannelRate_powerUpperCap]
          have hfeas_p := (isFeasibleP2_iff.mp (optimalPowerP2_spec C).1).1 k
          simpa only [← optimalAuxP2_def] using hfeas_p
      exact h1.trans (hval.symm ▸ h2)
    have hq_eq : q = optimalPowerP3 C w := eq_optimalPowerP3_of_isMaxOn C hq_mem hq_max
    have hsum_q_eq_pStar : ∑ k, q k = ∑ k, pStar k := by
      by_cases hP0 : C.Pmax = 0
      · have hp0' : pStar = 0 := by
          dsimp only [pStar]; rw [← hfp.1]; exact optimalPowerP3_of_pmax_zero C hoce0 hP0
        have hq0' : q = 0 := by
          rw [hq_eq]; exact optimalPowerP3_of_pmax_zero C (fun k ↦ (hw k).2) hP0
        simp [hp0', hq0']
      · have hP_pos : 0 < C.Pmax := lt_of_le_of_ne C.hPmax_nonneg (Ne.symm hP0)
        obtain ⟨lam, hlam, htot⟩ := proposition2_exists_waterLevel C hoce0 hP_pos hunsat
        have hp_eq := optimalPowerP3_eq_waterfilling C hoce0 hP_pos hunsat hlam htot
        have hp_sum : ∑ k, pStar k = C.Pmax := by
          dsimp only [pStar]; rw [← hfp.1, hp_eq]; exact htot
        have hq_sum_cap : C.Pmax ≤ ∑ k, powerUpperCap C w k := by
          by_contra hlt
          push Not at hlt
          have hopt_cap := proposition2_optimal_p3_cap C (fun k ↦ (hw k).2) hlt.le
          have hval_cap : optimalValueP3 C w = ∑ k, C.E k := by
            rw [optimalValueP3_apply,
              ← eq_optimalPowerP3_of_isMaxOn C hopt_cap.1 hopt_cap.2.1, hopt_cap.2.2]
          have hlt_E : optimalRateP2 C < ∑ k, C.E k := by
            by_contra hge
            push Not at hge
            have hE_eq : ∀ k, subchannelRate C k (wStar k) (pStar k) = C.E k := fun k ↦ by
              by_contra hne
              have hlt_k := lt_of_le_of_ne
                ((isFeasibleP2_iff.mp (optimalPowerP2_spec C).1).1 k) hne
              have hsum_lt := Finset.sum_lt_sum
                (fun j _ ↦ (isFeasibleP2_iff.mp (optimalPowerP2_spec C).1).1 j)
                ⟨k, Finset.mem_univ k, hlt_k⟩
              rw [← totalSubchannelRate_def, ← optimalRateP2_def] at hsum_lt; linarith
            have hp_cap_eq : ∀ k, pStar k = powerUpperCap C wStar k := fun k ↦
              le_antisymm (hbox.1 k).2
                (by
                  by_contra hltc
                  push Not at hltc
                  have hst := (strictMonoOn_subchannelRate_p C k (wStar k)) (hp0 k)
                    ((powerUpperCap_nonneg_iff C wStar k).mpr (hoce0 k)) hltc
                  dsimp only at hst
                  rw [subchannelRate_powerUpperCap, hE_eq k] at hst
                  exact lt_irrefl _ hst)
            have hsum_le_P : ∑ k, powerUpperCap C wStar k ≤ C.Pmax := by
              have : (∑ k, powerUpperCap C wStar k) = ∑ k, pStar k :=
                Finset.sum_congr rfl fun k _ ↦ (hp_cap_eq k).symm
              rw [this]; exact hbox.2
            linarith
          rw [hval] at hval_cap; linarith
        by_cases hcap_w : C.Pmax < ∑ k, powerUpperCap C w k
        · obtain ⟨lam_w, hlam_w, htot_w⟩ :=
            proposition2_exists_waterLevel C (fun k ↦ (hw k).2) hP_pos hcap_w
          have hqw := optimalPowerP3_eq_waterfilling C (fun k ↦ (hw k).2) hP_pos hcap_w
            hlam_w htot_w
          rw [hq_eq, hqw, htot_w, hp_sum]
        · have hcap_eq : ∑ k, powerUpperCap C w k = C.Pmax := by
            push Not at hcap_w; exact le_antisymm hcap_w hq_sum_cap
          rw [hq_eq, optimalPowerP3_of_sum_le C hcap_eq.le, hcap_eq, hp_sum]
    have hdiff0 : ∑ k, (pStar k - q k) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_q_eq_pStar, sub_self]
    have hnn : ∀ k, 0 ≤ pStar k - q k := fun k ↦ sub_nonneg.mpr (min_le_left _ _)
    have hq_eq_pStar : ∀ k, q k = pStar k := fun k ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hdiff0 k (Finset.mem_univ k)
      linarith
    intro k
    rw [← hq_eq_pStar k]
    exact (mem_feasibleSetP3_iff.mp hq_mem).2.2 k
  have hpStar_mem_w : pStar ∈ feasibleSetP3 C w :=
    mem_feasibleSetP3_iff.mpr ⟨(mem_feasibleSetP3_iff.mp hpStar_mem).1, hp0, hw_oce_pStar⟩
  have hle_val : optimalRateP2 C ≤ totalSubchannelRate C w pStar := by
    rw [← hfp.2.2.1, optimalValueP4_apply]
    have hp3 := (proposition3_optimal_p4 C hp0).2 (fun k ↦ (hw k).1)
    change totalSubchannelRate C (optimalAuxP4 C pStar) pStar ≤ totalSubchannelRate C w pStar
      at hp3
    exact hp3
  have hge_val : totalSubchannelRate C w pStar ≤ optimalRateP2 C := by
    rw [← hval]; exact totalSubchannelRate_le_optimalValueP3 C hpStar_mem_w
  have heq_rate : totalSubchannelRate C w pStar = totalSubchannelRate C wStar pStar := by
    rw [optimalRateP2_def] at hle_val hge_val; linarith
  have hmin : IsMinOn (fun u ↦ totalSubchannelRate C u pStar) {u : K → ℝ | ∀ k, 0 ≤ u k} w := by
    intro u hu
    change totalSubchannelRate C w pStar ≤ totalSubchannelRate C u pStar
    rw [heq_rate]
    have hp3 := (proposition3_optimal_p4 C hp0).2 hu
    change totalSubchannelRate C (optimalAuxP4 C pStar) pStar ≤ totalSubchannelRate C u pStar
      at hp3
    rw [show wStar = optimalAuxP2 C from rfl, ← hfp.2.1]
    exact hp3
  exact (proposition3_unique_p4 C hp0 hmin).trans hfp.2.1

private lemma exp_neg_sub_le_sub {u y : ℝ} (hu : 0 ≤ u) (huy : u ≤ y) :
    Real.exp (-u) - Real.exp (-y) ≤ y - u := by
  have hsub : Real.exp (-u) - Real.exp (-y) = Real.exp (-u) * (1 - Real.exp (-(y - u))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
  have hle1 : 1 - Real.exp (-(y - u)) ≤ y - u := by linarith [Real.add_one_le_exp (-(y - u))]
  have hexpu : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hnn : 0 ≤ 1 - Real.exp (-(y - u)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr huy)))
  calc Real.exp (-u) - Real.exp (-y) = Real.exp (-u) * (1 - Real.exp (-(y - u))) := hsub
    _ ≤ 1 * (1 - Real.exp (-(y - u))) := mul_le_mul_of_nonneg_right hexpu hnn
    _ ≤ y - u := by linarith

private lemma monotoneOn_exp_E0_sub_exp {E₀ y : ℝ} (hEy : E₀ = 2 * y + Real.exp (-y)) :
    MonotoneOn (fun u : ℝ ↦ Real.exp (E₀ - Real.exp (-u)) - Real.exp u) (Icc 0 y) := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (E₀ - Real.exp (-u)) - Real.exp u
  have hd : ∀ u, HasDerivAt g
      (Real.exp (-u) * Real.exp (E₀ - Real.exp (-u)) - Real.exp u) u := fun u ↦ by
    have hin : HasDerivAt (fun x : ℝ ↦ E₀ - Real.exp (-x)) (Real.exp (-u)) u := by
      simpa using ((hasDerivAt_id u).neg.exp).const_sub E₀
    exact (hin.exp.congr_deriv (by rw [mul_comm])).sub (Real.hasDerivAt_exp u)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    (fun u _ ↦ (hd u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hd u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hd u).deriv]
  have hdiff : u ≤ E₀ - u - Real.exp (-u) := by
    have hbd := exp_neg_sub_le_sub hu.1.le hu.2.le
    linarith [hEy, hu.2.le]
  have hexp_le : Real.exp u ≤ Real.exp (E₀ - u - Real.exp (-u)) := Real.exp_le_exp.mpr hdiff
  have heq : Real.exp (-u) * Real.exp (E₀ - Real.exp (-u)) =
      Real.exp (E₀ - u - Real.exp (-u)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [heq]
  linarith [hexp_le]

private lemma saturated_aux_step_bound {K : Type*} (C : SwarmDownlink K) {u y β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hu_nn : 0 ≤ u) (hu_le : u ≤ y) {k : K}
    (hopt : Real.log ((1 + Real.sqrt (1 + 4 * ((C.σSq * Real.exp y / (C.l k) ^ 2) *
      (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - y - Real.exp (-y) + 1) - 1)) *
        (C.l k) ^ 2 / C.σSq)) / 2) = y) :
    let φ : ℝ := Real.log ((1 + Real.sqrt (1 + 4 * (powerUpperCap C (fun _ ↦ u) k) *
      (C.l k) ^ 2 / C.σSq)) / 2)
    0 ≤ y - ((1 - β) * u + β * φ) ∧
      y - ((1 - β) * u + β * φ) ≤ (1 - β / 2) * (y - u) ∧
      powerUpperCap C (fun _ ↦ u) k ≤ powerUpperCap C (fun _ ↦ y) k := by
  intro φ
  set E₀ : ℝ := C.E k * Real.log 2 / (C.B k * C.T) + 1
  have hy_nn : 0 ≤ y := hu_nn.trans hu_le
  have hexp_opt : (1 + Real.sqrt (1 + 4 * ((C.σSq * Real.exp y / (C.l k) ^ 2) *
      (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - y - Real.exp (-y) + 1) - 1)) *
        (C.l k) ^ 2 / C.σSq)) / 2 = Real.exp y := by
    have hpos : 0 < (1 + Real.sqrt (1 + 4 * ((C.σSq * Real.exp y / (C.l k) ^ 2) *
        (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - y - Real.exp (-y) + 1) - 1)) *
          (C.l k) ^ 2 / C.σSq)) / 2 := by
      have hs : 0 ≤ Real.sqrt (1 + 4 * ((C.σSq * Real.exp y / (C.l k) ^ 2) *
          (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - y - Real.exp (-y) + 1) - 1)) *
            (C.l k) ^ 2 / C.σSq) := Real.sqrt_nonneg _
      linarith
    exact (Real.log_injOn_pos hpos (Real.exp_pos y)) (by simpa using hopt)
  have hsq_opt : Real.exp y ^ 2 - Real.exp y =
      Real.exp y * (Real.exp (E₀ - y - Real.exp (-y)) - 1) := by
    have hsqrt_pos : 1 ≤ Real.sqrt (1 + 4 * ((C.σSq * Real.exp y / (C.l k) ^ 2) *
        (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - y - Real.exp (-y) + 1) - 1)) *
          (C.l k) ^ 2 / C.σSq) := by
      linarith [hexp_opt, Real.one_le_exp hy_nn]
    have hrad_nn : 0 ≤ 1 + 4 * ((C.σSq * Real.exp y / (C.l k) ^ 2) *
        (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - y - Real.exp (-y) + 1) - 1)) *
          (C.l k) ^ 2 / C.σSq := by
      by_contra hneg; push Not at hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hsqrt_pos; linarith
    have hsqrt_eq : Real.sqrt (1 + 4 * ((C.σSq * Real.exp y / (C.l k) ^ 2) *
        (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - y - Real.exp (-y) + 1) - 1)) *
          (C.l k) ^ 2 / C.σSq) = 2 * Real.exp y - 1 := by linarith
    have hsq := congrArg (· ^ 2) hsqrt_eq
    rw [Real.sq_sqrt hrad_nn] at hsq
    have hsimp : 4 * ((C.σSq * Real.exp y / (C.l k) ^ 2) *
        (Real.exp (C.E k * Real.log 2 / (C.B k * C.T) - y - Real.exp (-y) + 1) - 1)) *
          (C.l k) ^ 2 / C.σSq =
        4 * (Real.exp y * (Real.exp (E₀ - y - Real.exp (-y)) - 1)) := by
      simp only [E₀]; field_simp [C.hσSq_pos.ne', (C.hl_pos k).ne']; ring_nf
    linarith [hsq, hsimp]
  have hEy : E₀ = 2 * y + Real.exp (-y) := by
    have heq1 : Real.exp y * Real.exp (E₀ - y - Real.exp (-y)) = Real.exp (2 * y) := by
      have : Real.exp y ^ 2 = Real.exp (2 * y) := by rw [← Real.exp_nat_mul]; ring_nf
      linarith
    rw [← Real.exp_add] at heq1
    have := Real.exp_injective heq1
    linarith
  have hexp_bound := exp_neg_sub_le_sub hu_nn hu_le
  have hau_nn : 0 ≤ E₀ - u - Real.exp (-u) := by linarith [hEy]
  have hpu_nn : 0 ≤ powerUpperCap C (fun _ ↦ u) k := by
    rw [powerUpperCap_apply]
    refine mul_nonneg (div_nonneg (mul_nonneg C.hσSq_pos.le (Real.exp_pos _).le) (sq_nonneg _))
      (sub_nonneg.mpr (Real.one_le_exp ?_))
    have hE_eq : C.E k * Real.log 2 / (C.B k * C.T) - u - Real.exp (-u) + 1 =
        E₀ - u - Real.exp (-u) := by simp only [E₀]; ring
    linarith
  have hR_def : Real.exp φ =
      (1 + Real.sqrt (1 + 4 * (powerUpperCap C (fun _ ↦ u) k) * (C.l k) ^ 2 / C.σSq)) / 2 := by
    dsimp only [φ]
    have hpos : 0 < (1 + Real.sqrt (1 + 4 * (powerUpperCap C (fun _ ↦ u) k) * (C.l k) ^ 2 /
        C.σSq)) / 2 := by
      have hs : 0 ≤ Real.sqrt (1 + 4 * (powerUpperCap C (fun _ ↦ u) k) * (C.l k) ^ 2 /
          C.σSq) := Real.sqrt_nonneg _
      linarith
    exact Real.exp_log hpos
  have hR_ge1 : 1 ≤ Real.exp φ := by
    rw [hR_def]
    have hs : 1 ≤ Real.sqrt (1 + 4 * (powerUpperCap C (fun _ ↦ u) k) *
        (C.l k) ^ 2 / C.σSq) := by
      have h4_nn : 0 ≤ 4 * (powerUpperCap C (fun _ ↦ u) k) * (C.l k) ^ 2 / C.σSq :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpu_nn) (sq_nonneg _)) C.hσSq_pos.le
      simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + 4 *
        (powerUpperCap C (fun _ ↦ u) k) * (C.l k) ^ 2 / C.σSq)
    linarith
  have hR_sq : Real.exp φ ^ 2 - Real.exp φ =
      Real.exp u * (Real.exp (E₀ - u - Real.exp (-u)) - 1) := by
    rw [hR_def]
    have hrad : 0 ≤ 1 + 4 * (powerUpperCap C (fun _ ↦ u) k) * (C.l k) ^ 2 / C.σSq :=
      add_nonneg zero_le_one
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpu_nn) (sq_nonneg _)) C.hσSq_pos.le)
    calc ((1 + Real.sqrt (1 + 4 * (powerUpperCap C (fun _ ↦ u) k) *
            (C.l k) ^ 2 / C.σSq)) / 2) ^ 2 -
          (1 + Real.sqrt (1 + 4 * (powerUpperCap C (fun _ ↦ u) k) * (C.l k) ^ 2 / C.σSq)) / 2
        = (Real.sqrt (1 + 4 * (powerUpperCap C (fun _ ↦ u) k) *
            (C.l k) ^ 2 / C.σSq) ^ 2 - 1) / 4 := by ring
      _ = powerUpperCap C (fun _ ↦ u) k * (C.l k) ^ 2 / C.σSq := by rw [Real.sq_sqrt hrad]; ring
      _ = Real.exp u * (Real.exp (E₀ - u - Real.exp (-u)) - 1) := by
          rw [powerUpperCap_apply]; simp only [E₀]
          field_simp [C.hσSq_pos.ne', (C.hl_pos k).ne']; ring_nf
  have hR_le_exp2y : Real.exp φ ^ 2 - Real.exp φ ≤ Real.exp (2 * y) - Real.exp y := by
    have hmono := monotoneOn_exp_E0_sub_exp hEy ⟨hu_nn, hu_le⟩ ⟨hy_nn, le_rfl⟩ hu_le
    have hlhs : Real.exp φ ^ 2 - Real.exp φ = Real.exp (E₀ - Real.exp (-u)) - Real.exp u := by
      rw [hR_sq, mul_sub, mul_one, mul_comm (Real.exp u), ← Real.exp_add]
      congr 2; ring
    have hrhs : Real.exp (2 * y) - Real.exp y = Real.exp (E₀ - Real.exp (-y)) - Real.exp y := by
      have : E₀ - Real.exp (-y) = 2 * y := by linarith [hEy]
      rw [this]
    rw [hlhs, hrhs]; exact hmono
  have hφ_le_y : φ ≤ y := by
    by_contra hlt; push Not at hlt
    have hEy1 : 1 ≤ Real.exp y := Real.one_le_exp hy_nn
    have hRgt : Real.exp y < Real.exp φ := Real.exp_lt_exp.mpr hlt
    have hquad : Real.exp y ^ 2 - Real.exp y < Real.exp φ ^ 2 - Real.exp φ := by
      have : (Real.exp φ - Real.exp y) * (Real.exp φ + Real.exp y - 1) =
          (Real.exp φ ^ 2 - Real.exp φ) - (Real.exp y ^ 2 - Real.exp y) := by ring
      have hp1 : 0 < Real.exp φ - Real.exp y := sub_pos.mpr hRgt
      have hp2 : 0 < Real.exp φ + Real.exp y - 1 := by linarith
      linarith [mul_pos hp1 hp2]
    have heq2y : Real.exp y ^ 2 = Real.exp (2 * y) := by rw [← Real.exp_nat_mul]; ring_nf
    linarith
  have hcap_le : powerUpperCap C (fun _ ↦ u) k ≤ powerUpperCap C (fun _ ↦ y) k := by
    have hmul := mul_le_mul_of_nonneg_right hR_le_exp2y
      (div_nonneg C.hσSq_pos.le (sq_nonneg (C.l k)))
    have hlhs : (Real.exp φ ^ 2 - Real.exp φ) * (C.σSq / (C.l k) ^ 2) =
        powerUpperCap C (fun _ ↦ u) k := by
      rw [hR_sq, powerUpperCap_apply]; simp only [E₀]
      field_simp [C.hσSq_pos.ne', (C.hl_pos k).ne']; ring_nf
    have hrhs : (Real.exp (2 * y) - Real.exp y) * (C.σSq / (C.l k) ^ 2) =
        powerUpperCap C (fun _ ↦ y) k := by
      have heq2y : Real.exp (2 * y) = Real.exp y ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      rw [heq2y, hsq_opt, powerUpperCap_apply]; simp only [E₀]
      field_simp [C.hσSq_pos.ne', (C.hl_pos k).ne']; ring_nf
    linarith
  have hmid_le_R : Real.exp ((y + u) / 2) ≤ Real.exp φ := by
    have hEy1 : 1 ≤ Real.exp ((y + u) / 2) := Real.one_le_exp (by linarith)
    have ht_quad : Real.exp ((y + u) / 2) ^ 2 - Real.exp ((y + u) / 2) ≤
        Real.exp φ ^ 2 - Real.exp φ := by
      have hsq_m : Real.exp ((y + u) / 2) ^ 2 = Real.exp (y + u) := by
        rw [← Real.exp_nat_mul]; ring_nf
      have hdiff_exp : y + u ≤ E₀ - Real.exp (-u) := by linarith [hEy, hexp_bound]
      have hexp_ge : Real.exp (y + u) ≤ Real.exp u * Real.exp (E₀ - u - Real.exp (-u)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hEu_le_m : Real.exp u ≤ Real.exp ((y + u) / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith [hR_sq, hsq_m, hexp_ge, hEu_le_m]
    by_contra hlt; push Not at hlt
    have hquad : Real.exp φ ^ 2 - Real.exp φ <
        Real.exp ((y + u) / 2) ^ 2 - Real.exp ((y + u) / 2) := by
      have : (Real.exp ((y + u) / 2) - Real.exp φ) *
            (Real.exp ((y + u) / 2) + Real.exp φ - 1) =
          (Real.exp ((y + u) / 2) ^ 2 - Real.exp ((y + u) / 2)) -
            (Real.exp φ ^ 2 - Real.exp φ) := by ring
      have hp1 : 0 < Real.exp ((y + u) / 2) - Real.exp φ := sub_pos.mpr hlt
      have hp2 : 0 < Real.exp ((y + u) / 2) + Real.exp φ - 1 := by linarith
      linarith [mul_pos hp1 hp2]
    linarith
  have hmid_le_φ : (y + u) / 2 ≤ φ := Real.exp_le_exp.mp hmid_le_R
  exact ⟨by nlinarith [sub_nonneg.mpr hβ1, hβ0, hu_le, hφ_le_y],
    by nlinarith [hβ0, hmid_le_φ], hcap_le⟩

/-- In the OCE-saturated regime `∑ k, powerUpperCap C (optimalAuxP2 C) k ≤ C.Pmax`, every
coordinate `k` of the auxiliary iterate `(pdsdIter C s).1 k` converges linearly to
`optimalAuxP2 C k` at rate `(1 - β / 2)^s`:
`0 ≤ w_k^* - w_k^s ≤ (1 - β / 2)^s * w_k^*`. -/
theorem pdsdIter_aux_saturated_linear_decay {K : Type*} [Fintype K] [Nonempty K]
    (C : SwarmDownlink K) (hsat : ∑ k, powerUpperCap C (optimalAuxP2 C) k ≤ C.Pmax) (s : ℕ)
    (k : K) :
    0 ≤ optimalAuxP2 C k - (pdsdIter C s).1 k ∧
      optimalAuxP2 C k - (pdsdIter C s).1 k ≤
        (1 - pdsdStepLength C / 2) ^ s * optimalAuxP2 C k := by
  have hfp := optimalP2_fixedPoint_and_zeroGap C
  have hwStar_nn : ∀ j, 0 ≤ optimalAuxP2 C j :=
    (isFeasibleP2_iff.mp (optimalPowerP2_spec C).1).2.2.2
  have hopt_cap : optimalPowerP3 C (optimalAuxP2 C) = powerUpperCap C (optimalAuxP2 C) :=
    optimalPowerP3_of_sum_le C hsat
  have hpStar_eq_cap : optimalPowerP2 C = powerUpperCap C (optimalAuxP2 C) := by
    rw [← hfp.1, hopt_cap]
  have hopt_k : ∀ j, Real.log ((1 + Real.sqrt (1 + 4 * ((C.σSq * Real.exp (optimalAuxP2 C j) /
      (C.l j) ^ 2) * (Real.exp (C.E j * Real.log 2 / (C.B j * C.T) - optimalAuxP2 C j -
        Real.exp (-optimalAuxP2 C j) + 1) - 1)) * (C.l j) ^ 2 / C.σSq)) / 2) =
      optimalAuxP2 C j := fun j ↦ by
    have := congrFun hfp.2.1 j
    rw [optimalAuxP4_apply, hpStar_eq_cap] at this
    simpa [powerUpperCap_apply] using this
  have hβ0 : 0 ≤ pdsdStepLength C := (pdsdStepLength_pos C).le
  have hβ1 : pdsdStepLength C ≤ 1 := pdsdStepLength_le_one C
  have h1β2 : 0 ≤ 1 - pdsdStepLength C / 2 := by linarith
  have hw_le_all : ∀ t : ℕ, ∀ j : K,
      0 ≤ optimalAuxP2 C j - (pdsdIter C t).1 j ∧
        optimalAuxP2 C j - (pdsdIter C t).1 j ≤
          (1 - pdsdStepLength C / 2) ^ t * optimalAuxP2 C j := by
    intro t
    induction t with
    | zero =>
      intro j
      simp only [pdsdIter_zero, initW_apply, sub_zero, pow_zero, one_mul]
      exact ⟨hwStar_nn j, le_rfl⟩
    | succ t ih =>
      have hw_t_le : ∀ j, (pdsdIter C t).1 j ≤ optimalAuxP2 C j := fun j ↦ by linarith [(ih j).1]
      have hstep : ∀ j,
          let φ := Real.log ((1 + Real.sqrt (1 + 4 *
            (powerUpperCap C (fun _ ↦ (pdsdIter C t).1 j) j) * (C.l j) ^ 2 / C.σSq)) / 2)
          0 ≤ optimalAuxP2 C j - ((1 - pdsdStepLength C) * (pdsdIter C t).1 j +
              pdsdStepLength C * φ) ∧
            optimalAuxP2 C j - ((1 - pdsdStepLength C) * (pdsdIter C t).1 j +
              pdsdStepLength C * φ) ≤
              (1 - pdsdStepLength C / 2) * (optimalAuxP2 C j - (pdsdIter C t).1 j) ∧
            powerUpperCap C (fun _ ↦ (pdsdIter C t).1 j) j ≤
              powerUpperCap C (fun _ ↦ optimalAuxP2 C j) j := fun j ↦
        saturated_aux_step_bound C hβ0 hβ1 ((pdsdIter_feasible_invariant C t).1 j).1
          (hw_t_le j) (hopt_k j)
      have hsum_cap_t : ∑ j, powerUpperCap C (pdsdIter C t).1 j ≤ C.Pmax := by
        calc ∑ j, powerUpperCap C (pdsdIter C t).1 j
            ≤ ∑ j, powerUpperCap C (optimalAuxP2 C) j :=
              Finset.sum_le_sum fun j _ ↦ by
                have hc := (hstep j).2.2
                simpa [powerUpperCap_apply] using hc
          _ ≤ C.Pmax := hsat
      have hhat_sum_le : ∑ j, powerUpperCap C (hatW C (pdsdStepLength C) (pdsdIter C t).1) j ≤
          C.Pmax := by
        calc ∑ j, powerUpperCap C (hatW C (pdsdStepLength C) (pdsdIter C t).1) j
            ≤ ∑ j, powerUpperCap C (optimalAuxP2 C) j := Finset.sum_le_sum fun j _ ↦ by
              have hhat_nn : 0 ≤ hatW C (pdsdStepLength C) (pdsdIter C t).1 j := by
                rw [hatW_apply]
                exact add_nonneg
                  (mul_nonneg (sub_nonneg.mpr hβ1) ((pdsdIter_feasible_invariant C t).1 j).1)
                  (mul_nonneg hβ0 (optimalAuxP4_nonneg C
                    ((isFeasibleP2_iff.mp (pdsdIter_feasible_invariant C t).2.1).2.2.1 j)))
              have hhat_le : hatW C (pdsdStepLength C) (pdsdIter C t).1 j ≤ optimalAuxP2 C j := by
                rw [hatW_apply, optimalPowerP3_of_sum_le C hsum_cap_t, optimalAuxP4_apply]
                have := (hstep j).1
                have heq : powerUpperCap C (pdsdIter C t).1 j =
                    powerUpperCap C (fun _ ↦ (pdsdIter C t).1 j) j := by
                  simp [powerUpperCap_apply]
                rw [← heq] at this
                linarith
              have hs' := (saturated_aux_step_bound C hβ0 hβ1 hhat_nn hhat_le (hopt_k j)).2.2
              simpa [powerUpperCap_apply] using hs'
          _ ≤ C.Pmax := hsat
      have hw_t_val :
          optimalValueP3 C (hatW C (pdsdStepLength C) (pdsdIter C t).1) = ∑ j, C.E j := by
        have hoce_hat : ∀ j,
            subchannelRate C j (hatW C (pdsdStepLength C) (pdsdIter C t).1 j) 0 ≤ C.E j :=
          fun j ↦ by
            have hgf := isFeasibleP2_iff.mp (isFeasibleP2_optimalAuxP4_of_isFeasibleP2 C
              (pdsdIter_feasible_invariant C t).2.1)
            have hw'_oce :
                subchannelRate C j (optimalAuxP4 C (optimalPowerP3 C (pdsdIter C t).1) j) 0 ≤
                  C.E j :=
              (subchannelRate_zero_le_of_nonneg C j _ (hgf.2.2.1 j)).trans (hgf.1 j)
            rw [hatW_apply]
            have hconv := (strictConvexOn_subchannelRate_w C j le_rfl).convexOn.2
              ((pdsdIter_feasible_invariant C t).1 j).1 (hgf.2.2.2 j)
              (sub_nonneg.mpr hβ1) hβ0 (by ring)
            simp only [smul_eq_mul] at hconv
            exact hconv.trans ((add_le_add
              (mul_le_mul_of_nonneg_left ((pdsdIter_feasible_invariant C t).1 j).2
                (sub_nonneg.mpr hβ1))
              (mul_le_mul_of_nonneg_left hw'_oce hβ0)).trans_eq (by ring))
        have hopt := proposition2_optimal_p3_cap C hoce_hat hhat_sum_le
        rw [optimalValueP3_apply, ← eq_optimalPowerP3_of_isMaxOn C hopt.1 hopt.2.1, hopt.2.2]
      have hoce_wStar : ∀ j, subchannelRate C j (optimalAuxP2 C j) 0 ≤ C.E j := fun j ↦ by
        have hp_iff := isFeasibleP2_iff.mp (optimalPowerP2_spec C).1
        exact (subchannelRate_zero_le_of_nonneg C j _ (hp_iff.2.2.1 j)).trans (hp_iff.1 j)
      have hRstar_eq_sum : optimalRateP2 C = ∑ j, C.E j := by
        have hopt := proposition2_optimal_p3_cap C hoce_wStar hsat
        rw [← hfp.2.2.2, optimalValueP3_apply,
          ← eq_optimalPowerP3_of_isMaxOn C hopt.1 hopt.2.1, hopt.2.2]
      have hGp_ge : ∑ j, C.E j ≤ optimalValueP3 C (optimalAuxP4 C (pdsdIter C t).2) := by
        rw [← hRstar_eq_sum]
        exact (pdsdIter_primalDual_bracket C t).2.trans (min_le_right _ _)
      have hnext_eq : (pdsdIter C (t + 1)).1 = hatW C (pdsdStepLength C) (pdsdIter C t).1 := by
        rw [pdsdIter_succ, nextW_def, ite_eq_left_iff.mpr fun hnot ↦
          False.elim (hnot (by rw [hw_t_val]; exact hGp_ge))]
      intro j
      rw [hnext_eq, hatW_apply, optimalPowerP3_of_sum_le C hsum_cap_t, optimalAuxP4_apply]
      have hs := hstep j
      have heq : powerUpperCap C (pdsdIter C t).1 j =
          powerUpperCap C (fun _ ↦ (pdsdIter C t).1 j) j := by
        simp [powerUpperCap_apply]
      rw [← heq] at hs
      refine ⟨hs.1, hs.2.1.trans ?_⟩
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih j).2 h1β2
  exact hw_le_all s k

/-- Vector convergence `(pdsdIter C s).1 → optimalAuxP2 C` as `s → ∞` across all parameter
regimes (both OCE-saturated and power-limited). -/
theorem tendsto_pdsdIter_aux {K : Type*} [Fintype K] [Nonempty K] (C : SwarmDownlink K) :
    Tendsto (fun s ↦ (pdsdIter C s).1) atTop (𝓝 (optimalAuxP2 C)) := by
  by_cases hsat : ∑ k, powerUpperCap C (optimalAuxP2 C) k ≤ C.Pmax
  · rw [tendsto_pi_nhds]
    intro k
    have hβ_pos : 0 < pdsdStepLength C := pdsdStepLength_pos C
    have hβ_le : pdsdStepLength C ≤ 1 := pdsdStepLength_le_one C
    have hr0 : 0 ≤ 1 - pdsdStepLength C / 2 := by linarith
    have hr1 : 1 - pdsdStepLength C / 2 < 1 := by linarith
    have ht_rhs : Tendsto (fun s ↦ (1 - pdsdStepLength C / 2) ^ s * optimalAuxP2 C k)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (optimalAuxP2 C k)
    have ht_sub : Tendsto (fun s ↦ optimalAuxP2 C k - (pdsdIter C s).1 k) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
        (fun s ↦ (pdsdIter_aux_saturated_linear_decay C hsat s k).1)
        (fun s ↦ (pdsdIter_aux_saturated_linear_decay C hsat s k).2)
    have heq : (fun s ↦ (pdsdIter C s).1 k) =
        fun s ↦ optimalAuxP2 C k - (optimalAuxP2 C k - (pdsdIter C s).1 k) := by
      ext s; ring
    rw [heq]
    have hsub' := tendsto_const_nhds (x := optimalAuxP2 C k) |>.sub ht_sub
    simpa only [sub_zero] using hsub'
  · push Not at hsat
    let W0 : Set (K → ℝ) := {w | ∀ k, 0 ≤ w k ∧ subchannelRate C k (w k) 0 ≤ C.E k}
    have hmem_iter : ∀ s, (pdsdIter C s).1 ∈ W0 := fun s ↦ (pdsdIter_feasible_invariant C s).1
    have hf_next : ∀ s, optimalValueP3 C (pdsdIter C (s + 1)).1 ≤
        optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2) := fun s ↦ by
      rw [pdsdIter_succ, optimalValueP3_nextW]
      exact min_le_right _ _
    have hf_ge : ∀ s, optimalRateP2 C ≤ optimalValueP3 C (pdsdIter C (s + 1)).1 := fun s ↦
      (pdsdIter_primalDual_bracket C (s + 1)).2.trans (min_le_left _ _)
    have hGp_mem : ∀ s, optimalAuxP4 C (pdsdIter C s).2 ∈ W0 := fun s k ↦ by
      have hgp := isFeasibleP2_iff.mp (pdsdIter_feasible_invariant C s).2.2
      exact ⟨hgp.2.2.2 k, (subchannelRate_zero_le_of_nonneg C k _ (hgp.2.2.1 k)).trans (hgp.1 k)⟩
    have hwStar_mem : optimalAuxP2 C ∈ W0 := fun k ↦ by
      have hfp := (optimalPowerP2_spec C).1
      have hiff := isFeasibleP2_iff.mp hfp
      exact ⟨hiff.2.2.2 k,
        (subchannelRate_zero_le_of_nonneg C k _ (hiff.2.2.1 k)).trans (hiff.1 k)⟩
    have hf_Gp : Tendsto (fun s ↦ optimalValueP3 C (optimalAuxP4 C (pdsdIter C s).2))
        atTop (𝓝 (optimalRateP2 C)) := by
      have hcont := (continuousOn_optimalValueP3 C (optimalAuxP2 C) hwStar_mem).tendsto
      have hev : Tendsto (fun s ↦ optimalAuxP4 C (pdsdIter C s).2) atTop
          (𝓝[W0] (optimalAuxP2 C)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_optimalAuxP4_pdsdIter C) (Filter.Eventually.of_forall hGp_mem)
      have hcomp : Tendsto (optimalValueP3 C ∘ fun s ↦ optimalAuxP4 C (pdsdIter C s).2) atTop
          (𝓝 (optimalValueP3 C (optimalAuxP2 C))) := hcont.comp hev
      rw [(optimalP2_fixedPoint_and_zeroGap C).2.2.2] at hcomp
      exact hcomp
    have hf_shift : Tendsto (fun s ↦ optimalValueP3 C (pdsdIter C (s + 1)).1)
        atTop (𝓝 (optimalRateP2 C)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf_Gp hf_ge hf_next
    have hf_w : Tendsto (fun s ↦ optimalValueP3 C (pdsdIter C s).1)
        atTop (𝓝 (optimalRateP2 C)) :=
      (tendsto_add_atTop_iff_nat 1).mp hf_shift
    refine (zero_oce_feasible_aux_compact C).tendsto_nhds_of_unique_mapClusterPt
      (Filter.Eventually.of_forall hmem_iter) fun w hw hclust ↦ ?_
    have hc_at : Tendsto (optimalValueP3 C) (𝓝 w ⊓ map (fun s ↦ (pdsdIter C s).1) atTop)
        (𝓝 (optimalValueP3 C w)) := by
      have hcW := continuousOn_optimalValueP3 C w hw
      have hle : 𝓝 w ⊓ map (fun s ↦ (pdsdIter C s).1) atTop ≤ 𝓝[W0] w :=
        le_inf inf_le_left
          (inf_le_right.trans (tendsto_principal.mpr (Filter.Eventually.of_forall hmem_iter)))
      exact hcW.tendsto.mono_left hle
    have hcl_val : MapClusterPt (optimalValueP3 C w) atTop
        (fun s ↦ optimalValueP3 C (pdsdIter C s).1) :=
      hclust.tendsto_comp' hc_at
    have hval_eq : optimalValueP3 C w = optimalRateP2 C := by
      by_contra hne
      obtain ⟨U, V, hUo, hVo, hwU, hRV, hdisj⟩ := t2_separation hne
      have h1 := hcl_val.frequently (hUo.mem_nhds hwU)
      have h2 := hf_w.eventually (hVo.mem_nhds hRV)
      obtain ⟨s, hs1, hs2⟩ := (h1.and_eventually h2).exists
      exact Set.disjoint_left.mp hdisj hs1 hs2
    exact optimalValueP3_eq_optimalRateP2_iff_of_lt C hsat hw hval_eq

end AuxiliaryIterateLimit

end Papers.arxiv_2609_39776
