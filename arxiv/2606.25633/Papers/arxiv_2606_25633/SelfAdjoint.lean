module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aakriti Sharma, "Complex symmetric
   generalized product type operators on weighted Bergman spaces", arXiv:2606.25633,
   https://arxiv.org/abs/2606.25633. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25633.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Self-Adjoint Weighted Composition-Differentiation Operators (`arXiv:2606.25633`)

Formalization under standard Lean axioms of Section 2, Theorem 2 of Aakriti Sharma,
"Complex symmetric generalized product type operators on weighted Bergman spaces"
(`arXiv:2606.25633`), together with Erratum 3 counterexamples and a joint non-vacuity witness.

## Main declarations

* `theorem2_selfAdjoint_iff`, `theorem2_selfAdjoint_coeffs`: repaired Theorem 2 characterization
  of self-adjoint operators $W_{u,\vartheta}^n$ on $A_\beta^2(\mathbb{D})$ ($c_0, c_2 \in
  \mathbb{R}$, $c_0 \ne 0$, $c_1 \in \mathbb{D}$, $1 - \overline{c_1} z$ denominators, and
  $c_2 z$ numerator).
* `erratum3_converse_counterexample`, `erratum3_forward_counterexample`: Erratum 3 counterexamples
  refuting the un-repaired paper formulation in both directions.
* `theorem2_nonvacuity_witness`: non-vacuity witness on $A_{1/2}^2(\mathbb{D})$ with $n = 1$.

## Source correspondence

* Section 2, Theorem 2: `theorem2_selfAdjoint_iff`,
  `theorem2_selfAdjoint_coeffs`, `theorem2_nonvacuity_witness`,
  `erratum3_converse_counterexample`, `erratum3_forward_counterexample`.

## Formalization Notes

* **Erratum 3 (Section 2, Theorem 2)**: omits $z$ in $\vartheta(z) = c_1 + c_2 z /
  (1 - \overline{c_1} z)$, writes $1 - c_1 z$ instead of $1 - \overline{c_1} z$, and omits
  $c_1 \in \mathbb{D}$.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexInnerProductSpace ENNReal Real

namespace Papers.arxiv_2606_25633

open Complex.DiskWeightedBergmanSpace

/-! ### Section 2, Theorem 2 and Erratum 3 -/

section Theorem2

private lemma cpow_neg_inv {w s : ℂ} : (w ^ (-s))⁻¹ = w ^ s := by
  rw [Complex.cpow_neg, inv_inv]

private lemma cpow_neg_eq_sub_one_mul {w s : ℂ} (hw : w ≠ 0) : w ^ (-s) = w ^ (-s - 1) * w := by
  conv_lhs => rw [show (-s : ℂ) = (-s - 1) + 1 by ring, Complex.cpow_add _ _ hw, Complex.cpow_one]

private lemma analyticOnNhd_cpow_const {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hslit : ∀ w ∈ U, f w ∈ slitPlane) (s : ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ (f w) ^ s) U :=
  DifferentiableOn.analyticOnNhd
    (fun w hw ↦ ((hf w hw).differentiableAt.cpow_const (hslit w hw)).differentiableWithinAt) hU

private lemma theorem2_kernel_eq_iff {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) :
    IsSelfAdjoint (weightedCompDiffOp β n hW) ↔
      ∀ (ξ : ℂ) (_ : ξ ∈ ball (0 : ℂ) 1) (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1),
        u z * star ξ ^ n * (1 - star ξ * ϑ z) ^ (-(β + n + 2 : ℂ)) =
          star (u ξ) * z ^ n * (1 - star (ϑ ξ) * z) ^ (-(β + n + 2 : ℂ)) := by
  rw [isSelfAdjoint_iff_forall_reproducingKernel]
  have hβ : -1 < β := Fact.out
  let Ksa : ℂ := ((β + 1 : ℝ) : ℂ) * (∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ))
  have hKsa_ne : Ksa ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Complex.ofReal_ne_zero.mpr (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]))
  refine forall₄_congr fun ξ hξ z hz ↦ ?_
  have hϑz : ϑ z ∈ ball (0 : ℂ) 1 := hW.mapsTo hz
  have hLHS :
      weightedCompDiffOp β n hW (reproducingKernel β ξ hξ) z =
        Ksa * (u z * star ξ ^ n * (1 - star ξ * ϑ z) ^ (-(β + n + 2 : ℂ))) := by
    rw [weightedCompDiffOp_apply_of_mem β n hW _ hz]
    have hev : (reproducingKernel β ξ hξ : ℂ → ℂ) =ᶠ[𝓝 (ϑ z)]
        fun w : ℂ ↦ ((β + 1 : ℝ) : ℂ) * (1 - star ξ * w) ^ (-(β + 2 : ℂ)) := by
      filter_upwards [isOpen_ball.mem_nhds hϑz] with w hw
      rw [reproducingKernel_apply_of_mem β ξ hξ hw, weightedBergmanKernel_def]
    have hnorm : ‖star ξ * ϑ z‖ < 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hϑz).le (norm_nonneg ξ)).trans_lt
        ((mul_one ‖ξ‖).trans_lt (mem_ball_zero_iff.mp hξ))
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
      iteratedDeriv_one_sub_mul_cpow n (β + 2 : ℂ) (star ξ) hnorm]
    have hprod_cast : (∏ i ∈ Finset.range n, ((β + 2 : ℂ) + i)) =
        ∏ i ∈ Finset.range n, ((β + 2 + i : ℝ) : ℂ) :=
      Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hprod_cast, show -((β + 2 : ℂ) + n) = -(β + n + 2 : ℂ) by ring]; dsimp only [Ksa]; ring
  rw [hLHS, show (weightedCompDiffOp β n hW).adjoint (reproducingKernel β ξ hξ) z =
      Ksa * (star (u ξ) * z ^ n * (1 - star (ϑ ξ) * z) ^ (-(β + n + 2 : ℂ))) by
    rw [lemma1_adjoint_reproducingKernel_apply hW hξ hz, weightedBergmanDerivKernel_def]
    dsimp only [Ksa]; ring, mul_right_inj' hKsa_ne]

private lemma theorem2_forward {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ) (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0)
    (hker : ∀ (ξ : ℂ) (_ : ξ ∈ ball (0 : ℂ) 1) (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1),
      u z * star ξ ^ n * (1 - star ξ * ϑ z) ^ (-(β + n + 2 : ℂ)) =
        star (u ξ) * z ^ n * (1 - star (ϑ ξ) * z) ^ (-(β + n + 2 : ℂ))) :
    (iteratedDeriv n u 0 / (n.factorial : ℂ)).re ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        u z = (((iteratedDeriv n u 0 / (n.factorial : ℂ)).re : ℝ) : ℂ) * z ^ n /
          (1 - star (ϑ 0) * z) ^ (β + n + 2 : ℂ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ϑ z = ϑ 0 + (((deriv ϑ 0).re : ℝ) : ℂ) * z / (1 - star (ϑ 0) * z)) := by
  let s : ℝ := β + n + 2
  have hs_cast : (s : ℂ) = (β + n + 2 : ℂ) := by dsimp only [s]; push_cast; ring
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hϑ0 : ϑ 0 ∈ ball (0 : ℂ) 1 := hW.mapsTo h0
  have hu_an : AnalyticOnNhd ℂ u (ball (0 : ℂ) 1) :=
    hW.differentiableOn_weight.analyticOnNhd isOpen_ball
  have hϑ_an : AnalyticOnNhd ℂ ϑ (ball (0 : ℂ) 1) :=
    hW.differentiableOn_symbol.analyticOnNhd isOpen_ball
  obtain ⟨z₁, hz₁, hz₁0, huz₁⟩ := exists_ne_and_ne_zero_of_analyticOnNhd hu_an hu_nz h0
  have hnorm_wz : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, ‖w * z‖ < 1 := fun w hw z hz ↦ by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (norm_nonneg w)).trans_lt
      ((mul_one ‖w‖).trans_lt (mem_ball_zero_iff.mp hw))
  let g : ℂ → ℂ := fun ξ ↦
    star (u z₁) * (star z₁ ^ n)⁻¹ *
      (1 - ξ * star (ϑ z₁)) ^ (-(s : ℂ)) * (1 - ϑ ξ * star z₁) ^ (s : ℂ)
  have hg_an : AnalyticAt ℂ g 0 :=
    (analyticAt_const.mul
      (analyticAt_cpow_const (f := fun ξ : ℂ ↦ 1 - ξ * star (ϑ z₁)) (by fun_prop)
        (by simp : (1 - (0 : ℂ) * star (ϑ z₁)) ∈ slitPlane) (-(s : ℂ)))).mul
      (analyticAt_cpow_const (f := fun ξ : ℂ ↦ 1 - ϑ ξ * star z₁)
        (by have := hϑ_an 0 h0; fun_prop)
        (one_sub_mul_mem_slitPlane_of_norm_lt_one
          (hnorm_wz (ϑ 0) hϑ0 (star z₁) (by simpa using hz₁)))
        (s : ℂ))
  have hg_ne : g 0 ≠ 0 := by
    have hs2_ne : 1 - ϑ 0 * star z₁ ≠ 0 := slitPlane_ne_zero
      (one_sub_mul_mem_slitPlane_of_norm_lt_one
        (hnorm_wz (ϑ 0) hϑ0 (star z₁) (by simpa using hz₁)))
    dsimp only [g]; simp only [zero_mul, sub_zero, Complex.one_cpow, mul_one]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr huz₁)
      (inv_ne_zero (pow_ne_zero n (star_ne_zero.mpr hz₁0))))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hs2_ne))
  have hug : ∀ᶠ ξ in 𝓝 (0 : ℂ), u ξ = ξ ^ n * g ξ := by
    filter_upwards [isOpen_ball.mem_nhds h0] with ξ hξ
    have hstar_eq := congrArg star (hker ξ hξ z₁ hz₁)
    have hϑξ : ϑ ξ ∈ ball (0 : ℂ) 1 := hW.mapsTo hξ
    have hϑz₁ : ϑ z₁ ∈ ball (0 : ℂ) 1 := hW.mapsTo hz₁
    have hst : ∀ w₁ ∈ ball (0 : ℂ) 1, ∀ w₂ ∈ ball (0 : ℂ) 1,
        star ((1 - star w₁ * w₂) ^ (-(β + n + 2 : ℂ))) = (1 - w₁ * star w₂) ^ (-(s : ℂ)) :=
      fun w₁ hw₁ w₂ hw₂ ↦ by
        rw [← hs_cast, show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; ring,
          star_one_sub_mul_cpow (hnorm_wz (star w₁) (by simpa using hw₁) w₂ hw₂) (-s), star_star]
    simp only [star_mul', star_pow, star_star, hst ξ hξ (ϑ z₁) hϑz₁,
      hst (ϑ ξ) hϑξ z₁ hz₁] at hstar_eq
    have hsz₁_ne : star z₁ ^ n ≠ 0 := pow_ne_zero n (star_ne_zero.mpr hz₁0)
    have hden_ne : (1 - ϑ ξ * star z₁) ^ (-(s : ℂ)) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero
        (one_sub_mul_mem_slitPlane_of_norm_lt_one
          (hnorm_wz (ϑ ξ) hϑξ (star z₁) (by simpa using hz₁)))))
    dsimp only [g]
    calc u ξ = (u ξ * star z₁ ^ n * (1 - ϑ ξ * star z₁) ^ (-(s : ℂ))) *
            (star z₁ ^ n)⁻¹ * ((1 - ϑ ξ * star z₁) ^ (-(s : ℂ)))⁻¹ := by
              field_simp [hsz₁_ne, hden_ne]
      _ = ξ ^ n * (star (u z₁) * (star z₁ ^ n)⁻¹ *
            (1 - ξ * star (ϑ z₁)) ^ (-(s : ℂ)) * (1 - ϑ ξ * star z₁) ^ (s : ℂ)) := by
            rw [← hstar_eq, cpow_neg_inv]; ring
  have hg0_eq : g 0 = iteratedDeriv n u 0 / (n.factorial : ℂ) := by
    have hug0 : (u : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ (z - 0) ^ n * g z := by
      filter_upwards [hug] with z hz; simp [hz]
    have hd : iteratedDeriv n u 0 = (n.factorial : ℂ) * g 0 := by
      rw [hug0.iteratedDeriv_eq n, iteratedDeriv_sub_pow_mul n hg_an]
    rw [hd, mul_comm (n.factorial : ℂ),
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
  obtain ⟨U, hU_mem, hU_open, h0U⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds h0) (Filter.inter_mem hug hg_an.eventually_analyticAt))
  have hg_ker : ∀ z ∈ U, ∀ ξ ∈ U,
      g z * (1 - star ξ * ϑ z) ^ (-(s : ℂ)) = star (g ξ) * (1 - star (ϑ ξ) * z) ^ (-(s : ℂ)) := by
    have h0s : star (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    refine eq_of_punctured_eq hU_open h0U
      (fun z hz _ ↦ continuousAt_const.mul ((continuousAt_const.sub
        (continuous_star.continuousAt.mul continuousAt_const)).cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mp (one_sub_mul_mem_slitPlane_of_norm_lt_one
          (hnorm_wz (star 0) h0s (ϑ z) (hW.mapsTo (hU_mem hz).1))))))
      (fun z hz _ ↦ (continuous_star.continuousAt.comp (hU_mem h0U).2.2.continuousAt).mul
        ((continuousAt_const.sub ((continuous_star.continuousAt.comp
          (hϑ_an 0 h0).continuousAt).mul continuousAt_const)).cpow continuousAt_const
          (Complex.mem_slitPlane_iff.mp (one_sub_mul_mem_slitPlane_of_norm_lt_one
            (hnorm_wz (star (ϑ 0)) (by simpa using hϑ0) z (hU_mem hz).1)))))
      (fun ξ hξ ↦ hg_an.continuousAt.mul ((continuousAt_const.sub
        (continuousAt_const.mul (hϑ_an 0 h0).continuousAt)).cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mp (one_sub_mul_mem_slitPlane_of_norm_lt_one
          (hnorm_wz (star ξ) (by simpa using (hU_mem hξ).1) (ϑ 0) hϑ0)))))
      (fun ξ hξ ↦ continuousAt_const.mul ((continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id)).cpow continuousAt_const
        (Complex.mem_slitPlane_iff.mp (by simp : (1 - star (ϑ ξ) * (0 : ℂ)) ∈ slitPlane))))
      (fun z hz hz0 ξ hξ hξ0 ↦ by
        have hkeq := hker ξ (hU_mem hξ).1 z (hU_mem hz).1
        rw [(hU_mem hz).2.1, (hU_mem hξ).2.1, star_mul', star_pow, ← hs_cast] at hkeq
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n hz0)
          (pow_ne_zero n (star_ne_zero.mpr hξ0))) (by linear_combination hkeq))
  have hg_U : ∀ z ∈ U, g z = star (g 0) * (1 - star (ϑ 0) * z) ^ (-(s : ℂ)) := fun z hz ↦ by
    simpa only [star_zero, zero_mul, sub_zero, Complex.one_cpow, mul_one] using hg_ker z hz 0 h0U
  have hg0_real : star (g 0) = g 0 := by
    simpa only [mul_zero, sub_zero, Complex.one_cpow, mul_one] using (hg_U 0 h0U).symm
  let c₀ : ℝ := (g 0).re
  have hc₀_eq : (c₀ : ℂ) = g 0 := Complex.conj_eq_iff_re.mp hg0_real
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hg_ne (by rw [← hc₀_eq, h, Complex.ofReal_zero])
  have hc₀_re_eq : (iteratedDeriv n u 0 / (n.factorial : ℂ)).re = c₀ := by rw [← hg0_eq]
  refine ⟨by rw [hc₀_re_eq]; exact hc₀_ne, ?_, ?_⟩
  · let u_rhs : ℂ → ℂ := fun z ↦
      (((iteratedDeriv n u 0 / (n.factorial : ℂ)).re : ℝ) : ℂ) * z ^ n /
        (1 - star (ϑ 0) * z) ^ (β + n + 2 : ℂ)
    have hu_rhs_an : AnalyticOnNhd ℂ u_rhs (ball (0 : ℂ) 1) :=
      (by fun_prop : AnalyticOnNhd ℂ
        (fun z : ℂ ↦ (((iteratedDeriv n u 0 / (n.factorial : ℂ)).re : ℝ) : ℂ) * z ^ n)
        (ball (0 : ℂ) 1)).div
        (analyticOnNhd_cpow_const isOpen_ball (by fun_prop)
          (fun z hz ↦ one_sub_mul_mem_slitPlane_of_norm_lt_one
            (hnorm_wz (star (ϑ 0)) (by simpa using hϑ0) z hz)) (β + n + 2 : ℂ))
        fun z hz ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero
          (one_sub_mul_mem_slitPlane_of_norm_lt_one
            (hnorm_wz (star (ϑ 0)) (by simpa using hϑ0) z hz))))
    refine hu_an.eqOn_of_preconnected_of_eventuallyEq hu_rhs_an
      (convex_ball (0 : ℂ) 1).isPreconnected h0 ?_
    filter_upwards [hU_open.mem_nhds h0U] with z hz
    rw [(hU_mem hz).2.1, hg_U z hz, hg0_real, ← hc₀_eq, hc₀_re_eq, ← hs_cast, Complex.cpow_neg]
    ring
  · have hker_U : ∀ ξ ∈ U, ∀ z ∈ U,
        (1 - star (ϑ 0) * z) ^ (-(s : ℂ)) * (1 - star ξ * ϑ z) ^ (-(s : ℂ)) =
          (1 - ϑ 0 * star ξ) ^ (-(s : ℂ)) * (1 - star (ϑ ξ) * z) ^ (-(s : ℂ)) :=
      fun ξ hξ z hz ↦ by
        have h := hg_ker z hz ξ hξ
        rw [hg_U z hz, hg_U ξ hξ, star_mul' (star (g 0)), star_star (g 0), hg0_real, ← hc₀_eq,
          show star ((1 - star (ϑ 0) * ξ) ^ (-(s : ℂ))) = (1 - ϑ 0 * star ξ) ^ (-(s : ℂ)) by
            rw [show -(s : ℂ) = ((-s : ℝ) : ℂ) by push_cast; ring,
              star_one_sub_mul_cpow
                (hnorm_wz (star (ϑ 0)) (by simpa using hϑ0) ξ (hU_mem hξ).1) (-s),
              star_star]] at h
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc₀_ne) (by linear_combination h)
    have hs_ne : -(s : ℂ) ≠ 0 := by
      have hβ : -1 < β := Fact.out; intro hs0; have hre := congrArg Complex.re hs0
      simp only [s, neg_re, ofReal_re, zero_re] at hre; linarith
    have hϑ_der0 : HasDerivAt ϑ (deriv ϑ 0) 0 :=
      (hW.differentiableOn_symbol.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    have hlin_c : ∀ w : ℂ,
        HasDerivAt (fun z : ℂ ↦ (1 - w * z) ^ (-(s : ℂ))) ((-(s : ℂ)) * (-w)) 0 := fun w ↦ by
      simpa using (((hasDerivAt_id (0 : ℂ)).const_mul w).const_sub (1 : ℂ)).cpow_const
        (by simp : (1 - w * (0 : ℂ)) ∈ slitPlane) (c := -(s : ℂ))
    have hϑ_star_U : ∀ ξ ∈ U,
        ϑ ξ = ϑ 0 + ξ * star (deriv ϑ 0) / (1 - star (ϑ 0) * ξ) := by
      intro ξ hξ; have hξb : ξ ∈ ball (0 : ℂ) 1 := (hU_mem hξ).1
      have hf₂ : HasDerivAt (fun z : ℂ ↦ (1 - star ξ * ϑ z) ^ (-(s : ℂ)))
          ((-(s : ℂ)) * (1 - ϑ 0 * star ξ) ^ (-(s : ℂ) - 1) * (-star ξ * deriv ϑ 0)) 0 := by
        have hd := ((hϑ_der0.const_mul (star ξ)).const_sub (1 : ℂ)).cpow_const
          (one_sub_mul_mem_slitPlane_of_norm_lt_one
            (hnorm_wz (star ξ) (by simpa using hξb) (ϑ 0) hϑ0))
          (c := -(s : ℂ))
        convert hd using 1; rw [mul_comm (star ξ) (ϑ 0)]; ring
      have hder_eq := mul_deriv_eq_const_mul (A := 1) (B := (1 - ϑ 0 * star ξ) ^ (-(s : ℂ)))
        (hlin_c (star (ϑ 0))) (by simp) hf₂
        (by rw [mul_comm (star ξ) (ϑ 0)]) (hlin_c (star (ϑ ξ)))
        (eventually_of_mem (hU_open.mem_nhds h0U) fun z hz ↦ hker_U ξ hξ z hz)
      have hden_ne : 1 - ϑ 0 * star ξ ≠ 0 := slitPlane_ne_zero
        (one_sub_mul_mem_slitPlane_of_norm_lt_one
          (hnorm_wz (ϑ 0) hϑ0 (star ξ) (by simpa using hξb)))
      rw [cpow_neg_eq_sub_one_mul hden_ne] at hder_eq
      have hpoly : (-star (ϑ 0)) * (1 - ϑ 0 * star ξ) + (-star ξ * deriv ϑ 0) =
          (1 - ϑ 0 * star ξ) * (-star (ϑ ξ)) :=
        mul_left_cancel₀ (mul_ne_zero hs_ne
          (Complex.cpow_ne_zero_iff.mpr (Or.inl hden_ne))) (by linear_combination hder_eq)
      have hstar_ϑξ : star (ϑ ξ) = star (ϑ 0) + star ξ * deriv ϑ 0 / (1 - ϑ 0 * star ξ) := by
        rw [add_comm (star (ϑ 0)), ← sub_eq_iff_eq_add, eq_div_iff hden_ne]
        linear_combination hpoly
      have hϑξ_eq := congrArg star hstar_ϑξ
      simp only [star_add, star_div₀, star_sub, star_one, star_mul', star_star] at hϑξ_eq
      rw [hϑξ_eq, mul_comm ξ (star (deriv ϑ 0))]
    have hder0_star : star (deriv ϑ 0) = deriv ϑ 0 := by
      let q : ℂ → ℂ := fun ξ ↦ ϑ 0 + ξ * star (deriv ϑ 0) / (1 - star (ϑ 0) * ξ)
      have hq_der : HasDerivAt q (star (deriv ϑ 0)) 0 := by
        have hnum : HasDerivAt (fun ξ : ℂ ↦ ξ * star (deriv ϑ 0)) (star (deriv ϑ 0)) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).mul_const (star (deriv ϑ 0))
        have hden : HasDerivAt (fun ξ : ℂ ↦ 1 - star (ϑ 0) * ξ) (-star (ϑ 0)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (star (ϑ 0))).const_sub (1 : ℂ)
        simpa [q] using (hnum.div hden (by simp : (1 - star (ϑ 0) * (0 : ℂ)) ≠ 0)).const_add (ϑ 0)
      rw [← hq_der.deriv,
        ← Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU_open.mem_nhds h0U) hϑ_star_U)]
    let c₂ : ℝ := (deriv ϑ 0).re
    have hc₂_eq : (c₂ : ℂ) = star (deriv ϑ 0) :=
      (Complex.conj_eq_iff_re.mp hder0_star).trans hder0_star.symm
    let ϑ_rhs : ℂ → ℂ := fun z ↦ ϑ 0 + (((deriv ϑ 0).re : ℝ) : ℂ) * z / (1 - star (ϑ 0) * z)
    have hϑ_rhs_an : AnalyticOnNhd ℂ ϑ_rhs (ball (0 : ℂ) 1) :=
      analyticOnNhd_const.add ((by fun_prop : AnalyticOnNhd ℂ
        (fun z : ℂ ↦ (((deriv ϑ 0).re : ℝ) : ℂ) * z) (ball (0 : ℂ) 1)).div (by fun_prop)
        fun z hz ↦ slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_norm_lt_one
          (hnorm_wz (star (ϑ 0)) (by simpa using hϑ0) z hz)))
    refine hϑ_an.eqOn_of_preconnected_of_eventuallyEq hϑ_rhs_an
      (convex_ball (0 : ℂ) 1).isPreconnected h0 ?_
    filter_upwards [hU_open.mem_nhds h0U] with z hz
    rw [hϑ_star_U z hz, ← hc₂_eq, mul_comm]

private lemma theorem2_converse {β : ℝ} {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : IsBoundedWeightedCompDiff β n u ϑ)
    {c₀ c₂ : ℝ} {c₁ : ℂ} (hc₁ : c₁ ∈ ball (0 : ℂ) 1)
    (hu_eq : ∀ z ∈ ball (0 : ℂ) 1,
      u z = (c₀ : ℂ) * z ^ n / (1 - star c₁ * z) ^ (β + n + 2 : ℂ))
    (hϑ_eq : ∀ z ∈ ball (0 : ℂ) 1,
      ϑ z = c₁ + (c₂ : ℂ) * z / (1 - star c₁ * z)) :
    ∀ (ξ : ℂ) (_ : ξ ∈ ball (0 : ℂ) 1) (z : ℂ) (_ : z ∈ ball (0 : ℂ) 1),
      u z * star ξ ^ n * (1 - star ξ * ϑ z) ^ (-(β + n + 2 : ℂ)) =
        star (u ξ) * z ^ n * (1 - star (ϑ ξ) * z) ^ (-(β + n + 2 : ℂ)) := by
  let s : ℝ := β + n + 2
  have hs_cast : (s : ℂ) = (β + n + 2 : ℂ) := by dsimp only [s]; push_cast; ring
  have hnorm_wz : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, ‖w * z‖ < 1 := fun w hw z hz ↦ by
    rw [norm_mul]; exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le
      (norm_nonneg w)).trans_lt ((mul_one ‖w‖).trans_lt (mem_ball_zero_iff.mp hw))
  have hre_pos : ∀ w ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1, 0 < (1 - w * z).re :=
    fun w hw z hz ↦ by
      have hre := Complex.re_le_norm (w * z); have hn := hnorm_wz w hw z hz
      simp only [sub_re, one_re]; linarith
  intro ξ hξ z hz; have hϑz : ϑ z ∈ ball (0 : ℂ) 1 := hW.mapsTo hz
  have hϑξ : ϑ ξ ∈ ball (0 : ℂ) 1 := hW.mapsTo hξ
  let A₁ : ℂ := 1 - star c₁ * z; let A₂ : ℂ := 1 - c₁ * star ξ
  let B₁ : ℂ := 1 - star ξ * ϑ z; let B₂ : ℂ := 1 - star (ϑ ξ) * z
  have hA₁_re : 0 < A₁.re := hre_pos (star c₁) (by simpa using hc₁) z hz
  have hA₂_re : 0 < A₂.re := hre_pos c₁ hc₁ (star ξ) (by simpa using hξ)
  have hA₁_ne : 1 - (starRingEnd ℂ) c₁ * z ≠ 0 := fun h ↦ by
    have h0 : A₁ = 0 := h; simp [h0] at hA₁_re
  have hA₂_ne : 1 - (starRingEnd ℂ) ξ * c₁ ≠ 0 := fun h ↦ by
    have h0 : A₂ = 0 := by dsimp only [A₂]; rw [Complex.star_def, mul_comm]; exact h
    simp [h0] at hA₂_re
  have hAB : A₁ * B₁ = A₂ * B₂ := by
    dsimp only [A₁, A₂, B₁, B₂]; rw [hϑ_eq z hz, hϑ_eq ξ hξ]
    simp only [Complex.star_def, map_add, map_div₀, map_sub, map_one, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
    field_simp [hA₁_ne, hA₂_ne]; ring
  have hcpow_eq : A₁ ^ (-(s : ℂ)) * B₁ ^ (-(s : ℂ)) = A₂ ^ (-(s : ℂ)) * B₂ ^ (-(s : ℂ)) := by
    rw [← mul_cpow_of_re_pos hA₁_re (hre_pos (star ξ) (by simpa using hξ) (ϑ z) hϑz) (-(s : ℂ)),
      ← mul_cpow_of_re_pos hA₂_re (hre_pos (star (ϑ ξ)) (by simpa using hϑξ) z hz) (-(s : ℂ)),
      hAB]
  have hstar_uξ : star (u ξ) = (c₀ : ℂ) * star ξ ^ n * A₂ ^ (-(s : ℂ)) := by
    rw [hu_eq ξ hξ, ← hs_cast]
    simp only [star_div₀, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.star_def, star_one_sub_mul_cpow (hnorm_wz (star c₁) (by simpa using hc₁) ξ hξ) s,
      star_star, div_eq_mul_inv, ← Complex.cpow_neg]
  rw [hu_eq z hz, hstar_uξ, ← hs_cast]
  change ((c₀ : ℂ) * z ^ n / A₁ ^ (s : ℂ)) * star ξ ^ n * B₁ ^ (-(s : ℂ)) =
    ((c₀ : ℂ) * star ξ ^ n * A₂ ^ (-(s : ℂ))) * z ^ n * B₂ ^ (-(s : ℂ))
  rw [div_eq_mul_inv, ← Complex.cpow_neg]
  linear_combination (c₀ : ℂ) * (z ^ n * star ξ ^ n) * hcpow_eq

/-- For `-1 < β`, `n : ℕ`, and a bounded weighted composition-differentiation operator `W_{u,ϑ}^n`
with `u` not identically zero on `Metric.ball (0 : ℂ) 1`, `W_{u,ϑ}^n` is self-adjoint if and only
if there exist `c₀, c₂ : ℝ` and `c₁ ∈ Metric.ball (0 : ℂ) 1` with `c₀ ≠ 0` such that
`u z = c₀ * z ^ n / (1 - star c₁ * z) ^ (β + n + 2)` and
`ϑ z = c₁ + c₂ * z / (1 - star c₁ * z)` on `Metric.ball (0 : ℂ) 1`. -/
theorem theorem2_selfAdjoint_iff {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) :
    IsSelfAdjoint (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW) ↔
      ∃ (c₀ c₂ : ℝ) (c₁ : ℂ), c₁ ∈ ball (0 : ℂ) 1 ∧ c₀ ≠ 0 ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          u z = (c₀ : ℂ) * z ^ n / (1 - star c₁ * z) ^ (β + n + 2 : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1,
          ϑ z = c₁ + (c₂ : ℂ) * z / (1 - star c₁ * z)) := by
  rw [theorem2_kernel_eq_iff hW]
  constructor
  · intro hker
    obtain ⟨hc₀, hu_eq, hϑ_eq⟩ := theorem2_forward hW hu_nz hker
    exact ⟨(iteratedDeriv n u 0 / (n.factorial : ℂ)).re, (deriv ϑ 0).re, ϑ 0,
      hW.mapsTo (mem_ball_self zero_lt_one), hc₀, hu_eq, hϑ_eq⟩
  · rintro ⟨c₀, c₂, c₁, hc₁, _, hu_eq, hϑ_eq⟩
    exact theorem2_converse hW hc₁ hu_eq hϑ_eq

/-- Explicit Taylor-coefficient form of `theorem2_selfAdjoint_iff` expressing `c₀`, `c₁`, and `c₂`
in terms of `iteratedDeriv n u 0`, `ϑ 0`, and `deriv ϑ 0`. -/
theorem theorem2_selfAdjoint_coeffs {β : ℝ} [Fact (-1 < β)] {n : ℕ} {u ϑ : ℂ → ℂ}
    (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff β n u ϑ)
    (hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) :
    IsSelfAdjoint (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp β n hW) ↔
      (iteratedDeriv n u 0 / (n.factorial : ℂ)).re ≠ 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        u z = (((iteratedDeriv n u 0 / (n.factorial : ℂ)).re : ℝ) : ℂ) * z ^ n /
          (1 - star (ϑ 0) * z) ^ (β + n + 2 : ℂ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        ϑ z = ϑ 0 + (((deriv ϑ 0).re : ℝ) : ℂ) * z / (1 - star (ϑ 0) * z)) := by
  rw [theorem2_kernel_eq_iff hW]
  exact ⟨theorem2_forward hW hu_nz, fun ⟨_, hu_eq, hϑ_eq⟩ ↦
    theorem2_converse hW (hW.mapsTo (mem_ball_self zero_lt_one)) hu_eq hϑ_eq⟩

/-- For `β = 0`, `n = 1`, `u z = z`, and `ϑ = fun _ ↦ 1 / 2` (satisfying `u z = c₀ * z ^ n /
(1 - c₁ * z) ^ (β + n + 2)` and `ϑ z = c₁ + c₂ / (1 - c₁ * z)` with `c₀ = 1`, `c₁ = 0`,
`c₂ = 1 / 2`), `W_{u,ϑ}^1` is bounded on `A_0^2(𝔻)` with non-zero weight `u` yet is not
self-adjoint. -/
theorem erratum3_converse_counterexample :
    ∃ hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff
        0 1 (fun z : ℂ ↦ z) (fun _ : ℂ ↦ (1 / 2 : ℂ)),
      (∃ z₀ ∈ ball (0 : ℂ) 1, (fun z : ℂ ↦ z) z₀ ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        (fun z : ℂ ↦ z) z =
          ((1 : ℝ) : ℂ) * z ^ 1 / (1 - (0 : ℂ) * z) ^ ((0 : ℝ) + 1 + 2 : ℂ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        (fun _ : ℂ ↦ (1 / 2 : ℂ)) z = (0 : ℂ) + ((1 / 2 : ℝ) : ℂ) / (1 - (0 : ℂ) * z)) ∧
      ¬ IsSelfAdjoint (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 1 hW) := by
  let u : ℂ → ℂ := fun z ↦ z; let ϑ : ℂ → ℂ := fun _ ↦ 1 / 2
  have hW : IsBoundedWeightedCompDiff 0 1 u ϑ :=
    isBoundedWeightedCompDiff_of_supNorm_lt_one (r := 1 / 2) (M := 1) 0 1
      differentiableOn_id (differentiableOn_const (1 / 2)) (by norm_num : (1 / 2 : ℝ) < 1)
      (fun _ _ ↦ by dsimp only [ϑ]; norm_num)
      (fun z hz ↦ (mem_ball_zero_iff.mp hz).le)
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 :=
    ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num, by dsimp only [u]; norm_num⟩
  refine ⟨hW, hu_nz, fun z _ ↦ by simp, fun z _ ↦ by simp, fun hsa ↦ ?_⟩
  have hu_eq := ((theorem2_selfAdjoint_coeffs hW hu_nz).mp hsa).2.1 (1 / 2)
    (by rw [mem_ball_zero_iff]; norm_num)
  have hu_der : iteratedDeriv 1 u 0 = 1 := by simp [u]
  rw [hu_der] at hu_eq
  dsimp only [u, ϑ] at hu_eq
  rw [show star (1 / 2 : ℂ) = 1 / 2 by norm_num,
    show (1 - (1 / 2 : ℂ) * (1 / 2)) ^ ((0 : ℝ) + (1 : ℕ) + 2 : ℂ) =
      (3 / 4 : ℂ) ^ ((3 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast] at hu_eq
  norm_num at hu_eq

/-- For `β = 0`, `n = 1`, `u z = z / (1 - (Complex.I / 4) * z) ^ (3 : ℂ)`, and
`ϑ z = -(Complex.I / 4) + ((1 / 8 : ℂ) * z) / (1 - (Complex.I / 4) * z)`, `W_{u,ϑ}^1` is bounded
and self-adjoint on `A_0^2(𝔻)` with non-zero weight `u`, yet `u` and `ϑ` admit no representation of
the form `u z = d₀ * z / (1 - d₁ * z) ^ 3`, `ϑ z = d₁ + d₂ / (1 - d₁ * z)` with `d₀, d₂ : ℝ` and
`d₁ : ℂ`. -/
theorem erratum3_forward_counterexample :
    ∃ (u ϑ : ℂ → ℂ)
      (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff 0 1 u ϑ),
      (∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) ∧
      IsSelfAdjoint (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp 0 1 hW) ∧
      ¬ ∃ (d₀ d₂ : ℝ) (d₁ : ℂ),
        (∀ z ∈ ball (0 : ℂ) 1, u z = (d₀ : ℂ) * z ^ 1 / (1 - d₁ * z) ^ (3 : ℂ)) ∧
        (∀ z ∈ ball (0 : ℂ) 1, ϑ z = d₁ + (d₂ : ℂ) / (1 - d₁ * z)) := by
  let u : ℂ → ℂ := fun z ↦ z / (1 - (Complex.I / 4) * z) ^ (3 : ℂ)
  let ϑ : ℂ → ℂ := fun z ↦ -(Complex.I / 4) + ((1 / 8 : ℂ) * z) / (1 - (Complex.I / 4) * z)
  have hW_raw := isBoundedWeightedCompDiff_fracLinear 0 1 0 (-(Complex.I / 4))
    (Complex.I / 4) (1 / 8) (by norm_num : (0 : ℝ) ≤ 3)
    (by rw [norm_div, Complex.norm_I]; norm_num)
    (by rw [norm_neg, norm_div, Complex.norm_I, norm_zero,
      show ‖(4 : ℂ)‖ = 4 by norm_num, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]; norm_num)
  rw [show (fun z : ℂ ↦ (z - 0) ^ 1 / (1 - (Complex.I / 4) * z) ^ ((3 : ℝ) : ℂ)) = u by
      ext z; dsimp only [u]; rw [sub_zero, pow_one, show ((3 : ℝ) : ℂ) = (3 : ℂ) by norm_num],
    show (fun z : ℂ ↦ -(Complex.I / 4) + (1 / 8 : ℂ) * (z - 0) / (1 - (Complex.I / 4) * z)) = ϑ by
      ext z; simp [ϑ]] at hW_raw
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num,
    div_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero
      (one_sub_mul_mem_slitPlane_of_norm_lt_one
        (by rw [norm_mul, norm_div, Complex.norm_I]; norm_num)))))⟩
  have hstar_c1 : star (-(Complex.I / 4)) = Complex.I / 4 := by
    rw [Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat]; ring
  have hsa : IsSelfAdjoint (weightedCompDiffOp 0 1 hW_raw) :=
    (theorem2_selfAdjoint_iff hW_raw hu_nz).mpr ⟨1, 1 / 8, -(Complex.I / 4),
      by rw [mem_ball_zero_iff, norm_neg, norm_div, Complex.norm_I]; norm_num, by norm_num,
      fun z _ ↦ by
        rw [hstar_c1, pow_one, Complex.ofReal_one, one_mul,
          show ((0 : ℝ) + (1 : ℕ) + 2 : ℂ) = (3 : ℂ) by norm_num],
      fun z _ ↦ by rw [hstar_c1]; push_cast; rfl⟩
  refine ⟨u, ϑ, hW_raw, hu_nz, hsa, ?_⟩
  rintro ⟨d₀, d₂, d₁, hu_rep, hϑ_rep⟩
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hd₁_im : d₁.im = -(1 / 4) := by
    have him := congrArg Complex.im (hϑ_rep 0 h0)
    simp only [ϑ, mul_zero, add_zero, sub_zero, div_one, neg_im, div_ofNat_im, Complex.I_im,
      add_im, Complex.ofReal_im] at him
    linarith
  have hcp3 : ∀ w : ℂ, w ^ (3 : ℂ) = w ^ 3 := fun w ↦ by simp
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - (Complex.I / 4) * z ≠ 0 := fun z hz ↦
    slitPlane_ne_zero (one_sub_mul_mem_slitPlane_of_norm_lt_one (by
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [norm_mul, norm_div, Complex.norm_I, show ‖(4 : ℂ)‖ = 4 by norm_num]
      nlinarith [norm_nonneg z]))
  have hcub_punct : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      (1 - d₁ * z) ^ 3 = (d₀ : ℂ) * (1 - (Complex.I / 4) * z) ^ 3 := by
    intro z hz hz0; have huz := hu_rep z hz
    dsimp only [u] at huz; rw [pow_one, hcp3, hcp3] at huz
    have hd_ne : (1 - d₁ * z) ^ 3 ≠ 0 := fun hzero ↦
      (div_ne_zero hz0 (pow_ne_zero 3 (hden_ne z hz)))
        (by rw [hzero, div_zero] at huz; exact huz)
    rw [div_eq_div_iff (pow_ne_zero 3 (hden_ne z hz)) hd_ne] at huz
    exact mul_left_cancel₀ hz0 (by linear_combination huz)
  have hcub_zero : (1 : ℂ) = (d₀ : ℂ) := by
    have hcontL : ContinuousAt (fun z : ℂ ↦ (1 - d₁ * z) ^ 3) 0 := by fun_prop
    have hcontR : ContinuousAt (fun z : ℂ ↦ (d₀ : ℂ) * (1 - (Complex.I / 4) * z) ^ 3) 0 := by
      fun_prop
    have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        (1 - d₁ * z) ^ 3 = (d₀ : ℂ) * (1 - (Complex.I / 4) * z) ^ 3 :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (isOpen_ball.mem_nhds h0) hcub_punct)
    simpa using tendsto_nhds_unique_of_eventuallyEq
      hcontL.continuousWithinAt hcontR.continuousWithinAt hev
  have hu_cub : ∀ z ∈ ball (0 : ℂ) 1, (1 - (Complex.I / 4) * z) ^ 3 = (1 - d₁ * z) ^ 3 := by
    intro z hz; by_cases hz0 : z = 0
    · simp [hz0]
    · have hp := hcub_punct z hz hz0; rw [← hcub_zero, one_mul] at hp; exact hp.symm
  have hd_left : HasDerivAt (fun z : ℂ ↦ (1 - (Complex.I / 4) * z) ^ 3)
      (-(3 * Complex.I / 4)) 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - (Complex.I / 4) * z) (-(Complex.I / 4)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (Complex.I / 4)).const_sub (1 : ℂ)
    convert hlin.pow 3 using 1; ring
  have hd_right : HasDerivAt (fun z : ℂ ↦ (1 - d₁ * z) ^ 3) (-3 * d₁) 0 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ 1 - d₁ * z) (-d₁) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul d₁).const_sub (1 : ℂ)
    convert hlin.pow 3 using 1; ring
  have hder_eq : -(3 * Complex.I / 4) = -3 * d₁ := by
    rw [← hd_left.deriv, ← hd_right.deriv,
      Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_ball.mem_nhds h0) hu_cub)]
  have hd₁_im2 : d₁.im = 1 / 4 := by
    have him := congrArg Complex.im hder_eq
    simp only [neg_im, div_ofNat_im, mul_im, re_ofNat, im_ofNat, Complex.I_im, neg_re] at him
    linarith
  linarith

/-- Explicit bounded, self-adjoint weighted composition-differentiation operator of order `n = 1`
on `DiskWeightedBergmanSpace 2 (1 / 2)` with parameters `c₀ = 1`, `c₁ = -(Complex.I / 4)`, and
`c₂ = 1 / 8`. -/
theorem theorem2_nonvacuity_witness :
    ∃ (u ϑ : ℂ → ℂ)
      (hW : Complex.DiskWeightedBergmanSpace.IsBoundedWeightedCompDiff (1 / 2) 1 u ϑ),
      (∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0) ∧
      IsSelfAdjoint (Complex.DiskWeightedBergmanSpace.weightedCompDiffOp (1 / 2) 1 hW) := by
  let u : ℂ → ℂ := fun z ↦ z / (1 - (Complex.I / 4) * z) ^ (7 / 2 : ℂ)
  let ϑ : ℂ → ℂ := fun z ↦ -(Complex.I / 4) + ((1 / 8 : ℂ) * z) / (1 - (Complex.I / 4) * z)
  have hW_raw := isBoundedWeightedCompDiff_fracLinear (1 / 2) 1 0 (-(Complex.I / 4))
    (Complex.I / 4) (1 / 8) (by norm_num : (0 : ℝ) ≤ 7 / 2)
    (by rw [norm_div, Complex.norm_I]; norm_num)
    (by rw [norm_neg, norm_div, Complex.norm_I, norm_zero,
      show ‖(4 : ℂ)‖ = 4 by norm_num, show ‖(1 / 8 : ℂ)‖ = 1 / 8 by norm_num]; norm_num)
  rw [show (fun z : ℂ ↦ (z - 0) ^ 1 / (1 - (Complex.I / 4) * z) ^ ((7 / 2 : ℝ) : ℂ)) = u by
      ext z; dsimp only [u]
      rw [sub_zero, pow_one, show ((7 / 2 : ℝ) : ℂ) = (7 / 2 : ℂ) by push_cast; norm_num],
    show (fun z : ℂ ↦ -(Complex.I / 4) + (1 / 8 : ℂ) * (z - 0) / (1 - (Complex.I / 4) * z)) = ϑ by
      ext z; simp [ϑ]] at hW_raw
  have hu_nz : ∃ z₀ ∈ ball (0 : ℂ) 1, u z₀ ≠ 0 := ⟨1 / 2, by rw [mem_ball_zero_iff]; norm_num,
    div_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (Or.inl (slitPlane_ne_zero
      (one_sub_mul_mem_slitPlane_of_norm_lt_one
        (by rw [norm_mul, norm_div, Complex.norm_I]; norm_num)))))⟩
  have hstar_c1 : star (-(Complex.I / 4)) = Complex.I / 4 := by
    rw [Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat]; ring
  exact ⟨u, ϑ, hW_raw, hu_nz, (theorem2_selfAdjoint_iff hW_raw hu_nz).mpr
    ⟨1, 1 / 8, -(Complex.I / 4),
      by rw [mem_ball_zero_iff, norm_neg, norm_div, Complex.norm_I]; norm_num, by norm_num,
      fun z _ ↦ by
        rw [hstar_c1, Complex.ofReal_one, one_mul, pow_one,
          show ((1 / 2 : ℝ) + (1 : ℕ) + 2 : ℂ) = (7 / 2 : ℂ) by norm_num],
      fun z _ ↦ by rw [hstar_c1]; push_cast; rfl⟩⟩

end Theorem2

end Papers.arxiv_2606_25633

end

end
