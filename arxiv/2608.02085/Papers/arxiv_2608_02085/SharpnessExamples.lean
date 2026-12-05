module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02085.PeriodBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Sharpness and Strict-Inequality Examples for Period Sandwich Bounds

This module formalizes the three sharpness and strict-inequality examples from Section 3.2 of
Feihu Liu, Jinlong Tang, Guoce Xin, and Chen Zhang, *Counterexamples to the Minimum Period
Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Equality witness**: for $\boldsymbol{a} = (2, 3, 5)$ and $j = 0$, the lower bound, actual
   minimum period, and Beck–Sam–Woods upper bound all equal $30$.
2. **Strict-inequality witness**: for $\boldsymbol{a} = (1, 1, 1, 1, 2, 2, 2, 2, 27, 27, 27, 103)$
   and $j = 0$, we obtain $103 < 2781 < 5562$.
3. **Distinct-parts strict-inequality witness**: for
   $\boldsymbol{a} = (2, 3, 4, 6, 9, 10, 15, 4006, 4103)$ and $j = 1$, `a.Nodup` holds and we
   obtain $5 < 15 < 30$.

## Main declarations

* `Papers.arxiv_2608_02085.period_bounds_sharp_example_one`: equality `30 = 30 = 30` for
  `[2, 3, 5]` at `j = 0`.
* `Papers.arxiv_2608_02085.period_bounds_strict_example_two`: strict inequality
  `103 < 2781 < 5562` for `[1, 1, 1, 1, 2, 2, 2, 2, 27, 27, 27, 103]` at `j = 0`.
* `Papers.arxiv_2608_02085.period_bounds_strict_nodup_example_three`: strict inequality
  `5 < 15 < 30` with pairwise distinct parts `[2, 3, 4, 6, 9, 10, 15, 4006, 4103]` at `j = 1`.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Section 3.2, lines
650–662):
* `[2, 3, 5]` (`j = 0`): `period_bounds_sharp_example_one`.
* `[1, 1, 1, 1, 2, 2, 2, 2, 27, 27, 27, 103]` (`j = 0`): `period_bounds_strict_example_two`.
* `[2, 3, 4, 6, 9, 10, 15, 4006, 4103]` (`j = 1`): `period_bounds_strict_nodup_example_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

open scoped Finset Topology BigOperators Real
open Filter Complex

private lemma im_nat_sq_mul_div_one_sub_sq {c : ℕ} {z : ℂ} (hnorm : ‖z‖ = 1) (hz : z ≠ 1) :
    ((c : ℂ) ^ 2 * z / (1 - z) ^ 2).im = 0 := by
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; exact zero_ne_one hnorm
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hconj_z : star z = z⁻¹ := by
    have hmul : z * star z = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
        Complex.ofReal_one]
    exact eq_inv_of_mul_eq_one_right hmul
  have hconj_eq : star (z / (1 - z) ^ 2) = z / (1 - z) ^ 2 := by
    simp only [star_div₀, star_pow, star_sub, star_one, hconj_z]
    field_simp [hz_ne, h1z_ne]
    ring
  rw [mul_div_assoc, show ((c : ℂ) ^ 2) = (((c : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.im_ofReal_mul, Complex.conj_eq_iff_im.mp hconj_eq, mul_zero]

private lemma im_neg_exp_mul_I_div_one_sub {x : ℝ} (hsin : Real.sin (x / 2) ≠ 0) :
    (-(Complex.exp ((x : ℂ) * Complex.I) / (1 - Complex.exp ((x : ℂ) * Complex.I)))).im =
      -(Real.cos (x / 2) / (2 * Real.sin (x / 2))) := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2
    have hsq := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have hsin_eq : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
    have h2 := Real.sin_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h2
    linarith
  let z : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  have hnorm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I x
  have hzre : z.re = Real.cos x := by
    simp [z, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hzim : z.im = Real.sin x := by
    simp [z, Complex.exp_mul_I, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
  have hns : Complex.normSq (1 - z) = 2 * (1 - Real.cos x) := by
    have hsq := Complex.normSq_eq_norm_sq z
    rw [hnorm, one_pow, Complex.normSq_apply, hzre, hzim] at hsq
    rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      zero_sub, hzre, hzim]
    linarith
  have h1cos : 2 * (1 - Real.cos x) = 4 * Real.sin (x / 2) ^ 2 := by linarith
  change (-(z / (1 - z))).im = _
  rw [Complex.neg_im, Complex.div_im, hns, h1cos]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, hzre, hzim]
  have hnum : Real.sin x * (1 - Real.cos x) - Real.cos x * -Real.sin x = Real.sin x := by
    have hsq := Real.sin_sq_add_cos_sq x
    nlinarith
  rw [← sub_div, hnum, hsin_eq]
  field_simp [hsin]
  ring

private lemma coeff_logDeriv_exampleTwo (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries
        (logDeriv (phiFun [1, 1, 1, 1, 2, 2, 2, 2, 27, 27, 27, 103] ζ)) 0) =
      (4 : ℂ) * PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 1)) 0) +
        (4 : ℂ) * PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 2)) 0) +
        (3 : ℂ) * PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 27)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 103)) 0) := by
  have ha1 : ∀ x ∈ List.replicate 4 1, 0 < x := by decide
  have ha2 : ∀ x ∈ List.replicate 4 2, 0 < x := by decide
  have ha27 : ∀ x ∈ List.replicate 3 27, 0 < x := by decide
  have ha103 : ∀ x ∈ ([103] : List ℕ), 0 < x := by decide
  have hdecomp : ([1, 1, 1, 1, 2, 2, 2, 2, 27, 27, 27, 103] : List ℕ) =
      List.replicate 4 1 ++ List.replicate 4 2 ++ List.replicate 3 27 ++ [103] := rfl
  rw [hdecomp, coeff_taylorSeries_logDeriv_phiFun_append
    (fun x hx ↦ by
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact ha1 x hx
        · exact ha2 x hx
      · exact ha27 x hx) ha103,
    coeff_taylorSeries_logDeriv_phiFun_append
      (fun x hx ↦ (List.mem_append.mp hx).elim (ha1 x) (ha2 x)) ha27,
    coeff_taylorSeries_logDeriv_phiFun_append ha1 ha2,
    coeff_taylorSeries_logDeriv_phiFun_replicate 4 (by norm_num) ζ k,
    coeff_taylorSeries_logDeriv_phiFun_replicate 4 (by norm_num) ζ k,
    coeff_taylorSeries_logDeriv_phiFun_replicate 3 (by norm_num) ζ k,
    coeff_taylorSeries_logDeriv_phiFun_cons (by norm_num) (fun _ h ↦ by simp at h) ζ k,
    coeff_taylorSeries_logDeriv_phiFun_nil, add_zero]
  norm_num

private lemma exampleTwo_twentySeven_dvd :
    let a : List ℕ := [1, 1, 1, 1, 2, 2, 2, 2, 27, 27, 27, 103]
    27 ∣ minPeriodZ (restrictedPartitionCoeff a 0) := by
  intro a
  have ha : ∀ x ∈ a, 0 < x := by decide
  have hne : a ≠ [] := by decide
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 27)
  have hζ : IsPrimitiveRoot ζ 27 := Complex.isPrimitiveRoot_exp 27 (by norm_num)
  have hdiv27 : 0 < divMultiplicity a 27 := by decide
  have hmult27 : divMultiplicity a 27 = 3 := by decide
  refine dvd_minPeriodZ_restrictedPartitionCoeff_of_isPrimitiveRoot ha hne (by decide)
    hζ hdiv27 ?_
  rw [hmult27]
  simp only [Nat.reduceSub]
  rw [coeff_taylorSeries_two_eq (analyticAt_phiFun_zero ha ζ) (phiFun_zero_ne_zero ha ζ)]
  have hnorm : ‖ζ‖ = 1 := norm_exp_two_pi_mul_I_div 27
  have hζ1 : ζ ^ 1 ≠ 1 := fun h ↦ by have hd := hζ.dvd_of_pow_eq_one 1 h; norm_num at hd
  have hζ2 : ζ ^ 2 ≠ 1 := fun h ↦ by have hd := hζ.dvd_of_pow_eq_one 2 h; norm_num at hd
  have hζ27 : ζ ^ 27 = 1 := hζ.pow_eq_one
  have hζ103 : ζ ^ 103 ≠ 1 := fun h ↦ by have hd := hζ.dvd_of_pow_eq_one 103 h; norm_num at hd
  set l0 : ℂ := PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0)
  set l1 : ℂ := PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFun a ζ)) 0)
  have hl0_re : l0.re = 98 := by
    have hre : l0 = deriv (phiFun a ζ) 0 / phiFun a ζ 0 := by
      simp only [l0, TauCeti.coeff_taylorSeries]; rfl
    rw [hre, re_logDeriv_phiFun_zero ha hnorm]
    norm_num [a]
  have hl1_im : l1.im = 0 := by
    dsimp only [l1]
    rw [coeff_logDeriv_exampleTwo,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hζ1,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hζ2,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hζ27,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hζ103]
    have hi1 := im_nat_sq_mul_div_one_sub_sq (c := 1) (by simpa using hnorm) hζ1
    have hi2 := im_nat_sq_mul_div_one_sub_sq (c := 2) (by rw [norm_pow, hnorm, one_pow]) hζ2
    have hi103 := im_nat_sq_mul_div_one_sub_sq (c := 103) (by rw [norm_pow, hnorm, one_pow]) hζ103
    have h4mul : ∀ w : ℂ, w.im = 0 → ((4 : ℂ) * w).im = 0 := fun w hw ↦ by
      simp [Complex.mul_im, hw]
    have h27im : ((3 : ℂ) * (-((27 : ℕ) : ℂ) ^ 2 / 12)).im = 0 := by norm_num [Complex.mul_im]
    simp only [Complex.add_im, h4mul _ hi1, h4mul _ hi2, h27im, hi103, add_zero]
  have hl0_im : 0 < l0.im := by
    let α : ℝ := Real.pi / 27
    have hα_pos : 0 < α := div_pos Real.pi_pos (by norm_num)
    have hα5_lt : 5 * α < 7 / 12 := by have hpi := Real.pi_lt_d2; dsimp only [α]; linarith
    have hα_half : α ≤ Real.pi / 2 := by dsimp only [α]; linarith [Real.pi_pos]
    have h2α_half : 2 * α ≤ Real.pi / 2 := by dsimp only [α]; linarith [Real.pi_pos]
    have hsin1 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
    have hsin2 : 0 < Real.sin (2 * α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    have hsin5 : 0 < Real.sin (5 * α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    have hζ1_exp : ζ ^ 1 = Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) := by
      simp only [ζ, α, pow_one, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring_nf
    have hζ2_exp : ζ ^ 2 = Complex.exp (((4 * α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      simp only [α, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring_nf
    have hζ103_exp : ζ ^ 103 = Complex.exp (((-10 * α : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      have hexp_eq : ((103 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 27) =
          ((-10 * α : ℝ) : ℂ) * Complex.I + 4 * (2 * Real.pi * Complex.I) := by
        simp only [α, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_ofNat]
        ring
      rw [hexp_eq, Complex.exp_add, show 4 * (2 * (Real.pi : ℂ) * Complex.I) =
          ((4 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    have him1 : (-(ζ ^ 1 / (1 - ζ ^ 1))).im = -(Real.cos α / (2 * Real.sin α)) := by
      rw [hζ1_exp]
      simpa [show 2 * α / 2 = α by ring] using
        im_neg_exp_mul_I_div_one_sub (x := 2 * α) (by simpa [show 2 * α / 2 = α by ring]
          using hsin1.ne')
    have him2 : (-(ζ ^ 2 / (1 - ζ ^ 2))).im = -(Real.cos (2 * α) / (2 * Real.sin (2 * α))) := by
      rw [hζ2_exp]
      simpa [show 4 * α / 2 = 2 * α by ring] using
        im_neg_exp_mul_I_div_one_sub (x := 4 * α) (by simpa [show 4 * α / 2 = 2 * α by ring]
          using hsin2.ne')
    have him103 : (-(ζ ^ 103 / (1 - ζ ^ 103))).im =
        Real.cos (5 * α) / (2 * Real.sin (5 * α)) := by
      rw [hζ103_exp]
      have hsin_neg : Real.sin (-10 * α / 2) ≠ 0 := by
        rw [show -10 * α / 2 = -(5 * α) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr hsin5.ne'
      rw [im_neg_exp_mul_I_div_one_sub hsin_neg, show -10 * α / 2 = -(5 * α) by ring,
        Real.cos_neg, Real.sin_neg]
      ring
    have hl0_im_eq : l0.im = (103 / 2 : ℝ) * (Real.cos (5 * α) / Real.sin (5 * α)) -
        2 * (Real.cos α / Real.sin α) - 4 * (Real.cos (2 * α) / Real.sin (2 * α)) := by
      dsimp only [l0]
      rw [coeff_logDeriv_exampleTwo,
        coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hζ1,
        coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hζ2,
        coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hζ27,
        coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hζ103]
      rw [show (4 : ℂ) * (-(((1 : ℕ) : ℂ) * ζ ^ 1 / (1 - ζ ^ 1))) =
          ((4 : ℕ) : ℂ) * (-(ζ ^ 1 / (1 - ζ ^ 1))) by push_cast; ring,
        show (4 : ℂ) * (-(((2 : ℕ) : ℂ) * ζ ^ 2 / (1 - ζ ^ 2))) =
          ((8 : ℕ) : ℂ) * (-(ζ ^ 2 / (1 - ζ ^ 2))) by push_cast; ring,
        show -(((103 : ℕ) : ℂ) * ζ ^ 103 / (1 - ζ ^ 103)) =
          ((103 : ℕ) : ℂ) * (-(ζ ^ 103 / (1 - ζ ^ 103))) by push_cast; ring]
      simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
        Complex.div_ofNat_im, zero_mul, add_zero, zero_div]
      rw [him1, him2, him103]
      norm_num
      ring
    have hb1 : 2 * (Real.cos α / Real.sin α) ≤ 27 := by
      have hjordan : 2 / 27 ≤ Real.sin α := by
        have hle := Real.mul_le_sin hα_pos.le hα_half
        have heq : 2 / Real.pi * α = 2 / 27 := by
          dsimp only [α]; field_simp [Real.pi_ne_zero]
        linarith
      have hdiv := div_le_div₀ (by norm_num) (Real.cos_le_one α) (by norm_num) hjordan
      linarith
    have hb2 : 4 * (Real.cos (2 * α) / Real.sin (2 * α)) ≤ 27 := by
      have hjordan : 4 / 27 ≤ Real.sin (2 * α) := by
        have hle := Real.mul_le_sin (by linarith) h2α_half
        have heq : 2 / Real.pi * (2 * α) = 4 / 27 := by
          dsimp only [α]; field_simp [Real.pi_ne_zero]; norm_num
        linarith
      have hdiv := div_le_div₀ (by norm_num) (Real.cos_le_one (2 * α)) (by norm_num) hjordan
      linarith
    have hb5 : 54 < (103 / 2 : ℝ) * (Real.cos (5 * α) / Real.sin (5 * α)) := by
      have hsin_lt : Real.sin (5 * α) < 7 / 12 := (Real.sin_lt (by linarith)).trans hα5_lt
      have hcos_gt : 239 / 288 < Real.cos (5 * α) := by
        have hle := Real.one_sub_sq_div_two_le_cos (x := 5 * α); nlinarith
      have h1 : (239 / 288 : ℝ) / (7 / 12) < Real.cos (5 * α) / (7 / 12) := by gcongr
      have h2 : Real.cos (5 * α) / (7 / 12) < Real.cos (5 * α) / Real.sin (5 * α) :=
        div_lt_div_of_pos_left (by linarith) hsin5 hsin_lt
      linarith
    linarith
  have hne_sq : l0 ^ 2 + l1 ≠ 0 := by
    intro heq
    have him0 : (l0 ^ 2 + l1).im = 0 := by rw [heq, Complex.zero_im]
    rw [Complex.add_im, sq, Complex.mul_im, hl0_re, hl1_im] at him0
    nlinarith
  exact div_ne_zero (mul_ne_zero (phiFun_zero_ne_zero ha ζ) hne_sq) (by norm_num)

/-- Sharpness example for the period sandwich bounds: for `a = [2, 3, 5]` and `j = 0`, all
three quantities equal `30`. -/
theorem period_bounds_sharp_example_one :
    let a : List ℕ := [2, 3, 5]
    bswLowerBoundPeriod a 0 = 30 ∧
      minPeriodZ (restrictedPartitionCoeff a 0) = 30 ∧
      bswPredictedPeriod a 0 = 30 := by
  intro a
  have ha : ∀ x ∈ a, 0 < x := by decide
  have hne : a ≠ [] := by decide
  have hnodup : a.Nodup := by decide
  have hlcm : listLcm a = 30 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [bswLowerBoundPeriod_zero_of_nodup ha hnodup, hlcm]
  · rw [minPeriodZ_restrictedPartitionCoeff_zero_of_nodup ha hne hnodup, hlcm]
  · rw [bswPredictedPeriod_zero_eq_listLcm ha, hlcm]

/-- Strict-inequality example for the period sandwich bounds: for
`a = [1, 1, 1, 1, 2, 2, 2, 2, 27, 27, 27, 103]` and `j = 0`, we have
`bswLowerBoundPeriod a 0 = 103`, `minPeriodZ (restrictedPartitionCoeff a 0) = 2781`, and
`bswPredictedPeriod a 0 = 5562`. -/
theorem period_bounds_strict_example_two :
    let a : List ℕ := [1, 1, 1, 1, 2, 2, 2, 2, 27, 27, 27, 103]
    bswLowerBoundPeriod a 0 = 103 ∧
      minPeriodZ (restrictedPartitionCoeff a 0) = 2781 ∧
      bswPredictedPeriod a 0 = 5562 := by
  intro a
  have ha : ∀ x ∈ a, 0 < x := by decide
  have hne : a ≠ [] := by decide
  have hlcm : listLcm a = 5562 := by decide
  have hpred : bswPredictedPeriod a 0 = 5562 := by
    rw [bswPredictedPeriod_zero_eq_listLcm ha, hlcm]
  have hlow : bswLowerBoundPeriod a 0 = 103 := by
    have hS : ∀ m : ℕ, m ∈ ({103} : Finset ℕ) ↔
        0 < m ∧ 0 + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ 0 + 2 := fun m ↦ by
      constructor
      · intro hm; rw [Finset.mem_singleton.mp hm]; decide
      · rintro ⟨hm0, hlo, hhi⟩
        obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a m).mp (by omega : 0 < divMultiplicity a m)
        have hmle : m ≤ 103 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
        have hdec : ∀ k ∈ Finset.Icc 1 103,
            1 ≤ divMultiplicity a k → divMultiplicity a k ≤ 2 → k = 103 := by decide
        exact Finset.mem_singleton.mpr (hdec m (Finset.mem_Icc.mpr ⟨hm0, hmle⟩) hlo hhi)
    rw [bswLowerBoundPeriod_eq_lcm_of_finset ha hS, Finset.lcm_singleton, normalize_eq]
    rfl
  have hdvd_2781 : minPeriodZ (restrictedPartitionCoeff a 0) ∣ 2781 := by
    refine minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero ha hne (by decide)
      fun ζ hζ hdiv hndvd ↦ ?_
    have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
    obtain ⟨x, hx, hmx⟩ := (divMultiplicity_pos_iff a (orderOf ζ)).mp hdiv
    have hle103 : orderOf ζ ≤ 103 := (Nat.le_of_dvd (ha x hx) hmx).trans (le_foldr_max hx)
    have hord2 : orderOf ζ = 2 := by
      have hdec : ∀ k ∈ Finset.Icc 1 103,
          0 < divMultiplicity a k → ¬ k ∣ 2781 → k = 2 := by decide
      exact hdec (orderOf ζ) (Finset.mem_Icc.mpr ⟨hord_pos, hle103⟩) hdiv hndvd
    have hmult2 : divMultiplicity a (orderOf ζ) = 4 := by rw [hord2]; decide
    rw [hmult2, eq_neg_one_of_orderOf_eq_two hord2]
    simp only [Nat.reduceSub]
    rw [coeff_taylorSeries_three_eq (analyticAt_phiFun_zero ha (-1)) (phiFun_zero_ne_zero ha (-1))]
    obtain ⟨hl0, hl1, hl2⟩ := coeff_logDeriv_phiFun_neg_one ha
    rw [hl0, hl1, hl2]
    simp only [a, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  have h2781_dvd : 2781 ∣ minPeriodZ (restrictedPartitionCoeff a 0) := by
    have h103_dvd : 103 ∣ minPeriodZ (restrictedPartitionCoeff a 0) := by
      rw [← hlow]
      exact (period_sandwich ha hne (by decide)).1
    rw [← show Nat.lcm 103 27 = 2781 by norm_num]
    exact Nat.lcm_dvd h103_dvd exampleTwo_twentySeven_dvd
  exact ⟨hlow, Nat.dvd_antisymm hdvd_2781 h2781_dvd, hpred⟩

private lemma divMultiplicity_exampleThree_le {m : ℕ}
    (hm : 1 < divMultiplicity [2, 3, 4, 6, 9, 10, 15, 4006, 4103] m) : m ≤ 15 := by
  by_contra hgt
  have hlt15 : 15 < m := Nat.lt_of_not_le hgt
  have h1 : divMultiplicity [2, 3, 4, 6, 9, 10, 15] m = 0 := by
    refine divMultiplicity_eq_zero_of_lt (by decide) fun x hx ↦ ?_
    have hxle : x ≤ 15 := (by decide : ∀ y ∈ ([2, 3, 4, 6, 9, 10, 15] : List ℕ), y ≤ 15) x hx
    omega
  have hsplit : ([2, 3, 4, 6, 9, 10, 15, 4006, 4103] : List ℕ) =
      [2, 3, 4, 6, 9, 10, 15] ++ [4006, 4103] := rfl
  rw [hsplit, divMultiplicity_append, h1, zero_add] at hm
  simp only [divMultiplicity_cons, divMultiplicity_nil, add_zero] at hm
  have hdvd1 : m ∣ 4006 := by
    by_contra h; rw [ite_eq_right h, zero_add] at hm; split_ifs at hm <;> omega
  have hdvd2 : m ∣ 4103 := by
    by_contra h; rw [ite_eq_right h, add_zero] at hm; split_ifs at hm; omega
  have hm1 : m ∣ 1 := by
    rw [← show Nat.gcd 4006 4103 = 1 by norm_num]
    exact Nat.dvd_gcd hdvd1 hdvd2
  have hmeq : m = 1 := Nat.dvd_one.mp hm1
  omega

private lemma coeff_logDeriv_exampleThree (ζ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (TauCeti.taylorSeries
        (logDeriv (phiFun [2, 3, 4, 6, 9, 10, 15, 4006, 4103] ζ)) 0) =
      PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 2)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 3)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 4)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 6)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 9)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 10)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 15)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 4006)) 0) +
        PowerSeries.coeff k (TauCeti.taylorSeries (logDeriv (phiFactor ζ 4103)) 0) := by
  iterate 9 rw [coeff_taylorSeries_logDeriv_phiFun_cons (by norm_num) (by decide)]
  rw [coeff_taylorSeries_logDeriv_phiFun_nil, add_zero]
  ring

private lemma exampleThree_three_dvd :
    let a : List ℕ := [2, 3, 4, 6, 9, 10, 15, 4006, 4103]
    3 ∣ minPeriodZ (restrictedPartitionCoeff a 1) := by
  intro a
  have ha : ∀ x ∈ a, 0 < x := by decide
  have hne : a ≠ [] := by decide
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hdiv3 : 1 < divMultiplicity a 3 := by decide
  have hmult3 : divMultiplicity a 3 = 4 := by decide
  refine dvd_minPeriodZ_restrictedPartitionCoeff_of_isPrimitiveRoot ha hne (by decide)
    hω hdiv3 ?_
  rw [hmult3]
  simp only [Nat.reduceSub]
  rw [coeff_taylorSeries_two_eq (analyticAt_phiFun_zero ha ω) (phiFun_zero_ne_zero ha ω)]
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hω1 : ω ≠ 1 := fun h ↦ by
    have hd := hω.dvd_of_pow_eq_one 1 (by simpa using h)
    norm_num at hd
  have hω_sq : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  have hω2 : ω ^ 2 ≠ 1 := fun h ↦ by have hd := hω.dvd_of_pow_eq_one 2 h; norm_num at hd
  have hω4 : ω ^ 4 = ω := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, hω3, one_mul, pow_one]
  have hω6 : ω ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hω3, one_pow]
  have hω9 : ω ^ 9 = 1 := by rw [show (9 : ℕ) = 3 * 3 by norm_num, pow_mul, hω3, one_pow]
  have hω10 : ω ^ 10 = ω := by
    rw [show (10 : ℕ) = 3 * 3 + 1 by norm_num, pow_add, pow_mul, hω3, one_pow, one_mul, pow_one]
  have hω15 : ω ^ 15 = 1 := by rw [show (15 : ℕ) = 3 * 5 by norm_num, pow_mul, hω3, one_pow]
  have hω4006 : ω ^ 4006 = ω := by
    rw [show (4006 : ℕ) = 3 * 1335 + 1 by norm_num, pow_add, pow_mul, hω3, one_pow, one_mul,
      pow_one]
  have hω4103 : ω ^ 4103 = ω ^ 2 := by
    rw [show (4103 : ℕ) = 3 * 1367 + 2 by norm_num, pow_add, pow_mul, hω3, one_pow, one_mul]
  have hω4_ne : ω ^ 4 ≠ 1 := by rw [hω4]; exact hω1
  have hω10_ne : ω ^ 10 ≠ 1 := by rw [hω10]; exact hω1
  have hω4006_ne : ω ^ 4006 ≠ 1 := by rw [hω4006]; exact hω1
  have hω4103_ne : ω ^ 4103 ≠ 1 := by rw [hω4103]; exact hω2
  have h1ω : 1 - ω ≠ 0 := sub_ne_zero.mpr hω1.symm
  have h1ω2 : 1 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω2.symm
  have hq1 : ω / (1 - ω) = (ω - 1) / 3 := by field_simp [h1ω]; linear_combination hω_sq
  have hq2 : ω ^ 2 / (1 - ω ^ 2) = -(ω + 2) / 3 := by
    field_simp [h1ω2]; linear_combination -hω3 + hω_sq
  have hs1 : ω / (1 - ω) ^ 2 = -1 / 3 := by field_simp [h1ω]; linear_combination hω_sq
  have hs2 : ω ^ 2 / (1 - ω ^ 2) ^ 2 = -1 / 3 := by
    field_simp [h1ω2]; linear_combination ω * hω3 + hω_sq
  set l0 : ℂ := PowerSeries.coeff 0 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0)
  set l1 : ℂ := PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (phiFun a ω)) 0)
  have hl0_eq : l0 = 24559 / 6 + (85 / 3) * ω := by
    dsimp only [l0]
    rw [coeff_logDeriv_exampleThree,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω2,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hω3,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω4_ne,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hω6,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hω9,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω10_ne,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hω15,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω4006_ne,
      coeff_zero_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω4103_ne,
      hω4, hω10, hω4006, hω4103]
    simp only [Nat.cast_ofNat]
    calc
      -(2 * ω ^ 2 / (1 - ω ^ 2)) + 3 / 2 + -(4 * ω / (1 - ω)) + 6 / 2 + 9 / 2 +
          -(10 * ω / (1 - ω)) + 15 / 2 + -(4006 * ω / (1 - ω)) +
          -(4103 * ω ^ 2 / (1 - ω ^ 2))
          = 33 / 2 - 4020 * (ω / (1 - ω)) - 4105 * (ω ^ 2 / (1 - ω ^ 2)) := by ring
      _ = 33 / 2 - 4020 * ((ω - 1) / 3) - 4105 * (-(ω + 2) / 3) := by rw [hq1, hq2]
      _ = 24559 / 6 + (85 / 3) * ω := by ring
  have hl1_eq : l1 = -131531411 / 12 := by
    dsimp only [l1]
    rw [coeff_logDeriv_exampleThree,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω2,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hω3,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω4_ne,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hω6,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hω9,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω10_ne,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_eq_one (by norm_num) hω15,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω4006_ne,
      coeff_one_taylorSeries_logDeriv_phiFactor_of_pow_ne_one hω4103_ne,
      hω4, hω10, hω4006, hω4103]
    simp only [Nat.cast_ofNat]
    calc
      2 ^ 2 * ω ^ 2 / (1 - ω ^ 2) ^ 2 + -(3 ^ 2) / 12 + 4 ^ 2 * ω / (1 - ω) ^ 2 +
          -(6 ^ 2) / 12 + -(9 ^ 2) / 12 + 10 ^ 2 * ω / (1 - ω) ^ 2 + -(15 ^ 2) / 12 +
          4006 ^ 2 * ω / (1 - ω) ^ 2 + 4103 ^ 2 * ω ^ 2 / (1 - ω ^ 2) ^ 2
          = -351 / 12 + (4 ^ 2 + 10 ^ 2 + 4006 ^ 2) * (ω / (1 - ω) ^ 2) +
              (2 ^ 2 + 4103 ^ 2) * (ω ^ 2 / (1 - ω ^ 2) ^ 2) := by ring
      _ = -351 / 12 + (4 ^ 2 + 10 ^ 2 + 4006 ^ 2) * (-1 / 3) +
              (2 ^ 2 + 4103 ^ 2) * (-1 / 3) := by rw [hs1, hs2]
      _ = -131531411 / 12 := by norm_num
  have hquad : l0 ^ 2 + l1 = 17376779 / 3 + (693430 / 3) * ω := by
    rw [hl0_eq, hl1_eq]
    linear_combination (7225 / 9) * hω_sq
  have hω_im_ne : ω.im ≠ 0 := by
    intro him
    have hre : (ω ^ 2 + ω + 1).re = 0 := by rw [hω_sq, Complex.zero_re]
    rw [Complex.add_re, Complex.add_re, Complex.one_re, sq, Complex.mul_re, him] at hre
    nlinarith
  have hquad_ne : l0 ^ 2 + l1 ≠ 0 := by
    intro h0
    have him : (l0 ^ 2 + l1).im = 0 := by rw [h0, Complex.zero_im]
    rw [hquad] at him
    have him' : (693430 / 3 : ℝ) * ω.im = 0 := by
      simpa [Complex.add_im, Complex.mul_im] using him
    rcases mul_eq_zero.mp him' with hnum | hω0
    · norm_num at hnum
    · exact hω_im_ne hω0
  exact div_ne_zero (mul_ne_zero (phiFun_zero_ne_zero ha ω) hquad_ne) (by norm_num)

/-- Distinct-parts strict-inequality example for the period sandwich bounds: for
`a = [2, 3, 4, 6, 9, 10, 15, 4006, 4103]` and `j = 1`, we have `a.Nodup`,
`bswLowerBoundPeriod a 1 = 5`, `minPeriodZ (restrictedPartitionCoeff a 1) = 15`, and
`bswPredictedPeriod a 1 = 30`. -/
theorem period_bounds_strict_nodup_example_three :
    let a : List ℕ := [2, 3, 4, 6, 9, 10, 15, 4006, 4103]
    a.Nodup ∧ bswLowerBoundPeriod a 1 = 5 ∧
      minPeriodZ (restrictedPartitionCoeff a 1) = 15 ∧
      bswPredictedPeriod a 1 = 30 := by
  intro a
  have hnodup : a.Nodup := by decide
  have ha : ∀ x ∈ a, 0 < x := by decide
  have hne : a ≠ [] := by decide
  have hlow : bswLowerBoundPeriod a 1 = 5 := by
    have hS : ∀ m : ℕ, m ∈ ({5} : Finset ℕ) ↔
        0 < m ∧ 1 + 1 ≤ divMultiplicity a m ∧ divMultiplicity a m ≤ 1 + 2 := fun m ↦ by
      constructor
      · intro hm; rw [Finset.mem_singleton.mp hm]; decide
      · rintro ⟨hm0, hlo, hhi⟩
        have hm15 : m ≤ 15 := divMultiplicity_exampleThree_le (by dsimp only [a] at hlo; omega)
        have hdec : ∀ k ∈ Finset.Icc 1 15,
            2 ≤ divMultiplicity a k → divMultiplicity a k ≤ 3 → k = 5 := by decide
        exact Finset.mem_singleton.mpr (hdec m (Finset.mem_Icc.mpr ⟨hm0, hm15⟩) hlo hhi)
    rw [bswLowerBoundPeriod_eq_lcm_of_finset ha hS, Finset.lcm_singleton, normalize_eq]
    rfl
  have hpred : bswPredictedPeriod a 1 = 30 := by
    have hS : ∀ m : ℕ, m ∈ ({1, 2, 3, 5} : Finset ℕ) ↔
        0 < m ∧ 1 < divMultiplicity a m := fun m ↦ by
      constructor
      · intro hm
        have hdec : ∀ k ∈ ({1, 2, 3, 5} : Finset ℕ), 0 < k ∧ 1 < divMultiplicity a k := by decide
        exact hdec m hm
      · rintro ⟨hm0, hgt⟩
        have hm15 : m ≤ 15 := divMultiplicity_exampleThree_le hgt
        have hdec : ∀ k ∈ Finset.Icc 1 15,
            1 < divMultiplicity a k → k ∈ ({1, 2, 3, 5} : Finset ℕ) := by decide
        exact hdec m (Finset.mem_Icc.mpr ⟨hm0, hm15⟩) hgt
    rw [bswPredictedPeriod_eq_lcm_of_finset ha hS]
    decide
  have hdvd_15 : minPeriodZ (restrictedPartitionCoeff a 1) ∣ 15 := by
    refine minPeriodZ_restrictedPartitionCoeff_dvd_of_forall_zero ha hne (by decide)
      fun ζ hζ hdiv hndvd ↦ ?_
    have hord_pos : 0 < orderOf ζ := orderOf_pos_of_mem_muFinset (listLcm_pos ha) hζ
    have hm15 : orderOf ζ ≤ 15 := divMultiplicity_exampleThree_le hdiv
    have hord2 : orderOf ζ = 2 := by
      have hdec : ∀ k ∈ Finset.Icc 1 15,
          1 < divMultiplicity a k → ¬ k ∣ 15 → k = 2 := by decide
      exact hdec (orderOf ζ) (Finset.mem_Icc.mpr ⟨hord_pos, hm15⟩) hdiv hndvd
    have hmult2 : divMultiplicity a (orderOf ζ) = 5 := by rw [hord2]; decide
    rw [hmult2, eq_neg_one_of_orderOf_eq_two hord2]
    simp only [Nat.reduceSub]
    rw [coeff_taylorSeries_three_eq (analyticAt_phiFun_zero ha (-1)) (phiFun_zero_ne_zero ha (-1))]
    obtain ⟨hl0, hl1, hl2⟩ := coeff_logDeriv_phiFun_neg_one ha
    rw [hl0, hl1, hl2]
    simp only [a, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num
  have h15_dvd : 15 ∣ minPeriodZ (restrictedPartitionCoeff a 1) := by
    have h5_dvd : 5 ∣ minPeriodZ (restrictedPartitionCoeff a 1) := by
      rw [← hlow]
      exact (period_sandwich ha hne (by decide)).1
    rw [← show Nat.lcm 5 3 = 15 by norm_num]
    exact Nat.lcm_dvd h5_dvd exampleThree_three_dvd
  exact ⟨hnodup, hlow, Nat.dvd_antisymm hdvd_15 h15_dvd, hpred⟩

end Papers.arxiv_2608_02085
