module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isonormal potentials in
   one degree of freedom", arXiv:2608.24624, https://arxiv.org/abs/2608.24624. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Papers.arxiv_2608_24624.FormalSeries

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.RingTheory.PowerSeries.Derivative
import PaperLib.Analysis.Analytic.TaylorHadamard
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.RingTheory.PowerSeries.Restricted
import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Involutions, Contour Residue Criterion, and Recursive Uniqueness

This module formalizes Section 6 of Treschev (*Isonormal potentials in one degree of freedom*,
`arXiv:2608.24624v1`), together with the resolution of the missing derivative normalization
`h'(0) = -1` in Lemma 6.1.

## Main declarations

* `Papers.arxiv_2608_24624.lem_inv_counterexample_homothety_two`: counterexample showing that
  Lemma 6.1 fails without the hypothesis `h'(0) = -1` (`h(z) = 2z` has
  vanishing contour integrals `I_{2k+1} = 0` for all `k ≥ 1`, yet `h` is not an involution).
* `Papers.arxiv_2608_24624.circleIntegral_comp_div_pow`: contour residue change-of-variables
  formula `∮_{C(0, r)} f(v(z)) / v(z)^{n+1} dz = 2πi · [ζ^n](f(ζ) w'(ζ))`.
* `Papers.arxiv_2608_24624.isInvolution_iff_exists_coordInvolution`,
  `Papers.arxiv_2608_24624.isInvolution_iff_exists_convergent_coordInvolution`,
  `Papers.arxiv_2608_24624.isInvolution_iff_circleIntegral_eq_zero`, and
  `Papers.arxiv_2608_24624.lem_inv_repaired_tfae`: repaired Lemma 6.1.
* `Papers.arxiv_2608_24624.prop_uni_contour_integral_eq`,
  `Papers.arxiv_2608_24624.prop_uni_recursive_coeff`,
  `Papers.arxiv_2608_24624.prop_uni_odd_part_invariance`,
  `Papers.arxiv_2608_24624.prop_uni_recursive_uniqueness`, and
  `Papers.arxiv_2608_24624.prop_uni_via_contour_recursion`: contour and recursive coefficient
  proof of Proposition 3.1.

## Source correspondence

* `isonormal_01.tex`, Section 6.

## Formalization Notes

* In Lemma 6.1, the hypothesis `h'(0) = -1` (part of the definition of
  `ℱ_inv` in Section 3) is omitted from the statement; for `h(z) = 2z ∈ ℱ_*`, `I_{2k+1} = 0` for
  all `k ≥ 1` while `h ∉ ℱ_inv`. Adding `h'(0) = -1` (`coeff 1 h.toPowerSeries = -1`) repairs
  all equivalences.
-/

public section

open Complex Filter Metric PowerSeries Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2608_24624

section CounterexampleLemmaSixOne

open TauCeti

/-- **Erratum 2 (`\label{lem:inv}` counterexample)**:
For `h(z) = 2z`, `h` is a convergent formal coordinate whose odd-order contour integrals
`∮_{C(0, R)} (z - h(z))^{-(2k+1)} dz` vanish for every `R > 0` and every `k ≥ 1`, yet `h` is
not an involution (`h'(0) = 2 ≠ -1` and `h ∘ h ≠ id`). -/
theorem lem_inv_counterexample_homothety_two :
    let h : FormalCoordinate ℂ := FormalCoordinate.homothety (Units.mk0 (2 : ℂ) (by norm_num))
    IsConvergentCoord h ∧
    (∀ (R : ℝ), 0 < R → ∀ k : ℕ, 1 ≤ k →
      (∮ z in C(0, R), (1 : ℂ) / (z - h.toPowerSeries.evalAt z) ^ (2 * k + 1)) = 0) ∧
    ¬ IsInvolution h := by
  dsimp only
  set h : FormalCoordinate ℂ := FormalCoordinate.homothety (Units.mk0 (2 : ℂ) (by norm_num))
  have hh_ps : h.toPowerSeries = (2 : ℂ) • (X : ℂ⟦X⟧) := by
    simp [h]
  have hh_poly :
      h.toPowerSeries = ((Polynomial.C (2 : ℂ) * Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) := by
    ext k
    rcases k with _ | _ | k <;> simp [hh_ps, coeff_X]
  refine ⟨?_, ?_, ?_⟩
  · rw [isConvergentCoord_def, hh_poly, radius_coe]
    exact ENNReal.zero_lt_top
  · intro R hR k hk
    have heval : ∀ z : ℂ, z - h.toPowerSeries.evalAt z = -z := fun z ↦ by
      rw [hh_poly, evalAt_coe, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_self_apply]
      ring
    have hpow : ∀ z : ℂ,
        (1 : ℂ) / (z - h.toPowerSeries.evalAt z) ^ (2 * k + 1) =
          (1 / (z - 0) ^ (2 * k + 1)) • (-1 : ℂ) := fun z ↦ by
      rw [heval z, sub_zero, Odd.neg_pow ⟨k, rfl⟩, smul_eq_mul]
      field_simp
    have hint_eq :
        (∮ z in C(0, R), (1 : ℂ) / (z - h.toPowerSeries.evalAt z) ^ (2 * k + 1)) =
          ∮ z in C(0, R), (1 / (z - 0) ^ (2 * k + 1)) • (fun _ : ℂ ↦ (-1 : ℂ)) z := by
      refine circleIntegral.integral_congr hR.le fun z _ ↦ hpow z
    rw [hint_eq,
      (differentiableOn_const (-1 : ℂ)).circleIntegral_one_div_sub_pow_smul (2 * k)
        (mem_ball_self hR)]
    have h2k : 2 * k ≠ 0 := by omega
    rw [iteratedDeriv_const, ite_eq_right_iff.mpr (fun h0 ↦ (h2k h0).elim), smul_zero]
  · intro hh_inv
    rw [isInvolution_def, hh_ps] at hh_inv
    have hc1 := hh_inv.1
    rw [coeff_smul, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim),
      smul_eq_mul, mul_one] at hc1
    norm_num at hc1

end CounterexampleLemmaSixOne

section ContourResidueChangeOfVariables

open TauCeti

private lemma eval_trunc_succ_eq_sum_range (F : ℂ⟦X⟧) (n : ℕ) (ζ : ℂ) :
    (trunc (n + 1) F).eval ζ = ∑ j ∈ Finset.range (n + 1), coeff j F * ζ ^ j := by
  have hdeg : (trunc (n + 1) F).natDegree < n + 1 := by
    rcases eq_or_ne (trunc (n + 1) F) 0 with h0 | hne
    · rw [h0, Polynomial.natDegree_zero]
      exact Nat.zero_lt_succ n
    · exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr (degree_trunc_lt F (n + 1))
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [coeff_trunc, ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_range.mp hj)).elim)]

private lemma eq_sum_taylor_add_pow_mul_iterate_dslope (f : ℂ → ℂ) (k : ℕ) (ζ : ℂ) :
    f ζ = (∑ j ∈ Finset.range k, coeff j (taylorSeries f 0) * ζ ^ j) +
      ζ ^ k * ((Function.swap dslope 0)^[k] f ζ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd := sub_smul_dslope ((Function.swap dslope 0)^[k] f) 0 ζ
    rw [sub_zero, smul_eq_mul, eq_sub_iff_add_eq] at hd
    have hstep : ((Function.swap dslope 0)^[k] f) ζ =
        coeff k (taylorSeries f 0) + ζ * ((Function.swap dslope 0)^[k + 1] f ζ) := by
      rw [coeff_taylorSeries, Function.iterate_succ_apply']
      dsimp only [Function.swap]
      linear_combination -hd
    rw [Finset.sum_range_succ, ih, hstep]
    ring

private lemma analyticOnNhd_iterate_dslope {f : ℂ → ℂ} {s : Set ℂ}
    (hf : AnalyticOnNhd ℂ f s) (k : ℕ) :
    AnalyticOnNhd ℂ ((Function.swap dslope 0)^[k] f) s := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.dslope 0

/-- Uniform Taylor remainder expansion for `G_m(ζ) = φ(ζ)^m * g(ζ)` on a fixed ball `ball 0 ρ`
independent of both the exponent `m` and the truncation degree `n`. -/
private lemma exists_uniform_ball_taylor_remainder_pow_mul {φ g : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hg : AnalyticAt ℂ g 0) :
    ∃ ρ > 0, ∀ m n : ℕ, ∃ R : ℂ → ℂ, AnalyticOnNhd ℂ R (ball 0 ρ) ∧
      ∀ ζ ∈ ball 0 ρ,
        φ ζ ^ m * g ζ =
          (trunc (n + 1) (taylorSeries (fun ξ ↦ φ ξ ^ m * g ξ) 0)).eval ζ + ζ ^ (n + 1) * R ζ := by
  obtain ⟨r_φ, hr_φ, hφ_on⟩ := hφ.exists_ball_analyticOnNhd
  obtain ⟨r_g, hr_g, hg_on⟩ := hg.exists_ball_analyticOnNhd
  set ρ := min r_φ r_g
  have hρ : 0 < ρ := lt_min hr_φ hr_g
  have hφ_ρ : AnalyticOnNhd ℂ φ (ball 0 ρ) :=
    hφ_on.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hg_ρ : AnalyticOnNhd ℂ g (ball 0 ρ) :=
    hg_on.mono (Metric.ball_subset_ball (min_le_right _ _))
  refine ⟨ρ, hρ, fun m n ↦ ?_⟩
  let G : ℂ → ℂ := fun ξ ↦ φ ξ ^ m * g ξ
  have hG_ρ : AnalyticOnNhd ℂ G (ball 0 ρ) := (hφ_ρ.pow m).mul hg_ρ
  refine ⟨(Function.swap dslope 0)^[n + 1] G,
    analyticOnNhd_iterate_dslope hG_ρ (n + 1), fun ζ _ ↦ ?_⟩
  rw [eval_trunc_succ_eq_sum_range]
  exact eq_sum_taylor_add_pow_mul_iterate_dslope G (n + 1) ζ

/-- Circle integral of `deriv v z / v z ^ (k + 2)` vanishes whenever `v` is differentiable at every
point of `sphere 0 r` and nonvanishing on `sphere 0 r`. -/
private lemma circleIntegral_deriv_div_pow_eq_zero {v : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hv : ∀ z ∈ sphere 0 r, DifferentiableAt ℂ v z) (hv_ne : ∀ z ∈ sphere 0 r, v z ≠ 0) (k : ℕ) :
    (∮ z in C(0, r), deriv v z / v z ^ (k + 2)) = 0 := by
  let F : ℂ → ℂ := fun z ↦ -(((k + 1 : ℂ))⁻¹ * (v z ^ (k + 1))⁻¹)
  have hF : ∀ z ∈ sphere 0 r,
      HasDerivWithinAt F (deriv v z / v z ^ (k + 2)) (sphere 0 r) z := by
    intro z hz
    have hvd : HasDerivWithinAt v (deriv v z) (sphere 0 r) z :=
      (hv z hz).hasDerivAt.hasDerivWithinAt
    have hvpow : HasDerivWithinAt (fun w ↦ v w ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * v z ^ k * deriv v z) (sphere 0 r) z :=
      hvd.pow (k + 1)
    have hinv : HasDerivWithinAt (fun w ↦ (v w ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) : ℂ) * v z ^ k * deriv v z) / (v z ^ (k + 1)) ^ 2)
        (sphere 0 r) z :=
      hvpow.inv (pow_ne_zero _ (hv_ne z hz))
    have hsmul : HasDerivWithinAt F
        (-(((k + 1 : ℂ))⁻¹ * (-(((k + 1 : ℕ) : ℂ) * v z ^ k * deriv v z) /
          (v z ^ (k + 1)) ^ 2))) (sphere 0 r) z :=
      (hinv.const_mul ((k + 1 : ℂ))⁻¹).neg
    convert hsmul using 1
    have hk1 : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hvz : v z ≠ 0 := hv_ne z hz
    push_cast
    field_simp [hk1, hvz]
    ring
  exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.le hF

/-- Circle integral of `deriv u z / u z` vanishes whenever `u` is analytic and nonvanishing on
`closedBall 0 r`. -/
private lemma circleIntegral_deriv_div_eq_zero_of_ne_zero {u : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : AnalyticOnNhd ℂ u (closedBall 0 r)) (hu_ne : ∀ z ∈ closedBall 0 r, u z ≠ 0) :
    (∮ z in C(0, r), deriv u z / u z) = 0 := by
  have hd : DifferentiableOn ℂ (fun z ↦ deriv u z / u z) (closedBall 0 r) :=
    (hu.deriv.differentiableOn).div hu.differentiableOn hu_ne
  exact (hd.diffContOnCl_ball Set.Subset.rfl).circleIntegral_eq_zero hr.le

/-- Uniform-radius contour residue change of variables for `φ(ζ)^m * g(ζ)`. -/
private theorem circleIntegral_pow_mul_comp_div_pow {φ g v w : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hg : AnalyticAt ℂ g 0)
    (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0) (hv' : deriv v 0 ≠ 0)
    (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ ζ in 𝓝 (0 : ℂ), v (w ζ) = ζ) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, ∀ m n : ℕ,
      (∮ z in C(0, r), (φ (v z) ^ m * g (v z)) / v z ^ (n + 1)) =
        (2 * π * I) * coeff n (taylorSeries (fun ζ ↦ φ ζ ^ m * g ζ * deriv w ζ) 0) := by
  obtain ⟨ρ, hρ, hG_rem⟩ := exists_uniform_ball_taylor_remainder_pow_mul hφ (hg.mul hw.deriv)
  let u : ℂ → ℂ := dslope v 0
  have hu_an : AnalyticAt ℂ u 0 := hv.dslope 0
  have hu0 : u 0 ≠ 0 := by
    simpa [u, dslope_same] using hv'
  have huv : ∀ z : ℂ, v z = z * u z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz, hv0]
    · simp [u, dslope_of_ne v hz, slope_def_field, hv0, mul_div_cancel₀ _ hz]
  have hwv : ∀ᶠ z in 𝓝 (0 : ℂ), w (v z) = z := by
    let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv v 0) hv')
    have hL : fderiv ℂ v 0 = (L : ℂ →L[ℂ] ℂ) := by
      apply ContinuousLinearMap.ext_ring
      simp [L]
    obtain ⟨Θ, hΘ_coe, h0_src, -, -, -⟩ := hv.exists_openPartialHomeomorph hL univ_mem
    have hw_mem_src : ∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ Θ.source :=
      hw.continuousAt.tendsto (by simpa [hw0] using Θ.open_source.mem_nhds h0_src)
    have hw_eq : w =ᶠ[𝓝 (0 : ℂ)] Θ.symm := by
      filter_upwards [hw_mem_src, hvw] with z hmem hzv
      have hleft := Θ.left_inv hmem
      rw [hΘ_coe, hzv] at hleft
      exact hleft.symm
    have hv_mem_src : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Θ.source := Θ.open_source.mem_nhds h0_src
    have hw_eq_v : ∀ᶠ z in 𝓝 (0 : ℂ), w (v z) = Θ.symm (v z) := by
      have hw_eq' : ∀ᶠ y in 𝓝 (v 0), w y = Θ.symm y := by
        rw [hv0]
        exact hw_eq
      exact hv.continuousAt.tendsto.eventually hw_eq'
    filter_upwards [hv_mem_src, hw_eq_v] with z hz_src hwz
    rw [hwz, ← hΘ_coe, Θ.left_inv hz_src]
  obtain ⟨r_v, hr_v, hv_on⟩ := hv.exists_ball_analyticOnNhd
  obtain ⟨r_u, hr_u, hu_on⟩ := hu_an.exists_ball_analyticOnNhd
  obtain ⟨r_u0, hr_u0, hu_ne⟩ :=
    Metric.eventually_nhds_iff.mp (hu_an.continuousAt.eventually_ne hu0)
  obtain ⟨r_w, hr_w, hw_on⟩ := hw.exists_ball_analyticOnNhd
  obtain ⟨r_wv, hr_wv, hwv_ball⟩ := Metric.eventually_nhds_iff.mp hwv
  let δ_tgt := min ρ r_w
  have hδ_tgt : 0 < δ_tgt := lt_min hρ hr_w
  have hv_to_tgt : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ ball (0 : ℂ) δ_tgt :=
    hv.continuousAt.tendsto (by simpa [hv0] using Metric.ball_mem_nhds (0 : ℂ) hδ_tgt)
  obtain ⟨r_vt, hr_vt, hvt_ball⟩ := Metric.eventually_nhds_iff.mp hv_to_tgt
  set r₀ := min (min (min r_v r_u) r_u0) (min r_wv r_vt)
  have hr₀ : 0 < r₀ :=
    lt_min (lt_min (lt_min hr_v hr_u) hr_u0) (lt_min hr_wv hr_vt)
  refine ⟨r₀, hr₀, fun r ⟨hr, hr_lt⟩ m n ↦ ?_⟩
  let G : ℂ → ℂ := fun ζ ↦ φ ζ ^ m * g ζ * deriv w ζ
  have hcb_v : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) r_v := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt
      (hr_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hcb_u : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) r_u := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    exact hz.trans_lt
      (hr_lt.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have hcb_u0 : ∀ z ∈ closedBall (0 : ℂ) r, u z ≠ 0 := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz
    exact hu_ne (hz.trans_lt (hr_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
  have hcb_vt : ∀ z ∈ closedBall (0 : ℂ) r, v z ∈ ball (0 : ℂ) δ_tgt := fun z hz ↦ by
    rw [Metric.mem_closedBall] at hz
    exact hvt_ball (hz.trans_lt (hr_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have hcb_ρ : ∀ z ∈ closedBall (0 : ℂ) r, v z ∈ ball (0 : ℂ) ρ := fun z hz ↦
    Metric.ball_subset_ball (min_le_left _ _) (hcb_vt z hz)
  have hcb_w : ∀ z ∈ closedBall (0 : ℂ) r, v z ∈ ball (0 : ℂ) r_w := fun z hz ↦
    Metric.ball_subset_ball (min_le_right _ _) (hcb_vt z hz)
  have hv_an_cb : AnalyticOnNhd ℂ v (closedBall (0 : ℂ) r) := hv_on.mono hcb_v
  have hu_an_cb : AnalyticOnNhd ℂ u (closedBall (0 : ℂ) r) := hu_on.mono hcb_u
  have hchain : ∀ z ∈ closedBall (0 : ℂ) r, deriv w (v z) * deriv v z = 1 := by
    intro z hz
    have hcomp_eq : (w ∘ v) =ᶠ[𝓝 z] id := by
      have hopen : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) (min r_wv r_vt) := fun y hy ↦ by
        rw [Metric.mem_closedBall] at hy
        rw [Metric.mem_ball]
        exact hy.trans_lt (hr_lt.trans_le (min_le_right _ _))
      have hmem : ball (0 : ℂ) (min r_wv r_vt) ∈ 𝓝 z :=
        Metric.isOpen_ball.mem_nhds (hopen hz)
      filter_upwards [hmem] with y hy
      rw [Metric.mem_ball] at hy
      exact hwv_ball (hy.trans_le (min_le_left _ _))
    have hderiv_id : deriv (w ∘ v) z = 1 := by
      rw [hcomp_eq.deriv_eq, deriv_id]
    have hdw : DifferentiableAt ℂ w (v z) := (hw_on (v z) (hcb_w z hz)).differentiableAt
    have hdv : DifferentiableAt ℂ v z := (hv_an_cb z hz).differentiableAt
    rw [deriv_comp z hdw hdv] at hderiv_id
    exact hderiv_id
  obtain ⟨R, hR_an, hR_eq⟩ := hG_rem m n
  set P := trunc (n + 1) (taylorSeries G 0)
  have hP_eval :
      ∀ ζ : ℂ, P.eval ζ = ∑ j ∈ Finset.range (n + 1), coeff j (taylorSeries G 0) * ζ ^ j :=
    eval_trunc_succ_eq_sum_range (taylorSeries G 0) n
  have hsphere_sub : sphere (0 : ℂ) r ⊆ closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall
  have hv_ne_sph : ∀ z ∈ sphere (0 : ℂ) r, v z ≠ 0 := by
    intro z hz
    rw [huv z]
    have hz0 : z ≠ 0 := by
      rw [mem_sphere_zero_iff_norm] at hz
      intro h0
      rw [h0, norm_zero] at hz
      linarith
    exact mul_ne_zero hz0 (hcb_u0 z (hsphere_sub hz))
  have hsplit : ∀ z ∈ sphere (0 : ℂ) r,
      (φ (v z) ^ m * g (v z)) / v z ^ (n + 1) =
        (∑ j ∈ Finset.range (n + 1),
          coeff j (taylorSeries G 0) * (deriv v z / v z ^ (n + 1 - j))) +
        R (v z) * deriv v z := by
    intro z hz
    have hz_cb := hsphere_sub hz
    have hvz : v z ≠ 0 := hv_ne_sph z hz
    have hfv : φ (v z) ^ m * g (v z) = G (v z) * deriv v z := by
      calc
        φ (v z) ^ m * g (v z)
            = (φ (v z) ^ m * g (v z)) * (deriv w (v z) * deriv v z) := by
              rw [hchain z hz_cb, mul_one]
        _ = G (v z) * deriv v z := by dsimp [G]; ring
    have hG_at : G (v z) = P.eval (v z) + v z ^ (n + 1) * R (v z) := by
      simpa [G, P, mul_assoc] using hR_eq (v z) (hcb_ρ z hz_cb)
    rw [hfv, hG_at, hP_eval (v z), add_mul, add_div,
      Finset.sum_mul, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_split : v z ^ (n + 1) = v z ^ j * v z ^ (n + 1 - j) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow_split]
      have hvzj : v z ^ j ≠ 0 := pow_ne_zero j hvz
      have hvznj : v z ^ (n + 1 - j) ≠ 0 := pow_ne_zero _ hvz
      field_simp [hvzj, hvznj]
    · have hvzn : v z ^ (n + 1) ≠ 0 := pow_ne_zero _ hvz
      field_simp [hvzn]
  have hint_congr :
      (∮ z in C(0, r), (φ (v z) ^ m * g (v z)) / v z ^ (n + 1)) =
        ∮ z in C(0, r),
          ((∑ j ∈ Finset.range (n + 1),
            coeff j (taylorSeries G 0) * (deriv v z / v z ^ (n + 1 - j))) +
          R (v z) * deriv v z) :=
    circleIntegral.integral_congr hr.le hsplit
  have hterm_int : ∀ j ∈ Finset.range (n + 1),
      CircleIntegrable
        (fun z ↦ coeff j (taylorSeries G 0) * (deriv v z / v z ^ (n + 1 - j))) 0 r := by
    intro j _
    refine ContinuousOn.circleIntegrable hr.le ?_
    refine continuousOn_const.mul ?_
    refine ContinuousOn.div ?_ ?_ (fun z hz ↦ pow_ne_zero _ (hv_ne_sph z hz))
    · exact (hv_an_cb.deriv.mono hsphere_sub).continuousOn
    · exact (hv_an_cb.mono hsphere_sub).continuousOn.pow _
  have hrem_an : AnalyticOnNhd ℂ (fun z ↦ R (v z) * deriv v z) (closedBall (0 : ℂ) r) := by
    intro z hz
    have hRv : AnalyticAt ℂ (fun y ↦ R (v y)) z :=
      (hR_an (v z) (hcb_ρ z hz)).comp (hv_an_cb z hz)
    exact hRv.mul (hv_an_cb.deriv z hz)
  have hrem_ci : CircleIntegrable (fun z ↦ R (v z) * deriv v z) 0 r :=
    (hrem_an.mono hsphere_sub).continuousOn.circleIntegrable hr.le
  rw [hint_congr,
    circleIntegral.integral_add (CircleIntegrable.fun_sum _ hterm_int) hrem_ci,
    circleIntegral.integral_fun_sum hterm_int]
  have hrem_zero : (∮ z in C(0, r), R (v z) * deriv v z) = 0 :=
    (hrem_an.differentiableOn.diffContOnCl_ball Set.Subset.rfl).circleIntegral_eq_zero hr.le
  rw [hrem_zero, add_zero, Finset.sum_range_succ]
  have hprev_zero :
      (∑ j ∈ Finset.range n,
        ∮ z in C(0, r), coeff j (taylorSeries G 0) * (deriv v z / v z ^ (n + 1 - j))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    rw [circleIntegral.integral_const_mul]
    have hsub_eq : n + 1 - j = (n - 1 - j) + 2 := by omega
    rw [hsub_eq,
      circleIntegral_deriv_div_pow_eq_zero hr
        (fun z hz ↦ (hv_an_cb z (hsphere_sub hz)).differentiableAt) hv_ne_sph (n - 1 - j),
      mul_zero]
  rw [hprev_zero, zero_add, Nat.add_sub_cancel_left, circleIntegral.integral_const_mul]
  simp only [pow_one]
  have htop_eq :
      (∮ z in C(0, r), deriv v z / v z) =
        (∮ z in C(0, r), (z - 0)⁻¹) + (∮ z in C(0, r), deriv u z / u z) := by
    have hcongr :
        (∮ z in C(0, r), deriv v z / v z) =
          ∮ z in C(0, r), ((z - 0)⁻¹ + deriv u z / u z) := by
      refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
      have hz0 : z ≠ 0 := by
        rw [mem_sphere_zero_iff_norm] at hz
        intro h0
        rw [h0, norm_zero] at hz
        linarith
      have huz : u z ≠ 0 := hcb_u0 z (hsphere_sub hz)
      have hdv_eq : deriv v z = u z + z * deriv u z := by
        have hv_fun : v = id * u := funext huv
        rw [hv_fun, deriv_mul differentiableAt_id (hu_an_cb z (hsphere_sub hz)).differentiableAt,
          deriv_id, id_eq]
        ring
      rw [hdv_eq, huv z, sub_zero]
      field_simp [hz0, huz]
    have hci1 : CircleIntegrable (fun z : ℂ ↦ (z - 0)⁻¹) 0 r :=
      circleIntegrable_sub_inv_iff.mpr (Or.inr (by simp [abs_of_pos hr, hr.ne]))
    have hci2 : CircleIntegrable (fun z : ℂ ↦ deriv u z / u z) 0 r := by
      refine ContinuousOn.circleIntegrable hr.le ?_
      exact ContinuousOn.div (hu_an_cb.deriv.mono hsphere_sub).continuousOn
        (hu_an_cb.mono hsphere_sub).continuousOn (fun z hz ↦ hcb_u0 z (hsphere_sub hz))
    rw [hcongr, circleIntegral.integral_add hci1 hci2]
  rw [htop_eq, circleIntegral.integral_sub_center_inv 0 hr.ne',
    circleIntegral_deriv_div_eq_zero_of_ne_zero hr hu_an_cb hcb_u0, add_zero, mul_comm]

/-- **Contour residue change-of-variables formula**:
If `f, v, w : ℂ → ℂ` are analytic at `0` with `v 0 = 0`, `deriv v 0 ≠ 0`, `w 0 = 0`, and
`v (w ζ) = ζ` near `0`, then for all sufficiently small `r > 0` and all `n : ℕ`,
`∮_{C(0, r)} f(v(z)) / v(z)^{n+1} dz = 2πi · [ζ^n](f(ζ) w'(ζ))`. -/
theorem circleIntegral_comp_div_pow {f v w : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0) (hv' : deriv v 0 ≠ 0)
    (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ ζ in 𝓝 (0 : ℂ), v (w ζ) = ζ) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, ∀ n : ℕ,
      (∮ z in C(0, r), f (v z) / v z ^ (n + 1)) =
        (2 * π * I) * coeff n (taylorSeries (fun ζ ↦ f ζ * deriv w ζ) 0) := by
  obtain ⟨r₀, hr₀, hci⟩ :=
    circleIntegral_pow_mul_comp_div_pow (analyticAt_const (v := (1 : ℂ))) hf hv hv0 hv' hw hw0 hvw
  refine ⟨r₀, hr₀, fun r hr n ↦ ?_⟩
  simpa using hci r hr 0 n

end ContourResidueChangeOfVariables

section RepairedLemmaSixOne

open TauCeti

/-- Unconditional algebraic equivalence `(A) ↔ (C)` of Lemma 6.1:
a formal coordinate `h` over any field `K` (`char K ≠ 2`) is an involution iff `h = v⁻¹ ∘ (-id) ∘ v`
for some formal coordinate `v`. -/
theorem isInvolution_iff_exists_coordInvolution {K : Type*} [Field K] [NeZero (2 : K)]
    (h : FormalCoordinate K) :
    IsInvolution h ↔ ∃ v : FormalCoordinate K, h = coordInvolution v := by
  refine ⟨fun hh ↦ ?_, ?_⟩
  · obtain ⟨hh1, hh2⟩ := (isInvolution_def h).mp hh
    let v : FormalCoordinate K :=
      { toPowerSeries := X - h.toPowerSeries
        constantCoeff_toPowerSeries := by simp
        isUnit_coeff_one := by
          rw [map_sub, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), hh1,
            sub_neg_eq_add, one_add_one_eq_two]
          exact (NeZero.ne (2 : K)).isUnit }
    refine ⟨v, ?_⟩
    have hvh : v * h = FormalCoordinate.homothety (-1 : Kˣ) * v := by
      apply FormalCoordinate.ext
      rw [FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_mul,
        FormalCoordinate.toPowerSeries_homothety]
      have hh_subst : h.toPowerSeries.subst h.toPowerSeries = X := by
        rw [← FormalCoordinate.toPowerSeries_mul, hh2, FormalCoordinate.toPowerSeries_one]
      have hmh : (((-1 : Kˣ) : K) • (X : K⟦X⟧)).subst v.toPowerSeries = -v.toPowerSeries := by
        rw [subst_smul v.hasSubst, subst_X v.hasSubst]
        simp
      rw [hmh]
      dsimp [v]
      rw [subst_sub h.hasSubst, subst_X h.hasSubst, hh_subst, neg_sub]
    calc
      h = v⁻¹ * (v * h) := by group
      _ = v⁻¹ * (FormalCoordinate.homothety (-1 : Kˣ) * v) := by rw [hvh]
      _ = coordInvolution v := by simp [coordInvolution_def, mul_assoc]
  · rintro ⟨v, rfl⟩
    exact coordInvolution_isInvolution v

/-- Convergent equivalence `(A) ↔ (C)` of Lemma 6.1:
a convergent coordinate `h ∈ ℱ_*` is an involution iff `h = v⁻¹ ∘ (-id) ∘ v` for some `v ∈ ℱ_*`. -/
theorem isInvolution_iff_exists_convergent_coordInvolution {h : FormalCoordinate ℂ}
    (hhc : IsConvergentCoord h) :
    IsInvolution h ↔ ∃ v : FormalCoordinate ℂ, IsConvergentCoord v ∧ h = coordInvolution v := by
  have hhc_rad : 0 < h.toPowerSeries.radius := (isConvergentCoord_def h).mp hhc
  refine ⟨fun hh ↦ ?_, ?_⟩
  · obtain ⟨hh1, hh2⟩ := (isInvolution_def h).mp hh
    let v : FormalCoordinate ℂ :=
      { toPowerSeries := X - h.toPowerSeries
        constantCoeff_toPowerSeries := by simp
        isUnit_coeff_one := by
          rw [map_sub, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), hh1,
            sub_neg_eq_add, one_add_one_eq_two]
          norm_num }
    have hv_conv : IsConvergentCoord v := by
      have hX_rad : 0 < (X : ℂ⟦X⟧).radius := by
        have hp : ((Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) = X := by simp
        rw [← hp, radius_coe]
        exact ENNReal.zero_lt_top
      have hneg_h : (-h.toPowerSeries).radius = h.toPowerSeries.radius :=
        le_antisymm (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
          (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
      rw [isConvergentCoord_def]
      dsimp [v]
      rw [sub_eq_add_neg]
      exact (lt_min hX_rad (hneg_h ▸ hhc_rad)).trans_le (min_radius_le_radius_add _ _)
    have hvh : v * h = FormalCoordinate.homothety (-1 : ℂˣ) * v := by
      apply FormalCoordinate.ext
      rw [FormalCoordinate.toPowerSeries_mul, FormalCoordinate.toPowerSeries_mul,
        FormalCoordinate.toPowerSeries_homothety]
      have hh_subst : h.toPowerSeries.subst h.toPowerSeries = X := by
        rw [← FormalCoordinate.toPowerSeries_mul, hh2, FormalCoordinate.toPowerSeries_one]
      have hmh : (((-1 : ℂˣ) : ℂ) • (X : ℂ⟦X⟧)).subst v.toPowerSeries = -v.toPowerSeries := by
        rw [subst_smul v.hasSubst, subst_X v.hasSubst]
        simp
      rw [hmh]
      dsimp [v]
      rw [subst_sub h.hasSubst, subst_X h.hasSubst, hh_subst, neg_sub]
    refine ⟨v, hv_conv, ?_⟩
    calc
      h = v⁻¹ * (v * h) := by group
      _ = v⁻¹ * (FormalCoordinate.homothety (-1 : ℂˣ) * v) := by rw [hvh]
      _ = coordInvolution v := by simp [coordInvolution_def, mul_assoc]
  · rintro ⟨v, -, rfl⟩
    exact coordInvolution_isInvolution v

/-- **Repaired Lemma 6.1 (`\label{lem:inv}`, `(A) ↔ (B)`)**:
For a convergent coordinate `h ∈ ℱ_*` with `h'(0) = -1` (`coeff 1 h.toPowerSeries = -1`),
`h` is an involution iff the odd-order contour integrals
`∮_{C(0, r)} (z - h(z))^{-(2k+1)} dz` vanish for all sufficiently small `r > 0` and all `k ≥ 1`. -/
theorem isInvolution_iff_circleIntegral_eq_zero {h : FormalCoordinate ℂ}
    (hhc : IsConvergentCoord h) (hh1 : coeff 1 h.toPowerSeries = -1) :
    IsInvolution h ↔
      ∃ R₀ > 0, ∀ r ∈ Set.Ioo 0 R₀, ∀ k : ℕ, 1 ≤ k →
        (∮ z in C(0, r), (1 : ℂ) / (z - h.toPowerSeries.evalAt z) ^ (2 * k + 1)) = 0 := by
  have hhc_rad : 0 < h.toPowerSeries.radius := (isConvergentCoord_def h).mp hhc
  let H : ℂ → ℂ := fun z ↦ h.toPowerSeries.evalAt z
  let u : ℂ → ℂ := fun z ↦ z - H z
  have hH_an : AnalyticAt ℂ H 0 := analyticAt_of_radius_pos hhc_rad
  have hH_ts : taylorSeries H 0 = h.toPowerSeries := taylorSeries_evalAt_of_radius_pos hhc_rad
  have hH0 : H 0 = 0 := by simp [H, h.constantCoeff_toPowerSeries]
  have hH'_0 : deriv H 0 = -1 := by
    have h1 := congrArg (coeff 1) hH_ts
    rw [coeff_taylorSeries, Function.iterate_one] at h1
    dsimp [Function.swap] at h1
    rw [dslope_same, hh1] at h1
    exact h1
  have hu_an : AnalyticAt ℂ u 0 := analyticAt_id.sub hH_an
  have hu0 : u 0 = 0 := by simp [u, hH0]
  have hu'_0 : deriv u 0 = 2 := by
    have hd : deriv u 0 = deriv id 0 - deriv H 0 :=
      deriv_sub differentiableAt_id hH_an.differentiableAt
    rw [hd, deriv_id, hH'_0]
    norm_num
  have hu'_ne : deriv u 0 ≠ 0 := by rw [hu'_0]; norm_num
  let L : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv u 0) hu'_ne)
  have hL : fderiv ℂ u 0 = (L : ℂ →L[ℂ] ℂ) := by
    apply ContinuousLinearMap.ext_ring
    simp [L]
  obtain ⟨Θ, hΘ_coe, h0_src, -, -, hΘ_symm⟩ := hu_an.exists_openPartialHomeomorph hL univ_mem
  have h0_tgt : 0 ∈ Θ.target := by
    simpa [hΘ_coe, hu0] using Θ.map_source h0_src
  let w : ℂ → ℂ := Θ.symm
  have hw_an : AnalyticAt ℂ w 0 := hΘ_symm 0 h0_tgt
  have hw0 : w 0 = 0 := by
    have h := Θ.left_inv h0_src
    rwa [hΘ_coe, hu0] at h
  have huw : ∀ᶠ ζ in 𝓝 (0 : ℂ), u (w ζ) = ζ := by
    filter_upwards [Θ.open_target.mem_nhds h0_tgt] with ζ hζ
    have h := Θ.right_inv hζ
    rwa [← hΘ_coe]
  let u_ps : ℂ⟦X⟧ := X - h.toPowerSeries
  have hu_ps_0 : constantCoeff u_ps = 0 := by simp [u_ps]
  have hu_ps_1 : IsUnit (coeff 1 u_ps) := by
    rw [map_sub, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), hh1,
      sub_neg_eq_add, one_add_one_eq_two]
    norm_num
  have hW_ts : taylorSeries w 0 = u_ps.substInvOfIsUnit hu_ps_1 := by
    have hX : taylorSeries (id : ℂ → ℂ) 0 = X := by
      have hid : (fun z : ℂ ↦ z - (0 : ℂ)) = id := funext sub_zero
      exact hid ▸ taylorSeries_sub_const (𝕜 := ℂ) (a := 0)
    have hu_ts : taylorSeries u 0 = u_ps := by
      have hsub : taylorSeries u 0 =
          taylorSeries (id : ℂ → ℂ) 0 - taylorSeries H 0 := by
        have : u = id + (-H) := by ext z; simp [u, sub_eq_add_neg]
        rw [this, taylorSeries_add analyticAt_id hH_an.neg]
        have hneg : taylorSeries (-H) 0 = -taylorSeries H 0 := by
          have h0 := taylorSeries_add hH_an hH_an.neg
          have hz : H + (-H) = fun _ : ℂ ↦ 0 := by ext z; simp
          rw [hz, taylorSeries_const, map_zero] at h0
          exact eq_neg_of_add_eq_zero_right h0.symm
        rw [hneg, sub_eq_add_neg]
      rw [hsub, hX, hH_ts]
    have hts_eq : u_ps.subst (taylorSeries w 0) = X := by
      have huw' : (u ∘ w) =ᶠ[𝓝 (0 : ℂ)] (id : ℂ → ℂ) := huw
      rw [← hu_ts, ← taylorSeries_comp_zero hu_an hw_an hw0, taylorSeries_congr huw']
      exact hX
    have hts_w0 : HasSubst (taylorSeries w 0) :=
      HasSubst.of_constantCoeff_zero' (by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries,
          Function.iterate_zero_apply, hw0])
    exact eq_substInvOfIsUnit_of_subst_eq_X (P := u_ps) hu_ps_0 hu_ps_1 hts_w0 hts_eq
  obtain ⟨r₀, hr₀, hci⟩ := circleIntegral_comp_div_pow (analyticAt_const (v := (1 : ℂ)))
    hu_an hu0 hu'_ne hw_an hw0 huw
  have hci_iff : ∀ r ∈ Set.Ioo 0 r₀, ∀ k : ℕ, 1 ≤ k →
      ((∮ z in C(0, r), (1 : ℂ) / u z ^ (2 * k + 1)) = 0 ↔
        coeff (2 * k + 1) (taylorSeries w 0) = 0) := by
    intro r hr k _
    rw [hci r hr (2 * k)]
    have hfun : (fun ζ : ℂ ↦ (1 : ℂ) * deriv w ζ) = deriv w := by ext ζ; simp
    rw [hfun, ← hw_an.derivative_taylorSeries, coeff_derivative]
    have hpi : (2 * (π : ℂ) * I) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have hk2 : (((2 * k : ℕ) : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * k)
    rw [mul_eq_zero, or_iff_right hpi, mul_eq_zero, or_iff_left hk2]
  set W_ps := taylorSeries w 0
  have hW_right : u_ps.subst W_ps = X := by
    rw [hW_ts]
    exact subst_substInvOfIsUnit_right u_ps hu_ps_0 hu_ps_1
  have hW_left : W_ps.subst u_ps = X := by
    rw [hW_ts]
    exact subst_substInvOfIsUnit_left u_ps hu_ps_0 hu_ps_1
  have hW_hasSubst : HasSubst W_ps :=
    HasSubst.of_constantCoeff_zero' (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries,
        Function.iterate_zero_apply, hw0])
  have hu_hasSubst : HasSubst u_ps := HasSubst.of_constantCoeff_zero' hu_ps_0
  have hnegX_hasSubst : HasSubst (-X : ℂ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hnegX_apply : ∀ {g : ℂ⟦X⟧}, HasSubst g → (-X : ℂ⟦X⟧).subst g = -g := fun hg ↦ by
    rw [← neg_one_smul ℂ (X : ℂ⟦X⟧), subst_smul hg, subst_X hg, neg_one_smul]
  have hcoeff_neg : ∀ (f : ℂ⟦X⟧) (n : ℕ),
      coeff n (f.subst (-X : ℂ⟦X⟧)) = (-1 : ℂ) ^ n * coeff n f := fun f n ↦ by
    rw [← neg_one_smul ℂ (X : ℂ⟦X⟧), ← rescale_eq_subst, coeff_rescale]
  have hh_subst_W : h.toPowerSeries.subst W_ps = W_ps - X := by
    have heq : W_ps - h.toPowerSeries.subst W_ps = X := by
      simpa [u_ps, subst_sub hW_hasSubst, subst_X hW_hasSubst] using hW_right
    linear_combination -heq
  refine ⟨fun hh ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨_, hh2⟩ := (isInvolution_def h).mp hh
    refine ⟨r₀, hr₀, fun r hr k hk ↦ ?_⟩
    rw [hci_iff r hr k hk]
    have hh_inv : h.toPowerSeries.subst h.toPowerSeries = X := by
      rw [← FormalCoordinate.toPowerSeries_mul, hh2, FormalCoordinate.toPowerSeries_one]
    have hh_W_sub : h.toPowerSeries.subst (W_ps - X) = W_ps := by
      calc
        h.toPowerSeries.subst (W_ps - X)
            = h.toPowerSeries.subst (h.toPowerSeries.subst W_ps) := by rw [hh_subst_W]
        _ = PowerSeries.subst W_ps (h.toPowerSeries.subst h.toPowerSeries) :=
              (subst_comp_subst_apply h.hasSubst hW_hasSubst h.toPowerSeries).symm
        _ = PowerSeries.subst W_ps (X : ℂ⟦X⟧) := by rw [hh_inv]
        _ = W_ps := subst_X hW_hasSubst
    have hWX_0 : constantCoeff (W_ps - X) = 0 := by
      rw [map_sub, constantCoeff_X, sub_zero, ← coeff_zero_eq_constantCoeff_apply,
        coeff_taylorSeries, Function.iterate_zero_apply, hw0]
    have hWX_hasSubst : HasSubst (W_ps - X) := HasSubst.of_constantCoeff_zero' hWX_0
    have hu_WX : u_ps.subst (W_ps - X) = -X := by
      dsimp [u_ps]
      rw [subst_sub hWX_hasSubst, subst_X hWX_hasSubst, hh_W_sub]
      ring
    have hWX_neg0 : constantCoeff ((W_ps - X).subst (-X : ℂ⟦X⟧)) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, hcoeff_neg, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, hWX_0]
    have hWX_neg_hasSubst : HasSubst ((W_ps - X).subst (-X : ℂ⟦X⟧)) :=
      HasSubst.of_constantCoeff_zero' hWX_neg0
    have hu_WX_neg : u_ps.subst ((W_ps - X).subst (-X : ℂ⟦X⟧)) = X := by
      rw [← subst_comp_subst_apply hWX_hasSubst hnegX_hasSubst u_ps, hu_WX,
        hnegX_apply hnegX_hasSubst, neg_neg]
    have hW_symm : (W_ps - X).subst (-X : ℂ⟦X⟧) = W_ps := by
      have hsymm := eq_substInvOfIsUnit_of_subst_eq_X (P := u_ps) hu_ps_0 hu_ps_1
        hWX_neg_hasSubst hu_WX_neg
      rwa [← hW_ts] at hsymm
    have hc := congrArg (coeff (2 * k + 1)) hW_symm
    rw [hcoeff_neg, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one,
      neg_one_mul, map_sub, coeff_X,
      ite_eq_right_iff.mpr (fun h0 ↦ by omega), sub_zero] at hc
    have h2 : (2 : ℂ) * coeff (2 * k + 1) W_ps = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  · obtain ⟨R₀, hR₀, hR_int⟩ := hB
    set r := min (r₀ / 2) (R₀ / 2)
    have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hR₀)
    have hr_r₀ : r ∈ Set.Ioo 0 r₀ :=
      ⟨hr, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)⟩
    have hr_R₀ : r ∈ Set.Ioo 0 R₀ :=
      ⟨hr, lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR₀)⟩
    have hW_odd_zero : ∀ k : ℕ, 1 ≤ k → coeff (2 * k + 1) W_ps = 0 := fun k hk ↦
      (hci_iff r hr_r₀ k hk).mp (hR_int r hr_R₀ k hk)
    have hW1 : coeff 1 W_ps = (2 : ℂ)⁻¹ := by
      rw [hW_ts, coeff_one_substInvOfIsUnit]
      have hu1_val : coeff 1 u_ps = 2 := by
        dsimp [u_ps]
        rw [map_sub, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), hh1,
          sub_neg_eq_add, one_add_one_eq_two]
      have hu_unit_eq : (hu_ps_1.unit : ℂ) = 2 := by
        rw [IsUnit.unit_spec, hu1_val]
      rw [Units.val_inv_eq_inv_val, hu_unit_eq]
    have hW_neg : W_ps.subst (-X : ℂ⟦X⟧) = W_ps - X := by
      ext m
      rw [hcoeff_neg, map_sub, coeff_X]
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
          ite_eq_right_iff.mpr (fun h0 ↦ by omega), sub_zero]
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
        rcases k with _ | k
        · simp [hW1]
          ring
        · have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          rw [hW_odd_zero (k + 1) hk1, ite_eq_right_iff.mpr (fun h0 ↦ by omega), neg_zero, sub_zero]
    have hh_eq_W_neg : h.toPowerSeries = W_ps.subst (-u_ps) := by
      calc
        h.toPowerSeries = PowerSeries.subst (X : ℂ⟦X⟧) h.toPowerSeries := (X_subst _).symm
        _ = PowerSeries.subst (W_ps.subst u_ps) h.toPowerSeries := by rw [hW_left]
        _ = PowerSeries.subst u_ps (h.toPowerSeries.subst W_ps) :=
              (subst_comp_subst_apply hW_hasSubst hu_hasSubst h.toPowerSeries).symm
        _ = PowerSeries.subst u_ps (W_ps.subst (-X : ℂ⟦X⟧)) := by rw [hh_subst_W, hW_neg]
        _ = PowerSeries.subst ((-X : ℂ⟦X⟧).subst u_ps) W_ps :=
              subst_comp_subst_apply hnegX_hasSubst hu_hasSubst W_ps
        _ = W_ps.subst (-u_ps) := by rw [hnegX_apply hu_hasSubst]
    have hnegu_hasSubst : HasSubst (-u_ps) :=
      HasSubst.of_constantCoeff_zero' (by rw [map_neg, hu_ps_0, neg_zero])
    have hh_subst_h : h.toPowerSeries.subst h.toPowerSeries = X := by
      calc
        h.toPowerSeries.subst h.toPowerSeries
            = PowerSeries.subst (W_ps.subst (-u_ps)) h.toPowerSeries := by rw [hh_eq_W_neg]
        _ = PowerSeries.subst (-u_ps) (h.toPowerSeries.subst W_ps) :=
              (subst_comp_subst_apply hW_hasSubst hnegu_hasSubst h.toPowerSeries).symm
        _ = PowerSeries.subst (-u_ps) (W_ps - X) := by rw [hh_subst_W]
        _ = PowerSeries.subst (-u_ps) W_ps - PowerSeries.subst (-u_ps) (X : ℂ⟦X⟧) :=
              subst_sub hnegu_hasSubst W_ps X
        _ = W_ps.subst (-u_ps) - (-u_ps) := by rw [subst_X hnegu_hasSubst]
        _ = h.toPowerSeries + u_ps := by rw [← hh_eq_W_neg, sub_neg_eq_add]
        _ = X := by dsimp [u_ps]; ring
    rw [isInvolution_def]
    refine ⟨hh1, FormalCoordinate.ext ?_⟩
    rw [FormalCoordinate.toPowerSeries_mul, hh_subst_h, FormalCoordinate.toPowerSeries_one]

/-- **Repaired Lemma 6.1 (`\label{lem:inv}`, full TFAE)**:
For `h ∈ ℱ_*` over `ℂ` with `h'(0) = -1`, the three conditions (A) `h ∈ ℱ_inv`, (B) vanishing of
all odd-order contour integrals `∮_{C(0, r)} (z - h(z))^{-(2k+1)} dz` for small `r > 0` and
`k ≥ 1`, and (C) `h = v⁻¹ ∘ (-id) ∘ v` for some `v ∈ ℱ_*`, are pairwise equivalent. -/
theorem lem_inv_repaired_tfae {h : FormalCoordinate ℂ}
    (hhc : IsConvergentCoord h) (hh1 : coeff 1 h.toPowerSeries = -1) :
    List.TFAE
      [ IsInvolution h,
        ∃ R₀ > 0, ∀ r ∈ Set.Ioo 0 R₀, ∀ k : ℕ, 1 ≤ k →
          (∮ z in C(0, r), (1 : ℂ) / (z - h.toPowerSeries.evalAt z) ^ (2 * k + 1)) = 0,
        ∃ v : FormalCoordinate ℂ, IsConvergentCoord v ∧ h = coordInvolution v ] := by
  tfae_have 1 ↔ 2 := isInvolution_iff_circleIntegral_eq_zero hhc hh1
  tfae_have 1 ↔ 3 := isInvolution_iff_exists_convergent_coordInvolution hhc
  tfae_finish

end RepairedLemmaSixOne

section PropositionThreeOneViaContourRecursion

open TauCeti

/-- **Section 6 contour identity (`\eqref{int1}`–`\eqref{int2}`)**:
If `v, w, ψ, φ : ℂ → ℂ` are analytic at `0` with `v 0 = 0`, `deriv v 0 ≠ 0`, `w 0 = 0`,
`v (w ζ) = ζ` near `0`, `φ 0 ≠ 0`, and `ψ ζ * φ ζ = ζ` near `0`, then for all sufficiently small
`r > 0` and all `k ≥ 1`,
`∮_{C(0, r)} (ψ (v z))^{-(2k+1)} dz = 2πi · [ζ^{2k}](φ(ζ)^{2k+1} w'(ζ))`. -/
theorem prop_uni_contour_integral_eq {v w ψ φ : ℂ → ℂ}
    (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 0) (hv' : deriv v 0 ≠ 0)
    (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = 0) (hvw : ∀ᶠ ζ in 𝓝 (0 : ℂ), v (w ζ) = ζ)
    (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 ≠ 0)
    (hψφ : ∀ᶠ ζ in 𝓝 (0 : ℂ), ψ ζ * φ ζ = ζ) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo 0 r₀, ∀ k : ℕ, 1 ≤ k →
      (∮ z in C(0, r), (1 : ℂ) / (ψ (v z)) ^ (2 * k + 1)) =
        (2 * π * I) * coeff (2 * k) (taylorSeries (fun ζ ↦ φ ζ ^ (2 * k + 1) * deriv w ζ) 0) := by
  obtain ⟨δ_φ, hδ_φ, hφ_ne⟩ := Metric.eventually_nhds_iff.mp (hφ.continuousAt.eventually_ne hφ0)
  obtain ⟨δ_ψφ, hδ_ψφ, hψφ_ball⟩ := Metric.eventually_nhds_iff.mp hψφ
  let δ := min δ_φ δ_ψφ
  have hδ : 0 < δ := lt_min hδ_φ hδ_ψφ
  have hv_to_δ : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ ball (0 : ℂ) δ :=
    hv.continuousAt.tendsto (by simpa [hv0] using Metric.ball_mem_nhds (0 : ℂ) hδ)
  obtain ⟨r_vδ, hr_vδ, hvδ_ball⟩ := Metric.eventually_nhds_iff.mp hv_to_δ
  obtain ⟨r₁, hr₁, hci⟩ :=
    circleIntegral_pow_mul_comp_div_pow hφ (analyticAt_const (v := (1 : ℂ))) hv hv0 hv' hw hw0 hvw
  refine ⟨min r_vδ r₁, lt_min hr_vδ hr₁, fun r ⟨hr, hr_lt⟩ k _ ↦ ?_⟩
  have hr_v : r < r_vδ := hr_lt.trans_le (min_le_left _ _)
  have hr_1 : r < r₁ := hr_lt.trans_le (min_le_right _ _)
  have hint_eq :
      (∮ z in C(0, r), (1 : ℂ) / (ψ (v z)) ^ (2 * k + 1)) =
        ∮ z in C(0, r), (φ (v z) ^ (2 * k + 1) * (1 : ℂ)) / v z ^ (2 * k + 1) := by
    refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hz
    have hz_lt : dist z 0 < r_vδ := by rw [dist_zero_right, hz]; exact hr_v
    have hvz_δ : dist (v z) 0 < δ := hvδ_ball hz_lt
    have hφvz : φ (v z) ≠ 0 := hφ_ne (hvz_δ.trans_le (min_le_left _ _))
    have hrel : ψ (v z) * φ (v z) = v z := hψφ_ball (hvz_δ.trans_le (min_le_right _ _))
    calc
      (1 : ℂ) / (ψ (v z)) ^ (2 * k + 1)
          = (φ (v z) ^ (2 * k + 1)) / (ψ (v z) * φ (v z)) ^ (2 * k + 1) := by
            rw [mul_pow]
            field_simp [hφvz]
      _ = (φ (v z) ^ (2 * k + 1) * (1 : ℂ)) / v z ^ (2 * k + 1) := by rw [hrel, mul_one]
  rw [hint_eq, hci r ⟨hr, hr_1⟩ (2 * k + 1) (2 * k)]
  have hfun :
      (fun ζ : ℂ ↦ φ ζ ^ (2 * k + 1) * (1 : ℂ) * deriv w ζ) =
        fun ζ : ℂ ↦ φ ζ ^ (2 * k + 1) * deriv w ζ := by
    ext ζ; ring
  rw [hfun]

/-- Binomial-type expansion `(P + X^d * T)^m = P^m + m * P^{m-1} * X^d * T + X^{d+1} * U` for
`1 ≤ d`. -/
private lemma add_X_pow_mul_pow_decomp {R : Type*} [CommRing R] {d : ℕ} (hd : 1 ≤ d)
    (P T : R⟦X⟧) (m : ℕ) :
    ∃ U : R⟦X⟧,
      (P + X ^ d * T) ^ m = P ^ m + (m : R⟦X⟧) * P ^ (m - 1) * X ^ d * T + X ^ (d + 1) * U := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ m ih =>
    obtain ⟨U, hU⟩ := ih
    rcases m with _ | m
    · refine ⟨0, ?_⟩
      simp
    · have hd_sub : d + 1 + (d - 1) = d + d := by omega
      refine ⟨U * P + U * (X ^ d * T) + ((m + 1 : ℕ) : R⟦X⟧) * P ^ m * (X ^ (d - 1) * T ^ 2), ?_⟩
      calc
        (P + X ^ d * T) ^ (m + 2)
            = (P + X ^ d * T) ^ (m + 1) * (P + X ^ d * T) := pow_succ _ _
        _ = (P ^ (m + 1) + ((m + 1 : ℕ) : R⟦X⟧) * P ^ m * X ^ d * T + X ^ (d + 1) * U) *
              (P + X ^ d * T) := by rw [hU]; rfl
        _ = P ^ (m + 2) + ((m + 2 : ℕ) : R⟦X⟧) * P ^ (m + 1) * X ^ d * T +
              ((m + 1 : ℕ) : R⟦X⟧) * P ^ m * ((X ^ d * X ^ d) * T ^ 2) +
              X ^ (d + 1) * (U * P + U * (X ^ d * T)) := by
            push_cast
            rw [pow_succ P (m + 1), pow_succ P m]
            ring
        _ = P ^ (m + 2) + ((m + 2 : ℕ) : R⟦X⟧) * P ^ (m + 1) * X ^ d * T +
              X ^ (d + 1) *
                (U * P + U * (X ^ d * T) +
                  ((m + 1 : ℕ) : R⟦X⟧) * P ^ m * (X ^ (d - 1) * T ^ 2)) := by
            have hX_split : X ^ d * X ^ d = (X ^ (d + 1) : R⟦X⟧) * X ^ (d - 1) := by
              rw [← pow_add, ← pow_add, hd_sub]
            rw [hX_split]
            ring

/-- **Section 6 recursive coefficient formula (`\eqref{c}`)**:
For formal power series `w, φ : K⟦X⟧` over a field `K` with `coeff 1 w = v₁⁻¹` and
`coeff 0 φ = v₁ / 2` (`v₁ ≠ 0`), for every `k ≥ 1`:
`[X^{2k}](φ^{2k+1} w') = (2k + 1) v₁⁻¹ (v₁ / 2)^{2k} φ_{2k} + [X^{2k}]((trunc (2k) φ)^{2k+1} w')`,
where the second term depends only on `φ_0, φ_1, …, φ_{2k-1}` and `w`. -/
theorem prop_uni_recursive_coeff {K : Type*} [Field K] {w φ : K⟦X⟧} {v₁ : K}
    (hw1 : coeff 1 w = v₁⁻¹) (hφ0 : coeff 0 φ = v₁ / 2) {k : ℕ} (hk : 1 ≤ k) :
    coeff (2 * k) (φ ^ (2 * k + 1) * d⁄dX w) =
      ((2 * k + 1 : ℕ) : K) * v₁⁻¹ * (v₁ / 2) ^ (2 * k) * coeff (2 * k) φ +
        coeff (2 * k) ((trunc (2 * k) φ : K⟦X⟧) ^ (2 * k + 1) * d⁄dX w) := by
  set P : K⟦X⟧ := (trunc (2 * k) φ : K⟦X⟧)
  set T : K⟦X⟧ := mk fun m ↦ coeff (m + 2 * k) φ
  have hφ_decomp : φ = P + X ^ (2 * k) * T := by
    ext m
    rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul']
    by_cases hm : m < 2 * k
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim),
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr hm h).elim), add_zero]
    · have hle : 2 * k ≤ m := not_lt.mp hm
      rw [ite_eq_right_iff.mpr (fun h ↦ (hm h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hle).elim), zero_add]
      simp [T, Nat.sub_add_cancel hle]
  have hd_pos : 1 ≤ 2 * k := by omega
  obtain ⟨U, hpow⟩ := add_X_pow_mul_pow_decomp hd_pos P T (2 * k + 1)
  have hmul_eq :
      φ ^ (2 * k + 1) * d⁄dX w =
        P ^ (2 * k + 1) * d⁄dX w +
        X ^ (2 * k) * (((2 * k + 1 : ℕ) : K⟦X⟧) * P ^ (2 * k) * T * d⁄dX w) +
        X ^ (2 * k + 1) * (U * d⁄dX w) := by
    rw [hφ_decomp, hpow]
    simp only [Nat.add_sub_cancel]
    ring
  rw [hmul_eq, map_add, map_add, coeff_X_pow_mul', coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
    ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr (Nat.lt_succ_self (2 * k)) h).elim),
    Nat.sub_self, add_zero, add_comm]
  congr 1
  rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_mul, map_natCast, map_pow]
  have hP0 : constantCoeff P = v₁ / 2 := by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_trunc,
      ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), hφ0]
  have hT0 : constantCoeff T = coeff (2 * k) φ := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [T]
  have hdw0 : constantCoeff (d⁄dX w) = v₁⁻¹ := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
    simpa using hw1
  rw [hP0, hT0, hdw0]
  ring

/-- **Dependence only on the odd part of `w`**:
When `φ` is even (`IsEvenSeries φ`), the recursive coefficient
`[X^{2k}](φ^{2k+1} w')` depends only on the odd-indexed coefficients `w_{2m+1}` of `w`. -/
theorem prop_uni_odd_part_invariance {K : Type*} [Field K] [NeZero (2 : K)]
    {w w_odd φ : K⟦X⟧} (hφ : IsEvenSeries φ)
    (hw_odd_coeff : ∀ m : ℕ, coeff (2 * m + 1) w_odd = coeff (2 * m + 1) w) (k : ℕ) :
    coeff (2 * k) (φ ^ (2 * k + 1) * d⁄dX w) =
      coeff (2 * k) (φ ^ (2 * k + 1) * d⁄dX w_odd) := by
  have hd_odd : IsOddSeries (d⁄dX (w - w_odd)) := by
    rw [isOddSeries_iff_coeff_even_eq_zero]
    intro m
    rw [coeff_derivative, map_sub, hw_odd_coeff m, sub_self, zero_mul]
  have hprod_odd : IsOddSeries (φ ^ (2 * k + 1) * d⁄dX (w - w_odd)) :=
    (hφ.pow (2 * k + 1)).mul_odd hd_odd
  have hc0 : coeff (2 * k) (φ ^ (2 * k + 1) * d⁄dX (w - w_odd)) = 0 :=
    hprod_odd.coeff_even_eq_zero k
  have hsub_eq :
      φ ^ (2 * k + 1) * d⁄dX (w - w_odd) =
        φ ^ (2 * k + 1) * d⁄dX w - φ ^ (2 * k + 1) * d⁄dX w_odd := by
    rw [map_sub, mul_sub]
  rw [hsub_eq, map_sub, sub_eq_zero] at hc0
  exact hc0

/-- **Strong-induction uniqueness from `\eqref{c}`**:
Over a field `K` of characteristic `0` (`[CharZero K]`), if two even power series `φ₁, φ₂ : K⟦X⟧`
have `coeff 0 φ₁ = v₁ / 2 = coeff 0 φ₂` (`v₁ ≠ 0`) and both satisfy
`[X^{2k}](φ_i^{2k+1} w') = 0` for all `k ≥ 1` (for a formal series `w` with `coeff 1 w = v₁⁻¹`),
then `φ₁ = φ₂`. -/
theorem prop_uni_recursive_uniqueness {K : Type*} [Field K] [CharZero K]
    {w φ₁ φ₂ : K⟦X⟧} {v₁ : K} (hv₁ : v₁ ≠ 0) (hw1 : coeff 1 w = v₁⁻¹)
    (hφ₁_even : IsEvenSeries φ₁) (hφ₂_even : IsEvenSeries φ₂)
    (hφ₁_0 : coeff 0 φ₁ = v₁ / 2) (hφ₂_0 : coeff 0 φ₂ = v₁ / 2)
    (hc₁ : ∀ k : ℕ, 1 ≤ k → coeff (2 * k) (φ₁ ^ (2 * k + 1) * d⁄dX w) = 0)
    (hc₂ : ∀ k : ℕ, 1 ≤ k → coeff (2 * k) (φ₂ ^ (2 * k + 1) * d⁄dX w) = 0) :
    φ₁ = φ₂ := by
  have hcoeff_all : ∀ n : ℕ, coeff n φ₁ = coeff n φ₂ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]
        rcases k with _ | k
        · simpa [hφ₁_0] using hφ₂_0.symm
        · set m := k + 1
          have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
          have htrunc_eq : trunc (2 * m) φ₁ = trunc (2 * m) φ₂ := by
            ext j
            rw [coeff_trunc, coeff_trunc]
            by_cases hj : j < 2 * m
            · rw [ite_eq_left_iff.mpr (fun h ↦ (h hj).elim),
                ite_eq_left_iff.mpr (fun h ↦ (h hj).elim), ih j (by omega)]
            · rw [ite_eq_right_iff.mpr (fun h ↦ (hj h).elim),
                ite_eq_right_iff.mpr (fun h ↦ (hj h).elim)]
          have hrec1 := prop_uni_recursive_coeff hw1 hφ₁_0 hm
          have hrec2 := prop_uni_recursive_coeff hw1 hφ₂_0 hm
          rw [hc₁ m hm] at hrec1
          rw [hc₂ m hm, ← htrunc_eq] at hrec2
          have hlin :
              ((2 * m + 1 : ℕ) : K) * v₁⁻¹ * (v₁ / 2) ^ (2 * m) * coeff (2 * m) φ₁ =
                ((2 * m + 1 : ℕ) : K) * v₁⁻¹ * (v₁ / 2) ^ (2 * m) * coeff (2 * m) φ₂ :=
            add_right_cancel (hrec1.symm.trans hrec2)
          have hfac : ((2 * m + 1 : ℕ) : K) * v₁⁻¹ * (v₁ / 2) ^ (2 * m) ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero ?_ (inv_ne_zero hv₁)) (pow_ne_zero _ ?_)
            · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (2 * m))
            · exact div_ne_zero hv₁ (by norm_num)
          exact mul_left_cancel₀ hfac hlin
      · rw [hφ₁_even.coeff_odd_eq_zero k, hφ₂_even.coeff_odd_eq_zero k]
  ext n
  exact hcoeff_all n

/-- **Section 6 contour-and-recursive proof of Proposition 3.1**:
If `v ∈ ℱ_*`, `h ∈ ℱ_inv` (`IsConvergentCoord h` and `IsInvolution h`), and `ψ ∈ ℱ_odd` satisfy
`id - h = ψ ∘ v`, then `h = h_v` (`coordInvolution v`) and `ψ = ψ_v` (`oddInversePart v`). -/
theorem prop_uni_via_contour_recursion {v h : FormalCoordinate ℂ} {ψ : ℂ⟦X⟧}
    (hv : IsConvergentCoord v) (hhc : IsConvergentCoord h)
    (hh : IsInvolution h) (hψ : IsOddSeries ψ)
    (heq : X - h.toPowerSeries = ψ.subst v.toPowerSeries) :
    h = coordInvolution v ∧ ψ = oddInversePart v := by
  have hv_rad : 0 < v.toPowerSeries.radius := (isConvergentCoord_def v).mp hv
  let v₁ : ℂ := coeff 1 v.toPowerSeries
  have hv₁ : v₁ ≠ 0 := v.isUnit_coeff_one.ne_zero
  let w_ps : ℂ⟦X⟧ := v⁻¹.toPowerSeries
  have hw_rad : 0 < w_ps.radius := by
    rw [show w_ps = v⁻¹.toPowerSeries from rfl, FormalCoordinate.toPowerSeries_inv]
    exact radius_pos_substInvOfIsUnit v.constantCoeff_toPowerSeries v.isUnit_coeff_one hv_rad
  have hw0 : constantCoeff w_ps = 0 := v⁻¹.constantCoeff_toPowerSeries
  have hw1 : coeff 1 w_ps = v₁⁻¹ := by
    dsimp [w_ps, v₁]
    rw [FormalCoordinate.toPowerSeries_inv, coeff_one_substInvOfIsUnit]
    simp
  have extract_phi :
      ∀ {h' : FormalCoordinate ℂ} {ψ' : ℂ⟦X⟧},
        IsConvergentCoord h' → IsInvolution h' → IsOddSeries ψ' →
        X - h'.toPowerSeries = ψ'.subst v.toPowerSeries →
        ∃ φ : ℂ⟦X⟧, IsEvenSeries φ ∧ ψ' * φ = X ∧ coeff 0 φ = v₁ / 2 ∧
          ∀ k : ℕ, 1 ≤ k → coeff (2 * k) (φ ^ (2 * k + 1) * d⁄dX w_ps) = 0 := by
    intro h' ψ' hh'c hh' hψ' heq'
    have hh'c_rad : 0 < h'.toPowerSeries.radius := (isConvergentCoord_def h').mp hh'c
    obtain ⟨hh'1, _⟩ := (isInvolution_def h').mp hh'
    have hψ'_odd : ψ'.subst (-X : ℂ⟦X⟧) = -ψ' := (isOddSeries_def ψ').mp hψ'
    have hψ'1 : coeff 1 ψ' = 2 * v₁⁻¹ := by
      have h1 := congrArg (coeff 1) heq'
      rw [map_sub, coeff_X, ite_eq_left_iff.mpr (fun h0 ↦ (h0 rfl).elim), hh'1,
        sub_neg_eq_add, one_add_one_eq_two, coeff_one_subst v.constantCoeff_toPowerSeries,
        Algebra.algebraMap_self_apply] at h1
      dsimp [v₁]
      calc
        coeff 1 ψ' = (coeff 1 ψ' * coeff 1 v.toPowerSeries) * (coeff 1 v.toPowerSeries)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hv₁, mul_one]
        _ = 2 * (coeff 1 v.toPowerSeries)⁻¹ := by rw [← h1]
    have hψ'_rad : 0 < ψ'.radius := by
      have hsub_eq : ψ' = PowerSeries.subst w_ps (X - h'.toPowerSeries) := by
        calc
          ψ' = PowerSeries.subst (X : ℂ⟦X⟧) ψ' := (X_subst ψ').symm
          _ = PowerSeries.subst (v.toPowerSeries.subst w_ps) ψ' := by
                rw [← FormalCoordinate.toPowerSeries_mul, mul_inv_cancel,
                  FormalCoordinate.toPowerSeries_one]
          _ = PowerSeries.subst w_ps (ψ'.subst v.toPowerSeries) :=
                (subst_comp_subst_apply v.hasSubst v⁻¹.hasSubst ψ').symm
          _ = PowerSeries.subst w_ps (X - h'.toPowerSeries) :=
                congrArg (PowerSeries.subst w_ps) heq'.symm
      have hX_rad : 0 < (X : ℂ⟦X⟧).radius := by
        have hp : ((Polynomial.X : Polynomial ℂ) : ℂ⟦X⟧) = X := by simp
        rw [← hp, radius_coe]
        exact ENNReal.zero_lt_top
      have hneg_h' : (-h'.toPowerSeries).radius = h'.toPowerSeries.radius :=
        le_antisymm (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
          (radius_le_radius_of_norm_coeff_le fun n ↦ by simp)
      have hdiff_rad : 0 < (X - h'.toPowerSeries).radius := by
        rw [sub_eq_add_neg]
        exact (lt_min hX_rad (hneg_h' ▸ hh'c_rad)).trans_le (min_radius_le_radius_add _ _)
      rw [hsub_eq]
      exact radius_pos_subst hdiff_rad hw_rad hw0
    let v_fn : ℂ → ℂ := fun z ↦ v.toPowerSeries.evalAt z
    let w_fn : ℂ → ℂ := fun ζ ↦ w_ps.evalAt ζ
    let h'_fn : ℂ → ℂ := fun z ↦ h'.toPowerSeries.evalAt z
    let ψ'_fn : ℂ → ℂ := fun ζ ↦ ψ'.evalAt ζ
    have hv_an : AnalyticAt ℂ v_fn 0 := analyticAt_of_radius_pos hv_rad
    have hw_an : AnalyticAt ℂ w_fn 0 := analyticAt_of_radius_pos hw_rad
    have hψ'_an : AnalyticAt ℂ ψ'_fn 0 := analyticAt_of_radius_pos hψ'_rad
    have hv0 : v_fn 0 = 0 := by simp [v_fn, v.constantCoeff_toPowerSeries]
    have hw0_fn : w_fn 0 = 0 := by simp [w_fn, hw0]
    have hψ'0 : ψ'_fn 0 = 0 := by simp [ψ'_fn, hψ'.constantCoeff_eq_zero]
    have hv' : deriv v_fn 0 ≠ 0 := by
      have h1 := congrArg (coeff 1) (taylorSeries_evalAt_of_radius_pos hv_rad)
      rw [coeff_taylorSeries, Function.iterate_one] at h1
      dsimp [Function.swap] at h1
      rw [dslope_same] at h1
      change deriv v_fn 0 = v₁ at h1
      rw [h1]
      exact hv₁
    have hvw : ∀ᶠ ζ in 𝓝 (0 : ℂ), v_fn (w_fn ζ) = ζ := by
      simpa [v_fn, w_fn, w_ps, FormalCoordinate.toPowerSeries_inv] using
        (eventually_evalAt_substInvOfIsUnit v.constantCoeff_toPowerSeries
          v.isUnit_coeff_one hv_rad).1
    let g_fn : ℂ → ℂ := dslope ψ'_fn 0
    have hg_an : AnalyticAt ℂ g_fn 0 := hψ'_an.dslope 0
    have hg0 : g_fn 0 ≠ 0 := by
      have h1 := congrArg (coeff 1) (taylorSeries_evalAt_of_radius_pos hψ'_rad)
      rw [coeff_taylorSeries, Function.iterate_one] at h1
      dsimp [Function.swap] at h1
      rw [hψ'1] at h1
      change g_fn 0 = 2 * v₁⁻¹ at h1
      rw [h1]
      exact mul_ne_zero (by norm_num) (inv_ne_zero hv₁)
    let φ_fn : ℂ → ℂ := fun ζ ↦ (g_fn ζ)⁻¹
    have hφ_an : AnalyticAt ℂ φ_fn 0 := hg_an.inv hg0
    have hφ0 : φ_fn 0 ≠ 0 := inv_ne_zero hg0
    have hψφ_fn : ∀ᶠ ζ in 𝓝 (0 : ℂ), ψ'_fn ζ * φ_fn ζ = ζ := by
      filter_upwards [hg_an.continuousAt.eventually_ne hg0] with ζ hζ
      have hmul : ζ * g_fn ζ = ψ'_fn ζ := by
        by_cases h0 : ζ = 0
        · simp [h0, hψ'0]
        · simp [g_fn, dslope_of_ne ψ'_fn h0, slope_def_field, hψ'0, mul_div_cancel₀ _ h0]
      dsimp [φ_fn]
      rw [← hmul, mul_assoc, mul_inv_cancel₀ hζ, mul_one]
    let φ : ℂ⟦X⟧ := taylorSeries φ_fn 0
    have hX : taylorSeries (id : ℂ → ℂ) 0 = X := by
      have hid : (fun z : ℂ ↦ z - (0 : ℂ)) = id := funext sub_zero
      exact hid ▸ taylorSeries_sub_const (𝕜 := ℂ) (a := 0)
    have hψφ_ps : ψ' * φ = X := by
      have hψφ_fn' : (ψ'_fn * φ_fn) =ᶠ[𝓝 (0 : ℂ)] (id : ℂ → ℂ) := hψφ_fn
      have hts := taylorSeries_congr hψφ_fn'
      rw [taylorSeries_mul hψ'_an hφ_an, taylorSeries_evalAt_of_radius_pos hψ'_rad, hX] at hts
      exact hts
    have hφ_0 : coeff 0 φ = v₁ / 2 := by
      have h0 := congrArg (coeff 1) hψφ_ps
      rw [coeff_one_mul, hψ'.constantCoeff_eq_zero, mul_zero, add_zero,
        ← coeff_zero_eq_constantCoeff_apply, hψ'1, coeff_X,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at h0
      have h2 : (2 : ℂ) ≠ 0 := by norm_num
      calc
        coeff 0 φ = (v₁ / 2) * ((2 * v₁⁻¹) * coeff 0 φ) := by
          field_simp [hv₁, h2]
        _ = (v₁ / 2) * 1 := by rw [h0]
        _ = v₁ / 2 := mul_one _
    have hφ_even : IsEvenSeries φ := by
      have hnegX : HasSubst (-X : ℂ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
      have hsub_neg : (ψ' * φ).subst (-X : ℂ⟦X⟧) = (X : ℂ⟦X⟧).subst (-X : ℂ⟦X⟧) := by
        rw [hψφ_ps]
      rw [subst_mul hnegX, subst_X hnegX, hψ'_odd, neg_mul] at hsub_neg
      have hmul_zero : ψ' * (φ.subst (-X : ℂ⟦X⟧) - φ) = 0 := by
        rw [mul_sub, hψφ_ps]
        linear_combination -hsub_neg
      have hψ'_ne : ψ' ≠ 0 := fun hz ↦ by
        rw [hz, map_zero] at hψ'1
        exact mul_ne_zero (by norm_num) (inv_ne_zero hv₁) hψ'1.symm
      rw [isEvenSeries_def]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul_zero).resolve_left hψ'_ne)
    refine ⟨φ, hφ_even, hψφ_ps, hφ_0, fun k hk ↦ ?_⟩
    obtain ⟨R₀, hR₀, hB⟩ := (isInvolution_iff_circleIntegral_eq_zero hh'c hh'1).mp hh'
    obtain ⟨r₁, hr₁, hci⟩ :=
      prop_uni_contour_integral_eq hv_an hv0 hv' hw_an hw0_fn hvw hφ_an hφ0 hψφ_fn
    have hh'_an : AnalyticAt ℂ h'_fn 0 := analyticAt_of_radius_pos hh'c_rad
    have hsub_an : AnalyticAt ℂ (fun z : ℂ ↦ z - h'_fn z) 0 := analyticAt_id.sub hh'_an
    have hcomp_an : AnalyticAt ℂ (fun z : ℂ ↦ ψ'_fn (v_fn z)) 0 :=
      hψ'_an.comp_of_eq hv_an hv0
    have hev_sub : ∀ᶠ z in 𝓝 (0 : ℂ), z - h'_fn z = ψ'_fn (v_fn z) := by
      refine (hsub_an.taylorSeries_eq_taylorSeries_iff hcomp_an).mp ?_
      have hsub_ts : taylorSeries (fun z : ℂ ↦ z - h'_fn z) 0 = X - h'.toPowerSeries := by
        have : (fun z : ℂ ↦ z - h'_fn z) = id + (-h'_fn) := by
          ext z; simp [sub_eq_add_neg]
        rw [this, taylorSeries_add analyticAt_id hh'_an.neg]
        have hneg : taylorSeries (-h'_fn) 0 = -taylorSeries h'_fn 0 := by
          have h0 := taylorSeries_add hh'_an hh'_an.neg
          have hz : h'_fn + (-h'_fn) = fun _ : ℂ ↦ 0 := by ext z; simp
          rw [hz, taylorSeries_const, map_zero] at h0
          exact eq_neg_of_add_eq_zero_right h0.symm
        rw [hneg, hX, taylorSeries_evalAt_of_radius_pos hh'c_rad, sub_eq_add_neg]
      have hcomp_fun : (fun z : ℂ ↦ ψ'_fn (v_fn z)) = ψ'_fn ∘ v_fn := rfl
      rw [hsub_ts, hcomp_fun, taylorSeries_comp_zero hψ'_an hv_an hv0,
        taylorSeries_evalAt_of_radius_pos hψ'_rad, taylorSeries_evalAt_of_radius_pos hv_rad, heq']
    obtain ⟨r_eq, hr_eq, heq_ball⟩ := Metric.eventually_nhds_iff.mp hev_sub
    set r := min (min R₀ r₁) r_eq / 2
    have hr : 0 < r := half_pos (lt_min (lt_min hR₀ hr₁) hr_eq)
    have hr_R₀ : r ∈ Set.Ioo 0 R₀ :=
      ⟨hr, (half_lt_self (lt_min (lt_min hR₀ hr₁) hr_eq)).trans_le
        ((min_le_left _ _).trans (min_le_left _ _))⟩
    have hr_r₁ : r ∈ Set.Ioo 0 r₁ :=
      ⟨hr, (half_lt_self (lt_min (lt_min hR₀ hr₁) hr_eq)).trans_le
        ((min_le_left _ _).trans (min_le_right _ _))⟩
    have hr_req : r < r_eq :=
      (half_lt_self (lt_min (lt_min hR₀ hr₁) hr_eq)).trans_le (min_le_right _ _)
    have hint_zero : (∮ z in C(0, r), (1 : ℂ) / (ψ'_fn (v_fn z)) ^ (2 * k + 1)) = 0 := by
      have hcongr :
          (∮ z in C(0, r), (1 : ℂ) / (ψ'_fn (v_fn z)) ^ (2 * k + 1)) =
            ∮ z in C(0, r), (1 : ℂ) / (z - h'_fn z) ^ (2 * k + 1) := by
        refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
        rw [mem_sphere_zero_iff_norm] at hz
        have hzeq := heq_ball (by rw [dist_zero_right, hz]; exact hr_req)
        rw [hzeq]
      rw [hcongr]
      exact hB r hr_R₀ k hk
    rw [hci r hr_r₁ k hk] at hint_zero
    have hts_prod :
        taylorSeries (fun ζ ↦ φ_fn ζ ^ (2 * k + 1) * deriv w_fn ζ) 0 =
          φ ^ (2 * k + 1) * d⁄dX w_ps := by
      have hfun :
          (fun ζ : ℂ ↦ φ_fn ζ ^ (2 * k + 1) * deriv w_fn ζ) =
            (φ_fn ^ (2 * k + 1)) * deriv w_fn := rfl
      rw [hfun, taylorSeries_mul (hφ_an.pow (2 * k + 1)) hw_an.deriv,
        taylorSeries_pow hφ_an (2 * k + 1), ← hw_an.derivative_taylorSeries,
        taylorSeries_evalAt_of_radius_pos hw_rad]
    rw [hts_prod] at hint_zero
    have hpi : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    exact (mul_eq_zero.mp hint_zero).resolve_left hpi
  obtain ⟨φ, hφ_even, hψφ, hφ0, hcφ⟩ := extract_phi hhc hh hψ heq
  obtain ⟨φ_v, hφv_even, hψvφv, hφv0, hcφv⟩ :=
    extract_phi (isConvergent_coordInvolution hv) (coordInvolution_isInvolution v)
      (oddInversePart_isOdd v) (sub_coordInvolution_eq_oddInversePart_subst v)
  have hφ_eq : φ = φ_v :=
    prop_uni_recursive_uniqueness hv₁ hw1 hφ_even hφv_even hφ0 hφv0 hcφ hcφv
  have hψ_eq : ψ = oddInversePart v := by
    have hmul : ψ * φ_v = oddInversePart v * φ_v := by
      calc
        ψ * φ_v = ψ * φ := by rw [← hφ_eq]
        _ = X := hψφ
        _ = oddInversePart v * φ_v := hψvφv.symm
    have hφv_ne : φ_v ≠ 0 := fun hz ↦ by
      rw [hz, map_zero] at hφv0
      exact div_ne_zero hv₁ (by norm_num) hφv0.symm
    exact mul_right_cancel₀ hφv_ne hmul
  refine ⟨?_, hψ_eq⟩
  have hsub_eq : X - h.toPowerSeries = X - (coordInvolution v).toPowerSeries := by
    rw [heq, hψ_eq, sub_coordInvolution_eq_oddInversePart_subst v]
  have hps_eq : h.toPowerSeries = (coordInvolution v).toPowerSeries := by
    linear_combination -hsub_eq
  exact FormalCoordinate.ext hps_eq

end PropositionThreeOneViaContourRecursion

end Papers.arxiv_2608_24624
