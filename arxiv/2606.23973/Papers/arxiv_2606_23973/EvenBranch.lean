module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Holcombe, "A Regularised Wallis
   Hierarchy", arXiv:2606.23973, https://arxiv.org/abs/2606.23973. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2606_23973.ZetaTails

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2606_23973.LogGammaMoments

/-!
# Closed-Form Evaluation of the Even Regularised Wallis Branch

This module formalizes the closed-form evaluation of the even branch $P_{2a}$ ($a \ge 1$) of the
regularised Wallis hierarchy from S. R. Holcombe, *A Regularised Wallis Hierarchy*
(`arXiv:2606.23973`), under standard Lean axioms.

Starting from Euler's cotangent expansion for the generating series of even Riemann zeta values
$\sum_{r=1}^{\infty} \zeta(2r) x^{2r} = (1 - \pi x \cot(\pi x)) / 2$ on $0 < |x| < 1$, the even
zeta tail $T_{2a} = \sum_{r=1}^{\infty} (\zeta(2r) - 1) / (r + a)$ is converted into a convergent
unit-interval integral, recognized via the logarithmic derivative of $\sin(\pi x) / (1 - x^2)$,
and integrated by parts into the elementary moment $K_a = \int_0^1 x^{2a-1} \log(1 - x^2)\,dx$ and
the log-sine moment $I_a = \int_0^1 x^{2a-1} \log(\sin(\pi x))\,dx$. Evaluating
$K_a = -H_a / (2a)$ and expanding $I_a$ into a finite sum of odd zeta values $\zeta(2\ell + 1)$
yields the finite closed forms for $\log P_{2a}$ and $P_{2a}$.

## Main declarations

* `Papers.arxiv_2606_23973.hasSum_zeta_even_mul_pow`,
  `Papers.arxiv_2606_23973.tsum_zeta_even_mul_pow`,
  `Papers.arxiv_2606_23973.hasSum_zeta_even_sub_one_mul_pow`,
  `Papers.arxiv_2606_23973.tsum_zeta_even_sub_one_mul_pow`: cotangent generating series for
  $\sum_{r \ge 1} \zeta(2r) x^{2r}$ and $\sum_{r \ge 1} (\zeta(2r) - 1) x^{2r}$ on $0 < |x| < 1$.
* `Papers.arxiv_2606_23973.inv_add_eq_two_mul_integral_pow`,
  `Papers.arxiv_2606_23973.intervalIntegrable_even_branch_integrand`,
  `Papers.arxiv_2606_23973.zetaTail_two_mul_eq_integral`,
  `Papers.arxiv_2606_23973.hasDerivAt_log_sin_pi_div_one_sub_sq`,
  `Papers.arxiv_2606_23973.zetaTail_two_mul_eq_ibp`: integral representation of $T_{2a}$,
  logarithmic derivative identity, and integration-by-parts reduction on $(0, 1)$.
* `Papers.arxiv_2606_23973.logSineMoment`, `Papers.arxiv_2606_23973.logOneSubSqMoment`,
  `Papers.arxiv_2606_23973.zetaTail_two_mul_eq_moments`,
  `Papers.arxiv_2606_23973.logOneSubSqMoment_eq`,
  `Papers.arxiv_2606_23973.logSineMoment_eq`: moments $I_a$ and $K_a$ and their closed-form
  evaluations in terms of harmonic numbers $H_a$ and odd zeta values $\zeta(2\ell + 1)$.
* `Papers.arxiv_2606_23973.log_wallisProd_two_mul`,
  `Papers.arxiv_2606_23973.wallisProd_two_mul`,
  `Papers.arxiv_2606_23973.hasProd_wallis_even_branch`: finite closed-form evaluations of
  $\log P_{2a}$, $P_{2a}$, and the infinite product representation of the even branch.

## Source correspondence

* Section 3 (*Evaluation of the two branches*, lines 162–274 and 396–419 of
  `regularised_wallis_hierarchy.tex`):
  - Lines 168–175 (even-zeta cotangent generating series): `hasSum_zeta_even_mul_pow`,
    `tsum_zeta_even_mul_pow`, `hasSum_zeta_even_sub_one_mul_pow`,
    `tsum_zeta_even_sub_one_mul_pow`.
  - Lines 176–208 (integral representation of $T_{2a}$, logarithmic derivative, and integration by
    parts): `inv_add_eq_two_mul_integral_pow`, `intervalIntegrable_even_branch_integrand`,
    `zetaTail_two_mul_eq_integral`, `hasDerivAt_log_sin_pi_div_one_sub_sq`,
    `zetaTail_two_mul_eq_ibp`.
  - Lines 209–273 and 396–419 (moments $I_a$ and $K_a$ and closed form of $P_{2a}$):
    `logSineMoment`, `logSineMoment_def`, `logOneSubSqMoment`, `logOneSubSqMoment_def`,
    `zetaTail_two_mul_eq_moments`, `logOneSubSqMoment_eq`, `logSineMoment_eq`,
    `log_wallisProd_two_mul`, `wallisProd_two_mul`, `hasProd_wallis_even_branch`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_23973

/-! ### Part 1: Even-zeta generating series via the cotangent expansion -/

private lemma hasSum_one_div_nat_add_one_pow {s : ℕ} (hs : 2 ≤ s) :
    HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s) (riemannZeta (s : ℂ)).re := by
  let g : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ s
  have htail : HasSum (fun r : ℕ ↦ g (r + 1))
      ((riemannZeta (s : ℂ)).re - ∑ i ∈ Finset.range 1, g i) := by
    have h := (hasSum_inv_nat_pow_add_two hs).congr_fun fun r ↦ by dsimp [g]
    have h0 : ∑ i ∈ Finset.range 1, g i = 1 := by simp [g]
    rwa [h0]
  exact (hasSum_nat_add_iff' 1).mp htail

private lemma riemannZeta_re_le_two {s : ℕ} (hs : 2 ≤ s) :
    (riemannZeta (s : ℂ)).re ≤ 2 := by
  have hle := riemannZeta_re_sub_one_le hs
  have hpow : 1 / (2 : ℝ) ^ (s - 2) ≤ 1 :=
    div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  linarith

private lemma ofReal_mem_integerComplement {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    (x : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have hnx : (n : ℝ) = x := Complex.ofReal_injective (by simpa using hn)
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hx0 (by simpa using hnx.symm)
  have hge : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn0
  linarith [hnx ▸ hge]

private lemma hasSum_cot_partial_fractions_real {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ 2 / (((n : ℝ) + 1) ^ 2 - x ^ 2))
      ((1 - Real.pi * x * Real.cot (Real.pi * x)) / 2) := by
  have hz : (x : ℂ) ∈ Complex.integerComplement := ofReal_mem_integerComplement hx0 hx
  have hcot_sum : HasSum
      (fun n : ℕ ↦ (1 : ℂ) / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1)))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) - 1 / (x : ℂ)) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hre := Complex.reCLM.hasSum hcot_sum
  have hrhs_re : (Complex.reCLM
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (x : ℂ)) - 1 / (x : ℂ))) =
      Real.pi * Real.cot (Real.pi * x) - 1 / x := by
    have hcot_eq : Complex.cot ((Real.pi : ℂ) * (x : ℂ)) = (Real.cot (Real.pi * x) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.cot_eq_cos_div_sin, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_div, ← Real.cot_eq_cos_div_sin]
    rw [Complex.reCLM_apply, hcot_eq,
      show (Real.pi : ℂ) * (Real.cot (Real.pi * x) : ℂ) - 1 / (x : ℂ) =
        ((Real.pi * Real.cot (Real.pi * x) - 1 / x : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [hrhs_re] at hre
  have hmul := hre.mul_left (-x / 2)
  have hval : (-x / 2) * (Real.pi * Real.cot (Real.pi * x) - 1 / x) =
      (1 - Real.pi * x * Real.cot (Real.pi * x)) / 2 := by
    field_simp [hx0]
    ring
  rw [hval] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  set m : ℝ := (n : ℝ) + 1
  have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hxm : x - m ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hxp : x + m ≠ 0 := by linarith [(abs_lt.mp hx).1]
  have hdiff : m ^ 2 - x ^ 2 ≠ 0 := by
    rw [show m ^ 2 - x ^ 2 = -(x - m) * (x + m) by ring]
    exact mul_ne_zero (neg_ne_zero.mpr hxm) hxp
  have hterm_c : (1 : ℂ) / ((x : ℂ) - ((n : ℂ) + 1)) + 1 / ((x : ℂ) + ((n : ℂ) + 1)) =
      ((1 / (x - m) + 1 / (x + m) : ℝ) : ℂ) := by
    dsimp [m]
    push_cast
    rfl
  rw [Complex.reCLM_apply, hterm_c, Complex.ofReal_re]
  field_simp [hxm, hxp, hdiff]
  ring

/-- Generating series for even Riemann zeta values on $0 < |x| < 1$:
$\sum_{k=0}^{\infty} \mathrm{Re}(\zeta(2(k+1))) x^{2(k+1)} = (1 - \pi x \cot(\pi x)) / 2$. -/
theorem hasSum_zeta_even_mul_pow {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ (riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re * x ^ (2 * (k + 1)))
      ((1 - Real.pi * x * Real.cot (Real.pi * x)) / 2) := by
  let F : ℕ → ℕ → ℝ := fun k n ↦ x ^ (2 * (k + 1)) / ((n + 1 : ℕ) : ℝ) ^ (2 * (k + 1))
  have hx2 : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
  have hu : Summable (fun k : ℕ ↦ (x ^ 2) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (sq_nonneg x) hx2).comp_injective
      fun _ _ h ↦ Nat.add_right_cancel h
  have hF_nn : ∀ k n : ℕ, 0 ≤ F k n := fun k n ↦ by
    dsimp [F]
    rw [pow_mul]
    positivity
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ F k n)
      ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re * x ^ (2 * (k + 1))) := fun k ↦ by
    have hz := hasSum_one_div_nat_add_one_pow (s := 2 * (k + 1)) (by omega)
    have hm := hz.mul_right (x ^ (2 * (k + 1)))
    rw [show ((2 * (k + 1) : ℕ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) by push_cast; ring] at hm
    exact hm.congr_fun fun n ↦ by dsimp [F]; ring
  have hlhs_sum : Summable
      (fun k : ℕ ↦ (riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re * x ^ (2 * (k + 1))) := by
    refine (hu.mul_left 2).of_norm_bounded fun k ↦ ?_
    have hs : 2 ≤ 2 * (k + 1) := by omega
    have hcast : 2 * ((k + 1 : ℕ) : ℂ) = ((2 * (k + 1) : ℕ) : ℂ) := by push_cast; ring
    have hnn : 0 ≤ (riemannZeta ((2 * (k + 1) : ℕ) : ℂ)).re := by
      linarith [riemannZeta_re_sub_one_nonneg hs]
    rw [hcast, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, pow_mul,
      abs_of_nonneg (pow_nonneg (sq_nonneg x) _)]
    exact mul_le_mul_of_nonneg_right (riemannZeta_re_le_two hs) (pow_nonneg (sq_nonneg x) _)
  have hF_sum : Summable (Function.uncurry F) := by
    rw [summable_prod_of_nonneg (fun ⟨k, n⟩ ↦ hF_nn k n)]
    exact ⟨fun k ↦ (hrow k).summable, hlhs_sum.congr fun k ↦ (hrow k).tsum_eq.symm⟩
  have hcol_tsum : ∀ n : ℕ, ∑' k : ℕ, F k n = x ^ 2 / (((n : ℝ) + 1) ^ 2 - x ^ 2) := fun n ↦ by
    set m : ℝ := (n : ℝ) + 1
    have hm1 : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hm0 : 0 < m := zero_lt_one.trans_le hm1
    have hrat_lt : x ^ 2 / m ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [sq_nonneg x]
    have hg := (hasSum_geometric_of_lt_one (by positivity) hrat_lt).mul_left (x ^ 2 / m ^ 2)
    have hval : x ^ 2 / m ^ 2 * (1 - x ^ 2 / m ^ 2)⁻¹ = x ^ 2 / (m ^ 2 - x ^ 2) := by
      have hdiff0 : m ^ 2 - x ^ 2 ≠ 0 := by nlinarith
      have h1sub : 1 - x ^ 2 / m ^ 2 = (m ^ 2 - x ^ 2) / m ^ 2 := by field_simp [hm0.ne']
      rw [h1sub, inv_div]
      field_simp [hm0.ne', hdiff0]
    rw [hval] at hg
    exact (hg.congr_fun fun k ↦ by
      dsimp [F, m]
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, div_pow,
        show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_add, pow_mul, pow_mul]
      field_simp [hm0.ne']).tsum_eq
  have hcomm := Summable.tsum_comm (f := F) hF_sum
  simp_rw [(fun k ↦ (hrow k).tsum_eq), hcol_tsum] at hcomm
  rw [(hasSum_cot_partial_fractions_real hx0 hx).tsum_eq] at hcomm
  exact hcomm ▸ hlhs_sum.hasSum

/-- Infinite-sum evaluation of $\sum_{k=0}^{\infty} \mathrm{Re}(\zeta(2(k+1))) x^{2(k+1)}$ on
$0 < |x| < 1$. -/
theorem tsum_zeta_even_mul_pow {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    (∑' k : ℕ, (riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re * x ^ (2 * (k + 1))) =
      (1 - Real.pi * x * Real.cot (Real.pi * x)) / 2 :=
  (hasSum_zeta_even_mul_pow hx0 hx).tsum_eq

/-- Generating series for shifted even zeta values $\zeta(2(k+1)) - 1$ on $0 < |x| < 1$. -/
theorem hasSum_zeta_even_sub_one_mul_pow {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) * x ^ (2 * (k + 1)))
      ((1 - Real.pi * x * Real.cot (Real.pi * x)) / 2 - x ^ 2 / (1 - x ^ 2)) := by
  have hx2 : x ^ 2 < 1 := by nlinarith [abs_lt.mp hx]
  have hgeom : HasSum (fun k : ℕ ↦ x ^ (2 * (k + 1))) (x ^ 2 / (1 - x ^ 2)) := by
    have hg := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left (x ^ 2)
    rw [← div_eq_mul_inv] at hg
    exact hg.congr_fun fun k ↦ by
      rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]
  exact ((hasSum_zeta_even_mul_pow hx0 hx).sub hgeom).congr_fun fun _ ↦ by ring

/-- Infinite-sum evaluation of $\sum_{k=0}^{\infty} (\mathrm{Re}(\zeta(2(k+1))) - 1) x^{2(k+1)}$
on $0 < |x| < 1$. -/
theorem tsum_zeta_even_sub_one_mul_pow {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    (∑' k : ℕ, ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) * x ^ (2 * (k + 1))) =
      (1 - Real.pi * x * Real.cot (Real.pi * x)) / 2 - x ^ 2 / (1 - x ^ 2) :=
  (hasSum_zeta_even_sub_one_mul_pow hx0 hx).tsum_eq

/-! ### Part 2: Integral representation of $T_{2a}$ and integration by parts -/

/-- Unit-interval power-integral representation $1 / (r + a) = 2 \int_0^1 x^{2r + 2a - 1}\,dx$ for
$r + a \ge 1$. -/
theorem inv_add_eq_two_mul_integral_pow {r a : ℕ} (hra : 1 ≤ r + a) :
    1 / ((r + a : ℕ) : ℝ) = 2 * ∫ x in (0 : ℝ)..1, x ^ (2 * r + 2 * a - 1) := by
  rw [integral_pow]
  have hexp : 2 * r + 2 * a - 1 + 1 = 2 * (r + a) := by omega
  have hexpR : ((2 * r + 2 * a - 1 : ℕ) : ℝ) + 1 = 2 * ((r + a : ℕ) : ℝ) := by
    exact_mod_cast hexp
  have hpos : (0 : ℝ) < ((r + a : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [hexp, hexpR, one_pow, zero_pow (by omega), sub_zero]
  field_simp [hpos.ne']

private noncomputable def evenTailTermIntegrand (a k : ℕ) (x : ℝ) : ℝ :=
  ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) * x ^ (2 * (k + 1) + 2 * a - 1)

private lemma evenTailTermIntegrand_nonneg (a k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ evenTailTermIntegrand a k x := by
  unfold evenTailTermIntegrand
  have hs : 2 ≤ 2 * (k + 1) := by omega
  have hcast : 2 * ((k + 1 : ℕ) : ℂ) = ((2 * (k + 1) : ℕ) : ℂ) := by push_cast; ring
  rw [hcast]
  exact mul_nonneg (riemannZeta_re_sub_one_nonneg hs) (pow_nonneg hx _)

private lemma integral_evenTailTermIntegrand {a : ℕ} (k : ℕ) :
    ∫ x in (0 : ℝ)..1, evenTailTermIntegrand a k x =
      (1 / 2 : ℝ) * (((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) := by
  unfold evenTailTermIntegrand
  rw [intervalIntegral.integral_const_mul]
  have hpow := inv_add_eq_two_mul_integral_pow (r := k + 1) (a := a) (by omega)
  have hint : (∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1) + 2 * a - 1)) =
      (1 / 2 : ℝ) * (1 / ((k + 1 + a : ℕ) : ℝ)) := by linarith
  rw [hint]
  ring

private lemma summable_zetaTail_two_mul_term (a : ℕ) :
    Summable (fun k : ℕ ↦
      ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) := by
  refine (summable_zetaTail_term (2 * a)).congr fun k ↦ ?_
  rw [wallisCutoff_two_mul]
  have h1 : (2 : ℂ) * ((a + k + 1 : ℕ) : ℂ) - ((2 * a : ℕ) : ℂ) = 2 * ((k + 1 : ℕ) : ℂ) := by
    push_cast; ring
  have h2 : a + k + 1 = k + 1 + a := by omega
  rw [h1, h2]

private lemma integrable_tsum_evenTailTermIntegrand (a : ℕ) :
    Integrable (fun x : ℝ ↦ ∑' k : ℕ, evenTailTermIntegrand a k x)
      (volume.restrict (Ioc (0 : ℝ) 1)) ∧
    HasSum (fun k : ℕ ↦ ∫ x, evenTailTermIntegrand a k x ∂volume.restrict (Ioc (0 : ℝ) 1))
      (∫ x, (∑' k : ℕ, evenTailTermIntegrand a k x) ∂volume.restrict (Ioc (0 : ℝ) 1)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hcont : ∀ k : ℕ, Continuous (evenTailTermIntegrand a k) := fun k ↦ by
    unfold evenTailTermIntegrand; fun_prop
  have hF_int : ∀ k : ℕ, Integrable (evenTailTermIntegrand a k) μ := fun k ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((hcont k).intervalIntegrable 0 1)
  have hnorm_int : ∀ k : ℕ, ∫ x, ‖evenTailTermIntegrand a k x‖ ∂μ =
      (1 / 2 : ℝ) * (((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) :=
    fun k ↦ by
      have hae : (fun x : ℝ ↦ ‖evenTailTermIntegrand a k x‖) =ᵐ[μ] evenTailTermIntegrand a k :=
        (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
          Real.norm_of_nonneg (evenTailTermIntegrand_nonneg a k hx.1.le)
      rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le zero_le_one,
        integral_evenTailTermIntegrand]
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x, ‖evenTailTermIntegrand a k x‖ ∂μ) :=
    ((summable_zetaTail_two_mul_term a).mul_left (1 / 2 : ℝ)).congr fun k ↦ (hnorm_int k).symm
  have hhas := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  refine ⟨?_, hhas⟩
  have hl_eq : ∀ k : ℕ, ∫⁻ x, ‖evenTailTermIntegrand a k x‖ₑ ∂μ =
      ENNReal.ofReal (∫ x, ‖evenTailTermIntegrand a k x‖ ∂μ) := fun k ↦ by
    dsimp [eNorm]
    exact lintegral_coe_eq_integral _ (hF_int k).norm
  have hmeas_e : ∀ k : ℕ, AEMeasurable (fun x : ℝ ↦ ‖evenTailTermIntegrand a k x‖ₑ) μ :=
    fun k ↦ (hF_int k).1.eNorm
  have hlt_top : ∫⁻ x, (∑' k : ℕ, ‖evenTailTermIntegrand a k x‖ₑ) ∂μ < ⊤ := by
    rw [lintegral_tsum hmeas_e]
    simp_rw [hl_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
    exact ENNReal.ofReal_lt_top
  have hae_sum : ∀ᵐ x ∂μ, Summable (fun k : ℕ ↦ evenTailTermIntegrand a k x) := by
    refine (ae_lt_top' (AEMeasurable.tsum hmeas_e) hlt_top.ne).mono fun x hx ↦ ?_
    have hne : (∑' k : ℕ, (‖evenTailTermIntegrand a k x‖₊ : ENNReal)) ≠ ⊤ := by
      simpa only [eNorm_eq_nnNorm] using hx.ne
    exact Summable.of_norm (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne))
  have hae_lim : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, evenTailTermIntegrand a k x)
      atTop (𝓝 (∑' k : ℕ, evenTailTermIntegrand a k x)) :=
    hae_sum.mono fun _ hx ↦ hx.hasSum.tendsto_sum_nat
  have hasm : AEStronglyMeasurable (fun x : ℝ ↦ ∑' k : ℕ, evenTailTermIntegrand a k x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦ (hF_int k).1)
      hae_lim
  refine ⟨hasm, ?_⟩
  exact lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) hlt_top

private lemma tsum_evenTailTermIntegrand_eq {a : ℕ} (ha : 1 ≤ a) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (∑' k : ℕ, evenTailTermIntegrand a k x) =
      2 * (x ^ (2 * a - 1) * ((1 - Real.pi * x * Real.cot (Real.pi * x)) / 2 -
        x ^ 2 / (1 - x ^ 2))) * (1 / 2 : ℝ) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have hxabs : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2
  have hcongr : (∑' k : ℕ, evenTailTermIntegrand a k x) =
      x ^ (2 * a - 1) * ∑' k : ℕ,
        ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) * x ^ (2 * (k + 1)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    unfold evenTailTermIntegrand
    have hexp : 2 * (k + 1) + 2 * a - 1 = (2 * a - 1) + 2 * (k + 1) := by omega
    rw [hexp, pow_add]
    ring
  rw [hcongr, tsum_zeta_even_sub_one_mul_pow hx0 hxabs]
  ring

/-- Interval integrability of the even-branch cotangent integrand on $[0, 1]$ for $a \ge 1$. -/
theorem intervalIntegrable_even_branch_integrand {a : ℕ} (ha : 1 ≤ a) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a - 1) * ((1 - Real.pi * x * Real.cot (Real.pi * x)) / 2 -
        x ^ 2 / (1 - x ^ 2)))
      MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine (integrable_tsum_evenTailTermIntegrand a).1.congr ?_
  have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with x hx hx1
  have hxoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  rw [tsum_evenTailTermIntegrand_eq ha hxoo]
  ring

/-- Unit-interval integral representation of the even zeta tail $T_{2a}$ for $a \ge 1$. -/
theorem zetaTail_two_mul_eq_integral {a : ℕ} (ha : 1 ≤ a) :
    zetaTail (2 * a) =
      2 * ∫ x in (0 : ℝ)..1,
        x ^ (2 * a - 1) * ((1 - Real.pi * x * Real.cot (Real.pi * x)) / 2 -
          x ^ 2 / (1 - x ^ 2)) := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have hhas := (integrable_tsum_evenTailTermIntegrand a).2
  have hterm : ∀ k : ℕ, ∫ x, evenTailTermIntegrand a k x ∂μ =
      (1 / 2 : ℝ) * (((riemannZeta (2 * ((k + 1 : ℕ) : ℂ))).re - 1) / ((k + 1 + a : ℕ) : ℝ)) :=
    fun k ↦ by
      rw [← intervalIntegral.integral_of_le zero_le_one, integral_evenTailTermIntegrand]
  have hrhs : ∫ x, (∑' k : ℕ, evenTailTermIntegrand a k x) ∂μ =
      ∫ x in (0 : ℝ)..1,
        x ^ (2 * a - 1) * ((1 - Real.pi * x * Real.cot (Real.pi * x)) / 2 -
          x ^ 2 / (1 - x ^ 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with x hx hx1
    have hxoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
    rw [tsum_evenTailTermIntegrand_eq ha hxoo]
    ring
  rw [zetaTail_two_mul]
  have htsum := hhas.tsum_eq
  rw [tsum_congr hterm, tsum_mul_left, hrhs] at htsum
  linarith

/-- Logarithmic derivative of $\sin(\pi t) / (1 - t^2)$ on $(0, 1)$. -/
theorem hasDerivAt_log_sin_pi_div_one_sub_sq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.sin (Real.pi * t) / (1 - t ^ 2)))
      (Real.pi * Real.cot (Real.pi * x) + 2 * x / (1 - x ^ 2)) x := by
  rcases hx with ⟨hx0, hx1⟩
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hden_pos : 0 < 1 - x ^ 2 := by nlinarith
  have hdsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * x) * Real.pi) x := by
    simpa using ((hasDerivAt_id x).const_mul Real.pi).sin
  have hdden : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have hdquot : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / (1 - t ^ 2))
      ((Real.cos (Real.pi * x) * Real.pi * (1 - x ^ 2) -
        Real.sin (Real.pi * x) * -(2 * x)) / (1 - x ^ 2) ^ 2) x :=
    hdsin.div hdden hden_pos.ne'
  have hdlog := hdquot.log (div_pos hsin_pos hden_pos).ne'
  refine hdlog.congr_deriv ?_
  rw [Real.cot_eq_cos_div_sin]
  field_simp [hsin_pos.ne', hden_pos.ne']
  ring

private lemma ae_mem_Ioo_of_uIoc :
    ∀ᵐ x : ℝ ∂volume, x ∈ uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
  have hne1 : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [hne1] with x hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩

private lemma sin_pi_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * x) := by
  rcases hx with ⟨hx0, hx1⟩
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma log_sin_pi_div_one_sub_sq_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Real.log (Real.sin (Real.pi * x) / (1 - x ^ 2)) =
      Real.log (Real.sin (Real.pi * x)) - Real.log (1 - x ^ 2) := by
  have hsin : 0 < Real.sin (Real.pi * x) := sin_pi_pos_of_mem_Ioo hx
  have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  exact Real.log_div hsin.ne' hden.ne'

private lemma intervalIntegrable_log_sin_pi :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.sin (Real.pi * x))) volume 0 1 := by
  have hc := (intervalIntegrable_log_sin (a := 0) (b := Real.pi)).comp_mul_left (c := Real.pi)
  simpa [Function.comp_def, Real.pi_ne_zero] using hc

private lemma intervalIntegrable_log_one_sub_sq :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x ^ 2)) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 - x)) volume 0 1 := by
    have hc := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left 1
    simpa only [sub_zero, sub_self] using hc.symm
  have h2 : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + x)) volume 0 1 := by
    refine (ContinuousOn.log (by fun_prop) fun x hx ↦ ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at hx
    linarith [hx.1]
  refine (h1.add h2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  filter_upwards [ae_mem_Ioo_of_uIoc] with x hx_imp hx
  obtain ⟨hx0, hx1⟩ := hx_imp hx
  have hm : 0 < 1 - x := sub_pos.mpr hx1
  have hp : 0 < 1 + x := by linarith
  change Real.log (1 - x) + Real.log (1 + x) = Real.log (1 - x ^ 2)
  rw [← Real.log_mul hm.ne' hp.ne', show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]

private lemma intervalIntegrable_pow_mul_log_sin_div_one_sub_sq (p : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ p * Real.log (Real.sin (Real.pi * x) / (1 - x ^ 2))) volume 0 1 := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ p * Real.log (Real.sin (Real.pi * x)))
      volume 0 1 :=
    intervalIntegrable_log_sin_pi.continuousOn_mul (by fun_prop)
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ p * Real.log (1 - x ^ 2)) volume 0 1 :=
    intervalIntegrable_log_one_sub_sq.continuousOn_mul (by fun_prop)
  refine (h1.sub h2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
  filter_upwards [ae_mem_Ioo_of_uIoc] with x hx_imp hx
  change x ^ p * Real.log (Real.sin (Real.pi * x)) - x ^ p * Real.log (1 - x ^ 2) =
    x ^ p * Real.log (Real.sin (Real.pi * x) / (1 - x ^ 2))
  rw [log_sin_pi_div_one_sub_sq_eq (hx_imp hx)]
  ring

/-- Integration-by-parts evaluation of $T_{2a}$ ($a \ge 1$) in terms of
$\int_0^1 x^{2a-1} \log(\sin(\pi x) / (1 - x^2))\,dx$. -/
theorem zetaTail_two_mul_eq_ibp {a : ℕ} (ha : 1 ≤ a) :
    zetaTail (2 * a) =
      1 / (2 * (a : ℝ)) - Real.log (Real.pi / 2) +
        2 * (a : ℝ) * ∫ x in (0 : ℝ)..1,
          x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x) / (1 - x ^ 2)) := by
  let F : ℝ → ℝ := fun t ↦ t ^ (2 * a) * Real.log (Real.sin (Real.pi * t) / (1 - t ^ 2))
  let G : ℝ → ℝ := fun t ↦
    2 * (a : ℝ) * (t ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * t) / (1 - t ^ 2))) +
      t ^ (2 * a - 1) -
      2 * (t ^ (2 * a - 1) * ((1 - Real.pi * t * Real.cot (Real.pi * t)) / 2 -
        t ^ 2 / (1 - t ^ 2)))
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G x) x := fun x hx ↦ by
    have hd1 := hasDerivAt_pow (2 * a) x
    have hd2 := hasDerivAt_log_sin_pi_div_one_sub_sq hx
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [G]
    have hpow : x ^ (2 * a) = x * x ^ (2 * a - 1) := by
      rw [mul_comm x (x ^ (2 * a - 1)), ← pow_succ, show 2 * a - 1 + 1 = 2 * a by omega]
    rw [hpow]
    push_cast
    ring
  have hG1 : IntervalIntegrable
      (fun t : ℝ ↦
        2 * (a : ℝ) * (t ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * t) / (1 - t ^ 2))))
      volume 0 1 :=
    (intervalIntegrable_pow_mul_log_sin_div_one_sub_sq (2 * a - 1)).const_mul (2 * (a : ℝ))
  have hG2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * a - 1)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hG3 : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (t ^ (2 * a - 1) * ((1 - Real.pi * t * Real.cot (Real.pi * t)) / 2 -
        t ^ 2 / (1 - t ^ 2)))) volume 0 1 :=
    (intervalIntegrable_even_branch_integrand ha).const_mul 2
  have ha0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog1 : Tendsto (fun t : ℝ ↦ Real.log t * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hp1 : Tendsto (fun t : ℝ ↦ t ^ (2 * a - 1)) (𝓝[>] 0) (𝓝 0) := by
      have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
        (((continuous_pow (2 * a - 1)).continuousAt (x := 0)).tendsto)
      simpa [zero_pow (by omega : 2 * a - 1 ≠ 0)] using ht
    have hpart1 : Tendsto (fun t : ℝ ↦ t ^ (2 * a - 1) * (Real.log t * t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hp1.mul hlog1
    let H0 : ℝ → ℝ :=
      fun t ↦ t ^ (2 * a) * Real.log (Real.pi * Real.sinc (Real.pi * t) / (1 - t ^ 2))
    have hcont0 : ContinuousAt H0 0 := by
      unfold H0
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log ?_ ?_)
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      · simp [Real.pi_ne_zero]
    have hpart2 : Tendsto H0 (𝓝[>] 0) (𝓝 0) := by
      simpa [H0, zero_pow (by omega : 2 * a ≠ 0)] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) hcont0.tendsto
    have hsum0 := hpart1.add hpart2
    rw [add_zero] at hsum0
    refine hsum0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hpit_ne : Real.pi * t ≠ 0 := by positivity
    have hsinc_pos : 0 < Real.sinc (Real.pi * t) :=
      Real.sinc_pos (by rw [abs_of_pos (by positivity)]; nlinarith [Real.pi_pos])
    have hden_pos : 0 < 1 - t ^ 2 := by nlinarith
    have hsin_eq : Real.sin (Real.pi * t) / (1 - t ^ 2) =
        t * (Real.pi * Real.sinc (Real.pi * t) / (1 - t ^ 2)) := by
      rw [Real.sinc_of_ne_zero hpit_ne]
      field_simp [hpit_ne, hden_pos.ne']
    dsimp [F, H0]
    rw [hsin_eq, Real.log_mul ht0.ne' (by positivity),
      show t ^ (2 * a) = t ^ (2 * a - 1) * t by
        rw [← pow_succ, show 2 * a - 1 + 1 = 2 * a by omega]]
    ring
  have hb1 : Tendsto F (𝓝[<] 1) (𝓝 (Real.log (Real.pi / 2))) := by
    let H1 : ℝ → ℝ := fun t ↦
      t ^ (2 * a) * Real.log (Real.pi * Real.sinc (Real.pi * (1 - t)) / (1 + t))
    have hcont1 : ContinuousAt H1 1 := by
      unfold H1
      refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log ?_ ?_)
      · exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      · simp [Real.pi_ne_zero]
    have hlim1 : Tendsto H1 (𝓝[<] 1) (𝓝 (Real.log (Real.pi / 2))) := by
      simpa [H1, show (1 : ℝ) + 1 = 2 by norm_num] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1 : ℝ)) hcont1.tendsto
    refine hlim1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hpi1mt : Real.pi * (1 - t) ≠ 0 := by positivity
    have h1pt : 1 + t ≠ 0 := by positivity
    have hsin_eq : Real.sin (Real.pi * t) / (1 - t ^ 2) =
        Real.pi * Real.sinc (Real.pi * (1 - t)) / (1 + t) := by
      rw [Real.sinc_of_ne_zero hpi1mt,
        show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub,
        show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
      field_simp [Real.pi_ne_zero, h1mt.ne', h1pt]
    dsimp [F, H1]
    rw [hsin_eq]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    ((hG1.add hG2).sub hG3) ha0 hb1
  rw [sub_zero, intervalIntegral.integral_sub (hG1.add hG2) hG3,
    intervalIntegral.integral_add hG1 hG2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow] at hftc
  have hexp : 2 * a - 1 + 1 = 2 * a := by omega
  have hexpR : ((2 * a - 1 : ℕ) : ℝ) + 1 = 2 * (a : ℝ) := by exact_mod_cast hexp
  rw [hexp, hexpR, one_pow, zero_pow (by omega : 2 * a ≠ 0), sub_zero] at hftc
  rw [zetaTail_two_mul_eq_integral ha]
  linarith

/-! ### Part 3: Moments $I_a$ and $K_a$ and closed form of $P_{2a}$ -/

/-- Log-sine moment $I_a = \int_0^1 x^{2a-1} \log(\sin(\pi x))\,dx$. -/
noncomputable def logSineMoment (a : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x))

/-- Definitional unfolding of `logSineMoment`. -/
lemma logSineMoment_def (a : ℕ) :
    logSineMoment a = ∫ x in (0 : ℝ)..1, x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x)) := by
  rfl

/-- Elementary log-quadratic moment $K_a = \int_0^1 x^{2a-1} \log(1 - x^2)\,dx$. -/
noncomputable def logOneSubSqMoment (a : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (2 * a - 1) * Real.log (1 - x ^ 2)

/-- Definitional unfolding of `logOneSubSqMoment`. -/
lemma logOneSubSqMoment_def (a : ℕ) :
    logOneSubSqMoment a = ∫ x in (0 : ℝ)..1, x ^ (2 * a - 1) * Real.log (1 - x ^ 2) := by
  rfl

/-- Decomposition of the even zeta tail $T_{2a}$ ($a \ge 1$) into $I_a$ and $K_a$. -/
theorem zetaTail_two_mul_eq_moments {a : ℕ} (ha : 1 ≤ a) :
    zetaTail (2 * a) =
      1 / (2 * (a : ℝ)) - Real.log (Real.pi / 2) +
        2 * (a : ℝ) * logSineMoment a - 2 * (a : ℝ) * logOneSubSqMoment a := by
  rw [zetaTail_two_mul_eq_ibp ha, logSineMoment_def, logOneSubSqMoment_def]
  have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x)))
      volume 0 1 :=
    intervalIntegrable_log_sin_pi.continuousOn_mul (by fun_prop)
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * a - 1) * Real.log (1 - x ^ 2))
      volume 0 1 :=
    intervalIntegrable_log_one_sub_sq.continuousOn_mul (by fun_prop)
  have hsplit : (∫ x in (0 : ℝ)..1,
        x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x) / (1 - x ^ 2))) =
      (∫ x in (0 : ℝ)..1, x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x))) -
        ∫ x in (0 : ℝ)..1, x ^ (2 * a - 1) * Real.log (1 - x ^ 2) := by
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr_ae (ae_mem_Ioo_of_uIoc.mono fun x hx_imp hx ↦ ?_)
    change x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x) / (1 - x ^ 2)) =
      x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x)) -
        x ^ (2 * a - 1) * Real.log (1 - x ^ 2)
    rw [log_sin_pi_div_one_sub_sq_eq (hx_imp hx)]
    ring
  rw [hsplit]
  ring

private lemma pow_two_mul_sub_one_eq_geom (a : ℕ) (x : ℝ) :
    x ^ (2 * a) - 1 = -(1 - x ^ 2) * ∑ j ∈ Finset.range a, x ^ (2 * j) := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      x ^ (2 * (a + 1)) - 1 = (x ^ (2 * a) - 1) + (x ^ (2 * a + 2) - x ^ (2 * a)) := by
        rw [show 2 * (a + 1) = 2 * a + 2 by omega]; ring
      _ = -(1 - x ^ 2) * ∑ j ∈ Finset.range (a + 1), x ^ (2 * j) := by
        rw [ih, pow_add, Finset.sum_range_succ]; ring

/-- Closed-form evaluation $K_a = -H_a / (2a)$ for $a \ge 1$. -/
theorem logOneSubSqMoment_eq {a : ℕ} (ha : 1 ≤ a) :
    logOneSubSqMoment a = -(harmonic a : ℝ) / (2 * (a : ℝ)) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun x ↦ ((x ^ (2 * a) - 1) / (2 * (a : ℝ))) * Real.log (1 - x ^ 2)
  let G : ℝ → ℝ := fun x ↦
    x ^ (2 * a - 1) * Real.log (1 - x ^ 2) +
      (1 / (a : ℝ)) * ∑ j ∈ Finset.range a, x ^ (2 * j + 1)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (G x) x := fun x ⟨hx0, hx1⟩ ↦ by
    have hden_pos : 0 < 1 - x ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun t : ℝ ↦ (t ^ (2 * a) - 1) / (2 * (a : ℝ))) (x ^ (2 * a - 1)) x := by
      refine (((hasDerivAt_pow (2 * a) x).sub_const 1).div_const (2 * (a : ℝ))).congr_deriv ?_
      push_cast
      field_simp [haR]
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t ^ 2)) (-(2 * x) / (1 - x ^ 2)) x := by
      have hdd : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-(2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_sub 1
      exact hdd.log hden_pos.ne'
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp [G]
    rw [pow_two_mul_sub_one_eq_geom a x]
    have hsum_mul : (∑ j ∈ Finset.range a, x ^ (2 * j)) * x =
        ∑ j ∈ Finset.range a, x ^ (2 * j + 1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ (pow_succ x (2 * j)).symm
    field_simp [haR, hden_pos.ne']
    linarith [hsum_mul]
  have hG1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * a - 1) * Real.log (1 - x ^ 2))
      volume 0 1 :=
    intervalIntegrable_log_one_sub_sq.continuousOn_mul (by fun_prop)
  have hG2 : IntervalIntegrable
      (fun x : ℝ ↦ (1 / (a : ℝ)) * ∑ j ∈ Finset.range a, x ^ (2 * j + 1)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have ha0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hcont0 : ContinuousAt F 0 := by
      unfold F
      exact ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) (by norm_num))
    simpa [F] using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) hcont0.tendsto
  have hb1 : Tendsto F (𝓝[<] 1) (𝓝 0) := by
    have hlog_lim : Tendsto (fun u : ℝ ↦ u * Real.log u) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    have hu_lim : Tendsto (fun x : ℝ ↦ 1 - x ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1 : ℝ))
          (((by fun_prop : Continuous fun x : ℝ ↦ 1 - x ^ 2).continuousAt (x := 1)).tendsto)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x ⟨hx0, hx1⟩
        exact mem_Ioi.mpr (by nlinarith)
    let P : ℝ → ℝ := fun x ↦ -(∑ j ∈ Finset.range a, x ^ (2 * j)) / (2 * (a : ℝ))
    have hP : Tendsto P (𝓝[<] 1) (𝓝 (P 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1 : ℝ))
        (((by fun_prop : Continuous P).continuousAt (x := 1)).tendsto)
    have hm := hP.mul (hlog_lim.comp hu_lim)
    rw [mul_zero] at hm
    refine hm.congr' (Eventually.of_forall fun x ↦ ?_)
    dsimp [F, P, Function.comp_def]
    rw [pow_two_mul_sub_one_eq_geom]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    (hG1.add hG2) ha0 hb1
  have hsum_fn : (∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range a, x ^ (2 * j + 1)) =
      ∑ j ∈ Finset.range a, ∫ x in (0 : ℝ)..1, x ^ (2 * j + 1) :=
    intervalIntegral.integral_finsetSum fun j _ ↦
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ (2 * j + 1)).intervalIntegrable 0 1
  rw [sub_zero, intervalIntegral.integral_add hG1 hG2, ← logOneSubSqMoment_def,
    intervalIntegral.integral_const_mul, hsum_fn] at hftc
  have hsum_int : ∑ j ∈ Finset.range a, (∫ x in (0 : ℝ)..1, x ^ (2 * j + 1)) =
      (harmonic a : ℝ) / 2 := by
    rw [harmonic, Rat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_pow, one_pow, zero_pow (by omega), sub_zero]
    push_cast
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj]
    ring
  rw [hsum_int] at hftc
  have hlin : (1 / (a : ℝ)) * ((harmonic a : ℝ) / 2) = (harmonic a : ℝ) / (2 * (a : ℝ)) := by
    field_simp [haR]
  rw [neg_div]
  linarith

private lemma poisson_log_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (x : ℝ) :
    HasSum (fun k : ℕ ↦ r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x))
      (-(1 / 2 : ℝ) * Real.log (1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2)) := by
  let e : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
  let z : ℂ := (r : ℂ) * e
  have hz : ‖z‖ < 1 := by
    dsimp [z, e]
    rw [norm_mul, Complex.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr1
  have hc := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_neg_log' hz)
  have hquad_pos : 0 < 1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2 := by
    have hc_le : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
    have hsq : 0 < (1 - r) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr1)
    nlinarith
  have hnorm_sq : ‖(1 : ℂ) - z‖ ^ 2 = 1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2 := by
    dsimp [z, e]
    rw [Complex.exp_ofReal_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, add_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
      Complex.add_im, zero_add]
    have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    nlinarith
  have hnorm_eq : ‖(1 : ℂ) - z‖ = Real.sqrt (1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hrhs : Complex.reCLM (-Complex.log (1 - z)) =
      -(1 / 2 : ℝ) * Real.log (1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2) := by
    rw [Complex.reCLM_apply, Complex.neg_re, Complex.log_re, hnorm_eq,
      Real.log_sqrt hquad_pos.le]
    ring
  rw [hrhs] at hc
  refine hc.congr_fun fun k ↦ ?_
  have hpow : z ^ (k + 1) =
      (r ^ (k + 1) : ℝ) * Complex.exp (((2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x : ℝ) : ℂ) *
        Complex.I) := by
    dsimp [z, e]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [Complex.reCLM_apply, show ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; ring,
    hpow, Complex.exp_ofReal_mul_I]
  simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero]
  ring

private lemma integral_poisson_log_eq_sum {a : ℕ} (ha : 1 ≤ a) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..1,
        x ^ (2 * a - 1) * Real.log (1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2)) =
      -∑ l ∈ Finset.Icc 1 (a - 1),
        (-1 : ℝ) ^ (l + 1) *
          ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) /
          (2 * Real.pi) ^ (2 * l) *
          ∑' k : ℕ, r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (2 * l + 1) := by
  let F : ℕ → ℝ → ℝ := fun k x ↦
    x ^ (2 * a - 1) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
      Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x))
  have hbound_sum : Summable (fun k : ℕ ↦ r ^ (k + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective fun _ _ h ↦ Nat.add_right_cancel h
  have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := 1) (μ := volume)
    (F := F)
    (f := fun x ↦ x ^ (2 * a - 1) *
      (-(1 / 2 : ℝ) * Real.log (1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2)))
    (bound := fun k _ ↦ r ^ (k + 1))
    (fun k ↦ (by fun_prop : Continuous (F k)).aestronglyMeasurable)
    (fun k ↦ ae_of_all _ fun x hx ↦ by
      rw [uIoc_of_le zero_le_one] at hx
      dsimp [F]
      rw [abs_mul, abs_mul, abs_div,
        abs_of_nonneg (pow_nonneg hx.1.le _), abs_of_nonneg (pow_nonneg hr0 _),
        abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
      have hx1 : x ^ (2 * a - 1) ≤ 1 := pow_le_one₀ hx.1.le hx.2
      have hdiv : r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤ r ^ (k + 1) :=
        div_le_self (pow_nonneg hr0 _) (by exact_mod_cast Nat.succ_pos k)
      have hcos : |Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)| ≤ 1 := Real.abs_cos_le_one _
      calc
        x ^ (2 * a - 1) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) *
            |Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)|)
          ≤ 1 * (r ^ (k + 1) * 1) :=
            mul_le_mul hx1 (mul_le_mul hdiv hcos (abs_nonneg _) (pow_nonneg hr0 _))
              (by positivity) zero_le_one
        _ = r ^ (k + 1) := by ring)
    (ae_of_all _ fun _ _ ↦ hbound_sum)
    intervalIntegrable_const
    (ae_of_all _ fun x _ ↦ (poisson_log_series hr0 hr1 x).mul_left (x ^ (2 * a - 1)))
  have hrhs_int : (∫ x in (0 : ℝ)..1,
        x ^ (2 * a - 1) *
          (-(1 / 2 : ℝ) * Real.log (1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2))) =
      -(1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1,
        x ^ (2 * a - 1) * Real.log (1 - 2 * r * Real.cos (2 * Real.pi * x) + r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hrhs_int] at hdct
  let term : ℕ → ℕ → ℝ := fun l k ↦
    ((-1 : ℝ) ^ (l + 1) *
      ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) /
      (2 * Real.pi) ^ (2 * l)) * (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (2 * l + 1))
  have hterm_sum : ∀ l : ℕ, Summable (fun k : ℕ ↦ r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (2 * l + 1)) :=
    fun l ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ div_le_self (pow_nonneg hr0 _)
        (one_le_pow₀ (by exact_mod_cast Nat.succ_pos k))) hbound_sum
  have hfin_sum : HasSum (fun k : ℕ ↦ ∑ l ∈ Finset.Icc 1 (a - 1), term l k)
      (∑ l ∈ Finset.Icc 1 (a - 1),
        (-1 : ℝ) ^ (l + 1) *
          ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) /
          (2 * Real.pi) ^ (2 * l) *
          ∑' k : ℕ, r ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (2 * l + 1)) :=
    hasSum_sum fun l _ ↦ (hterm_sum l).hasSum.mul_left _
  have hFk_eq : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, F k x = ∑ l ∈ Finset.Icc 1 (a - 1), term l k :=
    fun k ↦ by
      have hpull : ∫ x in (0 : ℝ)..1, F k x =
          (r ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) *
            ∫ x in (0 : ℝ)..1, x ^ (2 * a - 1) *
              Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [F]; ring
      rw [hpull, integral_pow_mul_cos_two_pi_mul (2 * a - 1) (by omega : 1 ≤ k + 1),
        show (2 * a - 1) / 2 = a - 1 by omega, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Icc] at hl
      have hsub : 2 * a - 1 - 2 * l + 1 = 2 * a - 2 * l := by omega
      have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2pi0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      dsimp [term]
      rw [hsub, mul_pow, pow_succ ((k + 1 : ℕ) : ℝ) (2 * l)]
      field_simp [hk0, h2pi0]
  have heq := hdct.unique (hfin_sum.congr_fun hFk_eq)
  linarith

/-- Closed-form evaluation of the log-sine moment $I_a$ ($a \ge 1$) in terms of $\log 2$ and odd
Riemann zeta values $\zeta(2\ell + 1)$. -/
theorem logSineMoment_eq {a : ℕ} (ha : 1 ≤ a) :
    logSineMoment a =
      -Real.log 2 / (2 * (a : ℝ)) -
        ∑ l ∈ Finset.Icc 1 (a - 1),
          (-1 : ℝ) ^ (l + 1) *
            ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
            ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l)) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m + 2 : ℕ) : ℝ)
  have hr_ge : ∀ m : ℕ, (1 / 2 : ℝ) ≤ r m := fun m ↦ by
    dsimp [r]
    have hle : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by exact_mod_cast (by omega : 2 ≤ m + 2))
    linarith
  have hr_lt : ∀ m : ℕ, r m < 1 := fun m ↦ by
    dsimp [r]
    have hpos : (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) := by positivity
    linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact hc.congr fun m ↦ by dsimp [Function.comp_def]; push_cast; ring
    simpa [r] using tendsto_const_nhds.sub hinv
  let G : ℕ → ℝ → ℝ := fun m x ↦
    (1 / 2 : ℝ) * (x ^ (2 * a - 1) *
      Real.log (1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2))
  have hG_cont : ∀ m : ℕ, Continuous (G m) := fun m ↦ by
    have hq : ∀ x : ℝ, 1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2 ≠ 0 := fun x ↦ by
      have hc_le : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
      have hrm0 : 0 ≤ r m := by linarith [hr_ge m]
      have hsq : 0 < (1 - r m) ^ 2 := sq_pos_of_pos (sub_pos.mpr (hr_lt m))
      exact (by nlinarith : 0 < 1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2).ne'
    dsimp [G]
    exact continuous_const.mul ((continuous_pow _).mul (Continuous.log (by fun_prop) hq))
  let g : ℝ → ℝ := fun x ↦ x ^ (2 * a - 1) * (Real.log 2 + Real.log (Real.sin (Real.pi * x)))
  let bound : ℝ → ℝ := fun x ↦ |Real.log (Real.sin (Real.pi * x))| + Real.log 4
  have hbound_int : IntervalIntegrable bound volume 0 1 :=
    intervalIntegrable_log_sin_pi.norm.add intervalIntegrable_const
  have hlhs_lim : Tendsto (fun m : ℕ ↦ ∫ x in (0 : ℝ)..1, G m x) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun m ↦ (hG_cont m).aestronglyMeasurable)
      (Eventually.of_forall fun m ↦ ?_) hbound_int ?_
    · filter_upwards [ae_mem_Ioo_of_uIoc] with x hx_imp hx
      have hxoo := hx_imp hx
      have hsin_pos : 0 < Real.sin (Real.pi * x) := sin_pi_pos_of_mem_Ioo hxoo
      have hrm_ge := hr_ge m
      have hrm_lt := hr_lt m
      have hquad_eq : 1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2 =
          (1 - r m) ^ 2 + 4 * r m * Real.sin (Real.pi * x) ^ 2 := by
        rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul_eq_one_sub]
        ring
      have hlow : Real.sin (Real.pi * x) ^ 2 ≤
          1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2 := by
        rw [hquad_eq]
        nlinarith [sq_nonneg (1 - r m), sq_nonneg (Real.sin (Real.pi * x))]
      have hhigh : 1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2 ≤ 4 := by
        rw [hquad_eq]
        have hs1 : Real.sin (Real.pi * x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        nlinarith
      have hlog_low : 2 * Real.log (Real.sin (Real.pi * x)) ≤
          Real.log (1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2) := by
        have hl := Real.log_le_log (sq_pos_of_pos hsin_pos) hlow
        rwa [Real.log_pow, Nat.cast_ofNat] at hl
      have hlog_high : Real.log (1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2) ≤
          Real.log 4 :=
        Real.log_le_log (lt_of_lt_of_le (sq_pos_of_pos hsin_pos) hlow) hhigh
      have habs_log : |Real.log (1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2)| ≤
          2 * |Real.log (Real.sin (Real.pi * x))| + 2 * Real.log 4 := by
        rw [abs_le]
        have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        constructor <;> linarith [neg_abs_le (Real.log (Real.sin (Real.pi * x))),
          le_abs_self (Real.log (Real.sin (Real.pi * x)))]
      have hxpow : x ^ (2 * a - 1) ≤ 1 := pow_le_one₀ hxoo.1.le hxoo.2.le
      dsimp [G, bound]
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
        abs_of_nonneg (pow_nonneg hxoo.1.le _)]
      nlinarith [abs_nonneg (Real.log (1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2))]
    · filter_upwards [ae_mem_Ioo_of_uIoc] with x hx_imp hx
      have hsin_pos : 0 < Real.sin (Real.pi * x) := sin_pi_pos_of_mem_Ioo (hx_imp hx)
      have hquad_lim : Tendsto
          (fun m : ℕ ↦ 1 - 2 * r m * Real.cos (2 * Real.pi * x) + r m ^ 2) atTop
          (𝓝 ((2 * Real.sin (Real.pi * x)) ^ 2)) := by
        have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((hr_lim.mul_const 2).mul_const (Real.cos (2 * Real.pi * x)))).add (hr_lim.pow 2)
        have hval : 1 - 1 * 2 * Real.cos (2 * Real.pi * x) + 1 ^ 2 =
            (2 * Real.sin (Real.pi * x)) ^ 2 := by
          rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul_eq_one_sub]
          ring
        rw [hval] at hlim
        exact hlim.congr fun m ↦ by ring
      have hlog_lim := (hquad_lim.log (by positivity)).const_mul (1 / 2 : ℝ)
      have hmul_lim := tendsto_const_nhds (x := x ^ (2 * a - 1)).mul hlog_lim
      have hg_eq : x ^ (2 * a - 1) * ((1 / 2 : ℝ) * Real.log ((2 * Real.sin (Real.pi * x)) ^ 2)) =
          g x := by
        dsimp [g]
        rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul two_ne_zero hsin_pos.ne']
        ring
      rw [hg_eq] at hmul_lim
      exact hmul_lim.congr fun m ↦ by dsimp [G]; ring
  have hg_int : ∫ x in (0 : ℝ)..1, g x =
      Real.log 2 / (2 * (a : ℝ)) + logSineMoment a := by
    have h1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * a - 1) * Real.log 2) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x)))
        volume 0 1 :=
      intervalIntegrable_log_sin_pi.continuousOn_mul (by fun_prop)
    rw [show g = fun x : ℝ ↦
          x ^ (2 * a - 1) * Real.log 2 + x ^ (2 * a - 1) * Real.log (Real.sin (Real.pi * x)) by
        funext x; dsimp [g]; ring,
      intervalIntegral.integral_add h1 h2, ← logSineMoment_def,
      intervalIntegral.integral_mul_const, integral_pow]
    have hexp : 2 * a - 1 + 1 = 2 * a := by omega
    have hexpR : ((2 * a - 1 : ℕ) : ℝ) + 1 = 2 * (a : ℝ) := by exact_mod_cast hexp
    rw [hexp, hexpR, one_pow, zero_pow (by omega : 2 * a ≠ 0), sub_zero]
    field_simp [haR]
  rw [hg_int] at hlhs_lim
  have hrhs_lim : Tendsto (fun m : ℕ ↦ ∫ x in (0 : ℝ)..1, G m x) atTop
      (𝓝 (-∑ l ∈ Finset.Icc 1 (a - 1),
        (-1 : ℝ) ^ (l + 1) *
          ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
          ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l)))) := by
    have hterm_lim : ∀ l ∈ Finset.Icc 1 (a - 1),
        Tendsto (fun m : ℕ ↦ ∑' k : ℕ, r m ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ^ (2 * l + 1)) atTop
          (𝓝 ((riemannZeta (2 * (l : ℂ) + 1)).re)) := fun l hl ↦ by
      rw [Finset.mem_Icc] at hl
      have hs : 2 ≤ 2 * l + 1 := by omega
      have hzeta := hasSum_one_div_nat_add_one_pow hs
      rw [show ((2 * l + 1 : ℕ) : ℂ) = 2 * (l : ℂ) + 1 by push_cast; ring] at hzeta
      rw [← hzeta.tsum_eq]
      refine tendsto_tsum_of_dominated_convergence hzeta.summable (fun k ↦ ?_)
        (Eventually.of_forall fun m k ↦ ?_)
      · simpa [one_pow] using (hr_lim.pow (k + 1)).div_const (((k + 1 : ℕ) : ℝ) ^ (2 * l + 1))
      · have hr0 : 0 ≤ r m := by linarith [hr_ge m]
        have hr1 : r m ≤ 1 := (hr_lt m).le
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hr0 _),
          abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_right (pow_le_one₀ hr0 hr1) (by positivity)
    have hsum_lim := (tendsto_finsetSum (Finset.Icc 1 (a - 1)) fun l hl ↦
      (hterm_lim l hl).const_mul
        ((-1 : ℝ) ^ (l + 1) *
          ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) /
          (2 * Real.pi) ^ (2 * l))).neg
    have hrhs_eq : (-∑ l ∈ Finset.Icc 1 (a - 1),
          ((-1 : ℝ) ^ (l + 1) *
            ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) /
            (2 * Real.pi) ^ (2 * l)) * (riemannZeta (2 * (l : ℂ) + 1)).re) =
        -∑ l ∈ Finset.Icc 1 (a - 1),
          (-1 : ℝ) ^ (l + 1) *
            ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
            ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l)) := by
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrhs_eq] at hsum_lim
    refine hsum_lim.congr fun m ↦ ?_
    have hr0 : 0 ≤ r m := by linarith [hr_ge m]
    have heq := integral_poisson_log_eq_sum ha hr0 (hr_lt m)
    dsimp [G]
    rw [intervalIntegral.integral_const_mul]
    linarith
  have heq := tendsto_nhds_unique hlhs_lim hrhs_lim
  rw [neg_div]
  linarith

/-- Closed-form evaluation of $\log P_{2a}$ for $a \ge 1$. -/
theorem log_wallisProd_two_mul {a : ℕ} (ha : 1 ≤ a) :
    Real.log (wallisProd (2 * a)) =
      Real.log Real.pi - (harmonic a : ℝ) - 1 / (2 * (a : ℝ)) +
        2 * (a : ℝ) * ∑ l ∈ Finset.Icc 1 (a - 1),
          (-1 : ℝ) ^ (l + 1) *
            ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
            ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l)) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [log_wallisProd_eq_neg_zetaTail, zetaTail_two_mul_eq_moments ha, logSineMoment_eq ha,
    logOneSubSqMoment_eq ha, Real.log_div Real.pi_ne_zero two_ne_zero]
  have h1 : 2 * (a : ℝ) * (-Real.log 2 / (2 * (a : ℝ))) = -Real.log 2 := by
    field_simp [haR]
  have h2 : 2 * (a : ℝ) * (-(harmonic a : ℝ) / (2 * (a : ℝ))) = -(harmonic a : ℝ) := by
    field_simp [haR]
  linarith

/-- Closed-form evaluation of the even regularised Wallis product $P_{2a}$ for $a \ge 1$. -/
theorem wallisProd_two_mul {a : ℕ} (ha : 1 ≤ a) :
    wallisProd (2 * a) =
      Real.pi * Real.exp
        (-(harmonic a : ℝ) - 1 / (2 * (a : ℝ)) +
          2 * (a : ℝ) * ∑ l ∈ Finset.Icc 1 (a - 1),
            (-1 : ℝ) ^ (l + 1) *
              ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
              ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l))) := by
  have hlog := log_wallisProd_two_mul ha
  rw [← Real.exp_log (wallisProd_pos (2 * a)), hlog,
    show Real.log Real.pi - (harmonic a : ℝ) - 1 / (2 * (a : ℝ)) +
        2 * (a : ℝ) * ∑ l ∈ Finset.Icc 1 (a - 1),
          (-1 : ℝ) ^ (l + 1) *
            ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
            ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l)) =
      Real.log Real.pi +
        (-(harmonic a : ℝ) - 1 / (2 * (a : ℝ)) +
          2 * (a : ℝ) * ∑ l ∈ Finset.Icc 1 (a - 1),
            (-1 : ℝ) ^ (l + 1) *
              ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
              ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l))) by ring,
    Real.exp_add, Real.exp_log Real.pi_pos]

/-- Explicit `HasProd` closed-form identity for the even branch $m = 2a$ ($a \ge 1$) of the
regularised Wallis hierarchy. -/
theorem hasProd_wallis_even_branch {a : ℕ} (ha : 1 ≤ a) :
    HasProd
      (fun k : ℕ ↦
        Real.exp (∑ j ∈ Finset.Icc 1 a, (((k + 2 : ℕ) : ℝ) ^ (2 * a - 2 * j)) / (j : ℝ)) *
          (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ^ ((k + 2) ^ (2 * a)))
      (Real.pi * Real.exp
        (-(harmonic a : ℝ) - 1 / (2 * (a : ℝ)) +
          2 * (a : ℝ) * ∑ l ∈ Finset.Icc 1 (a - 1),
            (-1 : ℝ) ^ (l + 1) *
              ((Nat.factorial (2 * a - 1) : ℝ) / (Nat.factorial (2 * a - 2 * l) : ℝ)) *
              ((riemannZeta (2 * (l : ℂ) + 1)).re / (2 * Real.pi) ^ (2 * l)))) := by
  have hp := hasProd_wallisFactor (2 * a)
  rw [wallisProd_two_mul ha] at hp
  refine hp.congr_fun fun k ↦ ?_
  rw [wallisFactor_def, wallisCutoff_two_mul]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hexp : ((2 * a : ℕ) : ℤ) - 2 * (j : ℤ) = ((2 * a - 2 * j : ℕ) : ℤ) := by omega
  rw [hexp, zpow_natCast]

end Papers.arxiv_2606_23973
