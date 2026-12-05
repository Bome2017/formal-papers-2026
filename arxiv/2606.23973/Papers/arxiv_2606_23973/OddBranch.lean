module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Holcombe, "A Regularised Wallis
   Hierarchy", arXiv:2606.23973, https://arxiv.org/abs/2606.23973. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2606_23973.LogGammaMoments
public import Papers.arxiv_2606_23973.ZetaTails
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evaluation of the Odd Branch of the Regularised Wallis Hierarchy

This module formalizes the odd-branch evaluation ($m = 2a + 1$, $a \ge 0$) of the regularised
Wallis hierarchy from S. R. Holcombe, *A Regularised Wallis Hierarchy* (`arXiv:2606.23973`), under
standard Lean axioms.

Replacing the reciprocal denominator $(r + a + 1)^{-1}$ in the odd-branch zeta tail
$T_{2a+1} = \sum_{r=1}^{\infty} \frac{\zeta(2r+1) - 1}{r + a + 1}$ by the unit-interval moment
$2 \int_0^1 x^{2r + 2a + 1}\,dx$ and interchanging summation and integration via Fubini–Tonelli
expresses $\log P_{2a+1}$ as the convergent integral
$$\log P_{2a+1} = \int_0^1 x^{2a+1}
  \left[\psi(1 + x) + \psi(1 - x) + 2\gamma + \frac{2x^2}{1 - x^2}\right] dx.$$
Applying the digamma recurrence $\psi(2 - x) = \psi(1 - x) + (1 - x)^{-1}$ cancels the simple pole
at $x = 1$ inside the bracket, decomposing the integral into finite binomial combinations of the
digamma moments $M_k = \int_0^1 x^k [\psi(1 + x) + \gamma]\,dx$ together with harmonic numbers and
$\log 2$.

## Main declarations

* `Papers.arxiv_2606_23973.inv_add_succ_eq_two_mul_integral_pow`: unit-interval power-moment
  identity $\frac{1}{r + a + 1} = 2 \int_0^1 x^{2r + 2a + 1}\,dx$.
* `Papers.arxiv_2606_23973.digamma_pole_cancellation`: algebraic cancellation of the endpoint pole
  at $x = 1$ between $\psi(1 - x)$ and $2x^2 / (1 - x^2)$ on $[0, 1)$.
* `Papers.arxiv_2606_23973.intervalIntegrable_odd_branch_integrand`: interval integrability of the
  odd-branch digamma integrand on $[0, 1]$.
* `Papers.arxiv_2606_23973.log_wallisProd_two_mul_add_one_eq_integral`: integral representation of
  $\log P_{2a+1}$ over $[0, 1]$.
* `Papers.arxiv_2606_23973.log_wallisProd_two_mul_add_one`: closed finite binomial evaluation of
  $\log P_{2a+1}$ in terms of the digamma moments $M_k$, harmonic numbers $H_{2a+1}$ and $H_a$, and
  $\log 2$.
* `Papers.arxiv_2606_23973.wallisProd_two_mul_add_one`,
  `Papers.arxiv_2606_23973.hasProd_wallis_odd_branch`: exponential closed form and `HasProd`
  infinite-product evaluation of the regularised Wallis hierarchy for odd weights $m = 2a + 1$.

## Source correspondence

* Section 3 (*Evaluation of the two branches*, lines 275–345 and 420–459 of
  `regularised_wallis_hierarchy.tex`):
  - Line 301 (unit-interval power moment): `inv_add_succ_eq_two_mul_integral_pow`.
  - Lines 305 and 315–318 (endpoint pole cancellation, integrability, and integral formula for
    $\log P_{2a+1}$): `digamma_pole_cancellation`, `intervalIntegrable_odd_branch_integrand`,
    `log_wallisProd_two_mul_add_one_eq_integral`.
  - Lines 325–341 (finite binomial evaluation of $\log P_{2a+1}$):
    `log_wallisProd_two_mul_add_one`.
  - Lines 420–459 (odd-branch infinite product hierarchy for $P_{2a+1}$):
    `wallisProd_two_mul_add_one`, `hasProd_wallis_odd_branch`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2606_23973

/-! ### Part 1: Moment identity, pole cancellation, and integral representation -/

/-- Unit-interval power-moment identity
$\frac{1}{r + a + 1} = 2 \int_0^1 x^{2r + 2a + 1}\,dx$. -/
theorem inv_add_succ_eq_two_mul_integral_pow (r a : ℕ) :
    1 / ((r + a + 1 : ℕ) : ℝ) = 2 * ∫ x in (0 : ℝ)..1, x ^ (2 * r + 2 * a + 1) := by
  rw [integral_pow]
  simp only [one_pow, zero_pow (by omega : 2 * r + 2 * a + 1 + 1 ≠ 0), sub_zero]
  have hden : ((2 * r + 2 * a + 1 : ℕ) : ℝ) + 1 = 2 * ((r + a + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  have hne : ((r + a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hden]
  field_simp [hne]

/-- Endpoint pole cancellation on $[0, 1)$: shifting $\psi(1 - x)$ to $\psi(2 - x) - (1 - x)^{-1}$
cancels the simple pole of $2x^2 / (1 - x^2)$ at $x = 1$, leaving a smooth rational remainder
$-(1 + 2x) / (1 + x)$. -/
theorem digamma_pole_cancellation {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant +
        2 * x ^ 2 / (1 - x ^ 2) =
      (Real.digamma (1 + x) + Real.eulerMascheroniConstant) +
        (Real.digamma (2 - x) + Real.eulerMascheroniConstant) - (1 + 2 * x) / (1 + x) := by
  rcases hx with ⟨hx0, hx1⟩
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hrec := Real.digamma_apply_add_one (x := 1 - x) fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show 1 - x + 1 = 2 - x by ring] at hrec
  have hpsi : Real.digamma (1 - x) = Real.digamma (2 - x) - 1 / (1 - x) := by linarith
  have hdiff : 1 - x ^ 2 ≠ 0 := by
    rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring]
    exact mul_ne_zero h1mx.ne' h1px.ne'
  rw [hpsi]
  field_simp [h1mx.ne', h1px.ne', hdiff]
  ring

private lemma continuousOn_digamma_Ioi : ContinuousOn Real.digamma (Ioi 0) := by
  simpa [funext Real.polygamma_zero] using (Real.contDiffOn_polygamma_Ioi 0).continuousOn

private lemma continuousOn_digamma_one_add :
    ContinuousOn (fun x : ℝ ↦ Real.digamma (1 + x) + Real.eulerMascheroniConstant)
      (uIcc (0 : ℝ) 1) := by
  refine (continuousOn_digamma_Ioi.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn
    fun x hx ↦ ?_).add continuousOn_const
  rw [uIcc_of_le zero_le_one] at hx
  exact mem_Ioi.mpr (by linarith [hx.1])

private lemma continuousOn_digamma_two_sub :
    ContinuousOn (fun x : ℝ ↦ Real.digamma (2 - x) + Real.eulerMascheroniConstant)
      (uIcc (0 : ℝ) 1) := by
  refine (continuousOn_digamma_Ioi.comp (by fun_prop : Continuous fun x : ℝ ↦ 2 - x).continuousOn
    fun x hx ↦ ?_).add continuousOn_const
  rw [uIcc_of_le zero_le_one] at hx
  exact mem_Ioi.mpr (by linarith [hx.2])

private lemma continuousOn_rat_term :
    ContinuousOn (fun x : ℝ ↦ (1 + 2 * x) / (1 + x)) (uIcc (0 : ℝ) 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  linarith [hx.1]

private noncomputable def oddBranchRegIntegrand (a : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * a + 1) *
    ((Real.digamma (1 + x) + Real.eulerMascheroniConstant) +
      (Real.digamma (2 - x) + Real.eulerMascheroniConstant) - (1 + 2 * x) / (1 + x))

private lemma continuousOn_oddBranchRegIntegrand (a : ℕ) :
    ContinuousOn (oddBranchRegIntegrand a) (uIcc (0 : ℝ) 1) :=
  (continuous_pow (2 * a + 1)).continuousOn.mul
    ((continuousOn_digamma_one_add.add continuousOn_digamma_two_sub).sub continuousOn_rat_term)

private lemma odd_branch_integrand_ae_eq (a : ℕ) :
    ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      x ^ (2 * a + 1) *
          (Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant +
            2 * x ^ 2 / (1 - x ^ 2)) =
        oddBranchRegIntegrand a x := by
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx1 hx
  rw [uIoc_of_le zero_le_one] at hx
  have hx_ico : x ∈ Ico (0 : ℝ) 1 :=
    ⟨hx.1.le, lt_of_le_of_ne hx.2 (mem_compl_singleton_iff.mp hx1)⟩
  simp only [oddBranchRegIntegrand, digamma_pole_cancellation hx_ico]

/-- Interval integrability of the odd-branch digamma integrand
$x^{2a+1}[\psi(1 + x) + \psi(1 - x) + 2\gamma + 2x^2 / (1 - x^2)]$ on $[0, 1]$. -/
theorem intervalIntegrable_odd_branch_integrand (a : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦
        x ^ (2 * a + 1) *
          (Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant +
            2 * x ^ 2 / (1 - x ^ 2)))
      MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hreg : IntegrableOn (oddBranchRegIntegrand a) (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (continuousOn_oddBranchRegIntegrand a).intervalIntegrable
  refine hreg.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [odd_branch_integrand_ae_eq a] with x hx hmem
  rw [uIoc_of_le zero_le_one] at hx
  exact (hx hmem).symm

private lemma summable_odd_zetaTail (a : ℕ) :
    Summable (fun k : ℕ ↦
      ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) / ((k + 1 + a + 1 : ℕ) : ℝ)) := by
  refine (summable_zetaTail_term (2 * a + 1)).congr fun k ↦ ?_
  rw [wallisCutoff_two_mul_add_one]
  have h1 : (2 : ℂ) * ((a + 1 + k + 1 : ℕ) : ℂ) - ((2 * a + 1 : ℕ) : ℂ) =
      2 * ((k + 1 : ℕ) : ℂ) + 1 := by
    push_cast
    ring
  have h2 : a + 1 + k + 1 = k + 1 + a + 1 := by omega
  rw [h1, h2]

/-- Integral representation of the odd-branch logarithmic Wallis product:
$\log P_{2a+1} = \int_0^1 x^{2a+1}[\psi(1 + x) + \psi(1 - x) + 2\gamma + 2x^2/(1 - x^2)]\,dx$. -/
theorem log_wallisProd_two_mul_add_one_eq_integral (a : ℕ) :
    Real.log (wallisProd (2 * a + 1)) =
      ∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 1) *
          (Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant +
            2 * x ^ 2 / (1 - x ^ 2)) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let F : ℕ → ℝ → ℝ := fun k x ↦
    2 * x ^ (2 * (k + 1) + 2 * a + 1) * ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1)
  have hzeta_nn : ∀ k : ℕ, 0 ≤ (riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1 := fun k ↦ by
    have hcast : 2 * ((k + 1 : ℕ) : ℂ) + 1 = ((2 * (k + 1) + 1 : ℕ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact riemannZeta_re_sub_one_nonneg (by omega)
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ by
    have hii : IntervalIntegrable (F k) volume 0 1 :=
      (by fun_prop : Continuous (F k)).intervalIntegrable 0 1
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii).mono_set
      Ioo_subset_Ioc_self
  have hF_eval : ∀ k : ℕ, ∫ x, F k x ∂μ =
      ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) / ((k + 1 + a + 1 : ℕ) : ℝ) :=
    fun k ↦ by
      have hii : ∫ x, F k x ∂μ = ∫ x in (0 : ℝ)..1, F k x := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      rw [hii]
      have hconst : (∫ x in (0 : ℝ)..1, F k x) =
          ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) *
            (2 * ∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1) + 2 * a + 1)) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [F]; ring
      rw [hconst, ← inv_add_succ_eq_two_mul_integral_pow (k + 1) a]
      ring
  have hF_norm_eval : ∀ k : ℕ, ∫ x, ‖F k x‖ ∂μ =
      ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) / ((k + 1 + a + 1 : ℕ) : ℝ) :=
    fun k ↦ by
      rw [← hF_eval k]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hnn : 0 ≤ F k x := by
        dsimp [F]
        exact mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hx.1.le _)) (hzeta_nn k)
      exact Real.norm_of_nonneg hnn
  have hF_sum : Summable (fun k : ℕ ↦ ∫ x, ‖F k x‖ ∂μ) :=
    (summable_odd_zetaTail a).congr fun k ↦ (hF_norm_eval k).symm
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  simp_rw [hF_eval] at hswap
  have hpt : ∫ x, (∑' k : ℕ, F k x) ∂μ =
      -∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 1) *
          (Real.digamma (1 + x) + Real.digamma (1 - x) + 2 * Real.eulerMascheroniConstant +
            2 * x ^ 2 / (1 - x ^ 2)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have habs : |x| < 1 := abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
    have hfac : (∑' k : ℕ, F k x) =
        (2 * x ^ (2 * a + 1)) *
          ∑' k : ℕ, ((riemannZeta (2 * ((k + 1 : ℕ) : ℂ) + 1)).re - 1) * x ^ (2 * (k + 1)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp [F]
      rw [show 2 * (k + 1) + 2 * a + 1 = (2 * a + 1) + 2 * (k + 1) by omega, pow_add]
      ring
    rw [hfac, tsum_zeta_odd_sub_one_mul_pow habs]
    ring
  rw [log_wallisProd_two_mul_add_one_eq_tsum a, hswap, hpt, neg_neg]

/-! ### Part 2: Finite binomial evaluation of $\log P_{2a+1}$ and $P_{2a+1}$ -/

private lemma integral_shifted_digamma (a : ℕ) :
    ∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 1) * (Real.digamma (2 - x) + Real.eulerMascheroniConstant) =
      (∑ k ∈ Finset.range (2 * a + 1),
          (-1 : ℝ) ^ k * (Nat.choose (2 * a + 1) k : ℝ) * digammaMoment k) -
        digammaMoment (2 * a + 1) := by
  let g : ℝ → ℝ := fun u ↦
    (1 - u) ^ (2 * a + 1) * (Real.digamma (1 + u) + Real.eulerMascheroniConstant)
  have hsub : (∫ x in (0 : ℝ)..1,
        x ^ (2 * a + 1) * (Real.digamma (2 - x) + Real.eulerMascheroniConstant)) =
      ∫ u in (0 : ℝ)..1, g u := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) g 1
    simp only [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [g]
    rw [show 1 - (1 - x) = x by ring, show 1 + (1 - x) = 2 - x by ring]
  rw [hsub]
  have hbin : ∀ u : ℝ, g u =
      ∑ k ∈ Finset.range (2 * a + 1 + 1),
        (-1 : ℝ) ^ k * (Nat.choose (2 * a + 1) k : ℝ) *
          (u ^ k * (Real.digamma (1 + u) + Real.eulerMascheroniConstant)) := fun u ↦ by
    dsimp [g]
    rw [show (1 : ℝ) - u = -u + 1 by ring, add_pow (-u) 1 (2 * a + 1), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul u, mul_pow]
    ring
  simp_rw [hbin]
  have hint_k : ∀ k ∈ Finset.range (2 * a + 1 + 1),
      IntervalIntegrable
        (fun u : ℝ ↦ (-1 : ℝ) ^ k * (Nat.choose (2 * a + 1) k : ℝ) *
          (u ^ k * (Real.digamma (1 + u) + Real.eulerMascheroniConstant)))
        volume 0 1 := fun k _ ↦
    (continuousOn_const.mul ((continuous_pow k).continuousOn.mul continuousOn_digamma_one_add)
      |>.intervalIntegrable)
  rw [intervalIntegral.integral_finsetSum hint_k]
  have hterm : ∀ k : ℕ,
      (∫ u in (0 : ℝ)..1,
        (-1 : ℝ) ^ k * (Nat.choose (2 * a + 1) k : ℝ) *
          (u ^ k * (Real.digamma (1 + u) + Real.eulerMascheroniConstant))) =
        (-1 : ℝ) ^ k * (Nat.choose (2 * a + 1) k : ℝ) * digammaMoment k := fun k ↦ by
    rw [intervalIntegral.integral_const_mul, ← digammaMoment_def]
  simp_rw [hterm]
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
    Odd.neg_one_pow ⟨a, rfl⟩]
  ring

private lemma one_add_mul_alternating_geom (N : ℕ) (x : ℝ) :
    (1 + x) * (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * x ^ j) = 1 - (-x) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ (-x) N]
    rw [neg_eq_neg_one_mul x, mul_pow]
    ring

private lemma rat_integrand_decomp (a : ℕ) {x : ℝ} (hx : 1 + x ≠ 0) :
    x ^ (2 * a + 1) * ((1 + 2 * x) / (1 + x)) =
      x ^ (2 * a + 1) - (∑ j ∈ Finset.range (2 * a + 2), (-1 : ℝ) ^ j * x ^ j) +
        1 / (1 + x) := by
  have hgeom := one_add_mul_alternating_geom (2 * a + 2) x
  have heven : (-x) ^ (2 * a + 2) = x ^ (2 * a + 2) := by
    rw [show 2 * a + 2 = 2 * (a + 1) by omega, pow_mul, neg_sq, ← pow_mul]
  rw [heven] at hgeom
  rw [← mul_div_assoc, div_eq_iff hx]
  calc
    x ^ (2 * a + 1) * (1 + 2 * x)
      = x ^ (2 * a + 1) * (1 + x) - (1 - x ^ (2 * a + 2)) + 1 := by ring
    _ = x ^ (2 * a + 1) * (1 + x) -
          (1 + x) * (∑ j ∈ Finset.range (2 * a + 2), (-1 : ℝ) ^ j * x ^ j) + 1 := by
        rw [hgeom]
    _ = (x ^ (2 * a + 1) - (∑ j ∈ Finset.range (2 * a + 2), (-1 : ℝ) ^ j * x ^ j) +
          1 / (1 + x)) * (1 + x) := by
        field_simp [hx]

private lemma integral_one_div_one_add :
    ∫ x in (0 : ℝ)..1, (1 : ℝ) / (1 + x) = Real.log 2 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 : ℝ) / (1 + x)) (uIcc (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ Real.log (1 + x))
    (fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      have hpos : 0 < 1 + x := by linarith [hx.1]
      simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hpos.ne')
    hcont.intervalIntegrable]
  norm_num

private lemma alternating_harmonic_sum_even (a : ℕ) :
    ∑ j ∈ Finset.range (2 * a + 2), (-1 : ℝ) ^ j / ((j : ℝ) + 1) =
      (harmonic (2 * a + 1) : ℝ) - (harmonic a : ℝ) + 1 / (2 * (a : ℝ) + 2) -
        1 / ((a : ℝ) + 1) := by
  have hmain : ∀ m : ℕ,
      ∑ j ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ j / ((j : ℝ) + 1) =
        (harmonic (2 * m + 2) : ℝ) - (harmonic (m + 1) : ℝ) := fun m ↦ by
    induction m with
    | zero =>
      simp [Finset.sum_range_succ, harmonic_succ, harmonic_zero]
      ring
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show (2 * m + 2) + 2 = (2 * m + 3) + 1 by omega,
        harmonic_succ (2 * m + 3), harmonic_succ (2 * m + 2), harmonic_succ (m + 1)]
      have heven : (-1 : ℝ) ^ (2 * m + 2) = 1 := Even.neg_one_pow ⟨m + 1, by omega⟩
      have hodd : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := Odd.neg_one_pow ⟨m + 1, by omega⟩
      rw [heven, hodd]
      have hd1 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hd2 : (2 : ℝ) * (m : ℝ) + 2 + 1 ≠ 0 := by positivity
      push_cast
      rw [show (2 : ℝ) * (m : ℝ) + 3 + 1 = 2 * ((m : ℝ) + 2) by ring,
        show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
      field_simp [hd1, hd2]
      ring
  rw [hmain a, show 2 * a + 2 = (2 * a + 1) + 1 by omega,
    harmonic_succ (2 * a + 1), harmonic_succ a]
  push_cast
  ring

private lemma integral_rat_term (a : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * a + 1) * ((1 + 2 * x) / (1 + x)) =
      -(harmonic (2 * a + 1) : ℝ) + (harmonic a : ℝ) + Real.log 2 + 1 / ((a : ℝ) + 1) := by
  have hcongr : (∫ x in (0 : ℝ)..1, x ^ (2 * a + 1) * ((1 + 2 * x) / (1 + x))) =
      ∫ x in (0 : ℝ)..1,
        (x ^ (2 * a + 1) - (∑ j ∈ Finset.range (2 * a + 2), (-1 : ℝ) ^ j * x ^ j) +
          1 / (1 + x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact rat_integrand_decomp a (by linarith [hx.1])
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * a + 1)) volume 0 1 :=
    (continuous_pow (2 * a + 1)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ ∑ j ∈ Finset.range (2 * a + 2), (-1 : ℝ) ^ j * x ^ j) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ (1 : ℝ) / (1 + x)) volume 0 1 := by
    refine (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at hx
    linarith [hx.1]
  rw [hcongr, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, integral_pow, integral_one_div_one_add,
    intervalIntegral.integral_finsetSum
      fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable 0 1]
  have hsum_pow : (∑ j ∈ Finset.range (2 * a + 2), ∫ x in (0 : ℝ)..1, (-1 : ℝ) ^ j * x ^ j) =
      ∑ j ∈ Finset.range (2 * a + 2), (-1 : ℝ) ^ j / ((j : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp [div_eq_mul_inv]
  rw [hsum_pow, alternating_harmonic_sum_even a]
  simp only [one_pow, zero_pow (by omega : 2 * a + 1 + 1 ≠ 0), sub_zero]
  push_cast
  ring

/-- Closed finite binomial evaluation of the logarithm of the odd-branch Wallis product:
$$\log P_{2a+1} = \sum_{k=0}^{2a} (-1)^k \binom{2a+1}{k} M_k + H_{2a+1} - H_a - \log 2
  - \frac{1}{a+1}.$$ -/
theorem log_wallisProd_two_mul_add_one (a : ℕ) :
    Real.log (wallisProd (2 * a + 1)) =
      (∑ k ∈ Finset.range (2 * a + 1),
          (-1 : ℝ) ^ k * (Nat.choose (2 * a + 1) k : ℝ) * digammaMoment k) +
        (harmonic (2 * a + 1) : ℝ) - (harmonic a : ℝ) - Real.log 2 - 1 / ((a : ℝ) + 1) := by
  rw [log_wallisProd_two_mul_add_one_eq_integral a,
    intervalIntegral.integral_congr_ae (odd_branch_integrand_ae_eq a)]
  have hi1 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 1) * (Real.digamma (1 + x) + Real.eulerMascheroniConstant))
      volume 0 1 :=
    ((continuous_pow (2 * a + 1)).continuousOn.mul continuousOn_digamma_one_add).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 1) * (Real.digamma (2 - x) + Real.eulerMascheroniConstant))
      volume 0 1 :=
    ((continuous_pow (2 * a + 1)).continuousOn.mul continuousOn_digamma_two_sub).intervalIntegrable
  have hi3 : IntervalIntegrable
      (fun x : ℝ ↦ x ^ (2 * a + 1) * ((1 + 2 * x) / (1 + x))) volume 0 1 :=
    ((continuous_pow (2 * a + 1)).continuousOn.mul continuousOn_rat_term).intervalIntegrable
  have hexpand : (∫ x in (0 : ℝ)..1, oddBranchRegIntegrand a x) =
      (∫ x in (0 : ℝ)..1,
          x ^ (2 * a + 1) * (Real.digamma (1 + x) + Real.eulerMascheroniConstant)) +
        (∫ x in (0 : ℝ)..1,
          x ^ (2 * a + 1) * (Real.digamma (2 - x) + Real.eulerMascheroniConstant)) -
        (∫ x in (0 : ℝ)..1, x ^ (2 * a + 1) * ((1 + 2 * x) / (1 + x))) := by
    rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_sub (hi1.add hi2) hi3]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [oddBranchRegIntegrand]; ring
  rw [hexpand, ← digammaMoment_def (2 * a + 1), integral_shifted_digamma a, integral_rat_term a]
  ring

/-- Exponential closed form for the odd-branch regularised Wallis product $P_{2a+1}$. -/
theorem wallisProd_two_mul_add_one (a : ℕ) :
    wallisProd (2 * a + 1) =
      Real.exp
        ((∑ k ∈ Finset.range (2 * a + 1),
            (-1 : ℝ) ^ k * (Nat.choose (2 * a + 1) k : ℝ) * digammaMoment k) +
          (harmonic (2 * a + 1) : ℝ) - (harmonic a : ℝ) - Real.log 2 - 1 / ((a : ℝ) + 1)) := by
  rw [← log_wallisProd_two_mul_add_one a, Real.exp_log (wallisProd_pos (2 * a + 1))]

/-- Unconditional `HasProd` infinite-product evaluation of the odd-branch regularised Wallis
hierarchy ($m = 2a + 1$, $a \ge 0$):
$$\prod_{n=2}^{\infty} \exp\!\left(\sum_{j=1}^{a+1} \frac{n^{2a + 1 - 2j}}{j}\right)
  \left(1 - \frac{1}{n^2}\right)^{n^{2a+1}} =
  \exp\!\left[\sum_{k=0}^{2a} (-1)^k \binom{2a+1}{k} M_k + H_{2a+1} - H_a - \log 2
    - \frac{1}{a+1}\right].$$ -/
theorem hasProd_wallis_odd_branch (a : ℕ) :
    HasProd
      (fun k : ℕ ↦
        Real.exp
            (∑ j ∈ Finset.Icc 1 (a + 1),
              (((k + 2 : ℕ) : ℝ) ^ ((2 * (a : ℤ) + 1) - 2 * (j : ℤ))) / (j : ℝ)) *
          (1 - 1 / ((k + 2 : ℕ) : ℝ) ^ 2) ^ ((k + 2) ^ (2 * a + 1)))
      (Real.exp
        ((∑ k ∈ Finset.range (2 * a + 1),
            (-1 : ℝ) ^ k * (Nat.choose (2 * a + 1) k : ℝ) * digammaMoment k) +
          (harmonic (2 * a + 1) : ℝ) - (harmonic a : ℝ) - Real.log 2 - 1 / ((a : ℝ) + 1))) := by
  rw [← wallisProd_two_mul_add_one a]
  refine (hasProd_wallisFactor (2 * a + 1)).congr_fun fun k ↦ ?_
  rw [wallisFactor_def, wallisCutoff_two_mul_add_one]
  congr 2

end Papers.arxiv_2606_23973
