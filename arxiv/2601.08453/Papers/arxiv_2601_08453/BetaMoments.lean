module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Gismatullin, Patrick Tardivel, "Beta
   distribution and associated Stirling numbers of the second kind", arXiv:2601.08453,
   https://arxiv.org/abs/2601.08453, DOI: https://doi.org/10.37190/0208-4147.00156. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2601_08453.AssociatedStirling
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.Probability.Distributions.IrwinHall.Basic

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Beta$(1, r)$ Moments and Closed Formula for Associated Stirling Numbers

This module formalizes the $\mathrm{Beta}(1, r)$ probability density $g_r$ (eq. (2)), the
$k$-th raw moment $\mathcal{M}_r(k, m) = \mathbb{E}[(X_1 + \dots + X_m)^k]$ of a sum of $m$
i.i.d. $\mathrm{Beta}(1, r)$ random variables (eq. (3)), its multinomial expansion via
single-variable Beta moments, the main closed-form identity (Theorem 2.1, eq. (4)) expressing
the $r$-associated Stirling numbers of the second kind `Nat.stirlingSecondAssoc r p m` in terms of
$\mathcal{M}_r(p - r m, m)$, the $r = 1$ Irwin--Hall specialization (`irwinHallMeasure m`) with
its moment generating function and the exponential generating function of Stirling numbers of the
second kind, and the standing-hypothesis existence witness for i.i.d. $\mathrm{Beta}(1, r)$
families.

## Main declarations

- `Papers.arxiv_2601_08453.betaOneDensity`: the $\mathrm{Beta}(1, r)$ density
  $g_r(x) = r(1 - x)^{r - 1} \mathbf{1}_{[0, 1]}(x)$ (eq. (2)).
- `Papers.arxiv_2601_08453.withDensity_betaOneDensity_eq_betaMeasure`: identification of the
  measure induced by $g_r$ with Mathlib's `ProbabilityTheory.betaMeasure 1 r`.
- `Papers.arxiv_2601_08453.betaSumMoment`: the $k$-th moment $\mathcal{M}_r(k, m)$ of the sum
  of $m$ i.i.d. $\mathrm{Beta}(1, r)$ variables (eq. (3)).
- `Papers.arxiv_2601_08453.betaSumMoment_eq_integral_sum` and
  `Papers.arxiv_2601_08453.betaSumMoment_eq_moment_sum`: characterization of
  `betaSumMoment r k m` on any probability space carrying $m$ independent $\mathrm{Beta}(1, r)$
  random variables.
- `Papers.arxiv_2601_08453.associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment` and
  `Papers.arxiv_2601_08453.associatedStirlingSecond_eq_factorial_div_mul_moment_sum`: the main
  closed-form identity (Theorem 2.1, eq. (4)) stated directly on `Nat.stirlingSecondAssoc`.
- `Papers.arxiv_2601_08453.betaMeasure_one_one_convolutionPower`: identification of the $m$-fold
  convolution power of $\mathrm{Beta}(1, 1)$ with `TauCeti.Probability.irwinHallMeasure m`.
- `Papers.arxiv_2601_08453.stirlingSecond_eq_choose_mul_moment_irwinHall`,
  `Papers.arxiv_2601_08453.moment_irwinHall_eq_stirlingSecond_div_choose`,
  `Papers.arxiv_2601_08453.hasSum_moment_irwinHall_div_factorial`,
  `Papers.arxiv_2601_08453.hasSum_moment_irwinHall_div_factorial_zero`,
  `Papers.arxiv_2601_08453.mgf_irwinHall`,
  `Papers.arxiv_2601_08453.mgf_irwinHall_zero`, and
  `Papers.arxiv_2601_08453.hasSum_stirlingSecond_div_factorial_tail`: the $r = 1$ Irwin--Hall
  moment, MGF, and Stirling exponential generating function identities.
- `Papers.arxiv_2601_08453.exists_iid_betaMeasure_witness`: non-vacuity witness for $m$ i.i.d.
  $\mathrm{Beta}(1, r)$ random variables.

## Source correspondence

Source file: `HAL_article.tex` (`arXiv:2601.08453v1`):

- Section 2, eq. (2): `Papers.arxiv_2601_08453.betaOneDensity`,
  `Papers.arxiv_2601_08453.withDensity_betaOneDensity_eq_betaMeasure`.
- Section 2, eq. (3): `Papers.arxiv_2601_08453.betaSumMoment`,
  `Papers.arxiv_2601_08453.betaSumMoment_eq_integral_sum`,
  `Papers.arxiv_2601_08453.betaSumMoment_eq_moment_sum`.
- Section 1 (eq. (1)), Section 2 (Theorem 2.1, eq. (4)), & Section 5.1:
  `Papers.arxiv_2601_08453.associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_eq_factorial_div_mul_moment_sum`,
  `Papers.arxiv_2601_08453.betaMeasure_one_one_convolutionPower`,
  `Papers.arxiv_2601_08453.stirlingSecond_eq_choose_mul_betaSumMoment_one`,
  `Papers.arxiv_2601_08453.betaSumMoment_one_eq_stirlingSecond_div_choose`,
  `Papers.arxiv_2601_08453.stirlingSecond_eq_choose_mul_moment_irwinHall`,
  `Papers.arxiv_2601_08453.moment_irwinHall_eq_stirlingSecond_div_choose`,
  `Papers.arxiv_2601_08453.hasSum_moment_irwinHall_div_factorial`,
  `Papers.arxiv_2601_08453.hasSum_moment_irwinHall_div_factorial_zero`,
  `Papers.arxiv_2601_08453.mgf_irwinHall`,
  `Papers.arxiv_2601_08453.mgf_irwinHall_zero`,
  `Papers.arxiv_2601_08453.hasSum_stirlingSecond_div_factorial_tail`.
-/

@[expose] public section

namespace Papers.arxiv_2601_08453

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal Nat

/-- The probability density $g_r(x) = r (1 - x)^{r - 1} \mathbf{1}_{[0, 1]}(x)$ of a
$\mathrm{Beta}(1, r)$ distribution (eq. (2)). -/
noncomputable def betaOneDensity (r : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Icc (0 : ℝ) 1 then (r : ℝ) * (1 - x) ^ (r - 1) else 0

/-- Definitional unfolding of `betaOneDensity`. -/
theorem betaOneDensity_def (r : ℕ) (x : ℝ) :
    betaOneDensity r x = if x ∈ Icc (0 : ℝ) 1 then (r : ℝ) * (1 - x) ^ (r - 1) else 0 :=
  rfl

/-- `betaOneDensity r` is everywhere nonnegative. -/
theorem betaOneDensity_nonneg (r : ℕ) (x : ℝ) : 0 ≤ betaOneDensity r x := by
  rw [betaOneDensity_def]
  split_ifs with hx
  · have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    positivity
  · exact le_rfl

/-- `betaOneDensity r` is Borel measurable. -/
@[fun_prop]
theorem measurable_betaOneDensity (r : ℕ) : Measurable (betaOneDensity r) :=
  Measurable.ite measurableSet_Icc (by fun_prop) (by fun_prop)

/-- For `r ≥ 1`, `betaOneDensity r` agrees almost everywhere with Mathlib's
`ProbabilityTheory.betaPDFReal 1 r`. -/
theorem betaOneDensity_ae_eq_betaPDFReal {r : ℕ} (hr : 1 ≤ r) :
    betaOneDensity r =ᵐ[volume] betaPDFReal 1 r := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hbeta : beta 1 (r : ℝ) = 1 / (r : ℝ) := by
    rw [beta, Real.Gamma_one, one_mul, add_comm (1 : ℝ) (r : ℝ), Real.Gamma_add_one hr_pos.ne']
    field_simp [(Real.Gamma_pos_of_pos hr_pos).ne', hr_pos.ne']
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with x hx0 hx1
  rw [betaOneDensity_def, betaPDFReal]
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hxIcc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    rw [ite_eq_left hxIcc, ite_eq_left ⟨hx.1, hx.2⟩, hbeta, one_div_one_div, sub_self,
      Real.rpow_zero, mul_one, ← Nat.cast_one, ← Nat.cast_sub hr, Real.rpow_natCast]
  · have hxNotIcc : x ∉ Icc (0 : ℝ) 1 := by
      rintro ⟨h0, h1'⟩
      exact hx ⟨lt_of_le_of_ne h0 hx0.symm, lt_of_le_of_ne h1' hx1⟩
    have hxNotAnd : ¬ (0 < x ∧ x < 1) := fun h ↦ hx h
    rw [ite_eq_right hxNotIcc, ite_eq_right hxNotAnd]

/-- For `r ≥ 1`, the measure with Lebesgue density `betaOneDensity r` equals Mathlib's
canonical Beta measure `ProbabilityTheory.betaMeasure 1 r`. -/
theorem withDensity_betaOneDensity_eq_betaMeasure {r : ℕ} (hr : 1 ≤ r) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (betaOneDensity r x)) = betaMeasure 1 r := by
  rw [betaMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [betaOneDensity_ae_eq_betaPDFReal hr] with x hx
  rw [hx, betaPDF]

/-- The $k$-th moment $\mathcal{M}_r(k, m) = \mathbb{E}[(X_1 + \dots + X_m)^k]$ of the sum of $m$
i.i.d. $\mathrm{Beta}(1, r)$ random variables (eq. (3)), defined via the $m$-fold
convolution power of `ProbabilityTheory.betaMeasure 1 r`. -/
noncomputable def betaSumMoment (r k m : ℕ) : ℝ :=
  ∫ x : ℝ, x ^ k ∂((betaMeasure 1 r).convolutionPower m)

/-- Definitional unfolding of `betaSumMoment`. -/
theorem betaSumMoment_def (r k m : ℕ) :
    betaSumMoment r k m = ∫ x : ℝ, x ^ k ∂((betaMeasure 1 r).convolutionPower m) :=
  rfl

/-- For `r ≥ 1`, the $0$-th moment $\mathcal{M}_r(0, m)$ equals `1`. -/
@[simp]
theorem betaSumMoment_zero_order {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    betaSumMoment r 0 m = 1 := by
  have _ : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  rw [betaSumMoment_def]
  simp

/-- On any probability space `(Ω, P)`, the $k$-th moment of the sum of $m$ independent
$\mathrm{Beta}(1, r)$ random variables equals `betaSumMoment r k m` (eq. (3)). -/
theorem betaSumMoment_eq_integral_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r k m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (betaMeasure 1 r) P) :
    ∫ ω, (∑ i, X i ω) ^ k ∂P = betaSumMoment r k m := by
  have hlaw : HasLaw (∑ i, X i) ((betaMeasure 1 r).convolutionPower m) P := by
    simpa only [Fintype.card_fin] using hindep.hasLaw_sum_convolutionPower hX
  rw [betaSumMoment_def, ← hlaw.integral_comp (f := fun x : ℝ ↦ x ^ k) (by fun_prop)]
  simp

/-- Moment formulation of `betaSumMoment_eq_integral_sum` using `ProbabilityTheory.moment`. -/
theorem betaSumMoment_eq_moment_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r k m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (betaMeasure 1 r) P) :
    moment (∑ i, X i) k P = betaSumMoment r k m := by
  rw [moment_def]
  simpa using betaSumMoment_eq_integral_sum hindep hX

/-- The $s$-th raw moment of a $\mathrm{Beta}(1, r)$ distribution is
$\mathbb{E}(X_1^s) = \frac{s! r!}{(s + r)!}$. -/
theorem integral_pow_betaMeasure_one {r : ℕ} (hr : 1 ≤ r) (s : ℕ) :
    ∫ x : ℝ, x ^ s ∂(betaMeasure 1 r) = ((s ! : ℝ) * (r ! : ℝ)) / ((s + r)! : ℝ) := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [TauCeti.Probability.integral_pow_betaMeasure h1 hr_pos s, Real.Gamma_one, one_mul,
    add_comm (1 : ℝ) (s : ℝ), add_comm (1 : ℝ) (r : ℝ),
    show (r : ℝ) + 1 + (s : ℝ) = ((s + r : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- Multinomial expansion of $\mathcal{M}_r(k, m)$ (Section 5.1, proof of Theorem 2.1):
$$\mathcal{M}_r(k, m) =
(r!)^m k! \sum_{i_1 + \dots + i_m = k} \frac{1}{(r + i_1)! \cdots (r + i_m)!}.$$ -/
theorem betaSumMoment_eq_sum_multinomial {r : ℕ} (hr : 1 ≤ r) (k m : ℕ) :
    betaSumMoment r k m =
      ((r ! : ℝ) ^ m * (k ! : ℝ)) *
        ∑ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
          (1 : ℝ) / ∏ j : Fin m, ((r + i j)! : ℝ) := by
  have _ : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  have hlaw := (betaMeasure 1 r).hasLaw_sum_pi_convolutionPower m
  rw [betaSumMoment_def, ← hlaw.integral_comp (f := fun x : ℝ ↦ x ^ k) (by fun_prop)]
  simp only [Function.comp_apply, Finset.sum_pow_eq_sum_piAntidiag]
  have hint : ∀ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
      Integrable (fun x : Fin m → ℝ ↦
        (Nat.multinomial Finset.univ i : ℝ) * ∏ j : Fin m, x j ^ i j)
        (Measure.pi fun _ : Fin m ↦ betaMeasure 1 r) := by
    intro i _
    refine Integrable.const_mul ?_ _
    refine Integrable.fintype_prod (f := fun j (t : ℝ) ↦ t ^ i j) fun j ↦ ?_
    exact TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one (Nat.cast_pos.mpr hr) (i j)
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_piAntidiag] at hi
  rw [integral_const_mul,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (t : ℝ) ↦ t ^ i j)]
  simp_rw [integral_pow_betaMeasure_one hr]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.multinomial, hi.1]
  have hprod_i_ne : (∏ j : Fin m, ((i j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_ri_ne : (∏ j : Fin m, ((r + i j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdvd : (∏ j : Fin m, (i j)!) ∣ k ! := by
    rw [← hi.1]
    exact Nat.prod_factorial_dvd_factorial_sum Finset.univ i
  have hcast_div :
      ((k ! / ∏ j : Fin m, (i j)!) : ℕ) * (∏ j : Fin m, ((i j)! : ℝ)) = (k ! : ℝ) := by
    have hnat := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.div_mul_cancel hdvd)
    push_cast at hnat
    exact hnat
  have hdiv_eq : (((k ! / ∏ j : Fin m, (i j)!) : ℕ) : ℝ) =
      (k ! : ℝ) / ∏ j : Fin m, ((i j)! : ℝ) :=
    eq_div_of_mul_eq hprod_i_ne hcast_div
  simp_rw [add_comm _ r]
  rw [hdiv_eq]
  field_simp [hprod_i_ne, hprod_ri_ne]

/-- **Main Closed-Form Identity** (Theorem 2.1, eq. (4)): for $m, r \in \mathbb{N}_{>0}$ and
$p \in \mathbb{N}$ with $p \ge r m$,
$$S_r(p, m) = \frac{p!}{m! (r!)^m (p - r m)!} \mathcal{M}_r(p - r m, m).$$ -/
theorem associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment
    {m r p : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : r * m ≤ p) :
    (Nat.stirlingSecondAssoc r p m : ℝ) =
      ((p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ))) *
        betaSumMoment r (p - r * m) m := by
  rw [associatedStirlingSecond_eq_factorial_div_factorial_mul_sum hr hp,
    betaSumMoment_eq_sum_multinomial hr (p - r * m) m]
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hr_ne : (r ! : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  have hk_ne : ((p - r * m)! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - r * m))
  have hm_pos : 0 < m := hm
  field_simp [hm_ne, hr_ne, hk_ne]

/-- **Main Closed-Form Identity** (Theorem 2.1, eq. (4)) stated directly for any family of
independent $\mathrm{Beta}(1, r)$ random variables $X_1, \dots, X_m$ on a probability space. -/
theorem associatedStirlingSecond_eq_factorial_div_mul_moment_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m r p : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hp : r * m ≤ p)
    {X : Fin m → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (betaMeasure 1 r) P) :
    (Nat.stirlingSecondAssoc r p m : ℝ) =
      ((p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ))) *
        moment (∑ i, X i) (p - r * m) P := by
  rw [betaSumMoment_eq_moment_sum hindep hX]
  exact associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment hm hr hp

/-- The $m$-fold convolution power of $\mathrm{Beta}(1, 1)$ is the Irwin--Hall distribution
on $[0, m]$ (Section 1, following eq. (1)). -/
theorem betaMeasure_one_one_convolutionPower (m : ℕ) :
    (betaMeasure 1 1).convolutionPower m = TauCeti.Probability.irwinHallMeasure m := by
  rw [TauCeti.Probability.betaMeasure_one_one, TauCeti.Probability.irwinHallMeasure_def]

/-- Irwin--Hall specialization ($r = 1$, Section 1 following eq. (1) & Section 2, Theorem 2.1):
for $1 \le m \le p$, $S(p, m) = \binom{p}{m} \mathcal{M}_1(p - m, m)$. -/
theorem stirlingSecond_eq_choose_mul_betaSumMoment_one
    {p m : ℕ} (hm : 1 ≤ m) (hp : m ≤ p) :
    (p.stirlingSecond m : ℝ) = (p.choose m : ℝ) * betaSumMoment 1 (p - m) m := by
  have h1 := associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment hm (le_rfl : 1 ≤ 1)
    (by simpa using hp)
  rw [associatedStirlingSecond_one, one_mul] at h1
  rw [h1, Nat.cast_choose ℝ hp]
  simp only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]

/-- Irwin--Hall moment identity (Section 2, following Theorem 2.1): for $m \ge 1$ and $k \in
\mathbb{N}$,
$\mathcal{M}_1(k, m) = S(m + k, m) / \binom{m + k}{m}$. -/
theorem betaSumMoment_one_eq_stirlingSecond_div_choose (k m : ℕ) (hm : 1 ≤ m) :
    betaSumMoment 1 k m = ((m + k).stirlingSecond m : ℝ) / ((m + k).choose m : ℝ) := by
  have h := stirlingSecond_eq_choose_mul_betaSumMoment_one (p := m + k) hm (Nat.le_add_right m k)
  rw [Nat.add_sub_cancel_left] at h
  have hchoose_pos : (0 : ℝ) < ((m + k).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m k))
  rw [h, mul_div_cancel_left₀ _ hchoose_pos.ne']

private lemma moment_irwinHall_eq_betaSumMoment_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (k m : ℕ)
    {Z : Ω → ℝ} (hZ : HasLaw Z (TauCeti.Probability.irwinHallMeasure m) P) :
    moment Z k P = betaSumMoment 1 k m := by
  simp only [moment_def, betaSumMoment_def, Nat.cast_one, betaMeasure_one_one_convolutionPower]
  rw [← hZ.integral_comp (f := fun x : ℝ ↦ x ^ k) (by fun_prop)]
  rfl

/-- Irwin--Hall specialization (Section 1, following eq. (1)): for $1 \le m \le p$ and $Z$
distributed
according to the Irwin--Hall law on $[0, m]$, $S_1(p, m) = \binom{p}{m} \mathbb{E}(Z^{p - m})$. -/
theorem stirlingSecond_eq_choose_mul_moment_irwinHall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p m : ℕ} (hm : 1 ≤ m) (hp : m ≤ p)
    {Z : Ω → ℝ} (hZ : HasLaw Z (TauCeti.Probability.irwinHallMeasure m) P) :
    (p.stirlingSecond m : ℝ) = (p.choose m : ℝ) * moment Z (p - m) P := by
  rw [moment_irwinHall_eq_betaSumMoment_one (p - m) m hZ]
  exact stirlingSecond_eq_choose_mul_betaSumMoment_one hm hp

/-- Irwin--Hall raw moment formula (Section 2, following Theorem 2.1): for $m \ge 1$ and $k \in
\mathbb{N}$,
$\mathbb{E}(Z^k) = S_1(m + k, m) / \binom{m + k}{m}$ when $Z \sim \mathrm{IrwinHall}(m)$. -/
theorem moment_irwinHall_eq_stirlingSecond_div_choose
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k m : ℕ} (hm : 1 ≤ m)
    {Z : Ω → ℝ} (hZ : HasLaw Z (TauCeti.Probability.irwinHallMeasure m) P) :
    moment Z k P = ((m + k).stirlingSecond m : ℝ) / ((m + k).choose m : ℝ) := by
  rw [moment_irwinHall_eq_betaSumMoment_one k m hZ]
  exact betaSumMoment_one_eq_stirlingSecond_div_choose k m hm

/-- Tail exponential generating function of Stirling numbers of the second kind (Section 2,
following Theorem 2.1): $\sum_{k \ge 0} S_1(m + k, m) \frac{t^{m + k}}{(m + k)!} = \frac{(e^t -
1)^m}{m!}$. -/
theorem hasSum_stirlingSecond_div_factorial_tail (m : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ ↦ ((m + k).stirlingSecond m : ℝ) * t ^ (m + k) / ((m + k)! : ℝ))
      ((Real.exp t - 1) ^ m / (m ! : ℝ)) := by
  have hfull := Real.hasSum_stirlingSecond_div_factorial m t
  have hzero :
      ∑ i ∈ Finset.range m, ((Nat.stirlingSecond i m : ℝ) * t ^ i / (i ! : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [Nat.stirlingSecond_eq_zero_of_lt hi]
  rw [← add_zero ((Real.exp t - 1) ^ m / (m ! : ℝ)), ← hzero, ← hasSum_nat_add_iff m] at hfull
  simpa only [Nat.add_comm _ m] using hfull

/-- Power-series expansion of the moment generating function of an Irwin--Hall random variable
$Z \sim \mathrm{IrwinHall}(m)$ (Section 2, following Theorem 2.1):
$\sum_{k \ge 0} \mathbb{E}(Z^k) \frac{t^k}{k!} = \left(\frac{e^t - 1}{t}\right)^m$. -/
theorem hasSum_moment_irwinHall_div_factorial
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} (hm : 1 ≤ m)
    {Z : Ω → ℝ} (hZ : HasLaw Z (TauCeti.Probability.irwinHallMeasure m) P)
    {t : ℝ} (ht : t ≠ 0) :
    HasSum (fun k : ℕ ↦ moment Z k P * t ^ k / (k ! : ℝ)) (((Real.exp t - 1) / t) ^ m) := by
  have htail := (hasSum_stirlingSecond_div_factorial_tail m t).mul_left ((m ! : ℝ) / t ^ m)
  have hm_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have htm_ne : t ^ m ≠ 0 := pow_ne_zero m ht
  have hlim :
      ((m ! : ℝ) / t ^ m) * ((Real.exp t - 1) ^ m / (m ! : ℝ)) = ((Real.exp t - 1) / t) ^ m := by
    rw [div_pow]
    field_simp [hm_ne, htm_ne]
  rw [hlim] at htail
  have heq : (fun k : ℕ ↦ ((m ! : ℝ) / t ^ m) *
      (((m + k).stirlingSecond m : ℝ) * t ^ (m + k) / ((m + k)! : ℝ))) =
      (fun k : ℕ ↦ moment Z k P * t ^ k / (k ! : ℝ)) := by
    ext k
    rw [moment_irwinHall_eq_stirlingSecond_div_choose hm hZ,
      Nat.cast_choose ℝ (Nat.le_add_right m k), Nat.add_sub_cancel_left]
    have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk_ne : ((m + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + k))
    rw [pow_add]
    field_simp [hm_ne, hk_ne, hmk_ne, htm_ne]
  rwa [heq] at htail

/-- Power-series expansion at $t = 0$ of the moment generating function (in particular for
$Z \sim \mathrm{IrwinHall}(m)$, Section 2, following Theorem 2.1):
$\sum_{k \ge 0} \mathbb{E}(Z^k) \frac{0^k}{k!} = 1$. -/
theorem hasSum_moment_irwinHall_div_factorial_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} :
    HasSum (fun k : ℕ ↦ moment Z k P * (0 : ℝ) ^ k / (k ! : ℝ)) 1 := by
  have hzero : moment Z 0 P * (0 : ℝ) ^ 0 / (0 ! : ℝ) = 1 := by
    simp [moment_def]
  rw [← hzero]
  refine hasSum_single 0 fun k hk ↦ ?_
  simp [zero_pow hk]

/-- Moment generating function of an Irwin--Hall random variable $Z \sim \mathrm{IrwinHall}(m)$
(Section 2, following Theorem 2.1): $M_Z(t) = \left(\frac{e^t - 1}{t}\right)^m$ for $t \ne 0$. -/
theorem mgf_irwinHall
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m : ℕ} (_hm : 1 ≤ m)
    {Z : Ω → ℝ} (hZ : HasLaw Z (TauCeti.Probability.irwinHallMeasure m) P)
    {t : ℝ} (ht : t ≠ 0) :
    mgf Z P t = ((Real.exp t - 1) / t) ^ m := by
  rw [← mgf_id_map hZ.aemeasurable, hZ.map_eq]
  let μ : Fin m → Measure ℝ := fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
  have hmap :
      TauCeti.Probability.irwinHallMeasure m = (Measure.pi μ).map (fun x : Fin m →
        ℝ ↦ ∑ i, x i) := by
    simpa only [Fintype.card_fin] using
      (TauCeti.Probability.map_sum_pi_uniformMeasure_zero_one (ι := Fin m)).symm
  rw [hmap, mgf_id_map (by fun_prop)]
  have hindep : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) ↦ x i) (Measure.pi μ) :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hsum_eq :
      (fun x : Fin m → ℝ ↦ ∑ i, x i) = ∑ i : Fin m, (fun x : Fin m → ℝ ↦ x i) := by
    ext x
    simp
  rw [hsum_eq, hindep.mgf_sum (fun i ↦ by fun_prop)]
  have hterm : ∀ i : Fin m,
      mgf (fun x : Fin m → ℝ ↦ x i) (Measure.pi μ) t = (Real.exp t - 1) / t := by
    intro i
    have hlaw : HasLaw (Function.eval i) (TauCeti.Probability.uniformMeasure 0 1) (Measure.pi μ) :=
      (measurePreserving_eval μ i).hasLaw
    change mgf (Function.eval i) (Measure.pi μ) t = _
    rw [← mgf_id_map hlaw.aemeasurable, hlaw.map_eq,
      TauCeti.Probability.mgf_id_uniformMeasure zero_lt_one ht]
    simp
  simp [hterm, ← div_pow]

/-- Moment generating function at $t = 0$ (in particular for $Z \sim \mathrm{IrwinHall}(m)$,
Section 2, following Theorem 2.1): $M_Z(0) = 1$. -/
theorem mgf_irwinHall_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} :
    mgf Z P 0 = 1 := by
  simp [mgf]

/-- Standing-hypothesis non-vacuity witness for Theorem 2.1: for any positive
integers $m, r \ge 1$, there exists a probability space $(\Omega, P)$ carrying $m$ independent
$\mathrm{Beta}(1, r)$ random variables. -/
theorem exists_iid_betaMeasure_witness (m r : ℕ) (_hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin m → Ω → ℝ), iIndepFun X P ∧ ∀ i, HasLaw (X i) (betaMeasure 1 r) P := by
  have _ : IsProbabilityMeasure (betaMeasure 1 r) :=
    isProbabilityMeasureBeta zero_lt_one (Nat.cast_pos.mpr hr)
  refine ⟨Fin m → ℝ, inferInstance, Measure.pi (fun _ : Fin m ↦ betaMeasure 1 r), inferInstance,
    fun (i : Fin m) (ω : Fin m → ℝ) ↦ ω i, iIndepFun_pi (fun _ ↦ aemeasurable_id), fun i ↦ ?_⟩
  exact (measurePreserving_eval (fun _ : Fin m ↦ betaMeasure 1 r) i).hasLaw

end Papers.arxiv_2601_08453
