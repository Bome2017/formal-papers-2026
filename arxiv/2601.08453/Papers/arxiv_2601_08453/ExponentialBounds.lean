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

public import PaperLib.Probability.Distributions.RayleighFading.Erlang
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2601_08453.AssociatedStirling
public import Papers.arxiv_2601_08453.BetaMoments

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Exponential-Moment Bounds and Large-$r$ Asymptotics

This module formalizes Section 3.3 and Section 5.4 of Gismatullin and Tardivel:

- Erlang identification and moments (`HAL_article.tex`, line 509): for $m \in \mathbb{N}_{>0}$,
  the $m$-fold convolution of `ProbabilityTheory.expMeasure 1` equals
  `ProbabilityTheory.erlangMeasure m 1`, with $k$-th raw moment $\frac{(m - 1 + k)!}{(m - 1)!}$.
- Proposition `\label{prop:bounds_expo}` (i) (eq. (176)): for $k \in \mathbb{N}$,
  $m \in \mathbb{N}_{>0}$, and $r \in \mathbb{N}_{>1}$,
  $$r^k \mathcal{M}_r(k, m) \le \left(\frac{r}{r - 1}\right)^{2 k}
  \mathbb{E}(\mathcal{E}_1 + \dots + \mathcal{E}_m)^k =
  \left(\frac{r}{r - 1}\right)^{2 k} \frac{(m - 1 + k)!}{(m - 1)!},$$
  where $\mathcal{E}_1, \dots, \mathcal{E}_m$ are i.i.d. standard exponential random variables
  (`ProbabilityTheory.expMeasure 1`).
- Proposition `\label{prop:bounds_expo}` (ii) (eq. (180)): sharpness as $r \to +\infty$,
  $$\lim_{r \to +\infty} r^k \mathcal{M}_r(k, m) =
  \mathbb{E}(\mathcal{E}_1 + \dots + \mathcal{E}_m)^k = \frac{(m - 1 + k)!}{(m - 1)!}.$$
- Equation (12), sharp numerator exponent, and large-$r$ asymptotic equivalence (lines 203–208):
  for $r \ge 2$, $m \ge 1$, and $p \ge r m$, dividing Proposition `\label{prop:bounds_expo}` (i)
  by $r^{p - r m}$ yields the sharp numerator exponent $r^{p - r m}$
  (`associatedStirlingSecond_le_expo_sharp`), implying the weaker eq. (12) inequality with
  $r^{2(p - r m)}$ (`associatedStirlingSecond_le_expo`). With $d = p - r m$ and $m \ge 1$ fixed,
  the ratio of $S_r(r m + d, m)$ to the sharp bound converges to $1$ as $r \to +\infty$
  (`tendsto_associatedStirlingSecond_div_expo_sharp`), whereas for $d \ge 1$ the ratio to the
  unadjusted eq. (12) bound converges to $0$
  (`tendsto_associatedStirlingSecond_div_expo_eq_zero`), refuting the unadjusted equivalence
  claim (`not_tendsto_associatedStirlingSecond_div_expo`).

## Main declarations

- `Papers.arxiv_2601_08453.integral_pow_expMeasure_one`: raw $s$-th moment of `expMeasure 1`.
- `Papers.arxiv_2601_08453.expMeasure_convolutionPower_eq_gammaMeasure` and
  `Papers.arxiv_2601_08453.expMeasure_convolutionPower_eq_erlangMeasure`: identification of the
  $m$-fold convolution of `expMeasure 1` with `gammaMeasure m 1` and `erlangMeasure m 1`.
- `Papers.arxiv_2601_08453.integral_pow_expMeasure_convolutionPower`,
  `Papers.arxiv_2601_08453.integral_pow_erlangMeasure_one`, and
  `Papers.arxiv_2601_08453.moment_sum_expMeasure`: raw $k$-th moment of `erlangMeasure m 1` and
  of a sum of $m$ i.i.d. standard exponential random variables.
- `Papers.arxiv_2601_08453.r_pow_mul_betaSumMoment_le_factorial_div`,
  `Papers.arxiv_2601_08453.r_pow_mul_betaSumMoment_le`,
  `Papers.arxiv_2601_08453.r_pow_mul_betaSumMoment_le_moment_sum_exp`, and
  `Papers.arxiv_2601_08453.r_pow_mul_moment_sum_betaMeasure_le`: Proposition
  `\label{prop:bounds_expo}` (i) (eq. (176)).
- `Papers.arxiv_2601_08453.tendsto_r_pow_mul_betaSumMoment` and
  `Papers.arxiv_2601_08453.tendsto_r_pow_mul_betaSumMoment_eq_moment_sum_exp`: Proposition
  `\label{prop:bounds_expo}` (ii) (eq. (180)).
- `Papers.arxiv_2601_08453.associatedStirlingSecond_le_expo_sharp` and
  `Papers.arxiv_2601_08453.associatedStirlingSecond_le_expo`: sharp large-$r$ upper bound for
  `Nat.stirlingSecondAssoc r p m` (numerator $r^{p - r m}$) and the weaker eq. (12) inequality
  (numerator $r^{2(p - r m)}$).
- `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_div_expo_sharp`,
  `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_div_expo_eq_zero`, and
  `Papers.arxiv_2601_08453.not_tendsto_associatedStirlingSecond_div_expo`: repaired
  $r \to +\infty$ asymptotic equivalence (limit $1$), limit $0$ of the unadjusted eq. (12) ratio
  for $d \ge 1$, and disproof of the unadjusted equivalence claim (`HAL_article.tex`,
  lines 205–208).
- `Papers.arxiv_2601_08453.exists_iid_expMeasure_witness`: standing-hypothesis non-vacuity
  witness for $m$ i.i.d. standard exponential random variables.

## Source correspondence

Source file: `HAL_article.tex` (`arXiv:2601.08453v1`):

- Section 5.4, Erlang/exponential moments (line 509):
  `Papers.arxiv_2601_08453.integral_pow_expMeasure_one`,
  `Papers.arxiv_2601_08453.expMeasure_convolutionPower_eq_gammaMeasure`,
  `Papers.arxiv_2601_08453.expMeasure_convolutionPower_eq_erlangMeasure`,
  `Papers.arxiv_2601_08453.integral_pow_expMeasure_convolutionPower`,
  `Papers.arxiv_2601_08453.integral_pow_erlangMeasure_one`,
  `Papers.arxiv_2601_08453.moment_sum_expMeasure`.
- Section 3.3 & Section 5.4, `\label{prop:bounds_expo}` (i) (lines 170–177, 500–510):
  `Papers.arxiv_2601_08453.r_pow_mul_betaSumMoment_le_factorial_div`,
  `Papers.arxiv_2601_08453.r_pow_mul_betaSumMoment_le`,
  `Papers.arxiv_2601_08453.r_pow_mul_betaSumMoment_le_moment_sum_exp`,
  `Papers.arxiv_2601_08453.r_pow_mul_moment_sum_betaMeasure_le`.
- Section 3.3 & Section 5.4, `\label{prop:bounds_expo}` (ii) (lines 178–182, 512–523):
  `Papers.arxiv_2601_08453.tendsto_r_pow_mul_betaSumMoment`,
  `Papers.arxiv_2601_08453.tendsto_r_pow_mul_betaSumMoment_eq_moment_sum_exp`.
- Section 3.3 recap, eq. (12) (lines 203–208):
  `Papers.arxiv_2601_08453.associatedStirlingSecond_le_expo_sharp`,
  `Papers.arxiv_2601_08453.associatedStirlingSecond_le_expo`,
  `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_div_expo_sharp`,
  `Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_div_expo_eq_zero`,
  `Papers.arxiv_2601_08453.not_tendsto_associatedStirlingSecond_div_expo`.

## Formalization Notes

- **`HAL_article.tex:205-208` (`arXiv:2601.08453v1`), large-$r$ asymptotic equivalence exponent**:
  dividing Proposition `\label{prop:bounds_expo}` (i),
  $r^k \mathcal{M}_r(k, m) \le (r / (r - 1))^{2 k} (m - 1 + k)! / (m - 1)!$, by $r^k$ (with
  $k = p - r m$) yields the numerator factor $r^{p - r m}$
  (`Papers.arxiv_2601_08453.associatedStirlingSecond_le_expo_sharp`) rather than
  $r^{2(p - r m)}$. The weaker eq. (12) inequality with $r^{2(p - r m)}$
  (`Papers.arxiv_2601_08453.associatedStirlingSecond_le_expo`) remains valid for $r \ge 2$,
  but for fixed $d = p - r m \ge 1$ and $m \ge 1$ its ratio to $S_r(r m + d, m)$ converges to
  $0$ as $r \to +\infty$
  (`Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_div_expo_eq_zero`), refuting the
  unadjusted equivalence claim
  (`Papers.arxiv_2601_08453.not_tendsto_associatedStirlingSecond_div_expo`). With the repaired
  numerator factor $r^d$, the ratio converges to $1$ as $r \to +\infty$
  (`Papers.arxiv_2601_08453.tendsto_associatedStirlingSecond_div_expo_sharp`).
-/

public section

namespace Papers.arxiv_2601_08453

open Filter MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Topology
open scoped Nat

/-- The $s$-th raw moment of the standard exponential distribution `expMeasure 1` is $s!$. -/
theorem integral_pow_expMeasure_one (s : ℕ) :
    ∫ x : ℝ, x ^ s ∂(expMeasure 1) = (s ! : ℝ) := by
  have hexp : expMeasure (1 : ℝ) = gammaMeasure 1 1 := rfl
  rw [hexp, TauCeti.Probability.integral_pow_gammaMeasure zero_lt_one zero_lt_one s,
    Real.Gamma_one, one_mul, one_pow, div_one, add_comm (1 : ℝ) (s : ℝ),
    Real.Gamma_nat_eq_factorial]

/-- The $m$-fold convolution power of `expMeasure 1` equals `gammaMeasure m 1` for $m \ge 1$. -/
theorem expMeasure_convolutionPower_eq_gammaMeasure {m : ℕ} (hm : 1 ≤ m) :
    (expMeasure (1 : ℝ)).convolutionPower m = gammaMeasure (m : ℝ) 1 := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let P : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ expMeasure 1
  let E : Fin m → (Fin m → ℝ) → ℝ := fun i ω ↦ ω i
  have hindep : iIndepFun E P :=
    iIndepFun_pi fun _ ↦ (measurable_id : Measurable (fun x : ℝ ↦ x)).aemeasurable
  have hlaw : ∀ i : Fin m, HasLaw (E i) (expMeasure 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := (measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) i).map_eq }
  have hconv : HasLaw (∑ i : Fin m, E i) ((expMeasure (1 : ℝ)).convolutionPower m) P := by
    simpa only [Fintype.card_fin] using hindep.hasLaw_sum_convolutionPower hlaw
  have hgamma : HasLaw (fun ω : Fin m → ℝ ↦ ∑ i : Fin m, E i ω)
      (gammaMeasure (∑ _ : Fin m, (1 : ℝ)) 1) P :=
    hindep.hasLaw_sum_gammaMeasure zero_lt_one Finset.univ_nonempty
      (fun _ _ ↦ zero_lt_one) (fun i _ ↦ hlaw i)
  have hfun : (∑ i : Fin m, E i) = fun ω : Fin m → ℝ ↦ ∑ i : Fin m, E i ω :=
    funext fun ω ↦ Finset.sum_apply ω Finset.univ E
  have hsum_one : ∑ _ : Fin m, (1 : ℝ) = (m : ℝ) := by simp
  rw [hfun] at hconv
  rw [← hconv.map_eq, hgamma.map_eq, hsum_one]

/-- The $m$-fold convolution power of `expMeasure 1` equals `erlangMeasure m 1` for $m \ge 1$. -/
theorem expMeasure_convolutionPower_eq_erlangMeasure {m : ℕ} (hm : 1 ≤ m) :
    (expMeasure (1 : ℝ)).convolutionPower m = erlangMeasure m 1 := by
  rw [expMeasure_convolutionPower_eq_gammaMeasure hm]
  conv_rhs => rw [← Nat.sub_add_cancel hm]
  rw [erlangMeasure_succ (m - 1) 1, ← Nat.cast_one, ← Nat.cast_add, Nat.sub_add_cancel hm]

/-- The $k$-th raw moment of the $m$-fold convolution of `expMeasure 1` equals
$\frac{(m - 1 + k)!}{(m - 1)!}$ for $m \ge 1$. -/
theorem integral_pow_expMeasure_convolutionPower {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂((expMeasure (1 : ℝ)).convolutionPower m) =
      ((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [expMeasure_convolutionPower_eq_gammaMeasure hm,
    TauCeti.Probability.integral_pow_gammaMeasure hm_pos zero_lt_one k, one_pow, mul_one]
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have hnat : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hnat]
    push_cast
    ring
  have hmk_eq : (m : ℝ) + (k : ℝ) = ((m - 1 + k : ℕ) : ℝ) + 1 := by
    rw [hm_eq]
    push_cast
    ring
  rw [hmk_eq, Real.Gamma_nat_eq_factorial, hm_eq, Real.Gamma_nat_eq_factorial]

/-- The $k$-th raw moment of the Erlang distribution `erlangMeasure m 1` equals
$\frac{(m - 1 + k)!}{(m - 1)!}$ for $m \ge 1$ (`HAL_article.tex`, line 509). -/
theorem integral_pow_erlangMeasure_one {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(erlangMeasure m 1) = ((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ) := by
  rw [← expMeasure_convolutionPower_eq_erlangMeasure hm]
  exact integral_pow_expMeasure_convolutionPower hm k

/-- For i.i.d. standard exponential random variables $\mathcal{E}_1, \dots, \mathcal{E}_m$
($m \ge 1$),
$\mathbb{E}(\mathcal{E}_1 + \dots + \mathcal{E}_m)^k = \frac{(m - 1 + k)!}{(m - 1)!}$. -/
theorem moment_sum_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {E : Fin m → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ i, HasLaw (E i) (expMeasure 1) P) (k : ℕ) :
    ∫ ω, (∑ i, E i ω) ^ k ∂P = ((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ) := by
  have hconv : HasLaw (∑ i, E i) ((expMeasure (1 : ℝ)).convolutionPower m) P := by
    simpa only [Fintype.card_fin] using hindep.hasLaw_sum_convolutionPower hlaw
  have hcomp := hconv.integral_comp (f := fun x : ℝ ↦ x ^ k) (by fun_prop)
  simp only [Function.comp_apply, Finset.sum_apply] at hcomp
  exact hcomp.trans (integral_pow_expMeasure_convolutionPower hm k)

private lemma factorial_mul_card_piAntidiag {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (k ! : ℝ) * ((Finset.piAntidiag (Finset.univ : Finset (Fin m)) k).card : ℝ) =
      ((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ) := by
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have hlaw := (expMeasure (1 : ℝ)).hasLaw_sum_pi_convolutionPower m
  have hint_eq : ∫ x : ℝ, x ^ k ∂((expMeasure (1 : ℝ)).convolutionPower m) =
      (k ! : ℝ) * ((Finset.piAntidiag (Finset.univ : Finset (Fin m)) k).card : ℝ) := by
    rw [← hlaw.integral_comp (f := fun x : ℝ ↦ x ^ k) (by fun_prop)]
    simp only [Function.comp_apply, Finset.sum_pow_eq_sum_piAntidiag]
    have hint : ∀ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
        Integrable (fun x : Fin m → ℝ ↦
          (Nat.multinomial Finset.univ i : ℝ) * ∏ j : Fin m, x j ^ i j)
          (Measure.pi fun _ : Fin m ↦ expMeasure 1) := by
      intro i _
      refine Integrable.const_mul ?_ _
      refine Integrable.fintype_prod (f := fun j (t : ℝ) ↦ t ^ i j) fun j ↦ ?_
      have hexp : expMeasure (1 : ℝ) = gammaMeasure 1 1 := rfl
      rw [hexp]
      have hir := (TauCeti.Probability.integrable_rpow_gammaMeasure_iff zero_lt_one zero_lt_one
        (i j : ℝ)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) (i j)])
      simpa only [Real.rpow_natCast] using hir
    rw [integral_finsetSum _ hint]
    have hterm : ∀ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
        (∫ x : Fin m → ℝ, (Nat.multinomial Finset.univ i : ℝ) * ∏ j : Fin m, x j ^ i j
          ∂(Measure.pi fun _ : Fin m ↦ expMeasure 1)) = (k ! : ℝ) := by
      intro i hi
      rw [Finset.mem_piAntidiag] at hi
      rw [integral_const_mul,
        MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (t : ℝ) ↦ t ^ i j)]
      simp_rw [integral_pow_expMeasure_one]
      rw [Nat.multinomial, hi.1]
      have hdvd : (∏ j : Fin m, (i j)!) ∣ k ! := by
        rw [← hi.1]
        exact Nat.prod_factorial_dvd_factorial_sum Finset.univ i
      have hnat := congrArg (fun n : ℕ ↦ (n : ℝ)) (Nat.div_mul_cancel hdvd)
      push_cast at hnat
      exact hnat
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [← hint_eq, integral_pow_expMeasure_convolutionPower hm k]

private noncomputable def betaFactor (r s : ℕ) : ℝ :=
  ((r : ℝ) ^ s * (r ! : ℝ)) / ((r + s)! : ℝ)

private lemma betaFactor_zero (r : ℕ) : betaFactor r 0 = 1 := by
  simp only [betaFactor, pow_zero, one_mul, Nat.add_zero]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

private lemma betaFactor_succ (r s : ℕ) :
    betaFactor r (s + 1) = betaFactor r s * ((r : ℝ) / ((r : ℝ) + s + 1)) := by
  simp only [betaFactor, pow_succ, ← Nat.add_assoc, Nat.factorial_succ]
  push_cast
  have hfac_ne : ((r + s)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hstep_ne : ((r : ℝ) + (s : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac_ne, hstep_ne]

private lemma betaFactor_nonneg (r s : ℕ) : 0 ≤ betaFactor r s := by
  dsimp [betaFactor]
  positivity

private lemma betaFactor_le_one {r : ℕ} (hr : 1 ≤ r) (s : ℕ) : betaFactor r s ≤ 1 := by
  induction s with
  | zero => rw [betaFactor_zero]
  | succ s ih =>
      rw [betaFactor_succ]
      have hratio : (r : ℝ) / ((r : ℝ) + s + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) s]
      calc
        betaFactor r s * ((r : ℝ) / ((r : ℝ) + s + 1)) ≤ betaFactor r s * 1 :=
          mul_le_mul_of_nonneg_left hratio (betaFactor_nonneg r s)
        _ = betaFactor r s := mul_one _
        _ ≤ 1 := ih

private lemma tendsto_betaFactor (s : ℕ) :
    Tendsto (fun r : ℕ ↦ betaFactor r s) atTop (nhds 1) := by
  induction s with
  | zero =>
      simp only [betaFactor_zero]
      exact tendsto_const_nhds
  | succ s ih =>
      simp_rw [betaFactor_succ]
      have hratio : Tendsto (fun r : ℕ ↦ (r : ℝ) / ((r : ℝ) + s + 1)) atTop (nhds 1) := by
        have hev : (fun r : ℕ ↦ (r : ℝ) / ((r : ℝ) + s + 1)) =ᶠ[atTop]
            fun r : ℕ ↦ 1 - ((s : ℝ) + 1) / ((r : ℝ) + s + 1) := by
          filter_upwards [eventually_ge_atTop 1] with r hr
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
          have hden : (r : ℝ) + s + 1 ≠ 0 := by positivity
          field_simp [hden]
          ring
        rw [tendsto_congr' hev]
        have hden_atTop : Tendsto (fun r : ℕ ↦ (r : ℝ) + s + 1) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
        have hzero : Tendsto (fun r : ℕ ↦ ((s : ℝ) + 1) / ((r : ℝ) + s + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hden_atTop
        simpa using tendsto_const_nhds.sub hzero
      simpa using ih.mul hratio

private lemma prod_real_pow_eq_pow_sum {ι : Type*} (s : Finset ι) (x : ℝ) (e : ι → ℕ) :
    (∏ j ∈ s, x ^ e j) = x ^ (∑ j ∈ s, e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add, ih]

private lemma prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ j ∈ s, 0 ≤ f j) (h1 : ∀ j ∈ s, f j ≤ 1) :
    (∏ j ∈ s, f j) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
      rw [Finset.prod_insert hj]
      have hfj0 : 0 ≤ f j := h0 j (Finset.mem_insert_self j s)
      have hfj1 : f j ≤ 1 := h1 j (Finset.mem_insert_self j s)
      have hprod0 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
      have hprod1 : (∏ i ∈ s, f i) ≤ 1 :=
        ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
      calc
        f j * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul hfj1 hprod1 hprod0 zero_le_one
        _ = 1 := one_mul 1

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, f i n) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod_nat {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun n : ℕ ↦ ∏ i ∈ s, f i n) atTop (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact tendsto_const_nhds
  | insert i s hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).mul
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma r_pow_mul_betaSumMoment_eq {r : ℕ} (hr : 1 ≤ r) (k m : ℕ) :
    (r : ℝ) ^ k * betaSumMoment r k m =
      (k ! : ℝ) * ∑ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
        ∏ j : Fin m, betaFactor r (i j) := by
  rw [betaSumMoment_eq_sum_multinomial hr k m, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_piAntidiag] at hi
  simp only [betaFactor, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [prod_real_pow_eq_pow_sum Finset.univ (r : ℝ) i, hi.1]
  have hprod_ne : (∏ j : Fin m, ((r + i j)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hprod_ne]

/-- Sharp intermediate bound $r^k \mathcal{M}_r(k, m) \le \frac{(m - 1 + k)!}{(m - 1)!}$ for
$r, m \in \mathbb{N}_{>0}$ and $k \in \mathbb{N}$. -/
theorem r_pow_mul_betaSumMoment_le_factorial_div {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) (k : ℕ) :
    (r : ℝ) ^ k * betaSumMoment r k m ≤ ((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ) := by
  rw [r_pow_mul_betaSumMoment_eq hr k m, ← factorial_mul_card_piAntidiag hm k]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc
    (∑ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
        ∏ j : Fin m, betaFactor r (i j)) ≤
      ∑ _ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact prod_le_one_real Finset.univ (fun j ↦ betaFactor r (i j))
        (fun j _ ↦ betaFactor_nonneg r (i j)) (fun j _ ↦ betaFactor_le_one hr (i j))
    _ = ((Finset.piAntidiag (Finset.univ : Finset (Fin m)) k).card : ℝ) := by simp

/-- **Proposition `\label{prop:bounds_expo}` (i) (eq. (176))**: for $k \in \mathbb{N}$,
$m \in \mathbb{N}_{>0}$, and $r \in \mathbb{N}_{>1}$ (`2 ≤ r`),
$$r^k \mathcal{M}_r(k, m) \le \left(\frac{r}{r - 1}\right)^{2 k}
\frac{(m - 1 + k)!}{(m - 1)!}.$$ -/
theorem r_pow_mul_betaSumMoment_le {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (k : ℕ) :
    (r : ℝ) ^ k * betaSumMoment r k m ≤
      ((r : ℝ) / ((r : ℝ) - 1)) ^ (2 * k) * (((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ)) := by
  have hr1 : 1 ≤ r := le_trans (by decide) hr
  have hr_cast : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hge1 : (1 : ℝ) ≤ (r : ℝ) / ((r : ℝ) - 1) := by
    rw [one_le_div (by linarith)]
    linarith
  have hpow_ge1 : (1 : ℝ) ≤ ((r : ℝ) / ((r : ℝ) - 1)) ^ (2 * k) := one_le_pow₀ hge1
  calc
    (r : ℝ) ^ k * betaSumMoment r k m ≤ ((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ) :=
      r_pow_mul_betaSumMoment_le_factorial_div hr1 hm k
    _ = 1 * (((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ)) := (one_mul _).symm
    _ ≤ ((r : ℝ) / ((r : ℝ) - 1)) ^ (2 * k) * (((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ)) :=
      mul_le_mul_of_nonneg_right hpow_ge1 (by positivity)

/-- **Proposition `\label{prop:bounds_expo}` (i) (eq. (176), explicit i.i.d. exponential form)**:
for $k \in \mathbb{N}$, $m \in \mathbb{N}_{>0}$, $r \in \mathbb{N}_{>1}$, and i.i.d. standard
exponential random variables $\mathcal{E}_1, \dots, \mathcal{E}_m$,
$$r^k \mathcal{M}_r(k, m) \le
\left(\frac{r}{r - 1}\right)^{2 k} \mathbb{E}(\mathcal{E}_1 + \dots + \mathcal{E}_m)^k.$$ -/
theorem r_pow_mul_betaSumMoment_le_moment_sum_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) {E : Fin m → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ i, HasLaw (E i) (expMeasure 1) P) (k : ℕ) :
    (r : ℝ) ^ k * betaSumMoment r k m ≤
      ((r : ℝ) / ((r : ℝ) - 1)) ^ (2 * k) * ∫ ω, (∑ i, E i ω) ^ k ∂P := by
  rw [moment_sum_expMeasure hm hindep hlaw k]
  exact r_pow_mul_betaSumMoment_le hr hm k

/-- **Proposition `\label{prop:bounds_expo}` (i) (eq. (176), i.i.d. Beta and exponential form)**:
for $k \in \mathbb{N}$, $m \in \mathbb{N}_{>0}$, $r \in \mathbb{N}_{>1}$, i.i.d.
$\mathrm{Beta}(1, r)$ variables $X_1, \dots, X_m$, and i.i.d. standard exponential variables
$\mathcal{E}_1, \dots, \mathcal{E}_m$,
$$(r : ℝ) ^ k * moment (∑ i, X i) k P ≤
  ((r : ℝ) / ((r : ℝ) - 1)) ^ (2 * k) * ∫ ω', (∑ i, E i ω') ^ k ∂P'.$$ -/
theorem r_pow_mul_moment_sum_betaMeasure_le
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {X : Fin m → Ω → ℝ} (hindepX : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (betaMeasure 1 r) P)
    {E : Fin m → Ω' → ℝ} (hindepE : iIndepFun E P')
    (hE : ∀ i, HasLaw (E i) (expMeasure 1) P') (k : ℕ) :
    (r : ℝ) ^ k * moment (∑ i, X i) k P ≤
      ((r : ℝ) / ((r : ℝ) - 1)) ^ (2 * k) * ∫ ω', (∑ i, E i ω') ^ k ∂P' := by
  rw [betaSumMoment_eq_moment_sum hindepX hX]
  exact r_pow_mul_betaSumMoment_le_moment_sum_exp hr hm hindepE hE k

/-- **Proposition `\label{prop:bounds_expo}` (ii) (eq. (180))**: the exponential upper bound in
Proposition `\label{prop:bounds_expo}` (i) is sharp as $r \to +\infty$,
$$\lim_{r \to +\infty} r^k \mathcal{M}_r(k, m) = \frac{(m - 1 + k)!}{(m - 1)!}.$$ -/
theorem tendsto_r_pow_mul_betaSumMoment {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) ^ k * betaSumMoment r k m) atTop
      (nhds (((m - 1 + k)! : ℝ) / ((m - 1)! : ℝ))) := by
  have hev : (fun r : ℕ ↦ (r : ℝ) ^ k * betaSumMoment r k m) =ᶠ[atTop]
      fun r : ℕ ↦ (k ! : ℝ) * ∑ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
        ∏ j : Fin m, betaFactor r (i j) := by
    filter_upwards [eventually_ge_atTop 1] with r hr
    exact r_pow_mul_betaSumMoment_eq hr k m
  rw [tendsto_congr' hev, ← factorial_mul_card_piAntidiag hm k]
  refine tendsto_const_nhds.mul ?_
  have hlim :
      Tendsto (fun r : ℕ ↦ ∑ i ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k,
        ∏ j : Fin m, betaFactor r (i j)) atTop
        (nhds (∑ _ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin m)) k, (1 : ℝ))) := by
    refine tendsto_finset_sum_nat _ fun i _ ↦ ?_
    simpa using tendsto_finset_prod_nat Finset.univ fun j _ ↦ tendsto_betaFactor (i j)
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hlim

/-- **Proposition `\label{prop:bounds_expo}` (ii) (eq. (180), explicit i.i.d. exponential form)**:
for $k \in \mathbb{N}$, $m \in \mathbb{N}_{>0}$, and i.i.d. standard exponential random variables
$\mathcal{E}_1, \dots, \mathcal{E}_m$,
$$\lim_{r \to +\infty} r^k \mathcal{M}_r(k, m) = \mathbb{E}(\mathcal{E}_1 + \dots +
\mathcal{E}_m)^k.$$
-/
theorem tendsto_r_pow_mul_betaSumMoment_eq_moment_sum_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 1 ≤ m) {E : Fin m → Ω → ℝ}
    (hindep : iIndepFun E P) (hlaw : ∀ i, HasLaw (E i) (expMeasure 1) P) (k : ℕ) :
    Tendsto (fun r : ℕ ↦ (r : ℝ) ^ k * betaSumMoment r k m) atTop
      (nhds (∫ ω, (∑ i, E i ω) ^ k ∂P)) := by
  rw [moment_sum_expMeasure hm hindep hlaw k]
  exact tendsto_r_pow_mul_betaSumMoment hm k

/-- **Sharp Equation (12) Bound**: dividing Proposition `\label{prop:bounds_expo}` (i) by
$r^{p - r m}$ yields the sharp numerator exponent $r^{p - r m}$ for $r \ge 2$, $m \ge 1$, and
$p \ge r m$:
$$S_r(p, m) \le \frac{p!\, r^{p - r m} (m - 1 + p - r m)!}
{m!\, (r!)^m (p - r m)!\, (r - 1)^{2(p - r m)} (m - 1)!}.$$ -/
theorem associatedStirlingSecond_le_expo_sharp
    {r p m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hpm : r * m ≤ p) :
    (Nat.stirlingSecondAssoc r p m : ℝ) ≤
      ((p ! : ℝ) * (r : ℝ) ^ (p - r * m) * ((m - 1 + (p - r * m))! : ℝ)) /
        ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ) *
          ((r : ℝ) - 1) ^ (2 * (p - r * m)) * ((m - 1)! : ℝ)) := by
  have hr1 : 1 ≤ r := le_trans (by decide) hr
  have hr_cast : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := by linarith
  have hrm1_ne : ((r : ℝ) - 1) ≠ 0 := by linarith
  set k := p - r * m
  have hmom := r_pow_mul_betaSumMoment_le hr hm k
  have hbeta_le : betaSumMoment r k m ≤
      ((r : ℝ) ^ k * ((m - 1 + k)! : ℝ)) / (((r : ℝ) - 1) ^ (2 * k) * ((m - 1)! : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hmom (pow_nonneg (by positivity : (0 : ℝ) ≤ r) k)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero k hr_ne)] at hdiv
    refine hdiv.trans_eq ?_
    rw [div_pow, show 2 * k = k + k by ring, pow_add]
    field_simp [hr_ne, hrm1_ne]
  rw [associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment hm hr1 hpm]
  have hpref_nonneg : 0 ≤ (p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * (k ! : ℝ)) := by positivity
  calc
    ((p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * (k ! : ℝ))) * betaSumMoment r k m ≤
        ((p ! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * (k ! : ℝ))) *
          (((r : ℝ) ^ k * ((m - 1 + k)! : ℝ)) /
            (((r : ℝ) - 1) ^ (2 * k) * ((m - 1)! : ℝ))) :=
      mul_le_mul_of_nonneg_left hbeta_le hpref_nonneg
    _ = ((p ! : ℝ) * (r : ℝ) ^ k * ((m - 1 + k)! : ℝ)) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (k ! : ℝ) *
            ((r : ℝ) - 1) ^ (2 * k) * ((m - 1)! : ℝ)) := by
      have hden : ((m ! : ℝ) * (r ! : ℝ) ^ m * (k ! : ℝ) *
          ((r : ℝ) - 1) ^ (2 * k) * ((m - 1)! : ℝ)) ≠ 0 := by positivity
      field_simp [hden]

/-- **Equation (12) (line 205 of `HAL_article.tex`)**: for $r \ge 2$, $m \ge 1$, and $p \ge r m$,
$$S_r(p, m) \le \frac{p!\, r^{2(p - r m)} (m - 1 + p - r m)!}
{m!\, (r!)^m (p - r m)!\, (r - 1)^{2(p - r m)} (m - 1)!}.$$ -/
theorem associatedStirlingSecond_le_expo {r p m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) (hpm : r * m ≤ p) :
    (Nat.stirlingSecondAssoc r p m : ℝ) ≤
      ((p ! : ℝ) * (r : ℝ) ^ (2 * (p - r * m)) * ((m - 1 + (p - r * m))! : ℝ)) /
        ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ) *
          ((r : ℝ) - 1) ^ (2 * (p - r * m)) * ((m - 1)! : ℝ)) := by
  have hr_cast : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hrm1_pos : 0 < (r : ℝ) - 1 := by linarith
  have hpow_rk : (r : ℝ) ^ (p - r * m) ≤ (r : ℝ) ^ (2 * (p - r * m)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  calc
    (Nat.stirlingSecondAssoc r p m : ℝ) ≤
        ((p ! : ℝ) * (r : ℝ) ^ (p - r * m) * ((m - 1 + (p - r * m))! : ℝ)) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ) *
            ((r : ℝ) - 1) ^ (2 * (p - r * m)) * ((m - 1)! : ℝ)) :=
      associatedStirlingSecond_le_expo_sharp hr hm hpm
    _ ≤ ((p ! : ℝ) * (r : ℝ) ^ (2 * (p - r * m)) * ((m - 1 + (p - r * m))! : ℝ)) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * ((p - r * m)! : ℝ) *
            ((r : ℝ) - 1) ^ (2 * (p - r * m)) * ((m - 1)! : ℝ)) := by
      gcongr

/-- **Repaired Large-$r$ Asymptotic Equivalence** (`HAL_article.tex`, lines 207–208): for
fixed $d = p - r m \in \mathbb{N}$ and $m \ge 1$, the ratio of $S_r(r m + d, m)$ to the
sharp upper bound (`associatedStirlingSecond_le_expo_sharp`, with numerator factor $r^d$)
tends to $1$ as $r \to +\infty$. -/
theorem tendsto_associatedStirlingSecond_div_expo_sharp (d m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun r : ℕ ↦
      (Nat.stirlingSecondAssoc r (r * m + d) m : ℝ) /
        ((((r * m + d)! : ℝ) * (r : ℝ) ^ d * ((m - 1 + d)! : ℝ)) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) *
            ((r : ℝ) - 1) ^ (2 * d) * ((m - 1)! : ℝ)))) atTop (𝓝 1) := by
  let L : ℝ := ((m - 1 + d)! : ℝ) / ((m - 1)! : ℝ)
  have hL_ne : L ≠ 0 := by
    dsimp only [L]
    positivity
  have hev : (fun r : ℕ ↦
      (Nat.stirlingSecondAssoc r (r * m + d) m : ℝ) /
        ((((r * m + d)! : ℝ) * (r : ℝ) ^ d * ((m - 1 + d)! : ℝ)) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) *
            ((r : ℝ) - 1) ^ (2 * d) * ((m - 1)! : ℝ)))) =ᶠ[atTop]
      fun r : ℕ ↦ (((r : ℝ) - 1) / (r : ℝ)) ^ (2 * d) *
        (((r : ℝ) ^ d * betaSumMoment r d m) / L) := by
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hr1 : 1 ≤ r := le_trans (by decide) hr
    have hr_cast : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    have hr_ne : (r : ℝ) ≠ 0 := by linarith
    have hrm1_ne : ((r : ℝ) - 1) ≠ 0 := by linarith
    rw [associatedStirlingSecond_eq_factorial_div_mul_betaSumMoment hm hr1 (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    dsimp only [L]
    have hpfac_ne : (((r * m + d)! : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hmfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hrfac_ne : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hdfac_ne : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1d_ne : (((m - 1 + d)! : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1_ne : (((m - 1)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    set P : ℝ := ((r * m + d)! : ℝ) / ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ))
    have hP_ne : P ≠ 0 := by
      dsimp only [P]
      positivity
    have hpow2 : (r : ℝ) ^ (2 * d) = (r : ℝ) ^ d * (r : ℝ) ^ d := by
      rw [show 2 * d = d + d by ring, pow_add]
    have hden_eq :
        ((((r * m + d)! : ℝ) * (r : ℝ) ^ d * ((m - 1 + d)! : ℝ)) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) *
            ((r : ℝ) - 1) ^ (2 * d) * ((m - 1)! : ℝ))) =
          P * (((r : ℝ) ^ d / ((r : ℝ) - 1) ^ (2 * d)) *
            (((m - 1 + d)! : ℝ) / ((m - 1)! : ℝ))) := by
      dsimp only [P]
      field_simp [hrm1_ne, hpfac_ne, hmfac_ne, hrfac_ne, hdfac_ne, hm1d_ne, hm1_ne]
    rw [hden_eq, mul_div_mul_left _ _ hP_ne, div_pow, hpow2]
    field_simp [hr_ne, hrm1_ne, hm1d_ne, hm1_ne]
  rw [tendsto_congr' hev]
  have hratio : Tendsto (fun r : ℕ ↦ ((r : ℝ) - 1) / (r : ℝ)) atTop (𝓝 1) := by
    have hev_sub : (fun r : ℕ ↦ ((r : ℝ) - 1) / (r : ℝ)) =ᶠ[atTop]
        fun r : ℕ ↦ 1 - (1 : ℝ) / (r : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
      field_simp [hr_pos.ne']
    rw [tendsto_congr' hev_sub]
    have hzero : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub hzero
  have hpow : Tendsto (fun r : ℕ ↦ (((r : ℝ) - 1) / (r : ℝ)) ^ (2 * d)) atTop (𝓝 1) := by
    simpa only [one_pow] using hratio.pow (2 * d)
  have hmom : Tendsto (fun r : ℕ ↦ ((r : ℝ) ^ d * betaSumMoment r d m) / L) atTop (𝓝 1) := by
    have hdiv := (tendsto_r_pow_mul_betaSumMoment hm d).div_const L
    have hlim1 : (((m - 1 + d)! : ℝ) / ((m - 1)! : ℝ)) / L = 1 := by
      dsimp only [L]
      exact div_self hL_ne
    rwa [hlim1] at hdiv
  simpa only [mul_one] using hpow.mul hmom

/-- **Limit of the Unadjusted Equation (12) Ratio** (`HAL_article.tex`, lines 205–208):
with the unadjusted numerator factor $r^{2 d}$, for $d \ge 1$ and $m \ge 1$ the ratio of
$S_r(r m + d, m)$ to the eq. (12) upper bound tends to $0$ rather than $1$ as
$r \to +\infty$. -/
theorem tendsto_associatedStirlingSecond_div_expo_eq_zero
    {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    Tendsto (fun r : ℕ ↦
      (Nat.stirlingSecondAssoc r (r * m + d) m : ℝ) /
        ((((r * m + d)! : ℝ) * (r : ℝ) ^ (2 * d) * ((m - 1 + d)! : ℝ)) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) *
            ((r : ℝ) - 1) ^ (2 * d) * ((m - 1)! : ℝ)))) atTop (𝓝 0) := by
  have h_eq : (fun r : ℕ ↦
      (Nat.stirlingSecondAssoc r (r * m + d) m : ℝ) /
        ((((r * m + d)! : ℝ) * (r : ℝ) ^ (2 * d) * ((m - 1 + d)! : ℝ)) /
          ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) *
            ((r : ℝ) - 1) ^ (2 * d) * ((m - 1)! : ℝ)))) =
      fun r : ℕ ↦ ((1 : ℝ) / (r : ℝ) ^ d) *
        ((Nat.stirlingSecondAssoc r (r * m + d) m : ℝ) /
          ((((r * m + d)! : ℝ) * (r : ℝ) ^ d * ((m - 1 + d)! : ℝ)) /
            ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) *
              ((r : ℝ) - 1) ^ (2 * d) * ((m - 1)! : ℝ)))) := by
    ext r
    rw [div_mul_div_comm, one_mul]
    congr 1
    rw [show 2 * d = d + d by ring, pow_add, div_eq_mul_inv, div_eq_mul_inv]
    ring
  rw [h_eq]
  have h_pow_atTop : Tendsto (fun r : ℕ ↦ (r : ℝ) ^ d) atTop atTop :=
    (tendsto_pow_atTop (Nat.ne_of_gt hd)).comp tendsto_natCast_atTop_atTop
  have h_inv_zero : Tendsto (fun r : ℕ ↦ (1 : ℝ) / (r : ℝ) ^ d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h_pow_atTop
  simpa only [zero_mul] using
    h_inv_zero.mul (tendsto_associatedStirlingSecond_div_expo_sharp d m hm)

/-- **Disproof of the Unadjusted Large-$r$ Equivalence** (`HAL_article.tex`, lines 205–208,
`arXiv:2601.08453v1`): the unadjusted eq. (12) upper bound (with $r^{2 d}$) is not
asymptotically equivalent to $S_r(r m + d, m)$ as $r \to +\infty$ when $d \ge 1$ (e.g.
$d = 1, m = 1$, where the ratio tends to $0 \ne 1$). -/
theorem not_tendsto_associatedStirlingSecond_div_expo :
    ¬ (∀ d m : ℕ, 1 ≤ m →
      Tendsto (fun r : ℕ ↦
        (Nat.stirlingSecondAssoc r (r * m + d) m : ℝ) /
          ((((r * m + d)! : ℝ) * (r : ℝ) ^ (2 * d) * ((m - 1 + d)! : ℝ)) /
            ((m ! : ℝ) * (r ! : ℝ) ^ m * (d ! : ℝ) *
              ((r : ℝ) - 1) ^ (2 * d) * ((m - 1)! : ℝ)))) atTop (𝓝 1)) := by
  intro h
  have h1 := h 1 1 le_rfl
  have h0 := tendsto_associatedStirlingSecond_div_expo_eq_zero (d := 1) (m := 1) le_rfl le_rfl
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

/-- Standing-hypothesis non-vacuity witness for Proposition `\label{prop:bounds_expo}`: for any
positive integer $m \ge 1$, there exists a probability space $(\Omega, P)$ carrying $m$
independent standard exponential random variables (`ProbabilityTheory.expMeasure 1`). -/
theorem exists_iid_expMeasure_witness (m : ℕ) (hm : 1 ≤ m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (E : Fin m → Ω → ℝ), iIndepFun E P ∧ ∀ i, HasLaw (E i) (expMeasure 1) P := by
  have _ := hm
  have _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨Fin m → ℝ, inferInstance, Measure.pi (fun _ : Fin m ↦ expMeasure 1), inferInstance,
    fun (i : Fin m) (ω : Fin m → ℝ) ↦ ω i, iIndepFun_pi (fun _ ↦ aemeasurable_id), fun i ↦ ?_⟩
  exact (measurePreserving_eval (fun _ : Fin m ↦ expMeasure 1) i).hasLaw

end Papers.arxiv_2601_08453
