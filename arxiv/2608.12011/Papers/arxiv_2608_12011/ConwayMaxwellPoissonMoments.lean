module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vencislav Popov, "$m$-Bell and $m$-Stirling
   numbers: Iterated binomial transforms, hyper-Bessel functions, and moments of the
   Conway--Maxwell--Poisson distribution", arXiv:2608.12011, https://arxiv.org/abs/2608.12011.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2608_12011.CarrierSystems
public import Papers.arxiv_2608_12011.DualsAndFactorials
public import Papers.arxiv_2608_12011.HyperBessel
public import Papers.arxiv_2608_12011.MBell
public import Papers.arxiv_2608_12011.MStirling

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Moments of the Conway--Maxwell--Poisson Distribution

This module formalizes the Conway--Maxwell--Poisson (CMP) probability distribution on `ℕ` and its
moment identities in terms of $m$-falling factorials, hyper-Bessel carriers, carrier-Touchard
sums, primitive $m$-Bell numbers, and generalized Dobiński sums from Vencislav Popov's preprint
(`arXiv:2608.12011`), under standard Lean axioms.

## Main definitions

* `cmpZ`: the CMP normalizing constant $Z(\lambda, \nu) = \sum_{j=0}^{\infty} \lambda^j / (j!)^\nu$.
* `cmpSummable`: the parameter validity predicate
  `(0 < nu ∧ 0 ≤ lam) ∨ (nu = 0 ∧ 0 ≤ lam ∧ lam < 1)`.
* `cmpMeasure`: the CMP probability measure on `ℕ` with weights
  $\lambda^k / ((k!)^\nu Z(\lambda, \nu))$.

## Main results

* `summable_cmpSeries`, `hasSum_cmpZ`, `cmpZ_pos`, `cmpZ_one_eq_exp`, `cmpZ_two_eq_besselI`, and
  `cmpZ_div_pow_eq_hyperBessel`: convergence, positivity, specializations to `exp` and `I_0`, and
  the hyper-Bessel normalizer identity $Z((y/m)^m, m) = C^{(m)}_0(y)$.
* `cmpMeasure_singleton`, `cmpMeasure_real_singleton`, `isProbabilityMeasure_cmpMeasure`,
  `cmpMeasure_one_eq_poissonMeasure`, `integrable_cmpMeasure_iff`, `integral_cmpMeasure`, and
  `integrable_pow_cmpMeasure`: probability measure properties, coincidence with `poissonMeasure` at
  $\nu = 1$, and integrability of all polynomial moments.
* `integral_descPochhammer_rpow_cmpMeasure` and `hasLaw_integral_descPochhammer_rpow_cmpMeasure`:
  powered factorial moments $\mathbb{E}[(X^{\underline{j}})^\nu] = \lambda^j$ for $\nu > 0$.
* `integral_mFallingFactorial_cmpMeasure` and `hasLaw_integral_mFallingFactorial_cmpMeasure`:
  $m$-falling moments $\mathbb{E}[(mX)^{\uuline{n}_m}] = y^n C^{(m)}_{n \bmod m}(y) / C^{(m)}_0(y)$,
  with specializations to $m = 1$ (Poisson) and $m = 2$ (modified Bessel).
* `pow_mul_integral_pow_cmpMeasure` and `hasLaw_pow_mul_integral_pow_cmpMeasure`: raw moments
  $m^n \mathbb{E}[X^n] = V_n(y) / C^{(m)}_0(y)$, with Touchard ($m = 1$) and mean ($m = 2, n = 1$)
  specializations.
* `pow_mul_integral_pow_cmpMeasure_unit`, `pow_mul_integral_pow_cmpMeasure_unit_eq_dobinski`, and
  their `HasLaw` counterparts: representation of scaled moments at $y = 1$ via primitive $m$-Bell
  numbers and generalized Dobiński sums, with specializations at $m = 1$ (`Nat.bell`) and $m = 2$.

## Source correspondence

* Section 8 (`\label{sec-cmp}`): `\label{eq-cmp-normalizer}`, `\label{lem-cmp-factorial}`,
  `\label{thm-cmp-falling}`, `\label{thm-cmp-moments}`, `\label{cor-cmp-mbell}`.
-/

@[expose] public section

namespace Papers.arxiv_2608_12011

open Filter Finset MeasureTheory Nat ProbabilityTheory
open scoped ENNReal NNReal Polynomial Topology

/-! ### 1. Normalizing Constant `cmpZ` and Summability -/

section Normalizer

/-- The Conway--Maxwell--Poisson normalizing series
`Z(lam, nu) = ∑' j : ℕ, lam ^ j / ((j ! : ℝ) ^ nu)`. -/
noncomputable def cmpZ (lam nu : ℝ) : ℝ :=
  ∑' j : ℕ, lam ^ j / ((j ! : ℝ) ^ nu)

/-- Definitional unfolding of `cmpZ`. -/
theorem cmpZ_def (lam nu : ℝ) :
    cmpZ lam nu = ∑' j : ℕ, lam ^ j / ((j ! : ℝ) ^ nu) := rfl

/-- Parameter domain on which the CMP series defines a convergent nonnegative distribution. -/
def cmpSummable (lam nu : ℝ) : Prop :=
  (0 < nu ∧ 0 ≤ lam) ∨ (nu = 0 ∧ 0 ≤ lam ∧ lam < 1)

/-- Definitional characterization of `cmpSummable`. -/
theorem cmpSummable_def (lam nu : ℝ) :
    cmpSummable lam nu ↔ (0 < nu ∧ 0 ≤ lam) ∨ (nu = 0 ∧ 0 ≤ lam ∧ lam < 1) := Iff.rfl

/-- Any `0 < nu` and `0 ≤ lam` satisfy `cmpSummable lam nu`. -/
theorem cmpSummable_of_pos_nu {lam nu : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam) :
    cmpSummable lam nu :=
  Or.inl ⟨hnu, hlam⟩

/-- For `nu = 0`, any `0 ≤ lam < 1` satisfies `cmpSummable lam 0`. -/
theorem cmpSummable_zero_nu {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    cmpSummable lam 0 :=
  Or.inr ⟨rfl, hlam0, hlam1⟩

/-- For `1 ≤ m` and `0 ≤ y`, the hyper-Bessel parameter `(y / m) ^ m` and `m` satisfy
`cmpSummable`. -/
theorem cmpSummable_div_pow {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 ≤ y) :
    cmpSummable ((y / m) ^ m) m :=
  Or.inl ⟨by exact_mod_cast hm, pow_nonneg (div_nonneg hy (Nat.cast_nonneg m)) m⟩

private lemma cmpSummable.nonneg_lam {lam nu : ℝ} (h : cmpSummable lam nu) : 0 ≤ lam := by
  rcases h with ⟨_, hlam⟩ | ⟨_, hlam, _⟩ <;> exact hlam

private lemma summable_cmpSeries_of_pos_nu {r nu : ℝ} (hnu : 0 < nu) (hr : 0 ≤ r) :
    Summable (fun j : ℕ ↦ r ^ j / ((j ! : ℝ) ^ nu)) := by
  let b : ℝ := (2 * r) ^ nu⁻¹
  have hb_nonneg : 0 ≤ b := by positivity
  have hb_pow : b ^ nu = 2 * r := Real.rpow_inv_rpow (by positivity) hnu.ne'
  have htend : Tendsto (fun j : ℕ ↦ b ^ j / (j ! : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial b).tendsto_atTop_zero
  have hev : ∀ᶠ j : ℕ in atTop, b ^ j / (j ! : ℝ) ≤ 1 :=
    ((tendsto_order.mp htend).2 1 zero_lt_one).mono fun _ hj ↦ hj.le
  refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
  filter_upwards [hev] with j hj
  have h1 : (b ^ j / (j ! : ℝ)) ^ nu ≤ (1 : ℝ) ^ nu :=
    Real.rpow_le_rpow (by positivity) hj hnu.le
  rw [Real.one_rpow, Real.div_rpow (by positivity) (by positivity)] at h1
  have hb_j : (b ^ j) ^ nu = (2 : ℝ) ^ j * r ^ j := by
    rw [← Real.rpow_natCast_mul hb_nonneg j nu, mul_comm (j : ℝ) nu,
      Real.rpow_mul_natCast hb_nonneg, hb_pow, mul_pow]
  rw [hb_j] at h1
  have hle : r ^ j / ((j ! : ℝ) ^ nu) ≤ (1 / 2 : ℝ) ^ j := by
    rw [one_div, inv_pow, ← one_div, le_div_iff₀ (by positivity)]
    rwa [div_mul_eq_mul_div, mul_comm (r ^ j)]
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle

/-- Summability of the CMP normalizing series under `cmpSummable lam nu`. -/
theorem summable_cmpSeries {lam nu : ℝ} (h : cmpSummable lam nu) :
    Summable (fun j : ℕ ↦ lam ^ j / ((j ! : ℝ) ^ nu)) := by
  rcases h with ⟨hnu, hlam⟩ | ⟨rfl, hlam0, hlam1⟩
  · exact summable_cmpSeries_of_pos_nu hnu hlam
  · simp only [Real.rpow_zero, div_one]
    exact summable_geometric_of_lt_one hlam0 hlam1

/-- `HasSum` characterization of `cmpZ lam nu` under `cmpSummable lam nu`. -/
theorem hasSum_cmpZ {lam nu : ℝ} (h : cmpSummable lam nu) :
    HasSum (fun j : ℕ ↦ lam ^ j / ((j ! : ℝ) ^ nu)) (cmpZ lam nu) := by
  rw [cmpZ_def]
  exact (summable_cmpSeries h).hasSum

/-- Lower bound `1 ≤ cmpZ lam nu` under `cmpSummable lam nu`. -/
theorem one_le_cmpZ {lam nu : ℝ} (h : cmpSummable lam nu) : 1 ≤ cmpZ lam nu := by
  have hlam : 0 ≤ lam := h.nonneg_lam
  have hs := hasSum_cmpZ h
  simpa using le_hasSum hs 0 fun _ _ ↦ by positivity

/-- Strict positivity `0 < cmpZ lam nu` under `cmpSummable lam nu`. -/
theorem cmpZ_pos {lam nu : ℝ} (h : cmpSummable lam nu) : 0 < cmpZ lam nu :=
  zero_lt_one.trans_le (one_le_cmpZ h)

/-- At `nu = 1`, `cmpZ lam 1 = Real.exp lam` for all `lam : ℝ`. -/
theorem cmpZ_one_eq_exp (lam : ℝ) : cmpZ lam 1 = Real.exp lam := by
  rw [cmpZ_def, Real.exp_eq_exp_ℝ, ← (NormedSpace.expSeries_div_hasSum_exp lam).tsum_eq]
  exact tsum_congr fun j ↦ by simp

/-- At `nu = 2` and `0 ≤ lam`, `cmpZ lam 2 = Real.besselI 0 (2 * Real.sqrt lam)`. -/
theorem cmpZ_two_eq_besselI {lam : ℝ} (hlam : 0 ≤ lam) :
    cmpZ lam 2 = Real.besselI 0 (2 * Real.sqrt lam) := by
  rw [cmpZ_def, show (Real.besselI 0 (2 * Real.sqrt lam)) =
      Real.besselI ((0 : ℕ) : ℝ) (2 * Real.sqrt lam) by simp,
    ← (Real.hasSum_besselI_natCast 0 (2 * Real.sqrt lam)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  have hnum : (2 * Real.sqrt lam / 2) ^ (2 * j + 0) = lam ^ j := by
    rw [add_zero, mul_div_cancel_left₀ _ two_ne_zero, pow_mul, Real.sq_sqrt hlam]
  have hden : (j ! : ℝ) * ((j + 0)! : ℝ) = (j ! : ℝ) ^ (2 : ℝ) := by
    rw [add_zero, Real.rpow_two, sq]
  rw [hnum, hden]

/-- Normalizer identity (`eq-cmp-normalizer`): for `1 ≤ m` and `y : ℝ`,
`cmpZ ((y / m) ^ m) m = hyperBessel m 0 y`. -/
theorem cmpZ_div_pow_eq_hyperBessel {m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    cmpZ ((y / m) ^ m) m = hyperBessel m 0 y := by
  rw [cmpZ_def, hyperBessel_zero_right hm]
  refine tsum_congr fun j ↦ ?_
  rw [← pow_mul, Real.rpow_natCast]

/-- Strict positivity `0 < hyperBessel m 0 y` for `1 ≤ m` and `0 ≤ y`. -/
theorem hyperBessel_zero_pos {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 ≤ y) :
    0 < hyperBessel m 0 y := by
  rw [← cmpZ_div_pow_eq_hyperBessel hm y]
  exact cmpZ_pos (cmpSummable_div_pow hm hy)

end Normalizer

/-! ### 2. The CMP Measure on `ℕ` and Polynomial Integrability -/

section CMPMeasure

/-- The Conway--Maxwell--Poisson probability measure on `ℕ` with parameters `(lam, nu)`. -/
noncomputable def cmpMeasure (lam nu : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) • Measure.dirac k

/-- Definitional unfolding of `cmpMeasure`. -/
theorem cmpMeasure_def (lam nu : ℝ) :
    cmpMeasure lam nu =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) • Measure.dirac k := rfl

/-- Singleton measure under `cmpMeasure`. -/
theorem cmpMeasure_singleton (lam nu : ℝ) (k : ℕ) :
    cmpMeasure lam nu {k} = ENNReal.ofReal (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) := by
  rw [cmpMeasure_def, Measure.sum_smul_dirac_singleton]

/-- Real-valued singleton probability under `cmpMeasure` on the valid domain `cmpSummable`. -/
theorem cmpMeasure_real_singleton {lam nu : ℝ} (h : cmpSummable lam nu) (k : ℕ) :
    (cmpMeasure lam nu).real {k} = lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu) := by
  have hlam : 0 ≤ lam := h.nonneg_lam
  have hZ : 0 < cmpZ lam nu := cmpZ_pos h
  rw [measureReal_def, cmpMeasure_singleton, ENNReal.toReal_ofReal (by positivity)]

/-- `cmpMeasure lam nu` is a probability measure whenever `cmpSummable lam nu` holds. -/
theorem isProbabilityMeasure_cmpMeasure {lam nu : ℝ} (h : cmpSummable lam nu) :
    IsProbabilityMeasure (cmpMeasure lam nu) := by
  have hlam : 0 ≤ lam := h.nonneg_lam
  have hZ : 0 < cmpZ lam nu := cmpZ_pos h
  have hsum : HasSum (fun k : ℕ ↦ lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) 1 := by
    have hs := (hasSum_cmpZ h).div_const (cmpZ lam nu)
    rw [div_self hZ.ne'] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [div_div]
  rw [cmpMeasure_def]
  exact hsum.isProbabilityMeasure_sum_dirac fun _ ↦ by positivity

/-- At `nu = 1`, `cmpMeasure (r : ℝ) 1` coincides with `ProbabilityTheory.poissonMeasure r`. -/
theorem cmpMeasure_one_eq_poissonMeasure (r : ℝ≥0) :
    cmpMeasure (r : ℝ) 1 = poissonMeasure r := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [cmpMeasure_singleton, poissonMeasure_singleton, cmpZ_one_eq_exp, Real.rpow_one,
    Real.exp_neg, ← div_eq_inv_mul, div_div, mul_comm (k ! : ℝ) (Real.exp (r : ℝ)), ← div_div]

/-- Integrability criterion with respect to `cmpMeasure lam nu`. -/
theorem integrable_cmpMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {lam nu : ℝ} (h : cmpSummable lam nu) {f : ℕ → E} :
    Integrable f (cmpMeasure lam nu) ↔
      Summable (fun k : ℕ ↦ (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) * ‖f k‖) := by
  have hlam : 0 ≤ lam := h.nonneg_lam
  have hZ : 0 < cmpZ lam nu := cmpZ_pos h
  rw [cmpMeasure_def, integrable_sum_dirac_iff (by simp)]
  congrm Summable (fun k ↦ ?_ * _)
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- `HasSum` integral formula with respect to `cmpMeasure lam nu`. -/
theorem hasSum_integral_cmpMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {lam nu : ℝ} (h : cmpSummable lam nu) {f : ℕ → E}
    (hf : Integrable f (cmpMeasure lam nu)) :
    HasSum (fun k : ℕ ↦ (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) • f k)
      (∫ k, f k ∂(cmpMeasure lam nu)) := by
  have hlam : 0 ≤ lam := h.nonneg_lam
  have hZ : 0 < cmpZ lam nu := cmpZ_pos h
  have heq : (fun k : ℕ ↦ (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) • f k) =
      fun k : ℕ ↦
        (ENNReal.ofReal (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu))).toReal • f k := by
    ext k
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [cmpMeasure_def, heq]
  apply hasSum_integral_sum_dirac (by simp)
  convert (integrable_cmpMeasure_iff h).1 hf using 2 with k
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- Integral formula with respect to `cmpMeasure lam nu` into any finite-dimensional real normed
space (in particular `ℝ`), without requiring an explicit integrability proof. -/
theorem integral_cmpMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {lam nu : ℝ} (h : cmpSummable lam nu) (f : ℕ → E) :
    ∫ k, f k ∂(cmpMeasure lam nu) =
      ∑' k : ℕ, (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) • f k := by
  have hlam : 0 ≤ lam := h.nonneg_lam
  have hZ : 0 < cmpZ lam nu := cmpZ_pos h
  rw [cmpMeasure_def, integral_sum_dirac (by simp)]
  congr with k
  rw [ENNReal.toReal_ofReal (by positivity)]

private lemma summable_pow_mul_cmpSeries {lam nu : ℝ} (h : cmpSummable lam nu) (n : ℕ) :
    Summable (fun k : ℕ ↦ (k : ℝ) ^ n * (lam ^ k / ((k ! : ℝ) ^ nu))) := by
  rcases h with ⟨hnu, hlam⟩ | ⟨rfl, hlam0, hlam1⟩
  · have hdom : Summable (fun k : ℕ ↦
        (n ! : ℝ) * ((Real.exp 1 * lam) ^ k / ((k ! : ℝ) ^ nu))) :=
      (summable_cmpSeries_of_pos_nu hnu (by positivity)).mul_left (n ! : ℝ)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hdom
    have hpow : (k : ℝ) ^ n / (n ! : ℝ) ≤ Real.exp (k : ℝ) :=
      Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) n
    have hexp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
      simp [← Real.exp_nat_mul]
    rw [hexp] at hpow
    have hkn : (k : ℝ) ^ n ≤ (n ! : ℝ) * (Real.exp 1) ^ k := by
      rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hpow
    calc
      (k : ℝ) ^ n * (lam ^ k / ((k ! : ℝ) ^ nu))
          ≤ ((n ! : ℝ) * (Real.exp 1) ^ k) * (lam ^ k / ((k ! : ℝ) ^ nu)) := by
            gcongr
      _ = (n ! : ℝ) * ((Real.exp 1 * lam) ^ k / ((k ! : ℝ) ^ nu)) := by
            rw [mul_pow]; ring
  · simp only [Real.rpow_zero, div_one]
    exact summable_pow_mul_geometric_of_norm_lt_one n (by simpa [Real.norm_of_nonneg hlam0]
      using hlam1)

/-- All power functions `k ↦ (k : ℝ) ^ n` are integrable with respect to `cmpMeasure lam nu` on
the valid domain `cmpSummable lam nu`. -/
theorem integrable_pow_cmpMeasure {lam nu : ℝ} (h : cmpSummable lam nu) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) (cmpMeasure lam nu) := by
  have hZ : 0 < cmpZ lam nu := cmpZ_pos h
  rw [integrable_cmpMeasure_iff h]
  have heq : (fun k : ℕ ↦ (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) * ‖(k : ℝ) ^ n‖) =
      fun k : ℕ ↦ (cmpZ lam nu)⁻¹ * ((k : ℝ) ^ n * (lam ^ k / ((k ! : ℝ) ^ nu))) := by
    ext k
    rw [Real.norm_of_nonneg (by positivity)]
    ring
  rw [heq]
  exact (summable_pow_mul_cmpSeries h n).mul_left (cmpZ lam nu)⁻¹

/-- All power functions `k ↦ (k : ℝ) ^ n` are integrable with respect to `cmpMeasure lam nu` when
`0 < nu` and `0 ≤ lam`. -/
theorem integrable_pow_cmpMeasure_of_pos_nu {lam nu : ℝ} (hnu : 0 < nu) (hlam : 0 ≤ lam)
    (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ n) (cmpMeasure lam nu) :=
  integrable_pow_cmpMeasure (cmpSummable_of_pos_nu hnu hlam) n

/-- Every polynomial `p : ℝ[X]` evaluated at `(k : ℝ)` is integrable with respect to
`cmpMeasure lam nu` under `cmpSummable lam nu`. -/
theorem integrable_poly_eval_cmpMeasure {lam nu : ℝ} (h : cmpSummable lam nu) (p : ℝ[X]) :
    Integrable (fun k : ℕ ↦ p.eval (k : ℝ)) (cmpMeasure lam nu) := by
  have heq : (fun k : ℕ ↦ p.eval (k : ℝ)) =
      fun k : ℕ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (k : ℝ) ^ i := by
    ext k
    rw [Polynomial.eval_eq_sum_range]
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_pow_cmpMeasure h i).const_mul (p.coeff i)

private lemma integral_hasLaw_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {μ : Measure ℕ} (hX : HasLaw X μ P) (f : ℕ → ℝ) :
    ∫ ω, f (X ω) ∂P = ∫ k : ℕ, f k ∂μ :=
  hX.integral_comp .of_discrete

end CMPMeasure

/-! ### 3. Powered Factorial Moments (`lem-cmp-factorial`) -/

section PoweredFactorialMoments

private lemma integral_descPochhammer_rpow_cmpMeasure_of_nonneg {lam nu : ℝ}
    (hnu : 0 < nu) (hlam : 0 ≤ lam) (j : ℕ) :
    ∫ k : ℕ, ((descPochhammer ℝ j).eval (k : ℝ)) ^ nu ∂(cmpMeasure lam nu) = lam ^ j := by
  have hs : cmpSummable lam nu := cmpSummable_of_pos_nu hnu hlam
  have hZ : 0 < cmpZ lam nu := cmpZ_pos hs
  rw [integral_cmpMeasure hs]
  let term : ℕ → ℝ := fun k ↦
    (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) * ((descPochhammer ℝ j).eval (k : ℝ)) ^ nu
  have hterm_eq : (fun k : ℕ ↦
      (lam ^ k / ((k ! : ℝ) ^ nu * cmpZ lam nu)) • ((descPochhammer ℝ j).eval (k : ℝ)) ^ nu) =
      term := funext fun _ ↦ smul_eq_mul _ _
  rw [hterm_eq]
  have hlt : ∀ k : ℕ, k < j → term k = 0 := fun k hk ↦ by
    dsimp only [term]
    rw [descPochhammer_eval_natCast_of_lt hk, Real.zero_rpow hnu.ne', mul_zero]
  have hshift : ∀ i : ℕ, term (i + j) =
      (lam ^ j / cmpZ lam nu) * (lam ^ i / ((i ! : ℝ) ^ nu)) := fun i ↦ by
    dsimp only [term]
    rw [descPochhammer_eval_eq_descFactorial]
    have hfac_nat : i ! * (i + j).descFactorial j = (i + j)! := by
      simpa [Nat.add_sub_cancel] using Nat.factorial_mul_descFactorial (Nat.le_add_left j i)
    have hdf_pos : 0 < (i + j).descFactorial j := by
      by_contra h0
      have h0' : (i + j).descFactorial j = 0 := by omega
      rw [h0', mul_zero] at hfac_nat
      exact (Nat.factorial_ne_zero (i + j)) hfac_nat.symm
    have hfac_real : ((i + j)! : ℝ) = (i ! : ℝ) * ((i + j).descFactorial j : ℝ) := by
      exact_mod_cast hfac_nat.symm
    have hfac_rpow : ((i + j)! : ℝ) ^ nu =
        (i ! : ℝ) ^ nu * ((i + j).descFactorial j : ℝ) ^ nu := by
      rw [hfac_real, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hdf_rpow_ne : ((i + j).descFactorial j : ℝ) ^ nu ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hdf_pos) nu).ne'
    have hifac_rpow_ne : (i ! : ℝ) ^ nu ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos i)) nu).ne'
    rw [hfac_rpow, pow_add]
    field_simp [hZ.ne', hdf_rpow_ne, hifac_rpow_ne]
  have hsum_shift : HasSum (fun i : ℕ ↦ term (i + j)) (lam ^ j) := by
    have h1 := (hasSum_cmpZ hs).mul_left (lam ^ j / cmpZ lam nu)
    rw [div_mul_cancel₀ _ hZ.ne'] at h1
    exact h1.congr_fun hshift
  have hsum : HasSum term (lam ^ j) := by
    have hzero : ∑ k ∈ Finset.range j, term k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hlt k (Finset.mem_range.mp hk)
    rw [← hasSum_nat_add_iff' j, hzero, sub_zero]
    exact hsum_shift
  exact hsum.tsum_eq

/-- Powered factorial moments of the CMP distribution (`lem-cmp-factorial`): for `0 < nu`,
`0 < lam`, and `j : ℕ`,
`∫ k, ((descPochhammer ℝ j).eval (k : ℝ)) ^ nu ∂(cmpMeasure lam nu) = lam ^ j`. -/
theorem integral_descPochhammer_rpow_cmpMeasure {lam nu : ℝ} (hnu : 0 < nu) (hlam : 0 < lam)
    (j : ℕ) :
    ∫ k : ℕ, ((descPochhammer ℝ j).eval (k : ℝ)) ^ nu ∂(cmpMeasure lam nu) = lam ^ j :=
  integral_descPochhammer_rpow_cmpMeasure_of_nonneg hnu hlam.le j

/-- Random-variable (`HasLaw`) form of `lem-cmp-factorial`: for `0 < nu`, `0 < lam`, and
`X` distributed as `cmpMeasure lam nu`,
`∫ ω, ((descPochhammer ℝ j).eval (X ω : ℝ)) ^ nu ∂P = lam ^ j`. -/
theorem hasLaw_integral_descPochhammer_rpow_cmpMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {lam nu : ℝ} (hnu : 0 < nu) (hlam : 0 < lam)
    (hX : HasLaw X (cmpMeasure lam nu) P) (j : ℕ) :
    ∫ ω, ((descPochhammer ℝ j).eval (X ω : ℝ)) ^ nu ∂P = lam ^ j := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ ((descPochhammer ℝ j).eval (k : ℝ)) ^ nu)]
  exact integral_descPochhammer_rpow_cmpMeasure hnu hlam j

end PoweredFactorialMoments

/-! ### 4. Generalized $m$-Falling Moments (`thm-cmp-falling`) -/

section FallingMoments

private lemma mFallingFactorial_eval_mul {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (x : ℝ) :
    (mFallingFactorial ℝ m n).eval ((m : ℝ) * x) =
      (m : ℝ) ^ n * ((descPochhammer ℝ (n / m)).eval x) ^ m *
        (x - ((n / m : ℕ) : ℝ)) ^ (n % m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mFallingFactorial_succ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, ih]
    have hmul : (m : ℝ) * x - ((m * (n / m) : ℕ) : ℝ) =
        (m : ℝ) * (x - ((n / m : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hmul]
    set q := n / m
    set r := n % m
    have hr_lt : r < m := Nat.mod_lt n hm
    have hdm : m * q + r = n := Nat.div_add_mod n m
    by_cases hr1 : r + 1 < m
    · have hq' : (n + 1) / m = q := by
        rw [show n + 1 = m * q + (r + 1) by omega, Nat.mul_add_div hm,
          Nat.div_eq_of_lt hr1, add_zero]
      have hr' : (n + 1) % m = r + 1 := by
        rw [show n + 1 = m * q + (r + 1) by omega, Nat.add_mod, Nat.mul_mod_right,
          zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr1]
      rw [hq', hr', pow_succ (m : ℝ) n, pow_succ (x - (q : ℝ)) r]
      ring
    · have hrm : r + 1 = m := by omega
      have hq' : (n + 1) / m = q + 1 := by
        rw [show n + 1 = m * (q + 1) by rw [Nat.mul_add, mul_one]; omega,
          Nat.mul_div_right _ hm]
      have hr' : (n + 1) % m = 0 := by
        rw [show n + 1 = m * (q + 1) by rw [Nat.mul_add, mul_one]; omega,
          Nat.mul_mod_right]
      rw [hq', hr', pow_zero, mul_one, descPochhammer_succ_eval, mul_pow, pow_succ (m : ℝ) n]
      have hpow_m : (x - (q : ℝ)) ^ r * (x - (q : ℝ)) = (x - (q : ℝ)) ^ m := by
        rw [← pow_succ, hrm]
      linear_combination (m : ℝ) ^ n * (m : ℝ) * ((descPochhammer ℝ q).eval x) ^ m * hpow_m

/-- Generalized $m$-falling moments of the CMP distribution (`thm-cmp-falling`): for `1 ≤ m`,
`0 < y`, and `n : ℕ`,
`∫ k, (mFallingFactorial ℝ m n).eval (m * k : ℝ) ∂(cmpMeasure ((y / m) ^ m) m) =`
`y ^ n * (hyperBessel m (n % m) y / hyperBessel m 0 y)`. -/
theorem integral_mFallingFactorial_cmpMeasure {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y)
    (n : ℕ) :
    ∫ k : ℕ, (mFallingFactorial ℝ m n).eval (m * k : ℝ) ∂(cmpMeasure ((y / m) ^ m) m) =
      y ^ n * (hyperBessel m (n % m) y / hyperBessel m 0 y) := by
  let lam : ℝ := (y / m) ^ m
  have hs : cmpSummable lam m := cmpSummable_div_pow hm hy.le
  have hZ : cmpZ lam m = hyperBessel m 0 y := cmpZ_div_pow_eq_hyperBessel hm y
  have hZ_pos : 0 < hyperBessel m 0 y := hyperBessel_zero_pos hm hy.le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_cmpMeasure hs]
  let term : ℕ → ℝ := fun k ↦
    (lam ^ k / ((k ! : ℝ) ^ (m : ℝ) * cmpZ lam m)) *
      (mFallingFactorial ℝ m n).eval (m * k : ℝ)
  have hterm_eq : (fun k : ℕ ↦
      (lam ^ k / ((k ! : ℝ) ^ (m : ℝ) * cmpZ lam m)) •
        (mFallingFactorial ℝ m n).eval (m * k : ℝ)) = term :=
    funext fun _ ↦ smul_eq_mul _ _
  rw [hterm_eq]
  set q := n / m
  set r := n % m
  have hr_lt : r < m := Nat.mod_lt n hm
  have hdm : m * q + r = n := Nat.div_add_mod n m
  have hlt : ∀ k : ℕ, k < q → term k = 0 := fun k hk ↦ by
    dsimp only [term]
    rw [mFallingFactorial_eval_mul hm n (k : ℝ),
      descPochhammer_eval_natCast_of_lt hk, zero_pow (by omega : m ≠ 0), mul_zero, zero_mul,
      mul_zero]
  have hshift : ∀ i : ℕ, term (i + q) =
      ((m : ℝ) ^ r * y ^ (m * q) / hyperBessel m 0 y) *
        ((i : ℝ) ^ r * (y / m) ^ (m * i) / ((i ! : ℝ) ^ m)) := fun i ↦ by
    dsimp only [term]
    rw [hZ, mFallingFactorial_eval_mul hm n ((i + q : ℕ) : ℝ),
      descPochhammer_eval_eq_descFactorial, Real.rpow_natCast]
    have hfac_nat : i ! * (i + q).descFactorial q = (i + q)! := by
      simpa [Nat.add_sub_cancel] using Nat.factorial_mul_descFactorial (Nat.le_add_left q i)
    have hdf_pos : 0 < (i + q).descFactorial q := by
      by_contra h0
      have h0' : (i + q).descFactorial q = 0 := by omega
      rw [h0', mul_zero] at hfac_nat
      exact (Nat.factorial_ne_zero (i + q)) hfac_nat.symm
    have hfac_m : ((i + q)! : ℝ) ^ m =
        (i ! : ℝ) ^ m * ((i + q).descFactorial q : ℝ) ^ m := by
      have hfac_real : ((i + q)! : ℝ) = (i ! : ℝ) * ((i + q).descFactorial q : ℝ) := by
        exact_mod_cast hfac_nat.symm
      rw [hfac_real, mul_pow]
    have hsub : ((i + q : ℕ) : ℝ) - (q : ℝ) = (i : ℝ) := by push_cast; ring
    have hlam_q : (m : ℝ) ^ (m * q) * lam ^ q = y ^ (m * q) := by
      dsimp only [lam]
      rw [← pow_mul, ← mul_pow, mul_div_cancel₀ _ hm_ne]
    have hlam_i : lam ^ i = (y / m) ^ (m * i) := by
      dsimp only [lam]; rw [← pow_mul]
    have hdf_m_ne : ((i + q).descFactorial q : ℝ) ^ m ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr hdf_pos.ne')
    have hifac_m_ne : (i ! : ℝ) ^ m ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
    have hm_n : (m : ℝ) ^ n = (m : ℝ) ^ (m * q) * (m : ℝ) ^ r := by
      conv_lhs => rw [← hdm, pow_add]
    rw [hfac_m, hsub, pow_add lam i q, hm_n]
    calc
      (lam ^ i * lam ^ q /
            ((i ! : ℝ) ^ m * ((i + q).descFactorial q : ℝ) ^ m * hyperBessel m 0 y)) *
          ((m : ℝ) ^ (m * q) * (m : ℝ) ^ r * ((i + q).descFactorial q : ℝ) ^ m * (i : ℝ) ^ r)
          = ((m : ℝ) ^ r * ((m : ℝ) ^ (m * q) * lam ^ q) / hyperBessel m 0 y) *
              ((i : ℝ) ^ r * lam ^ i / (i ! : ℝ) ^ m) := by
            field_simp [hZ_pos.ne', hdf_m_ne, hifac_m_ne]
      _ = ((m : ℝ) ^ r * y ^ (m * q) / hyperBessel m 0 y) *
            ((i : ℝ) ^ r * (y / m) ^ (m * i) / ((i ! : ℝ) ^ m)) := by
          rw [hlam_q, hlam_i]
  have hsum_shift : HasSum (fun i : ℕ ↦ term (i + q))
      (y ^ n * (hyperBessel m r y / hyperBessel m 0 y)) := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · have hnq : n = m * q := by omega
      have hterm0 : (fun i : ℕ ↦ term (i + q)) = fun i : ℕ ↦
          (y ^ n / hyperBessel m 0 y) * ((y / m) ^ (m * i) / ((i ! : ℝ) ^ m)) := by
        ext i
        rw [hshift i, hr0, pow_zero, pow_zero, one_mul, one_mul, hnq]
      rw [hterm0, hr0, div_self hZ_pos.ne', mul_one]
      have h1 := (hasSum_hyperBessel_zero hm y).mul_left (y ^ n / hyperBessel m 0 y)
      rwa [div_mul_cancel₀ _ hZ_pos.ne'] at h1
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have h0 : term q = 0 := by
        simpa using (hshift 0).trans
          (by rw [Nat.cast_zero, zero_pow hr0, zero_mul, zero_div, mul_zero])
      have hstep : (fun k : ℕ ↦ term ((k + 1) + q)) = fun k : ℕ ↦
          (y ^ n / hyperBessel m 0 y) *
            ((y / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))) := by
        ext k
        rw [hshift (k + 1)]
        have hfac_split : ((k + 1)! : ℝ) ^ m =
            ((k + 1 : ℕ) : ℝ) ^ r * (k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r) := by
          conv_lhs => rw [← Nat.add_sub_cancel' hr_lt.le, pow_add]
          nth_rw 1 [Nat.factorial_succ, Nat.cast_mul, mul_pow]
        have hpow_split : (y / m) ^ (m * (k + 1)) =
            (y / m) ^ r * (y / m) ^ (m * k + (m - r)) := by
          rw [← pow_add,
            show r + (m * k + (m - r)) = m * (k + 1) by rw [Nat.mul_add, mul_one]; omega]
        have hyn : ((m : ℝ) ^ r * y ^ (m * q)) * (y / m) ^ r = y ^ n := by
          rw [div_pow, mul_comm ((m : ℝ) ^ r), mul_assoc, mul_div_cancel₀ _ (pow_ne_zero r hm_ne),
            ← pow_add, hdm]
        have hk1_ne : ((k + 1 : ℕ) : ℝ) ^ r ≠ 0 :=
          pow_ne_zero r (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
        have hfac_ne : (k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r) ≠ 0 :=
          mul_ne_zero (pow_ne_zero r (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
            (pow_ne_zero (m - r) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))))
        rw [hfac_split, hpow_split]
        calc
          ((m : ℝ) ^ r * y ^ (m * q) / hyperBessel m 0 y) *
              (((k + 1 : ℕ) : ℝ) ^ r * ((y / m) ^ r * (y / m) ^ (m * k + (m - r))) /
                (((k + 1 : ℕ) : ℝ) ^ r * (k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r)))
              = (((m : ℝ) ^ r * y ^ (m * q) * (y / m) ^ r) / hyperBessel m 0 y) *
                  ((y / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))) := by
                field_simp [hZ_pos.ne', hk1_ne, hfac_ne]
          _ = (y ^ n / hyperBessel m 0 y) *
                ((y / m) ^ (m * k + (m - r)) / ((k ! : ℝ) ^ r * ((k + 1)! : ℝ) ^ (m - r))) := by
              rw [hyn]
      have hsucc : HasSum (fun k : ℕ ↦ term ((k + 1) + q))
          (y ^ n * (hyperBessel m r y / hyperBessel m 0 y)) := by
        rw [hstep]
        have h1 := (hasSum_hyperBessel_of_pos_of_lt hr1 hr_lt y).mul_left
          (y ^ n / hyperBessel m 0 y)
        simpa [mul_div_assoc', div_mul_eq_mul_div] using h1
      rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one, zero_add, h0, sub_zero]
      exact hsucc
  have hsum : HasSum term (y ^ n * (hyperBessel m r y / hyperBessel m 0 y)) := by
    have hzero : ∑ k ∈ Finset.range q, term k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ hlt k (Finset.mem_range.mp hk)
    rw [← hasSum_nat_add_iff' q, hzero, sub_zero]
    exact hsum_shift
  exact hsum.tsum_eq

/-- Random-variable (`HasLaw`) form of `thm-cmp-falling`: for `1 ≤ m`, `0 < y`, and
`X` distributed as `cmpMeasure ((y / m) ^ m) m`,
`∫ ω, (mFallingFactorial ℝ m n).eval (m * X ω : ℝ) ∂P =`
`y ^ n * (hyperBessel m (n % m) y / hyperBessel m 0 y)`. -/
theorem hasLaw_integral_mFallingFactorial_cmpMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y)
    (hX : HasLaw X (cmpMeasure ((y / m) ^ m) m) P) (n : ℕ) :
    ∫ ω, (mFallingFactorial ℝ m n).eval (m * X ω : ℝ) ∂P =
      y ^ n * (hyperBessel m (n % m) y / hyperBessel m 0 y) := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (mFallingFactorial ℝ m n).eval (m * k : ℝ))]
  exact integral_mFallingFactorial_cmpMeasure hm hy n

/-- `m = 1` specialization of `thm-cmp-falling` for `cmpMeasure y 1`. -/
theorem integral_descPochhammer_cmpMeasure_one {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∫ k : ℕ, (descPochhammer ℝ n).eval (k : ℝ) ∂(cmpMeasure y 1) = y ^ n := by
  have h := integral_mFallingFactorial_cmpMeasure (m := 1) le_rfl hy n
  have hZ : hyperBessel 1 0 y ≠ 0 := (hyperBessel_zero_pos le_rfl hy.le).ne'
  simp only [div_one, pow_one, Nat.cast_one, one_mul, Nat.mod_one,
    mFallingFactorial_one_eq_descPochhammer, div_self hZ, mul_one] at h
  exact h

/-- `m = 1` specialization of `thm-cmp-falling` for `ProbabilityTheory.poissonMeasure r`. -/
theorem integral_descPochhammer_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    ∫ k : ℕ, (descPochhammer ℝ n).eval (k : ℝ) ∂(poissonMeasure r) = (r : ℝ) ^ n := by
  rcases eq_or_lt_of_le r.2 with hr0 | hr_pos
  · have hr_eq : r = 0 := NNReal.coe_eq_zero.mp hr0.symm
    subst hr_eq
    rw [← cmpMeasure_one_eq_poissonMeasure]
    simp only [NNReal.coe_zero]
    rw [integral_cmpMeasure (cmpSummable_of_pos_nu one_pos le_rfl)]
    simp only [cmpZ_one_eq_exp, Real.exp_zero, Real.rpow_one, mul_one, smul_eq_mul]
    rw [tsum_eq_single 0]
    · cases n <;> simp
    · intro k hk; simp [zero_pow hk]
  · rw [← cmpMeasure_one_eq_poissonMeasure]
    simpa using integral_descPochhammer_cmpMeasure_one hr_pos n

/-- Random-variable (`HasLaw`) form of the Poisson falling-factorial moment identity. -/
theorem hasLaw_integral_descPochhammer_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) (n : ℕ) :
    ∫ ω, (descPochhammer ℝ n).eval (X ω : ℝ) ∂P = (r : ℝ) ^ n := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (descPochhammer ℝ n).eval (k : ℝ))]
  exact integral_descPochhammer_poissonMeasure r n

/-- `m = 2` specialization of `thm-cmp-falling` for even and odd `n`. -/
theorem integral_mFallingFactorial_two_cmpMeasure {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∫ k : ℕ, (mFallingFactorial ℝ 2 n).eval (2 * k : ℝ) ∂(cmpMeasure ((y / 2) ^ 2) 2) =
      if Even n then y ^ n else y ^ n * Real.besselI 1 y / Real.besselI 0 y := by
  have h := integral_mFallingFactorial_cmpMeasure (m := 2) (by decide) hy n
  have hI0 : Real.besselI 0 y ≠ 0 := (Real.besselI_zero_left_pos y).ne'
  simp only [Nat.cast_ofNat] at h
  rw [h, hyperBessel_two_zero]
  rcases Nat.even_or_odd n with hn | hn
  · have hmod : n % 2 = 0 := Nat.even_iff.mp hn
    rw [ite_eq_left hn, hmod, hyperBessel_two_zero, div_self hI0, mul_one]
  · have hmod : n % 2 = 1 := Nat.odd_iff.mp hn
    rw [ite_eq_right (Nat.not_even_iff_odd.mpr hn), hmod, hyperBessel_two_one, mul_div_assoc']

/-- `m = 2` specialization of `thm-cmp-falling` when `n` is even. -/
theorem integral_mFallingFactorial_two_cmpMeasure_even {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hn : Even n) :
    ∫ k : ℕ, (mFallingFactorial ℝ 2 n).eval (2 * k : ℝ) ∂(cmpMeasure ((y / 2) ^ 2) 2) =
      y ^ n := by
  rw [integral_mFallingFactorial_two_cmpMeasure hy n, ite_eq_left hn]

/-- `m = 2` specialization of `thm-cmp-falling` when `n` is odd. -/
theorem integral_mFallingFactorial_two_cmpMeasure_odd {y : ℝ} (hy : 0 < y) {n : ℕ}
    (hn : Odd n) :
    ∫ k : ℕ, (mFallingFactorial ℝ 2 n).eval (2 * k : ℝ) ∂(cmpMeasure ((y / 2) ^ 2) 2) =
      y ^ n * Real.besselI 1 y / Real.besselI 0 y := by
  rw [integral_mFallingFactorial_two_cmpMeasure hy n, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]

/-- Random-variable (`HasLaw`) form of the `m = 2` specialization of `thm-cmp-falling`. -/
theorem hasLaw_integral_mFallingFactorial_two_cmpMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {y : ℝ} (hy : 0 < y)
    (hX : HasLaw X (cmpMeasure ((y / 2) ^ 2) 2) P) (n : ℕ) :
    ∫ ω, (mFallingFactorial ℝ 2 n).eval (2 * X ω : ℝ) ∂P =
      if Even n then y ^ n else y ^ n * Real.besselI 1 y / Real.besselI 0 y := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (mFallingFactorial ℝ 2 n).eval (2 * k : ℝ))]
  exact integral_mFallingFactorial_two_cmpMeasure hy n

end FallingMoments

/-! ### 5. Raw Moments via Carrier-Touchard Sums (`thm-cmp-moments`) -/

section RawMoments

/-- Raw moments of the CMP distribution (`thm-cmp-moments`): for `[NeZero m]`, `0 < y`, and
`n : ℕ`,
`(m : ℝ) ^ n * ∫ k, (k : ℝ) ^ n ∂(cmpMeasure ((y / m) ^ m) m) =`
`carrierTouchard m (fun r ↦ hyperBessel m r.1) n y / hyperBessel m 0 y`. -/
theorem pow_mul_integral_pow_cmpMeasure {m : ℕ} [NeZero m] {y : ℝ} (hy : 0 < y) (n : ℕ) :
    (m : ℝ) ^ n * ∫ k : ℕ, (k : ℝ) ^ n ∂(cmpMeasure ((y / m) ^ m) m) =
      carrierTouchard m (fun r ↦ hyperBessel m r.1) n y / hyperBessel m 0 y := by
  have hm : 1 ≤ m := NeZero.pos m
  have hs : cmpSummable ((y / m) ^ m) m := cmpSummable_div_pow hm hy.le
  have hpoly : (fun k : ℕ ↦ ((m : ℝ) * (k : ℝ)) ^ n) =
      fun k : ℕ ↦ ∑ j ∈ Finset.range (n + 1),
        (mStirlingSecond m n j : ℝ) * (mFallingFactorial ℝ m j).eval (m * k : ℝ) := by
    ext k
    have hx := congrArg (Polynomial.eval ((m : ℝ) * (k : ℝ)))
      (X_pow_eq_sum_mStirlingSecond_mFallingFactorial ℝ m n)
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul, Nat.cast_mul] using hx
  have hint_j : ∀ j ∈ Finset.range (n + 1),
      Integrable (fun k : ℕ ↦
        (mStirlingSecond m n j : ℝ) * (mFallingFactorial ℝ m j).eval (m * k : ℝ))
        (cmpMeasure ((y / m) ^ m) m) := by
    intro j _
    have hcomp : (fun k : ℕ ↦
          (mStirlingSecond m n j : ℝ) * (mFallingFactorial ℝ m j).eval (m * k : ℝ)) =
        fun k : ℕ ↦
          (mStirlingSecond m n j : ℝ) *
            ((mFallingFactorial ℝ m j).comp (Polynomial.C (m : ℝ) * Polynomial.X)).eval
              (k : ℝ) := by
      ext k
      simp [Polynomial.eval_comp]
    rw [hcomp]
    exact (integrable_poly_eval_cmpMeasure hs _).const_mul (mStirlingSecond m n j : ℝ)
  calc
    (m : ℝ) ^ n * ∫ k : ℕ, (k : ℝ) ^ n ∂(cmpMeasure ((y / m) ^ m) m)
        = ∫ k : ℕ, ((m : ℝ) * (k : ℝ)) ^ n ∂(cmpMeasure ((y / m) ^ m) m) := by
          simp_rw [mul_pow, integral_const_mul]
    _ = ∫ k : ℕ, (∑ j ∈ Finset.range (n + 1),
          (mStirlingSecond m n j : ℝ) * (mFallingFactorial ℝ m j).eval (m * k : ℝ))
          ∂(cmpMeasure ((y / m) ^ m) m) := by rw [hpoly]
    _ = ∑ j ∈ Finset.range (n + 1),
          (mStirlingSecond m n j : ℝ) *
            ∫ k : ℕ, (mFallingFactorial ℝ m j).eval (m * k : ℝ)
              ∂(cmpMeasure ((y / m) ^ m) m) := by
          rw [integral_finsetSum _ hint_j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul]
    _ = ∑ j ∈ Finset.range (n + 1),
          (mStirlingSecond m n j : ℝ) *
            (y ^ j * (hyperBessel m (j % m) y / hyperBessel m 0 y)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_mFallingFactorial_cmpMeasure hm hy j]
    _ = (∑ j ∈ Finset.range (n + 1),
          (mStirlingSecond m n j : ℝ) * y ^ j * hyperBessel m (j % m) y) /
          hyperBessel m 0 y := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = carrierTouchard m (fun r ↦ hyperBessel m r.1) n y / hyperBessel m 0 y := by
          rw [carrierTouchard_def]

/-- Random-variable (`HasLaw`) form of `thm-cmp-moments`: for `[NeZero m]`, `0 < y`, and
`X` distributed as `cmpMeasure ((y / m) ^ m) m`,
`(m : ℝ) ^ n * ∫ ω, (X ω : ℝ) ^ n ∂P =`
`carrierTouchard m (fun r ↦ hyperBessel m r.1) n y / hyperBessel m 0 y`. -/
theorem hasLaw_pow_mul_integral_pow_cmpMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} [NeZero m] {y : ℝ} (hy : 0 < y)
    (hX : HasLaw X (cmpMeasure ((y / m) ^ m) m) P) (n : ℕ) :
    (m : ℝ) ^ n * ∫ ω, (X ω : ℝ) ^ n ∂P =
      carrierTouchard m (fun r ↦ hyperBessel m r.1) n y / hyperBessel m 0 y := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (k : ℝ) ^ n)]
  exact pow_mul_integral_pow_cmpMeasure hy n

/-- `m = 1` specialization of `thm-cmp-moments`: raw moments of `poissonMeasure ⟨y, hy.le⟩`
equal `(mTouchardPoly ℝ 1 n).eval y`. -/
theorem integral_pow_poissonMeasure_of_pos {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ n ∂(poissonMeasure ⟨y, hy.le⟩) = (mTouchardPoly ℝ 1 n).eval y := by
  have h := pow_mul_integral_pow_cmpMeasure (m := 1) hy n
  have hZ : hyperBessel 1 0 y ≠ 0 := (hyperBessel_zero_pos le_rfl hy.le).ne'
  have hpo : cmpMeasure y 1 = poissonMeasure ⟨y, hy.le⟩ :=
    cmpMeasure_one_eq_poissonMeasure ⟨y, hy.le⟩
  simp only [Nat.cast_one, div_one, pow_one, one_pow, one_mul, carrierTouchard_def] at h
  rw [hpo] at h
  rw [h, eval_mTouchardPoly]
  have hnum :
      (∑ k ∈ Finset.range (n + 1),
        (mStirlingSecond 1 n k : ℝ) * y ^ k *
          hyperBessel 1 (⟨k % 1, Nat.mod_lt k one_pos⟩ : Fin 1).1 y) =
      (∑ k ∈ Finset.range (n + 1), (mStirlingSecond 1 n k : ℝ) * y ^ k) * hyperBessel 1 0 y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Nat.mod_one]
  rw [hnum, mul_div_cancel_right₀ _ hZ]

/-- Raw moments of `poissonMeasure r` for any `r : ℝ≥0` equal `(mTouchardPoly ℝ 1 n).eval r`. -/
theorem integral_pow_poissonMeasure (r : ℝ≥0) (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ n ∂(poissonMeasure r) = (mTouchardPoly ℝ 1 n).eval (r : ℝ) := by
  rcases eq_or_lt_of_le r.2 with hr0 | hr_pos
  · have hr_eq : r = 0 := NNReal.coe_eq_zero.mp hr0.symm
    subst hr_eq
    rw [← cmpMeasure_one_eq_poissonMeasure]
    simp only [NNReal.coe_zero]
    rw [integral_cmpMeasure (cmpSummable_of_pos_nu one_pos le_rfl), eval_mTouchardPoly]
    simp only [cmpZ_one_eq_exp, Real.exp_zero, Real.rpow_one, mul_one, smul_eq_mul]
    rw [tsum_eq_single 0]
    · cases n with
      | zero => simp
      | succ n =>
        rw [Nat.cast_zero, zero_pow (Nat.succ_ne_zero n), mul_zero]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        cases k with
        | zero => simp
        | succ k => simp
    · intro k hk; simp [zero_pow hk]
  · exact integral_pow_poissonMeasure_of_pos hr_pos n

/-- Random-variable (`HasLaw`) form of the Poisson raw-moment Touchard identity. -/
theorem hasLaw_integral_pow_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {r : ℝ≥0} (hX : HasLaw X (poissonMeasure r) P) (n : ℕ) :
    ∫ ω, (X ω : ℝ) ^ n ∂P = (mTouchardPoly ℝ 1 n).eval (r : ℝ) := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (k : ℝ) ^ n)]
  exact integral_pow_poissonMeasure r n

/-- Mean of `cmpMeasure lam 2` (`m = 2`, `n = 1`) for `0 < lam`:
`∫ k, (k : ℝ) ∂(cmpMeasure lam 2) =`
`Real.sqrt lam * Real.besselI 1 (2 * Real.sqrt lam) / Real.besselI 0 (2 * Real.sqrt lam)`. -/
theorem integral_id_cmpMeasure_two {lam : ℝ} (hlam : 0 < lam) :
    ∫ k : ℕ, (k : ℝ) ∂(cmpMeasure lam 2) =
      Real.sqrt lam * Real.besselI 1 (2 * Real.sqrt lam) / Real.besselI 0 (2 * Real.sqrt lam) := by
  let y : ℝ := 2 * Real.sqrt lam
  have hy : 0 < y := by positivity
  have hlam_eq : (y / (2 : ℕ)) ^ 2 = lam := by
    dsimp only [y]
    rw [Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.sq_sqrt hlam.le]
  have h := pow_mul_integral_pow_cmpMeasure (m := 2) hy 1
  rw [hlam_eq] at h
  simp only [Nat.cast_ofNat, pow_one] at h
  rw [carrierTouchard_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h
  have h0 : mStirlingSecond 2 1 0 = 0 := by simp
  have h1 : mStirlingSecond 2 1 1 = 1 := by simp
  rw [h0, h1, Nat.cast_zero, zero_mul, zero_mul, zero_add, Nat.cast_one, one_mul, pow_one,
    show (⟨1 % 2, Nat.mod_lt 1 (by decide)⟩ : Fin 2).1 = 1 from rfl,
    hyperBessel_two_one, hyperBessel_two_zero] at h
  have hI0 : Real.besselI 0 y ≠ 0 := (Real.besselI_zero_left_pos y).ne'
  dsimp only [y] at h
  linarith [show 2 * ∫ k : ℕ, (k : ℝ) ∂(cmpMeasure lam 2) =
      2 * (Real.sqrt lam * Real.besselI 1 (2 * Real.sqrt lam) /
        Real.besselI 0 (2 * Real.sqrt lam)) by
    rw [h]; ring]

/-- Random-variable (`HasLaw`) form of the mean of `cmpMeasure lam 2` (`m = 2`, `n = 1`). -/
theorem hasLaw_integral_id_cmpMeasure_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {lam : ℝ} (hlam : 0 < lam) (hX : HasLaw X (cmpMeasure lam 2) P) :
    ∫ ω, (X ω : ℝ) ∂P =
      Real.sqrt lam * Real.besselI 1 (2 * Real.sqrt lam) / Real.besselI 0 (2 * Real.sqrt lam) := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (k : ℝ))]
  exact integral_id_cmpMeasure_two hlam

end RawMoments

/-! ### 6. Primitive $m$-Bell Numbers and Generalized Dobiński Moments (`cor-cmp-mbell`) -/

section BellMoments

private lemma one_div_pow_eq_zpow_neg (m : ℕ) :
    (1 / (m : ℝ)) ^ m = (m : ℝ) ^ (-(m : ℤ)) := by
  rw [one_div, inv_pow, zpow_neg, zpow_natCast]

/-- Primitive $m$-Bell representation of scaled moments at `y = 1` (`cor-cmp-mbell`):
for `1 ≤ m` and `n : ℕ`,
`(m : ℝ) ^ n * ∫ k, (k : ℝ) ^ n ∂(cmpMeasure ((1 / (m : ℝ)) ^ m) m) =`
`∑ r ∈ Finset.range m, (mBellPrim m r n : ℝ) * (hyperBessel m r 1 / hyperBessel m 0 1)`. -/
theorem pow_mul_integral_pow_cmpMeasure_unit {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (m : ℝ) ^ n * ∫ k : ℕ, (k : ℝ) ^ n ∂(cmpMeasure ((1 / (m : ℝ)) ^ m) m) =
      ∑ r ∈ Finset.range m,
        (mBellPrim m r n : ℝ) * (hyperBessel m r 1 / hyperBessel m 0 1) := by
  have : NeZero m := ⟨by omega⟩
  have h := pow_mul_integral_pow_cmpMeasure (m := m) (y := 1) one_pos n
  rw [h, carrierTouchard_one_eq_sum_mBellPrim,
    Fin.sum_univ_eq_sum_range (fun r ↦ (mBellPrim m r n : ℝ) * hyperBessel m r 1) m,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_div_assoc]

/-- Generalized Dobiński representation of scaled CMP moments at `y = 1` (`cor-cmp-mbell`):
for `1 ≤ m` and `n : ℕ`,
`(m : ℝ) ^ n * ∫ k, (k : ℝ) ^ n ∂(cmpMeasure ((1 / (m : ℝ)) ^ m) m) =`
`generalDobinskiSum m n / hyperBessel m 0 1`. -/
theorem pow_mul_integral_pow_cmpMeasure_unit_eq_dobinski {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (m : ℝ) ^ n * ∫ k : ℕ, (k : ℝ) ^ n ∂(cmpMeasure ((1 / (m : ℝ)) ^ m) m) =
      generalDobinskiSum m n / hyperBessel m 0 1 := by
  rw [pow_mul_integral_pow_cmpMeasure_unit hm n, generalDobinskiSum_eq hm n, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_div_assoc]

/-- Random-variable (`HasLaw`) form of `cor-cmp-mbell` in terms of primitive $m$-Bell numbers. -/
theorem hasLaw_pow_mul_integral_pow_cmpMeasure_unit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hX : HasLaw X (cmpMeasure ((1 / (m : ℝ)) ^ m) m) P) (n : ℕ) :
    (m : ℝ) ^ n * ∫ ω, (X ω : ℝ) ^ n ∂P =
      ∑ r ∈ Finset.range m,
        (mBellPrim m r n : ℝ) * (hyperBessel m r 1 / hyperBessel m 0 1) := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (k : ℝ) ^ n)]
  exact pow_mul_integral_pow_cmpMeasure_unit hm n

/-- Random-variable (`HasLaw`) form of `cor-cmp-mbell` in terms of `generalDobinskiSum`. -/
theorem hasLaw_pow_mul_integral_pow_cmpMeasure_unit_eq_dobinski {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hX : HasLaw X (cmpMeasure ((1 / (m : ℝ)) ^ m) m) P) (n : ℕ) :
    (m : ℝ) ^ n * ∫ ω, (X ω : ℝ) ^ n ∂P =
      generalDobinskiSum m n / hyperBessel m 0 1 := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (k : ℝ) ^ n)]
  exact pow_mul_integral_pow_cmpMeasure_unit_eq_dobinski hm n

/-- Variant of `pow_mul_integral_pow_cmpMeasure_unit` written with negative integer power
`(m : ℝ) ^ (-(m : ℤ))`. -/
theorem pow_mul_integral_pow_cmpMeasure_zpow {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (m : ℝ) ^ n * ∫ k : ℕ, (k : ℝ) ^ n ∂(cmpMeasure ((m : ℝ) ^ (-(m : ℤ))) m) =
      ∑ r ∈ Finset.range m,
        (mBellPrim m r n : ℝ) * (hyperBessel m r 1 / hyperBessel m 0 1) := by
  rw [← one_div_pow_eq_zpow_neg m]
  exact pow_mul_integral_pow_cmpMeasure_unit hm n

/-- Classical Dobiński moment identity (`m = 1`):
`∫ k, (k : ℝ) ^ n ∂(cmpMeasure 1 1) = Nat.bell n`. -/
theorem integral_pow_cmpMeasure_one_one (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ n ∂(cmpMeasure 1 1) = (Nat.bell n : ℝ) := by
  have h := pow_mul_integral_pow_cmpMeasure_unit (m := 1) le_rfl n
  have hZ : hyperBessel 1 0 1 ≠ 0 := (hyperBessel_zero_pos le_rfl zero_le_one).ne'
  simp only [Nat.cast_one, one_pow, one_mul, div_one, Finset.range_one, Finset.sum_singleton,
    div_self hZ, mul_one] at h
  rw [h, ← mBell_one_eq_bell n, mBell_def, Finset.range_one, Finset.sum_singleton]

/-- Classical Dobiński moment identity for `ProbabilityTheory.poissonMeasure 1`. -/
theorem integral_pow_poissonMeasure_one (n : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ n ∂(poissonMeasure 1) = (Nat.bell n : ℝ) := by
  rw [← cmpMeasure_one_eq_poissonMeasure]
  simpa using integral_pow_cmpMeasure_one_one n

/-- Random-variable (`HasLaw`) form of the `m = 1` unit-rate Poisson moment identity. -/
theorem hasLaw_integral_pow_poissonMeasure_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : HasLaw X (poissonMeasure 1) P) (n : ℕ) :
    ∫ ω, (X ω : ℝ) ^ n ∂P = (Nat.bell n : ℝ) := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (k : ℝ) ^ n)]
  exact integral_pow_poissonMeasure_one n

/-- `m = 2` specialization of `cor-cmp-mbell` at `lam = 1 / 4`:
`2 ^ n * ∫ k, (k : ℝ) ^ n ∂(cmpMeasure (1 / 4) 2) =`
`(mBellPrim 2 0 n : ℝ) + (mBellPrim 2 1 n : ℝ) * (Real.besselI 1 1 / Real.besselI 0 1)`. -/
theorem pow_mul_integral_pow_cmpMeasure_two_quarter (n : ℕ) :
    (2 : ℝ) ^ n * ∫ k : ℕ, (k : ℝ) ^ n ∂(cmpMeasure (1 / 4) 2) =
      (mBellPrim 2 0 n : ℝ) +
        (mBellPrim 2 1 n : ℝ) * (Real.besselI 1 1 / Real.besselI 0 1) := by
  have h := pow_mul_integral_pow_cmpMeasure_unit (m := 2) (by decide) n
  have hI0 : Real.besselI 0 1 ≠ 0 := (Real.besselI_zero_left_pos 1).ne'
  norm_num at h
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    hyperBessel_two_zero, hyperBessel_two_one, div_self hI0, mul_one] at h
  exact h

/-- `m = 2` Dobiński moment identity at `lam = 1 / 4`. -/
theorem pow_mul_integral_pow_cmpMeasure_two_quarter_eq_dobinski (n : ℕ) :
    (2 : ℝ) ^ n * ∫ k : ℕ, (k : ℝ) ^ n ∂(cmpMeasure (1 / 4) 2) =
      besselDobinskiSum n / Real.besselI 0 1 := by
  rw [pow_mul_integral_pow_cmpMeasure_two_quarter n, besselDobinskiSum_eq n, add_div,
    mul_div_cancel_right₀ _ (Real.besselI_zero_left_pos 1).ne', mul_div_assoc]

/-- Random-variable (`HasLaw`) form of the `m = 2` specialization of `cor-cmp-mbell` at
`lam = 1 / 4`. -/
theorem hasLaw_pow_mul_integral_pow_cmpMeasure_two_quarter {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℕ} (hX : HasLaw X (cmpMeasure (1 / 4) 2) P) (n : ℕ) :
    (2 : ℝ) ^ n * ∫ ω, (X ω : ℝ) ^ n ∂P =
      (mBellPrim 2 0 n : ℝ) +
        (mBellPrim 2 1 n : ℝ) * (Real.besselI 1 1 / Real.besselI 0 1) := by
  rw [integral_hasLaw_eq hX (fun k : ℕ ↦ (k : ℝ) ^ n)]
  exact pow_mul_integral_pow_cmpMeasure_two_quarter n

end BellMoments

/-! ### 7. Non-Vacuity Benchmarks -/

section NonVacuity

/-- Non-vacuity witness for `m = 2`, `lam = 1 / 4`, and `m = 3`, `lam = 1 / 27`: genuine
probability spaces on `ℕ` satisfying `HasLaw id`, positive normalizers, and the concrete
`n = 1` mean identity `2 * E[X] = I₁(1) / I₀(1)`. -/
theorem cmp_nonvacuity_witness :
    IsProbabilityMeasure (cmpMeasure (1 / 4) 2) ∧
      IsProbabilityMeasure (cmpMeasure (1 / 27) 3) ∧
      HasLaw id (cmpMeasure (1 / 27) 3) (cmpMeasure (1 / 27) 3) ∧
      2 * ∫ k : ℕ, (k : ℝ) ∂(cmpMeasure (1 / 4) 2) = Real.besselI 1 1 / Real.besselI 0 1 := by
  refine ⟨isProbabilityMeasure_cmpMeasure (cmpSummable_of_pos_nu two_pos (by norm_num)),
    isProbabilityMeasure_cmpMeasure (cmpSummable_of_pos_nu (by norm_num) (by norm_num)),
    HasLaw.id, ?_⟩
  have h := pow_mul_integral_pow_cmpMeasure_two_quarter 1
  have h0 : mBellPrim 2 0 1 = 0 := by simp
  have h1 : mBellPrim 2 1 1 = 1 := by simp
  simpa [h0, h1] using h

end NonVacuity

end Papers.arxiv_2608_12011
