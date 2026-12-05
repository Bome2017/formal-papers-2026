module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   heterogeneous Stirling numbers and Bell polynomials", arXiv:2601.09964,
   https://arxiv.org/abs/2601.09964. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2601_09964.BellIdentities
public import Papers.arxiv_2601_09964.Defs

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.RingTheory.MvPowerSeries.Basic

/-!
# Dobiński-Type Series, Binomial Recurrences, and Spivey-Type Identities

Dobiński-type infinite-series formulas and $\lambda \to 0, 1$ limits (Theorem 2.6 and Eqs. 11--12),
the binomial recurrence for $H_{n + 1, \lambda}^Y(x)$ (Theorem 2.7), and the Spivey-type bivariate
recurrence relation for $H_{n + m, \lambda}^Y(t)$ together with its classical $\lambda = 0, 1$
specializations (Theorem 2.8) from Section 2 of *Probabilistic heterogeneous Stirling numbers and
Bell polynomials* by Taekyun Kim and Dae San Kim (`arXiv:2601.09964v1`,
`TK_Kim_143.tex`).

## Main declarations

- **Dobiński-type formulas & limits (Theorem 2.6, Eqs. 11--12)**:
  `degAscMoment_iidPartialSum_eq_sum_probHetStirlingSecond`, `hasSum_probHetBell_dobinski`,
  `summable_probHetBell_dobinski`, `probHetBell_eq_exp_neg_mul_tsum`, `tendsto_probHetBell_one`,
  `tendsto_probHetBell_zero`, `probLahBell_eq_exp_neg_mul_tsum`,
  `exists_probLahBell_dobinski_upper_index_typo_counterexample`, `probBell_eq_exp_neg_mul_tsum`.
- **Binomial recurrence (Theorem 2.7)**: `probHetBell_succ`, `probBell_succ`, `probLahBell_succ`.
- **Spivey-type bivariate recurrence (Theorem 2.8)**: `probHetBell_add_index`,
  `probBell_add_index`, `probLahBell_add_index`.

## Source correspondence

Source file: `TK_Kim_143.tex`:
- Section 1, Eqs. `\label{11}`--`\label{12}` (lines 148--155): `probBell_eq_exp_neg_mul_tsum`,
  `probLahBell_eq_exp_neg_mul_tsum`,
  `exists_probLahBell_dobinski_upper_index_typo_counterexample`.
- Section 2, Eq. `\label{29}` & Theorem 2.6 (lines 320--341):
  `degAscMoment_iidPartialSum_eq_sum_probHetStirlingSecond`, `hasSum_probHetBell_dobinski`,
  `summable_probHetBell_dobinski`, `probHetBell_eq_exp_neg_mul_tsum`, `tendsto_probHetBell_one`,
  `tendsto_probHetBell_zero`, `probLahBell_eq_exp_neg_mul_tsum`, `probBell_eq_exp_neg_mul_tsum`.
- Section 2, Eq. `\label{30}` & Theorem 2.7 (lines 342--355): `probHetBell_succ`, `probBell_succ`,
  `probLahBell_succ`.
- Section 2, Eqs. `\label{31}`--`\label{37}` & Theorem 2.8 (lines 356--416):
  `probHetBell_add_index`, `probBell_add_index`, `probLahBell_add_index`.

## Formalization Notes

- **Section 1, Eq. `\label{12}` (`TK_Kim_143.tex`, line 154)**:
  The display prints a finite upper summation limit $k \le n$ in
  $\mathrm{LB}_n^Y(x) = e^{-x} \sum_{k=0}^n \frac{\mathbb{E}[\langle S_k \rangle_n]}{k!} x^k$,
  whereas Section 2 (line 335) states the true infinite series $\sum_{k=0}^\infty$ proved in
  `probLahBell_eq_exp_neg_mul_tsum`. Theorem
  `exists_probLahBell_dobinski_upper_index_typo_counterexample` refutes the printed finite-sum
  formula at $n = 0$, $x = 1$ on the i.i.d. product space
  $\mu = \bigotimes_{j=0}^\infty \delta_1$ on `ℕ → ℝ` with $Y_j(\omega) = \omega(j)$ and
  $Y = Y_0$, where $\mathrm{LB}_0^Y(1) = 1 \ne e^{-1}$.
- **Section 2, Eqs. `\label{36}`--`\label{37}` (lines 386--397)**: In the intermediate
  calculation, the multinomial composition index range $l_1 + \cdots + l_j = n$ arises from
  positive-order terms $l_i \ge 1$ of $e_\lambda^{-Y_i}(\dots) - 1$, and line 395 writes
  $\langle S_j + ny \rangle_{l, \lambda}$ which line 397 and Theorem 2.8 state accurately as
  $\langle S_j + n\lambda \rangle_{m - k, \lambda}$.
-/

@[expose] public section

open Combinatorics Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2601_09964

/-! ### Dobiński-type infinite series and classical limits -/

section Dobinski

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {a : ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) (𝓝 a) (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) (𝓝 a) (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Falling-Pochhammer expansion of the $j$-fold i.i.d. partial-sum degenerate rising moment:
$\mathbb{E}[\langle S_k \rangle_{n, \lambda}] =
\sum_{j=0}^{n} H_\lambda^Y(n, j)\, k^{\underline{j}}$. -/
theorem degAscMoment_iidPartialSum_eq_sum_probHetStirlingSecond
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) (k : ℕ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq k ω) n ∂μ =
      ∑ j ∈ Finset.range (n + 1),
        probHetStirlingSecond Y μ lam n j * (descPochhammer ℝ j).eval (k : ℝ) := by
  let u : PowerSeries ℝ := probDegAscReducedEGF Y μ lam
  have hpow : (probDegAscEGF Y μ lam) ^ k =
      ∑ j ∈ Finset.range (k + 1), PowerSeries.C (k.choose j : ℝ) * u ^ j := by
    have hegf : probDegAscEGF Y μ lam = u + 1 := by
      dsimp only [u]; rw [probDegAscReducedEGF_eq_sub_one, sub_add_cancel]
    rw [hegf, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, ← map_natCast (PowerSeries.C (R := ℝ)), mul_comm]
  have hterm (j : ℕ) :
      (n.factorial : ℝ) * PowerSeries.coeff n (PowerSeries.C (k.choose j : ℝ) * u ^ j) =
        probHetStirlingSecond Y μ lam n j * (descPochhammer ℝ j).eval (k : ℝ) := by
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hst : (n.factorial : ℝ) * PowerSeries.coeff n (u ^ j) =
        (j.factorial : ℝ) * probHetStirlingSecond Y μ lam n j := by
      rw [probHetStirlingSecond_def, PowerSeries.coeff_smul, smul_eq_mul]
      calc (n.factorial : ℝ) * PowerSeries.coeff n (u ^ j)
          = (j.factorial : ℝ) *
              ((n.factorial : ℝ) * ((j.factorial : ℝ)⁻¹ * PowerSeries.coeff n (u ^ j))) := by
            field_simp [hj_ne]
        _ = (j.factorial : ℝ) * probHetStirlingSecond Y μ lam n j := rfl
    rw [PowerSeries.coeff_C_mul, ← mul_assoc, mul_right_comm (n.factorial : ℝ), hst,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul]
    ring
  rw [degAscMoment_iidPartialSum_eq_coeff_pow hiid hident lam k hY, hpow, map_sum,
    Finset.mul_sum]
  simp_rw [hterm]
  rcases le_total k n with hkn | hnk
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun j _ hjk ↦ ?_
    have hlt : k < j := by simp only [Finset.mem_range, not_lt] at hjk; omega
    rw [descPochhammer_eval_natCast_of_lt hlt, mul_zero]
  · symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnk)) fun j _ hjn ↦ ?_
    have hlt : n < j := by simp only [Finset.mem_range, not_lt] at hjn; omega
    rw [probHetStirlingSecond_eq_zero_of_lt Y μ lam hlt, zero_mul]

private lemma hasSum_descPochhammer_div_factorial_mul_pow (j : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ ↦ (descPochhammer ℝ j).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k)
      (x ^ j * Real.exp x) := by
  have hexp : HasSum (fun m : ℕ ↦ x ^ j * (x ^ m / (m.factorial : ℝ))) (x ^ j * Real.exp x) := by
    rw [_root_.Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).mul_left (x ^ j)
  have hshift :
      HasSum
        (fun m : ℕ ↦
          (descPochhammer ℝ j).eval ((m + j : ℕ) : ℝ) / ((m + j).factorial : ℝ) * x ^ (m + j))
        (x ^ j * Real.exp x) := by
    refine hexp.congr_fun fun m ↦ ?_
    rw [descPochhammer_eval_eq_descFactorial]
    have hfac_nat := (Nat.factorial_mul_descFactorial (Nat.le_add_left j m)).symm
    rw [Nat.add_sub_cancel] at hfac_nat
    have hfac : ((m + j).factorial : ℝ) =
        (m.factorial : ℝ) * ((m + j).descFactorial j : ℝ) := by
      exact_mod_cast hfac_nat
    have hdesc_ne : ((m + j).descFactorial j : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr (Nat.le_add_left j m))
    rw [hfac, pow_add]
    field_simp [hdesc_ne]
  have hinit :
      ∑ i ∈ Finset.range j,
          (descPochhammer ℝ j).eval (i : ℝ) / (i.factorial : ℝ) * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [descPochhammer_eval_natCast_of_lt (Finset.mem_range.mp hi), zero_div, zero_mul]
  rw [← sub_zero (x ^ j * Real.exp x), ← hinit] at hshift
  exact (hasSum_nat_add_iff' j).mp hshift

/-- Convergent Dobiński-type series
$\sum_{k=0}^{\infty} \frac{\mathbb{E}[\langle S_k \rangle_{n, \lambda}]}{k!} x^k =
e^x H_{n, \lambda}^Y(x)$ for an i.i.d. sequence with finite moments up to order `n`. -/
theorem hasSum_probHetBell_dobinski
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam x : ℝ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    HasSum
      (fun k : ℕ ↦
        (∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq k ω) n ∂μ) /
          (k.factorial : ℝ) * x ^ k)
      (Real.exp x * probHetBell Y μ lam n x) := by
  have hsum :
      HasSum
        (fun k : ℕ ↦
          ∑ j ∈ Finset.range (n + 1),
            probHetStirlingSecond Y μ lam n j *
              ((descPochhammer ℝ j).eval (k : ℝ) / (k.factorial : ℝ) * x ^ k))
        (∑ j ∈ Finset.range (n + 1),
          probHetStirlingSecond Y μ lam n j * (x ^ j * Real.exp x)) :=
    hasSum_sum fun j _ ↦
      (hasSum_descPochhammer_div_factorial_mul_pow j x).mul_left (probHetStirlingSecond Y μ lam n j)
  have hlim :
      ∑ j ∈ Finset.range (n + 1),
          probHetStirlingSecond Y μ lam n j * (x ^ j * Real.exp x) =
        Real.exp x * probHetBell Y μ lam n x := by
    rw [probHetBell_eq_sum_probHetStirlingSecond, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hlim]
  refine hsum.congr_fun fun k ↦ ?_
  rw [degAscMoment_iidPartialSum_eq_sum_probHetStirlingSecond hiid hident lam k hY, Finset.sum_div,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Summability of the Dobiński-type series
$\sum_{k=0}^{\infty} \frac{\mathbb{E}[\langle S_k \rangle_{n, \lambda}]}{k!} x^k$. -/
theorem summable_probHetBell_dobinski
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam x : ℝ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Summable
      (fun k : ℕ ↦
        (∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq k ω) n ∂μ) /
          (k.factorial : ℝ) * x ^ k) :=
  (hasSum_probHetBell_dobinski hiid hident lam x hY).summable

/-- Dobiński-type infinite series representation
$H_{n, \lambda}^Y(x) = e^{-x} \sum_{k=0}^{\infty}
\frac{\mathbb{E}[\langle S_k \rangle_{n, \lambda}]}{k!} x^k$. -/
theorem probHetBell_eq_exp_neg_mul_tsum
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam x : ℝ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probHetBell Y μ lam n x =
      Real.exp (-x) * ∑' k : ℕ,
        (∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq k ω) n ∂μ) /
          (k.factorial : ℝ) * x ^ k := by
  rw [(hasSum_probHetBell_dobinski hiid hident lam x hY).tsum_eq, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- Classical Lah--Bell limit $\lim_{\lambda \to 1} H_{n, \lambda}^Y(x) = \mathrm{LB}_n^Y(x)$. -/
theorem tendsto_probHetBell_one {Y : Ω → ℝ} {μ : Measure Ω} {n : ℕ} (x : ℝ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Filter.Tendsto (fun lam : ℝ ↦ probHetBell Y μ lam n x) (𝓝 1)
      (𝓝 (probLahBell Y μ n x)) := by
  simp_rw [probHetBell_eq_sum_probHetStirlingSecond, probLahBell_eq_sum_probLahNumber]
  exact tendsto_finset_sum_real _ fun k _ ↦
    (tendsto_probHetStirlingSecond_one k hY).mul tendsto_const_nhds

/-- Classical probabilistic Bell limit
$\lim_{\lambda \to 0} H_{n, \lambda}^Y(x) = \phi_n^Y(x)$. -/
theorem tendsto_probHetBell_zero {Y : Ω → ℝ} {μ : Measure Ω} {n : ℕ} (x : ℝ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Filter.Tendsto (fun lam : ℝ ↦ probHetBell Y μ lam n x) (𝓝 0)
      (𝓝 (probBell Y μ n x)) := by
  simp_rw [probHetBell_eq_sum_probHetStirlingSecond, probBell_eq_sum_probStirlingSecond]
  exact tendsto_finset_sum_real _ fun k _ ↦
    (tendsto_probHetStirlingSecond_zero k hY).mul tendsto_const_nhds

/-- Dobiński-type series $\mathrm{LB}_n^Y(x) =
e^{-x} \sum_{k=0}^{\infty} \frac{\mathbb{E}[\langle S_k \rangle_n]}{k!} x^k$ for probabilistic
Lah--Bell polynomials. -/
theorem probLahBell_eq_exp_neg_mul_tsum
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (x : ℝ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probLahBell Y μ n x =
      Real.exp (-x) * ∑' k : ℕ,
        (∫ ω, (ascPochhammer ℝ n).eval (iidPartialSum Yseq k ω) ∂μ) /
          (k.factorial : ℝ) * x ^ k := by
  simpa only [probHetBell_one_lam, degenerateAscFactorial_one_left] using
    probHetBell_eq_exp_neg_mul_tsum hiid hident 1 x hY

/-- Counterexample refuting the printed finite upper summation limit $k \le n$ in Section 1,
Eq. `\label{12}` (`TK_Kim_143.tex`, line 154:
$\mathrm{LB}_n^Y(x) = e^{-x} \sum_{k=0}^n \frac{\mathbb{E}[\langle S_k \rangle_n]}{k!} x^k$,
whereas line 335 states the true infinite series $\sum_{k=0}^\infty$ proved in
`probLahBell_eq_exp_neg_mul_tsum`). On the i.i.d. product space
$\mu = \bigotimes_{j=0}^\infty \delta_1$ on `ℕ → ℝ` with $Y_j(\omega) = \omega(j)$ and
$Y = Y_0$, all moment and exponential tail hypotheses hold, yet at $n = 0$ and $x = 1$ we have
$\mathrm{LB}_0^Y(1) = 1 \ne e^{-1}$. -/
theorem exists_probLahBell_dobinski_upper_index_typo_counterexample :
    ∃ (μ : Measure (ℕ → ℝ)) (Yseq : ℕ → (ℕ → ℝ) → ℝ) (Y : (ℕ → ℝ) → ℝ),
      μ = Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (1 : ℝ)) ∧
      IsProbabilityMeasure μ ∧
      iIndepFun Yseq μ ∧
      (∀ j, IdentDistrib (Yseq j) Y μ μ) ∧
      (∀ r : ℕ, Integrable (fun ω ↦ Y ω ^ r) μ) ∧
      (∀ s : ℝ, Filter.Tendsto
        (fun m : ℕ ↦ |s| ^ m * (∫ ω, |Y ω| ^ m ∂μ) / (m.factorial : ℝ))
        Filter.atTop (𝓝 0)) ∧
      probLahBell Y μ 0 1 = 1 ∧
      Real.exp (-1) * ∑ k ∈ Finset.range (0 + 1),
        (∫ ω, (ascPochhammer ℝ 0).eval (iidPartialSum Yseq k ω) ∂μ) /
          (k.factorial : ℝ) * (1 : ℝ) ^ k = Real.exp (-1) ∧
      probLahBell Y μ 0 1 ≠
        Real.exp (-1) * ∑ k ∈ Finset.range (0 + 1),
          (∫ ω, (ascPochhammer ℝ 0).eval (iidPartialSum Yseq k ω) ∂μ) /
            (k.factorial : ℝ) * (1 : ℝ) ^ k := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (1 : ℝ))
  let Yseq : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let Y : (ℕ → ℝ) → ℝ := Yseq 0
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hμ_dirac : μ = Measure.dirac (fun _ : ℕ ↦ (1 : ℝ)) :=
    Measure.infinitePi_dirac (fun _ : ℕ ↦ (1 : ℝ))
  have hfin_sum :
      Real.exp (-1) * ∑ k ∈ Finset.range (0 + 1),
        (∫ ω, (ascPochhammer ℝ 0).eval (iidPartialSum Yseq k ω) ∂μ) /
          (k.factorial : ℝ) * (1 : ℝ) ^ k = Real.exp (-1) := by
    simp
  refine ⟨μ, Yseq, Y, rfl, hprob,
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Measure.dirac (1 : ℝ)),
    fun j ↦ Measure.identDistrib_eval_infinitePi (Measure.dirac (1 : ℝ)) j 0,
    fun r ↦ ?_, fun s ↦ ?_, probLahBell_zero Y μ 1, hfin_sum, ?_⟩
  · rw [hμ_dirac]
    exact integrable_dirac' ((measurable_pi_apply 0).pow_const r).stronglyMeasurable (by simp)
  · have hint (m : ℕ) : ∫ ω, |Y ω| ^ m ∂μ = 1 := by
      rw [hμ_dirac, integral_dirac' (fun ω : ℕ → ℝ ↦ |Y ω| ^ m) _
        ((continuous_abs.measurable.comp (measurable_pi_apply 0)).pow_const m).stronglyMeasurable]
      simp [Y, Yseq]
    simp_rw [hint, mul_one]
    exact (NormedSpace.expSeries_div_hasSum_exp |s|).summable.tendsto_atTop_zero
  · rw [probLahBell_zero, hfin_sum]
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne'

/-- Dobiński-type series $\phi_n^Y(x) =
e^{-x} \sum_{k=0}^{\infty} \frac{\mathbb{E}[S_k^n]}{k!} x^k$ for probabilistic Bell polynomials.
-/
theorem probBell_eq_exp_neg_mul_tsum
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (x : ℝ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probBell Y μ n x =
      Real.exp (-x) * ∑' k : ℕ,
        (∫ ω, iidPartialSum Yseq k ω ^ n ∂μ) / (k.factorial : ℝ) * x ^ k := by
  simpa only [probHetBell_zero_lam, degenerateAscFactorial_zero_left] using
    probHetBell_eq_exp_neg_mul_tsum hiid hident 0 x hY

end Dobinski

/-! ### Binomial recurrence relation -/

section BinomialRecurrence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Binomial recurrence relation
$H_{n + 1, \lambda}^Y(x) = x \sum_{k=0}^{n} \binom{n}{k} \mathbb{E}[\langle Y \rangle_{k + 1,
\lambda}]\, H_{n - k, \lambda}^Y(x)$. -/
theorem probHetBell_succ (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam (n + 1) x =
      x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * degAscMoment Y μ lam (k + 1) * probHetBell Y μ lam (n - k) x := by
  rw [probHetBell_eq_completeBellPoly_mul_degAscMoment, completeBellPoly_succ_eq_sum_choose,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← probHetBell_eq_completeBellPoly_mul_degAscMoment]
  ring

/-- Classical $\lambda = 0$ binomial recurrence
$\phi_{n + 1}^Y(x) = x \sum_{k=0}^{n} \binom{n}{k} \mathbb{E}[Y^{k + 1}]\, \phi_{n - k}^Y(x)$. -/
theorem probBell_succ (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probBell Y μ (n + 1) x =
      x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * moment Y (k + 1) μ * probBell Y μ (n - k) x := by
  simpa only [probHetBell_zero_lam, degAscMoment_zero_lam] using probHetBell_succ Y μ 0 n x

/-- Classical $\lambda = 1$ binomial recurrence
$\mathrm{LB}_{n + 1}^Y(x) = x \sum_{k=0}^{n} \binom{n}{k} \mathbb{E}[\langle Y \rangle_{k + 1}]\,
\mathrm{LB}_{n - k}^Y(x)$. -/
theorem probLahBell_succ (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probLahBell Y μ (n + 1) x =
      x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (∫ ω, (ascPochhammer ℝ (k + 1)).eval (Y ω) ∂μ) *
          probLahBell Y μ (n - k) x := by
  simpa only [probHetBell_one_lam, degAscMoment_one_lam] using probHetBell_succ Y μ 1 n x

end BinomialRecurrence

/-! ### Spivey-type bivariate recurrence relation -/

section SpiveyRecurrence

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma degenerateAscFactorial_add_nat (lam y : ℝ) (l m : ℕ) :
    degenerateAscFactorial lam y (l + m) =
      degenerateAscFactorial lam y l * degenerateAscFactorial lam (y + (l : ℝ) * lam) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, degenerateAscFactorial_succ, ih, degenerateAscFactorial_succ]
    push_cast
    ring

private lemma degenerateAscFactorial_sum_finset {ι : Type*} [DecidableEq ι] (lam : ℝ)
    (s : Finset ι) (x : ι → ℝ) (r : ℕ) :
    degenerateAscFactorial lam (∑ i ∈ s, x i) r =
      ∑ a ∈ Finset.piAntidiag s r,
        (Nat.multinomial s a : ℝ) * ∏ i ∈ s, degenerateAscFactorial lam (x i) (a i) := by
  induction s using Finset.cons_induction generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r => simp
  | cons i s his ih =>
    rw [Finset.sum_cons, degenerateAscFactorial_add, Finset.piAntidiag_cons his,
      Finset.sum_disjiUnion, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [Finset.sum_map, ih (r - u), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hasum : ∑ t ∈ s, a t = r - u := (Finset.mem_piAntidiag.mp ha).1
    have hai : a i = 0 := by
      by_contra h0
      exact his ((Finset.mem_piAntidiag.mp ha).2 i h0)
    have hmult : Nat.multinomial (Finset.cons i s his)
        (a + fun t ↦ if t = i then u else 0) = r.choose u * Nat.multinomial s a := by
      rw [Nat.multinomial_cons his]
      have hval : (a + fun t ↦ if t = i then u else 0) i = u := by simp [hai]
      have hsum' : ∑ t ∈ s, (a + fun t ↦ if t = i then u else 0) t = r - u := by
        rw [← hasum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hti : t ≠ i := fun h ↦ his (h ▸ ht)
        simp [hti]
      rw [hval, hsum', Nat.add_sub_of_le hur]
      congr 1
      refine Nat.multinomial_congr fun t ht ↦ ?_
      have hti : t ≠ i := fun h ↦ his (h ▸ ht)
      simp [hti]
    have hprod : ∏ t ∈ Finset.cons i s his,
          degenerateAscFactorial lam (x t)
            ((addRightEmbedding (fun t ↦ if t = i then u else 0) a) t) =
        degenerateAscFactorial lam (x i) u * ∏ t ∈ s, degenerateAscFactorial lam (x t) (a t) := by
      rw [Finset.prod_cons]
      have hval : (addRightEmbedding (fun t ↦ if t = i then u else 0) a) i = u := by simp [hai]
      rw [hval]
      congr 1
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have hti : t ≠ i := fun h ↦ his (h ▸ ht)
      simp [hti]
    change (r.choose u : ℝ) * degenerateAscFactorial lam (x i) u *
        ((Nat.multinomial s a : ℝ) * ∏ t ∈ s, degenerateAscFactorial lam (x t) (a t)) =
      (Nat.multinomial (Finset.cons i s his) (a + fun t ↦ if t = i then u else 0) : ℝ) *
        ∏ t ∈ Finset.cons i s his,
          degenerateAscFactorial lam (x t)
            ((addRightEmbedding (fun t ↦ if t = i then u else 0) a) t)
    rw [hmult, Nat.cast_mul, hprod]
    ring

private lemma measurable_degenerateAscFactorial' (lam : ℝ) (n : ℕ) :
    Measurable fun x : ℝ ↦ degenerateAscFactorial lam x n := by
  simp_rw [degenerateAscFactorial_def]; fun_prop

private lemma integrable_and_integral_prod_range_of_iIndepFun
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ i, IdentDistrib (Yseq i) Y μ μ)
    (g : ℕ → ℝ → ℝ) (hg_meas : ∀ i, Measurable (g i))
    (hg_int : ∀ i, Integrable (fun ω ↦ g i (Y ω)) μ) (j : ℕ) :
    Integrable (fun ω ↦ ∏ i ∈ Finset.range j, g i (Yseq i ω)) μ ∧
      ∫ ω, (∏ i ∈ Finset.range j, g i (Yseq i ω)) ∂μ =
        ∏ i ∈ Finset.range j, ∫ ω, g i (Y ω) ∂μ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hhead : IndepFun (∏ i ∈ Finset.range j, (g i ∘ Yseq i)) (g j ∘ Yseq j) μ :=
      (hiid.comp g hg_meas).indepFun_finsetProd_of_notMem₀
        (fun i ↦ ((hg_meas i).comp_aemeasurable (hident i).aemeasurable_fst))
        (Finset.notMem_range_self (n := j))
    have hprod_eq :
        (∏ i ∈ Finset.range j, (g i ∘ Yseq i)) =
          (fun ω ↦ ∏ i ∈ Finset.range j, g i (Yseq i ω)) :=
      funext fun ω ↦ Finset.prod_apply ω _ _
    rw [hprod_eq] at hhead
    change IndepFun (fun ω ↦ ∏ i ∈ Finset.range j, g i (Yseq i ω))
      (fun ω ↦ g j (Yseq j ω)) μ at hhead
    have hgj_int : Integrable (fun ω ↦ g j (Yseq j ω)) μ :=
      ((hident j).comp (hg_meas j)).symm.integrable_snd (hg_int j)
    have hgj_eq : ∫ ω, g j (Yseq j ω) ∂μ = ∫ ω, g j (Y ω) ∂μ :=
      ((hident j).comp (hg_meas j)).integral_eq
    simp_rw [Finset.prod_range_succ]
    refine ⟨?_, ?_⟩
    · exact ProbabilityTheory.IndepFun.integrable_mul hhead ih.1 hgj_int
    · rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hhead
        ih.1.aestronglyMeasurable hgj_int.aestronglyMeasurable, ih.2, hgj_eq]

private lemma expectation_spivey_inner_term
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ i, IdentDistrib (Yseq i) Y μ μ)
    (lam : ℝ) {j n d : ℕ}
    (hY : ∀ r ≤ n + d, Integrable (fun ω ↦ Y ω ^ r) μ)
    {l : ℕ → ℕ} (hl : l ∈ Finset.piAntidiag (Finset.range j) n) :
    ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq j ω + (n : ℝ) * lam) d *
        ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i) ∂μ =
      ∑ a ∈ Finset.piAntidiag (Finset.range j) d,
        (Nat.multinomial (Finset.range j) a : ℝ) *
          ∏ i ∈ Finset.range j, degAscMoment Y μ lam (l i + a i) := by
  have hlsum : ∑ i ∈ Finset.range j, l i = n := (Finset.mem_piAntidiag.mp hl).1
  have hshift_sum (ω : Ω) :
      iidPartialSum Yseq j ω + (n : ℝ) * lam =
        ∑ i ∈ Finset.range j, (Yseq i ω + (l i : ℝ) * lam) := by
    rw [iidPartialSum_def, ← hlsum, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  have hterm_id (a : ℕ → ℕ) (ha : a ∈ Finset.piAntidiag (Finset.range j) d) (ω : Ω) :
      ((Nat.multinomial (Finset.range j) a : ℝ) *
          ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω + (l i : ℝ) * lam) (a i)) *
        (∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i)) =
      (Nat.multinomial (Finset.range j) a : ℝ) *
        ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i + a i) := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [degenerateAscFactorial_add_nat, mul_comm]
  have hprod_res (a : ℕ → ℕ) (ha : a ∈ Finset.piAntidiag (Finset.range j) d) :
      Integrable (fun ω ↦ (Nat.multinomial (Finset.range j) a : ℝ) *
        ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i + a i)) μ ∧
      ∫ ω, ((Nat.multinomial (Finset.range j) a : ℝ) *
        ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i + a i)) ∂μ =
        (Nat.multinomial (Finset.range j) a : ℝ) *
          ∏ i ∈ Finset.range j, degAscMoment Y μ lam (l i + a i) := by
    have hasum : ∑ i ∈ Finset.range j, a i = d := (Finset.mem_piAntidiag.mp ha).1
    have hbound (i : ℕ) (hi : i ∈ Finset.range j) : l i + a i ≤ n + d := by
      have hli : l i ≤ n := hlsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      have hai : a i ≤ d := hasum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
      exact Nat.add_le_add hli hai
    have hres := integrable_and_integral_prod_range_of_iIndepFun hiid hident
      (fun i x ↦ degenerateAscFactorial lam x (l i + a i))
      (fun i ↦ measurable_degenerateAscFactorial' lam (l i + a i))
      (fun i ↦ by
        by_cases hi : i ∈ Finset.range j
        · exact integrable_degenerateAscFactorial lam fun r hr ↦ hY r (hr.trans (hbound i hi))
        · have hli0 : l i = 0 := by
            by_contra h0; exact hi ((Finset.mem_piAntidiag.mp hl).2 i h0)
          have hai0 : a i = 0 := by
            by_contra h0; exact hi ((Finset.mem_piAntidiag.mp ha).2 i h0)
          simp [hli0, hai0])
      j
    exact ⟨hres.1.const_mul _, by rw [integral_const_mul, hres.2]; rfl⟩
  have hpt (ω : Ω) :
      degenerateAscFactorial lam (iidPartialSum Yseq j ω + (n : ℝ) * lam) d *
          ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i) =
        ∑ a ∈ Finset.piAntidiag (Finset.range j) d,
          (Nat.multinomial (Finset.range j) a : ℝ) *
            ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i + a i) := by
    rw [hshift_sum, degenerateAscFactorial_sum_finset, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a ha ↦ hterm_id a ha ω
  simp_rw [hpt]
  rw [integral_finsetSum _ fun a ha ↦ (hprod_res a ha).1]
  exact Finset.sum_congr rfl fun a ha ↦ (hprod_res a ha).2

private noncomputable def bivariateExp2 (p q : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 p + Finsupp.single 1 q

@[simp] private lemma bivariateExp2_apply_zero (p q : ℕ) : bivariateExp2 p q 0 = p := by
  simp [bivariateExp2]

@[simp] private lemma bivariateExp2_apply_one (p q : ℕ) : bivariateExp2 p q 1 = q := by
  simp [bivariateExp2]

private lemma bivariateExp2_add (p₁ q₁ p₂ q₂ : ℕ) :
    bivariateExp2 p₁ q₁ + bivariateExp2 p₂ q₂ = bivariateExp2 (p₁ + p₂) (q₁ + q₂) := by
  ext i
  fin_cases i <;> simp

private lemma coeff_bivariateExp2_mul (φ ψ : MvPowerSeries (Fin 2) ℝ) (n m : ℕ) :
    MvPowerSeries.coeff (bivariateExp2 n m) (φ * ψ) =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (m + 1),
        MvPowerSeries.coeff (bivariateExp2 p q) φ *
          MvPowerSeries.coeff (bivariateExp2 (n - p) (m - q)) ψ := by
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  refine (Finset.sum_nbij'
    (fun x : ℕ × ℕ ↦ (bivariateExp2 x.1 x.2, bivariateExp2 (n - x.1) (m - x.2)))
    (fun e : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) ↦ (e.1 0, e.1 1))
    ?_ ?_ ?_ ?_ ?_).symm
  · intro x hx
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hx
    have hpn : x.1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hqm : x.2 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [Finset.mem_antidiagonal, bivariateExp2_add, Nat.add_sub_of_le hpn, Nat.add_sub_of_le hqm]
  · intro e he
    have heq := Finset.mem_antidiagonal.mp he
    have h0 : e.1 0 + e.2 0 = n := by
      have := DFunLike.congr_fun heq 0
      simpa [bivariateExp2] using this
    have h1 : e.1 1 + e.2 1 = m := by
      have := DFunLike.congr_fun heq 1
      simpa [bivariateExp2] using this
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro x _
    ext <;> simp
  · intro e he
    have heq := Finset.mem_antidiagonal.mp he
    have h0 : e.1 0 + e.2 0 = n := by
      have := DFunLike.congr_fun heq 0
      simpa [bivariateExp2] using this
    have h1 : e.1 1 + e.2 1 = m := by
      have := DFunLike.congr_fun heq 1
      simpa [bivariateExp2] using this
    ext i
    · fin_cases i <;> simp [bivariateExp2]
    · fin_cases i <;> simp [bivariateExp2] <;> omega
  · intro _ _
    rfl

private lemma exp_subst_add_mv (u v : MvPowerSeries (Fin 2) ℝ)
    (hu0 : MvPowerSeries.constantCoeff u = 0) (hv0 : MvPowerSeries.constantCoeff v = 0) :
    (PowerSeries.exp ℝ).subst (u + v) =
      (PowerSeries.exp ℝ).subst u * (PowerSeries.exp ℝ).subst v := by
  have hexp_X :
      (PowerSeries.exp ℝ).subst
          (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) =
        (PowerSeries.exp ℝ).subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℝ) *
          (PowerSeries.exp ℝ).subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) := by
    ext e
    have hsub01 : PowerSeries.HasSubst
        (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
    rw [PowerSeries.coeff_subst hsub01, MvPowerSeries.coeff_mul]
    have hsupp : Function.support
        (fun d : ℕ ↦ PowerSeries.coeff d (PowerSeries.exp ℝ) •
          MvPowerSeries.coeff e
            ((MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
              MvPowerSeries (Fin 2) ℝ) ^ d)) ⊆
        ({e 0 + e 1} : Finset ℕ) := by
      intro d hd
      rw [Function.mem_support, smul_eq_mul] at hd
      rw [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      apply hd
      rw [MvPowerSeries.coeff_X_add_X_pow]
      simp [Ne.symm hne]
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, smul_eq_mul,
      MvPowerSeries.coeff_X_add_X_pow]
    simp only [↓reduceIte, PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
    let p₀ : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := (Finsupp.single 0 (e 0), Finsupp.single 1 (e 1))
    have hp₀_mem : p₀ ∈ Finset.antidiagonal e := by
      rw [Finset.mem_antidiagonal]
      ext i
      fin_cases i <;> simp [p₀]
    rw [Finset.sum_eq_single p₀]
    · simp only [p₀, PowerSeries.coeff_subst_single, Finsupp.single_eq_same, ↓reduceIte,
        PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
      have hch : (((e 0 + e 1).factorial : ℝ)) =
          ((e 0 + e 1).choose (e 0) : ℝ) * ((e 0).factorial : ℝ) * ((e 1).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (e 0) (e 1))
        rw [Nat.add_sub_cancel_left] at h
        exact_mod_cast h.symm
      have h0_ne : ((e 0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (e 0))
      have h1_ne : ((e 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (e 1))
      have h01_ne : ((e 0 + e 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (e 0 + e 1))
      have hch_ne : (((e 0 + e 1).choose (e 0) : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right (e 0) (e 1))).ne'
      rw [hch]
      field_simp [h0_ne, h1_ne, h01_ne, hch_ne]
    · intro p hp hp_ne
      rw [PowerSeries.coeff_subst_single, PowerSeries.coeff_subst_single]
      split_ifs with ha hb
      · exfalso
        apply hp_ne
        have heq := Finset.mem_antidiagonal.mp hp
        have h0 : p.1 0 = e 0 := by
          have := DFunLike.congr_fun heq 0
          rw [ha, hb] at this
          simpa using this
        have h1 : p.2 1 = e 1 := by
          have := DFunLike.congr_fun heq 1
          rw [ha, hb] at this
          simpa using this
        ext i <;> fin_cases i
        · rw [ha]; simp [p₀, h0]
        · rw [ha]; simp [p₀]
        · rw [hb]; simp [p₀]
        · rw [hb]; simp [p₀, h1]
      · simp
      · simp
      · simp
    · intro hnot
      exact absurd hp₀_mem hnot
  let φ : Fin 2 → MvPowerSeries (Fin 2) ℝ := ![u, v]
  have hφ : MvPowerSeries.HasSubst φ :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [φ, hu0, hv0]
  have hsub01 : PowerSeries.HasSubst
      (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have h1 := congrArg (MvPowerSeries.subst φ) hexp_X
  simp only [PowerSeries.subst] at h1
  rw [MvPowerSeries.subst_comp_subst_apply hsub01.const hφ, MvPowerSeries.subst_add hφ,
    MvPowerSeries.subst_X hφ, MvPowerSeries.subst_X hφ, MvPowerSeries.subst_mul hφ,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 0).const hφ,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 1).const hφ,
    MvPowerSeries.subst_X hφ, MvPowerSeries.subst_X hφ] at h1
  simpa [PowerSeries.subst, φ] using h1

private lemma bivariate_shifted_reduced_egf_pow_coeff
    {Y : Ω → ℝ} {μ : Measure Ω} (lam : ℝ) (j n d : ℕ) :
    let f : PowerSeries ℝ := probDegAscReducedEGF Y μ lam
    let S : MvPowerSeries (Fin 2) ℝ := MvPowerSeries.X 0 + MvPowerSeries.X 1
    let G : MvPowerSeries (Fin 2) ℝ := f.subst S - f.subst (MvPowerSeries.X 1)
    (n.factorial : ℝ) * (d.factorial : ℝ) *
        MvPowerSeries.coeff (bivariateExp2 n d) (G ^ j) =
      ∑ l ∈ (Finset.piAntidiag (Finset.range j) n).filter
          (fun l ↦ ∀ i ∈ Finset.range j, 1 ≤ l i),
        ∑ a ∈ Finset.piAntidiag (Finset.range j) d,
          (Nat.multinomial (Finset.range j) l : ℝ) * (Nat.multinomial (Finset.range j) a : ℝ) *
            ∏ i ∈ Finset.range j, degAscMoment Y μ lam (l i + a i) := by
  intro f S G
  have hsubS : PowerSeries.HasSubst S :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [S])
  have hG_coeff (p q : ℕ) :
      (p.factorial : ℝ) * (q.factorial : ℝ) * MvPowerSeries.coeff (bivariateExp2 p q) G =
        if 1 ≤ p then degAscMoment Y μ lam (p + q) else 0 := by
    have hsubst_pq : MvPowerSeries.coeff (bivariateExp2 p q) (f.subst S) =
        (p + q).choose p * PowerSeries.coeff (p + q) f := by
      rw [PowerSeries.coeff_subst hsubS]
      have hsupp : Function.support
          (fun m : ℕ ↦ PowerSeries.coeff m f • MvPowerSeries.coeff (bivariateExp2 p q) (S ^ m)) ⊆
          ({p + q} : Finset ℕ) := by
        intro m hm
        rw [Function.mem_support, smul_eq_mul] at hm
        rw [Finset.coe_singleton, Set.mem_singleton_iff]
        by_contra hne
        apply hm
        dsimp only [S]
        rw [MvPowerSeries.coeff_X_add_X_pow]
        simp [Ne.symm hne]
      rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, smul_eq_mul, mul_comm]
      dsimp only [S]
      rw [MvPowerSeries.coeff_X_add_X_pow]
      simp
    have hsingle : MvPowerSeries.coeff (bivariateExp2 p q) (f.subst (MvPowerSeries.X 1)) =
        if p = 0 then PowerSeries.coeff q f else 0 := by
      rw [PowerSeries.coeff_subst_single]
      have hiff : bivariateExp2 p q = Finsupp.single 1 q ↔ p = 0 := by
        constructor
        · intro h
          simpa using DFunLike.congr_fun h 0
        · rintro rfl
          ext i
          fin_cases i <;> simp
      by_cases hp0 : p = 0
      · subst hp0
        simp [hiff]
      · have h1 : bivariateExp2 p q ≠ Finsupp.single 1 q := fun h ↦ hp0 (hiff.mp h)
        simp [h1, hp0]
    dsimp only [G]
    rw [map_sub, hsubst_pq, hsingle]
    rcases p with _ | p
    · simp
    · simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true, ↓reduceIte,
        sub_zero]
      have hch : (((p + 1 + q).factorial : ℝ)) =
          ((p + 1 + q).choose (p + 1) : ℝ) * ((p + 1).factorial : ℝ) * (q.factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (p + 1) q)
        rw [Nat.add_sub_cancel_left] at h
        exact_mod_cast h.symm
      obtain ⟨m, hm⟩ : ∃ m, p + 1 + q = m + 1 := ⟨p + q, by ring⟩
      have hm_ne : ((m + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
      have hch_ne : (((p + 1 + q).choose (p + 1) : ℝ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right (p + 1) q)).ne'
      rw [hm, coeff_probDegAscReducedEGF_succ, ← hm, hch]
      field_simp [hm_ne, hch_ne]
  induction j generalizing n d with
  | zero =>
    cases n with
    | zero =>
      cases d with
      | zero =>
        simp [bivariateExp2]
      | succ d =>
        have hne : bivariateExp2 0 (d + 1) ≠ 0 := by
          intro h
          have h1 := DFunLike.congr_fun h 1
          simp at h1
        rw [pow_zero, MvPowerSeries.coeff_one]; simp [hne]
    | succ n =>
      have hne : bivariateExp2 (n + 1) d ≠ 0 := by
        intro h
        have h0 := DFunLike.congr_fun h 0
        simp at h0
      rw [pow_zero, MvPowerSeries.coeff_one]; simp [hne]
  | succ j ih =>
    have hcons :
        Finset.range (j + 1) = Finset.cons j (Finset.range j) Finset.notMem_range_self := by
      ext x
      simp; omega
    rw [pow_succ', coeff_bivariateExp2_mul, Finset.mul_sum]
    have hlhs_step :
        ∑ p ∈ Finset.range (n + 1),
            (n.factorial : ℝ) * (d.factorial : ℝ) *
              ∑ q ∈ Finset.range (d + 1),
                MvPowerSeries.coeff (bivariateExp2 p q) G *
                  MvPowerSeries.coeff (bivariateExp2 (n - p) (d - q)) (G ^ j) =
          ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (d + 1),
            (n.choose p : ℝ) * (d.choose q : ℝ) *
              ((p.factorial : ℝ) * (q.factorial : ℝ) * MvPowerSeries.coeff (bivariateExp2 p q) G) *
              (((n - p).factorial : ℝ) * ((d - q).factorial : ℝ) *
                MvPowerSeries.coeff (bivariateExp2 (n - p) (d - q)) (G ^ j)) := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have hchn : (n.factorial : ℝ) =
          (n.choose p : ℝ) * (p.factorial : ℝ) * ((n - p).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hpn).symm
      have hchd : (d.factorial : ℝ) =
          (d.choose q : ℝ) * (q.factorial : ℝ) * ((d - q).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hqd).symm
      rw [hchn, hchd]
      ring
    rw [hlhs_step]
    simp_rw [hG_coeff, ih]
    rw [hcons, Finset.piAntidiag_cons Finset.notMem_range_self n,
      Finset.piAntidiag_cons Finset.notMem_range_self d, Finset.filter_disjiUnion]
    simp_rw [Finset.sum_disjiUnion, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [Finset.sum_comm]
    rcases p with _ | p
    · simp only [Nat.not_le_of_lt Nat.zero_lt_one, ↓reduceIte, zero_mul, mul_zero,
        Finset.sum_const_zero]
      symm
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hemp : ((Finset.piAntidiag (Finset.range j) (n - 0)).map
          (addRightEmbedding fun t ↦ if t = j then 0 else 0)).filter
          (fun l ↦ ∀ i ∈ Finset.cons j (Finset.range j) Finset.notMem_range_self, 1 ≤ l i) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun l hl hpos ↦ ?_
        obtain ⟨l', hl', rfl⟩ := Finset.mem_map.mp hl
        have hlj : l' j = 0 := by
          by_contra h0
          exact Finset.notMem_range_self ((Finset.mem_piAntidiag.mp hl').2 j h0)
        have h1 := hpos j (Finset.mem_cons_self j _)
        simp [hlj] at h1
      rw [hemp, Finset.sum_empty]
    · have hfilt : ((Finset.piAntidiag (Finset.range j) (n - (p + 1))).map
          (addRightEmbedding fun t ↦ if t = j then p + 1 else 0)).filter
          (fun l ↦ ∀ i ∈ Finset.cons j (Finset.range j) Finset.notMem_range_self, 1 ≤ l i) =
          ((Finset.piAntidiag (Finset.range j) (n - (p + 1))).filter
            (fun l' ↦ ∀ i ∈ Finset.range j, 1 ≤ l' i)).map
            (addRightEmbedding fun t ↦ if t = j then p + 1 else 0) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_map, addRightEmbedding_apply,
          Finset.forall_mem_cons]
        constructor
        · rintro ⟨⟨l', hl', rfl⟩, _, hall⟩
          refine ⟨l', ⟨hl', fun i hi ↦ ?_⟩, rfl⟩
          have hne : i ≠ j := fun h ↦ Finset.notMem_range_self (h ▸ hi)
          simpa [hne] using hall i hi
        · rintro ⟨l', ⟨hl', hall⟩, rfl⟩
          refine ⟨⟨l', hl', rfl⟩, by simp; omega, fun i hi ↦ ?_⟩
          have hne : i ≠ j := fun h ↦ Finset.notMem_range_self (h ▸ hi)
          simpa [hne] using hall i hi
      simp only [Nat.one_le_iff_ne_zero, ne_eq, Nat.succ_ne_zero, not_false_eq_true,
        ↓reduceIte] at hfilt ⊢
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqd : q ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      rw [hfilt, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' hl' ↦ ?_
      have hl'mem := (Finset.mem_filter.mp hl').1
      have hlj : l' j = 0 := by
        by_contra h0
        exact Finset.notMem_range_self ((Finset.mem_piAntidiag.mp hl'mem).2 j h0)
      rw [Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' ha' ↦ ?_
      have haj : a' j = 0 := by
        by_contra h0
        exact Finset.notMem_range_self ((Finset.mem_piAntidiag.mp ha').2 j h0)
      have hmult_l :
          Nat.multinomial (Finset.cons j (Finset.range j) Finset.notMem_range_self)
            (l' + fun t ↦ if t = j then p + 1 else 0) =
          n.choose (p + 1) * Nat.multinomial (Finset.range j) l' := by
        rw [Nat.multinomial_cons Finset.notMem_range_self]
        have hval : (l' + fun t ↦ if t = j then p + 1 else 0) j = p + 1 := by simp [hlj]
        have hsum' : ∑ t ∈ Finset.range j, (l' + fun t ↦ if t = j then p + 1 else 0) t =
            n - (p + 1) := by
          rw [← (Finset.mem_piAntidiag.mp hl'mem).1]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hne : t ≠ j := fun h ↦ Finset.notMem_range_self (h ▸ ht)
          simp [hne]
        rw [hval, hsum', Nat.add_sub_of_le hpn]
        congr 1
        refine Nat.multinomial_congr fun t ht ↦ ?_
        have hne : t ≠ j := fun h ↦ Finset.notMem_range_self (h ▸ ht)
        simp [hne]
      have hmult_a :
          Nat.multinomial (Finset.cons j (Finset.range j) Finset.notMem_range_self)
            (a' + fun t ↦ if t = j then q else 0) =
          d.choose q * Nat.multinomial (Finset.range j) a' := by
        rw [Nat.multinomial_cons Finset.notMem_range_self]
        have hval : (a' + fun t ↦ if t = j then q else 0) j = q := by simp [haj]
        have hsum' : ∑ t ∈ Finset.range j, (a' + fun t ↦ if t = j then q else 0) t = d - q := by
          rw [← (Finset.mem_piAntidiag.mp ha').1]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hne : t ≠ j := fun h ↦ Finset.notMem_range_self (h ▸ ht)
          simp [hne]
        rw [hval, hsum', Nat.add_sub_of_le hqd]
        congr 1
        refine Nat.multinomial_congr fun t ht ↦ ?_
        have hne : t ≠ j := fun h ↦ Finset.notMem_range_self (h ▸ ht)
        simp [hne]
      have hprod_m :
          ∏ i ∈ Finset.cons j (Finset.range j) Finset.notMem_range_self,
              degAscMoment Y μ lam
                ((addRightEmbedding (fun t ↦ if t = j then p + 1 else 0) l') i +
                  (addRightEmbedding (fun t ↦ if t = j then q else 0) a') i) =
            degAscMoment Y μ lam (p + 1 + q) *
              ∏ i ∈ Finset.range j, degAscMoment Y μ lam (l' i + a' i) := by
        rw [Finset.prod_cons]
        simp only [addRightEmbedding_apply, Pi.add_apply, ↓reduceIte, hlj, haj, zero_add]
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ j := fun h ↦ Finset.notMem_range_self (h ▸ hi)
        simp [hne]
      simp only [addRightEmbedding_apply] at hprod_m ⊢
      rw [hmult_l, hmult_a, hprod_m, Nat.cast_mul, Nat.cast_mul]
      ring

/-- Spivey-type bivariate recurrence relation
$H_{n + m, \lambda}^Y(t) = \sum_{j=0}^{n} \sum_{k=0}^{m} \binom{m}{k} \frac{t^j}{j!}
\sum_{l_1 + \cdots + l_j = n,\, l_i \ge 1} \binom{n}{l_1, \dots, l_j}
\mathbb{E}\!\left[\langle S_j + n\lambda \rangle_{m - k, \lambda} \prod_{i=1}^{j}
\langle Y_i \rangle_{l_i, \lambda}\right] H_{k, \lambda}^Y(t)$. -/
theorem probHetBell_add_index
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam t : ℝ)
    {n m : ℕ} (hY : ∀ r ≤ n + m, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probHetBell Y μ lam (n + m) t =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (t ^ j / (j.factorial : ℝ)) *
          (∑ l ∈ (Finset.piAntidiag (Finset.range j) n).filter
              (fun l ↦ ∀ i ∈ Finset.range j, 1 ≤ l i),
            (Nat.multinomial (Finset.range j) l : ℝ) *
              ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq j ω + (n : ℝ) * lam) (m - k) *
                ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i) ∂μ) *
          probHetBell Y μ lam k t := by
  let R := MvPowerSeries (Fin 2) ℝ
  let f : PowerSeries ℝ := probDegAscReducedEGF Y μ lam
  let S : R := MvPowerSeries.X 0 + MvPowerSeries.X 1
  let A : R := f.subst (MvPowerSeries.X 1)
  let G : R := f.subst S - A
  have hf0 : PowerSeries.constantCoeff f = 0 := constantCoeff_probDegAscReducedEGF Y μ lam
  have hsubS : PowerSeries.HasSubst S :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [S])
  have hA0 : MvPowerSeries.constantCoeff A = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (by simp) f hf0
  have hsubA : PowerSeries.HasSubst A := PowerSeries.HasSubst.of_constantCoeff_zero hA0
  have hG0 : MvPowerSeries.constantCoeff G = 0 := by
    dsimp only [G]
    rw [map_sub, hA0, sub_zero,
      PowerSeries.constantCoeff_subst_eq_zero (by simp [S]) f hf0]
  have hsubG : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  let E : PowerSeries ℝ := (PowerSeries.exp ℝ).subst (PowerSeries.C t * f)
  have hlhs :
      (n.factorial : ℝ) * (m.factorial : ℝ) *
          MvPowerSeries.coeff (bivariateExp2 n m)
            ((PowerSeries.exp ℝ).subst (MvPowerSeries.C t * (f.subst S))) =
        probHetBell Y μ lam (n + m) t := by
    have hE_eq :
        (PowerSeries.exp ℝ).subst (MvPowerSeries.C t * (f.subst S)) = E.subst S := by
      have htf : PowerSeries.HasSubst (PowerSeries.C t * f) :=
        (PowerSeries.HasSubst.of_constantCoeff_zero' hf0).mul_right
      dsimp only [E]
      rw [PowerSeries.subst_comp_subst_apply htf hsubS,
        PowerSeries.subst_mul hsubS, PowerSeries.subst_C]
    rw [hE_eq, PowerSeries.coeff_subst hsubS]
    have hsupp : Function.support
        (fun r : ℕ ↦ PowerSeries.coeff r E • MvPowerSeries.coeff (bivariateExp2 n m) (S ^ r)) ⊆
        ({n + m} : Finset ℕ) := by
      intro r hr
      rw [Function.mem_support, smul_eq_mul] at hr
      rw [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      apply hr
      dsimp only [S]
      rw [MvPowerSeries.coeff_X_add_X_pow]
      simp [Ne.symm hne]
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, smul_eq_mul]
    dsimp only [S]
    rw [MvPowerSeries.coeff_X_add_X_pow]
    simp only [bivariateExp2_apply_zero, bivariateExp2_apply_one, ↓reduceIte]
    have hch : (((n + m).factorial : ℝ)) =
        ((n + m).choose n : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m)
      rw [Nat.add_sub_cancel_left] at h
      exact_mod_cast h.symm
    rw [probHetBell_def, hch]
    dsimp only [E]
    ring
  have hprod_series :
      (PowerSeries.exp ℝ).subst (MvPowerSeries.C t * (f.subst S)) =
        (PowerSeries.exp ℝ).subst (MvPowerSeries.C t * A) *
          (PowerSeries.exp ℝ).subst (MvPowerSeries.C t * G) := by
    have hsplit : MvPowerSeries.C t * (f.subst S) =
        MvPowerSeries.C t * A + MvPowerSeries.C t * G := by
      dsimp only [G]
      rw [← mul_add, add_sub_cancel]
    have htA0 : MvPowerSeries.constantCoeff (MvPowerSeries.C t * A) = 0 := by simp [hA0]
    have htG0 : MvPowerSeries.constantCoeff (MvPowerSeries.C t * G) = 0 := by simp [hG0]
    rw [hsplit, exp_subst_add_mv _ _ htA0 htG0]
  have hA_coeff (u v : ℕ) :
      MvPowerSeries.coeff (bivariateExp2 u v) ((PowerSeries.exp ℝ).subst (MvPowerSeries.C t * A)) =
        if u = 0 then PowerSeries.coeff v E else 0 := by
    have hEA : (PowerSeries.exp ℝ).subst (MvPowerSeries.C t * A) = E.subst (MvPowerSeries.X 1) := by
      have htf : PowerSeries.HasSubst (PowerSeries.C t * f) :=
        (PowerSeries.HasSubst.of_constantCoeff_zero' hf0).mul_right
      dsimp only [E, A]
      rw [PowerSeries.subst_comp_subst_apply htf (PowerSeries.HasSubst.X 1),
        PowerSeries.subst_mul (PowerSeries.HasSubst.X 1), PowerSeries.subst_C]
    rw [hEA, PowerSeries.coeff_subst_single]
    have hiff : bivariateExp2 u v = Finsupp.single 1 v ↔ u = 0 := by
      constructor
      · intro h
        simpa using DFunLike.congr_fun h 0
      · rintro rfl
        ext i
        fin_cases i <;> simp
    by_cases hu0 : u = 0
    · subst hu0
      simp [hiff]
    · have h1 : bivariateExp2 u v ≠ Finsupp.single 1 v := fun h ↦ hu0 (hiff.mp h)
      simp [h1, hu0]
  have hG0q (q : ℕ) : MvPowerSeries.coeff (bivariateExp2 0 q) G = 0 := by
    have h0q : bivariateExp2 0 q = Finsupp.single 1 q := by
      ext i
      fin_cases i <;> simp
    dsimp only [G]
    rw [map_sub, PowerSeries.coeff_subst_single, PowerSeries.coeff_subst hsubS]
    have hsupp : Function.support
        (fun w : ℕ ↦
          PowerSeries.coeff w f • MvPowerSeries.coeff (bivariateExp2 0 q) (S ^ w)) ⊆
        ({q} : Finset ℕ) := by
      intro w hw
      rw [Function.mem_support, smul_eq_mul] at hw
      rw [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      apply hw
      dsimp only [S]
      rw [MvPowerSeries.coeff_X_add_X_pow]
      simp [Ne.symm hne]
    rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_singleton, smul_eq_mul]
    dsimp only [S]
    rw [MvPowerSeries.coeff_X_add_X_pow]
    simp [h0q]
  have hG_pow_zero : ∀ r s d : ℕ, r < s → MvPowerSeries.coeff (bivariateExp2 r d) (G ^ s) = 0 := by
    intro r s d hrs
    induction s generalizing r d with
    | zero => exact absurd hrs (Nat.not_lt_zero r)
    | succ s ihs =>
      rw [pow_succ', coeff_bivariateExp2_mul]
      cases r with
      | zero =>
        refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have hp0 : p = 0 := by have := Finset.mem_range.mp hp; omega
        subst hp0
        rw [hG0q q, zero_mul]
      | succ r =>
        rw [Finset.sum_range_succ']
        have h0 : ∑ q ∈ Finset.range (d + 1),
            MvPowerSeries.coeff (bivariateExp2 0 q) G *
              MvPowerSeries.coeff (bivariateExp2 (r + 1 - 0) (d - q)) (G ^ s) = 0 :=
          Finset.sum_eq_zero fun q _ ↦ by rw [hG0q q, zero_mul]
        rw [h0, add_zero]
        refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        have han : a < r + 1 := Finset.mem_range.mp ha
        rw [ihs (r + 1 - (a + 1)) (d - q) (by omega), mul_zero]
  have hG_exp_coeff (d : ℕ) :
      MvPowerSeries.coeff (bivariateExp2 n d) ((PowerSeries.exp ℝ).subst (MvPowerSeries.C t * G)) =
        ∑ j ∈ Finset.range (n + 1),
          (t ^ j / (j.factorial : ℝ)) * MvPowerSeries.coeff (bivariateExp2 n d) (G ^ j) := by
    have htG : PowerSeries.HasSubst (MvPowerSeries.C t * G) := by
      simpa [Algebra.smul_def] using hsubG.smul (MvPowerSeries.C t)
    rw [PowerSeries.coeff_subst htG]
    have hsupp : Function.support
        (fun j : ℕ ↦ PowerSeries.coeff j (PowerSeries.exp ℝ) •
          MvPowerSeries.coeff (bivariateExp2 n d) ((MvPowerSeries.C t * G) ^ j)) ⊆
        ↑(Finset.range (n + 1)) := by
      intro j hj
      rw [Function.mem_support] at hj
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hnot
      have hnj : n < j := by omega
      apply hj
      rw [mul_pow, ← map_pow (MvPowerSeries.C (R := ℝ)), MvPowerSeries.coeff_C_mul,
        hG_pow_zero n j d hnj, mul_zero, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_pow, ← map_pow (MvPowerSeries.C (R := ℝ)), MvPowerSeries.coeff_C_mul,
      PowerSeries.coeff_exp, Algebra.smul_def, map_div₀, map_one, map_natCast]
    ring
  rw [← hlhs, hprod_series, coeff_bivariateExp2_mul, Finset.sum_eq_single 0]
  · simp only [Nat.sub_zero, hA_coeff 0, ↓reduceIte, hG_exp_coeff, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchm : (m.factorial : ℝ) =
        (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkm).symm
    have hinner := bivariate_shifted_reduced_egf_pow_coeff (Y := Y) (μ := μ) lam j n (m - k)
    dsimp only at hinner
    have hexp_sum :
        ∑ l ∈ (Finset.piAntidiag (Finset.range j) n).filter
            (fun l ↦ ∀ i ∈ Finset.range j, 1 ≤ l i),
          (Nat.multinomial (Finset.range j) l : ℝ) *
            ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq j ω + (n : ℝ) * lam) (m - k) *
              ∏ i ∈ Finset.range j, degenerateAscFactorial lam (Yseq i ω) (l i) ∂μ =
        (n.factorial : ℝ) * ((m - k).factorial : ℝ) *
          MvPowerSeries.coeff (bivariateExp2 n (m - k)) (G ^ j) := by
      rw [hinner]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hY' : ∀ r ≤ n + (m - k), Integrable (fun ω ↦ Y ω ^ r) μ :=
        fun r hr ↦ hY r (hr.trans (by omega))
      rw [expectation_spivey_inner_term hiid hident lam hY' (Finset.mem_filter.mp hl).1,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hexp_sum, hchm, probHetBell_def]
    dsimp only [E]
    ring
  · intro u _ hu0
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [hA_coeff u q, hu0]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hnot

/-- Classical $\lambda = 0$ Spivey-type bivariate recurrence
$\phi_{n + m}^Y(t) = \sum_{j=0}^{n} \sum_{k=0}^{m} \binom{m}{k} \frac{t^j}{j!}
\sum_{l_1 + \cdots + l_j = n,\, l_i \ge 1} \binom{n}{l_1, \dots, l_j}
\mathbb{E}\!\left[S_j^{m - k} \prod_{i=1}^{j} Y_i^{l_i}\right] \phi_k^Y(t)$. -/
theorem probBell_add_index
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (t : ℝ)
    {n m : ℕ} (hY : ∀ r ≤ n + m, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probBell Y μ (n + m) t =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (t ^ j / (j.factorial : ℝ)) *
          (∑ l ∈ (Finset.piAntidiag (Finset.range j) n).filter
              (fun l ↦ ∀ i ∈ Finset.range j, 1 ≤ l i),
            (Nat.multinomial (Finset.range j) l : ℝ) *
              ∫ ω, iidPartialSum Yseq j ω ^ (m - k) *
                ∏ i ∈ Finset.range j, Yseq i ω ^ l i ∂μ) *
          probBell Y μ k t := by
  simpa only [probHetBell_zero_lam, mul_zero, add_zero, degenerateAscFactorial_zero_left] using
    probHetBell_add_index hiid hident 0 t hY

/-- Classical $\lambda = 1$ Spivey-type bivariate recurrence
$\mathrm{LB}_{n + m}^Y(t) = \sum_{j=0}^{n} \sum_{k=0}^{m} \binom{m}{k} \frac{t^j}{j!}
\sum_{l_1 + \cdots + l_j = n,\, l_i \ge 1} \binom{n}{l_1, \dots, l_j}
\mathbb{E}\!\left[\langle S_j + n \rangle_{m - k} \prod_{i=1}^{j} \langle Y_i \rangle_{l_i}\right]
\mathrm{LB}_k^Y(t)$. -/
theorem probLahBell_add_index
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (t : ℝ)
    {n m : ℕ} (hY : ∀ r ≤ n + m, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probLahBell Y μ (n + m) t =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℝ) * (t ^ j / (j.factorial : ℝ)) *
          (∑ l ∈ (Finset.piAntidiag (Finset.range j) n).filter
              (fun l ↦ ∀ i ∈ Finset.range j, 1 ≤ l i),
            (Nat.multinomial (Finset.range j) l : ℝ) *
              ∫ ω, (ascPochhammer ℝ (m - k)).eval (iidPartialSum Yseq j ω + (n : ℝ)) *
                ∏ i ∈ Finset.range j, (ascPochhammer ℝ (l i)).eval (Yseq i ω) ∂μ) *
          probLahBell Y μ k t := by
  simpa only [probHetBell_one_lam, mul_one, degenerateAscFactorial_one_left] using
    probHetBell_add_index hiid hident 1 t hY

end SpiveyRecurrence

end Papers.arxiv_2601_09964
