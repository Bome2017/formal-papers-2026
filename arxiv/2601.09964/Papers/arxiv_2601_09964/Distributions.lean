module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim and Dae San Kim,
"Probabilistic heterogeneous Stirling numbers and Bell polynomials", arXiv:2601.09964 (v1),
https://arxiv.org/abs/2601.09964. Original paper copyright (c) 2026 Taekyun Kim and Dae San Kim,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2601_09964.Defs

import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Independence.InfinitePi

/-!
# Poisson and Bernoulli Applications of Probabilistic Heterogeneous Stirling and Bell Polynomials

Distribution-specific moment, exponential generating series, partial-sum expectation, and
polynomial evaluation identities for Poisson, Bernoulli, and discrete-uniform random variables from
Section 2 (lines 532--627) of *Probabilistic heterogeneous Stirling numbers and Bell polynomials*
by Taekyun Kim and Dae San Kim (`arXiv:2601.09964v1`,
`TK_Kim_143.tex`), together with formal counterexamples for the two
index discrepancies in the printed statements of Theorems 2.16 and 2.20 and a joint
intended-domain non-vacuity witness on infinite i.i.d. product spaces.

## Main declarations

- **Poisson moments, formal EGF & partial sums**: `integrable_pow_of_hasLaw_poissonMeasure`,
  `tendsto_abs_moment_div_factorial_of_hasLaw_poissonMeasure`, `poisson_degAscMoment_nnreal`,
  `poisson_degAscMoment`, `poisson_probDegAscEGF_nnreal`, `poisson_probDegAscEGF`,
  `hasLaw_iidPartialSum_poissonMeasure`, `poisson_degAscMoment_iidPartialSum_nnreal`,
  `poisson_degAscMoment_iidPartialSum`, `poisson_degAscMoment_sum_range`,
  `exists_poisson_partialSum_index_typo_counterexample`, `poisson_probHetBell_nnreal`,
  `poisson_probHetBell`.
- **Bernoulli moments, Bell/Stirling evaluations & discrete-uniform rising sums**:
  `integrable_pow_of_hasLaw_bernoulliMeasure`,
  `tendsto_abs_moment_div_factorial_of_hasLaw_bernoulliMeasure`, `bernoulli_degAscMoment_of_pos`,
  `bernoulli_probDegAscReducedEGF`, `bernoulli_probDegAscEGF`, `bernoulli_probHetStirlingSecond`,
  `bernoulli_probHetBell`, `sum_Icc_degenerateAscFactorial_eq_sum_hetStirlingSecond`,
  `uniformOn_Icc_degAscMoment_eq_sum_hetStirlingSecond`,
  `bernoulli_degAscMoment_iidPartialSum_eq_sum_range`,
  `bernoulli_degAscMoment_iidPartialSum_eq_sum_Icc`,
  `exists_bernoulli_partialSum_zero_erratum_counterexample`.
- **Joint intended-domain non-vacuity witness**:
  `exists_poisson_and_bernoulli_intended_domain_witness`.

## Source correspondence

Source file: `TK_Kim_143.tex`:
- Section 1, Eq. `\label{1}` (lines 92--96, verified unconditionally for Poisson and Bernoulli):
  `integrable_pow_of_hasLaw_poissonMeasure`,
  `tendsto_abs_moment_div_factorial_of_hasLaw_poissonMeasure`,
  `integrable_pow_of_hasLaw_bernoulliMeasure`,
  `tendsto_abs_moment_div_factorial_of_hasLaw_bernoulliMeasure`.
- Section 2, Eqs. `\label{48}`--`\label{49}` & Theorem 2.16 (lines 532--548):
  `poisson_degAscMoment_nnreal`, `poisson_degAscMoment`, `poisson_probDegAscEGF_nnreal`,
  `poisson_probDegAscEGF`, `hasLaw_iidPartialSum_poissonMeasure`,
  `poisson_degAscMoment_iidPartialSum_nnreal`, `poisson_degAscMoment_iidPartialSum`,
  `poisson_degAscMoment_sum_range`, `exists_poisson_partialSum_index_typo_counterexample`.
- Section 2, Eq. `\label{50}` & Theorem 2.17 (lines 549--561): `poisson_probHetBell_nnreal`,
  `poisson_probHetBell`.
- Section 2, Eqs. `\label{51}`--`\label{54}` & Theorem 2.18 (lines 562--586):
  `bernoulli_degAscMoment_of_pos`, `bernoulli_probDegAscReducedEGF`, `bernoulli_probDegAscEGF`,
  `bernoulli_probHetStirlingSecond`, `bernoulli_probHetBell`.
- Section 2, Eq. `\label{55}` & Lemma 2.19 (lines 587--599): general ring identity
  `sum_Icc_degenerateAscFactorial_eq_sum_hetStirlingSecond` (in `Papers.arxiv_2601_09964`) and
  discrete-uniform expectation specialization
  `uniformOn_Icc_degAscMoment_eq_sum_hetStirlingSecond`.
- Section 2, Eqs. `\label{56}`--`\label{58}` & Theorem 2.20 (lines 600--627):
  `bernoulli_degAscMoment_iidPartialSum_eq_sum_range`,
  `bernoulli_degAscMoment_iidPartialSum_eq_sum_Icc`,
  `exists_bernoulli_partialSum_zero_erratum_counterexample`.

## Formalization Notes

1. **Theorem 2.16 middle partial-sum index discrepancy (lines 545--547)**: Eq. `\label{49}` (line
   539) derives $\mathbb{E}[\langle S_k \rangle_{n, \lambda}] =
   \mathbb{E}[\langle Y_1 + \cdots + Y_k \rangle_{n, \lambda}] = H_{n, \lambda}(k\alpha)$, whereas
   the displayed chain in Theorem 2.16 writes $Y_1 + Y_2 + \cdots + Y_n$ in the middle term.
   `poisson_degAscMoment_iidPartialSum` and `poisson_degAscMoment_sum_range` formalize the $k$-term
   sum matching $S_k$ and Eq. `\label{49}`, while
   `exists_poisson_partialSum_index_typo_counterexample` exhibits an infinite i.i.d.
   $\mathrm{Po}(\mathbb{R}, 1)$ space on which $\alpha = 1$, $k = 2$, $n = 1$, $\lambda = 1$ gives
   $\mathbb{E}[\langle S_2 \rangle_{1, 1}] = H_{1, 1}(2) = 2$ whereas the $n$-term sum gives
   $\mathbb{E}[\langle S_1 \rangle_{1, 1}] = 1 \neq 2$.
2. **Theorem 2.20 lower summation bound at $n = 0$ (lines 622--627)**: Eq. `\label{57}` (line 613)
   sums from $j = 0$ to $n$, whereas Theorem 2.20 states "For $n \ge 0$" with lower summation bound
   $j = 1$. Since $H_\lambda(n, 0) = 0$ for $n \ge 1$ and $H_\lambda(0, 0) = 1$, the $j = 1$ sum
   agrees for all $n \ge 1$ (`bernoulli_degAscMoment_iidPartialSum_eq_sum_Icc`) and the $j = 0$ sum
   holds for all $n \ge 0$ (`bernoulli_degAscMoment_iidPartialSum_eq_sum_range`). At $n = 0$,
   `exists_bernoulli_partialSum_zero_erratum_counterexample` shows on an infinite i.i.d.
   $\mathrm{Ber}(1, 0, 1/2)$ space that $\mathbb{E}[\langle S_1 \rangle_{0, 1}] = 1$ while the
   empty $j \in [1, 0]$ sum evaluates to $0 \neq 1$.
-/

@[expose] public section

open Combinatorics Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2601_09964

/-! ### Exponential moment tail helper -/

section MomentTailHelper

private lemma tendsto_abs_moment_div_factorial_of_integrable_exp_abs {Ω : Type*}
    [MeasurableSpace Ω] {Y : Ω → ℝ} {μ : Measure Ω}
    (hpow : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) μ) (s : ℝ)
    (hexp : Integrable (fun ω ↦ Real.exp (|s| * |Y ω|)) μ) :
    Filter.Tendsto
      (fun n : ℕ ↦ |s| ^ n * (∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ)) Filter.atTop (𝓝 0) := by
  let g : ℕ → Ω → ℝ := fun n ω ↦ (|s| * |Y ω|) ^ n / (n.factorial : ℝ)
  have hg_eq (n : ℕ) : g n = fun ω ↦ (|s| ^ n / (n.factorial : ℝ)) * |Y ω| ^ n := by
    ext ω; dsimp [g]; rw [mul_pow]; ring
  have hg_int (n : ℕ) : Integrable (g n) μ := by rw [hg_eq n]; exact (hpow n).const_mul _
  have hg_nonneg (n : ℕ) (ω : Ω) : 0 ≤ g n ω := by dsimp [g]; positivity
  have hint_nonneg (n : ℕ) : 0 ≤ ∫ ω, g n ω ∂μ := integral_nonneg (hg_nonneg n)
  have hpoint (ω : Ω) :
      (∑' n : ℕ, ENNReal.ofReal (g n ω)) = ENNReal.ofReal (Real.exp (|s| * |Y ω|)) := by
    have hsum : HasSum (fun n : ℕ ↦ g n ω) (Real.exp (|s| * |Y ω|)) := by
      rw [_root_.Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (|s| * |Y ω|)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hg_nonneg n ω) hsum.summable, hsum.tsum_eq]
  have htsum_lt_top : (∑' n : ℕ, ENNReal.ofReal (∫ ω, g n ω ∂μ)) < ⊤ := by
    calc ∑' n : ℕ, ENNReal.ofReal (∫ ω, g n ω ∂μ)
        = ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (g n ω) ∂μ := by
          congr 1 with n
          exact ofReal_integral_eq_lintegral_ofReal (hg_int n)
            (Filter.Eventually.of_forall (hg_nonneg n))
      _ = ∫⁻ ω, (∑' n : ℕ, ENNReal.ofReal (g n ω)) ∂μ :=
          (lintegral_tsum fun n ↦ (hg_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal).symm
      _ = ∫⁻ ω, ‖Real.exp (|s| * |Y ω|)‖ₑ ∂μ := by
          refine lintegral_congr fun ω ↦ ?_
          rw [hpoint ω, Real.eNorm_eq_ofReal (Real.exp_pos _).le]
      _ < ⊤ := hexp.2
  have hsummable : Summable (fun n : ℕ ↦ ∫ ω, g n ω ∂μ) := by
    simpa only [ENNReal.toReal_ofReal (hint_nonneg _)] using
      ENNReal.summable_toReal htsum_lt_top.ne
  refine hsummable.tendsto_atTop_zero.congr fun n ↦ ?_
  rw [hg_eq n, integral_const_mul]; ring

end MomentTailHelper

/-! ### Poisson distribution applications -/

section Poisson

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every raw power moment $\mathbb{E}[Y^n]$ of a real-valued Poisson random variable
`HasLaw Y Po(ℝ, r) μ` is integrable. -/
theorem integrable_pow_of_hasLaw_poissonMeasure {Y : Ω → ℝ} {μ : Measure Ω} {r : ℝ≥0}
    (hY : HasLaw Y Po(ℝ, r) μ) (n : ℕ) :
    Integrable (fun ω ↦ Y ω ^ n) μ := by
  have hbase : Integrable (fun x : ℝ ↦ x ^ n) Po(ℝ, r) := by
    simpa only [Real.rpow_natCast] using
      integrable_rpow_of_mem_interior_integrableExpSet
        (X := fun x : ℝ ↦ x) (μ := Po(ℝ, r))
        (by simp [TauCeti.Probability.integrableExpSet_id_map_cast_poissonMeasure])
        (Nat.cast_nonneg n)
  exact hY.integrable_fun_comp hbase

/-- Exponential moment tail condition $\lim_{n \to \infty} |s|^n \mathbb{E}[|Y|^n] / n! = 0$ for
every $s \in \mathbb{R}$ when `Y` has Poisson law `Po(ℝ, r)`. -/
theorem tendsto_abs_moment_div_factorial_of_hasLaw_poissonMeasure {Y : Ω → ℝ} {μ : Measure Ω}
    {r : ℝ≥0} (hY : HasLaw Y Po(ℝ, r) μ) (s : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ |s| ^ n * (∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ)) Filter.atTop (𝓝 0) := by
  have habs_pow : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) μ :=
    (forall_integrable_pow_iff_aemeasurable_and_integrable_abs_pow.mp
      (integrable_pow_of_hasLaw_poissonMeasure hY)).2
  have hexp_po : Integrable (fun x : ℝ ↦ Real.exp (|s| * |x|)) Po(ℝ, r) := by
    have hpos := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r |s|
    have hneg := TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure r (-|s|)
    refine (hpos.add hneg).mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx, show |s| * -x = -|s| * x by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  exact tendsto_abs_moment_div_factorial_of_integrable_exp_abs habs_pow s
    (hY.integrable_fun_comp hexp_po)

/-- For a real-valued Poisson random variable `HasLaw Y Po(ℝ, r) μ`, the $n$-th degenerate
rising-factorial moment equals `(hetBellPoly lam n).eval (r : ℝ)`. -/
theorem poisson_degAscMoment_nnreal {Y : Ω → ℝ} {μ : Measure Ω} {r : ℝ≥0}
    (hY : HasLaw Y Po(ℝ, r) μ) (lam : ℝ) (n : ℕ) :
    degAscMoment Y μ lam n = (hetBellPoly lam n).eval (r : ℝ) := by
  have hmeas_deg : Measurable fun x : ℝ ↦ degenerateAscFactorial lam x n := by
    simp_rw [degenerateAscFactorial_def]; fun_prop
  rw [degAscMoment_def, ← Function.comp_def (f := fun x : ℝ ↦ degenerateAscFactorial lam x n),
    hY.integral_comp hmeas_deg.aestronglyMeasurable,
    integral_map Measurable.of_discrete.aemeasurable hmeas_deg.aestronglyMeasurable,
    integral_poissonMeasure r (fun k ↦ degenerateAscFactorial lam (k : ℝ) n),
    Real.eval_hetBellPoly_eq_exp_neg_mul_tsum lam (r : ℝ) n, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [smul_eq_mul]; ring

/-- For a real-valued Poisson random variable with positive real parameter $\alpha > 0$
(`HasLaw Y Po(ℝ, α.toNNReal) μ`), the $n$-th degenerate rising-factorial moment equals
$H_{n, \lambda}(\alpha)$. -/
theorem poisson_degAscMoment {Y : Ω → ℝ} {μ : Measure Ω} {α : ℝ} (hα : 0 < α)
    (hY : HasLaw Y Po(ℝ, α.toNNReal) μ) (lam : ℝ) (n : ℕ) :
    degAscMoment Y μ lam n = (hetBellPoly lam n).eval α := by
  rw [poisson_degAscMoment_nnreal hY lam n, Real.coe_toNNReal α hα.le]

/-- Formal exponential generating series identity
$\mathbb{E}[e_\lambda^{-Y}(-X)] = \exp\bigl(r (e_\lambda^{-1}(-X) - 1)\bigr)$ in
$\mathbb{R}\llbracket X \rrbracket$ for `HasLaw Y Po(ℝ, r) μ`. -/
theorem poisson_probDegAscEGF_nnreal {Y : Ω → ℝ} {μ : Measure Ω} {r : ℝ≥0}
    (hY : HasLaw Y Po(ℝ, r) μ) (lam : ℝ) :
    probDegAscEGF Y μ lam =
      (PowerSeries.exp ℝ).subst
        (PowerSeries.C (r : ℝ) * (PowerSeries.rescale (-1) (PowerSeries.degExp lam (-1)) - 1)) := by
  ext n
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hn_ne
  rw [coeff_probDegAscEGF, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul,
    poisson_degAscMoment_nnreal hY lam n,
    PowerSeries.factorial_mul_coeff_subst_exp_degExp_sub_one lam (r : ℝ) n]

/-- Formal exponential generating series identity
$\mathbb{E}[e_\lambda^{-Y}(-X)] = \exp\bigl(\alpha (e_\lambda^{-1}(-X) - 1)\bigr)$ in
$\mathbb{R}\llbracket X \rrbracket$ for a Poisson random variable with rate $\alpha > 0$. -/
theorem poisson_probDegAscEGF {Y : Ω → ℝ} {μ : Measure Ω} {α : ℝ} (hα : 0 < α)
    (hY : HasLaw Y Po(ℝ, α.toNNReal) μ) (lam : ℝ) :
    probDegAscEGF Y μ lam =
      (PowerSeries.exp ℝ).subst
        (PowerSeries.C α * (PowerSeries.rescale (-1) (PowerSeries.degExp lam (-1)) - 1)) := by
  rw [poisson_probDegAscEGF_nnreal hY lam, Real.coe_toNNReal α hα.le]

/-- The $k$-fold partial sum `iidPartialSum Yseq k` of an i.i.d. real-valued Poisson sequence of
rate `r` has law `Po(ℝ, k * r)`. -/
theorem hasLaw_iidPartialSum_poissonMeasure {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω}
    {r : ℝ≥0} (hY : HasLaw Y Po(ℝ, r) μ) (hiid : iIndepFun Yseq μ)
    (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (k : ℕ) :
    HasLaw (iidPartialSum Yseq k) Po(ℝ, (k : ℝ≥0) * r) μ := by
  have : IsProbabilityMeasure μ := hiid.isProbabilityMeasure
  induction k with
  | zero =>
    have h0_meas : Po(ℝ, ((0 : ℕ) : ℝ≥0) * r) = Measure.dirac (0 : ℝ) := by
      rw [Nat.cast_zero, zero_mul, TauCeti.Probability.poissonMeasure_zero,
        Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero]
    rw [h0_meas]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun ω ↦ iidPartialSum_zero Yseq ω)
  | succ k ih =>
    have hYk : HasLaw (Yseq k) Po(ℝ, r) μ :=
      ⟨(hident k).aemeasurable_fst, (hident k).map_eq.trans hY.map_eq⟩
    have hind : IndepFun (iidPartialSum Yseq k) (Yseq k) μ :=
      indepFun_iidPartialSum_of_le hiid (fun i ↦ (hident i).aemeasurable_fst) (le_refl k)
    have hadd := hind.hasLaw_add_map_cast_poissonMeasure ih hYk
    have hrate : (k : ℝ≥0) * r + r = ((k + 1 : ℕ) : ℝ≥0) * r := by push_cast; ring
    have hfun : iidPartialSum Yseq (k + 1) = iidPartialSum Yseq k + Yseq k := by
      ext ω; exact iidPartialSum_succ Yseq k ω
    rwa [hrate, ← hfun] at hadd

/-- For an i.i.d. sequence `Yseq` of real-valued Poisson random variables with rate `r : ℝ≥0`,
$\mathbb{E}[\langle S_k \rangle_{n, \lambda}] = H_{n, \lambda}(k r)$. -/
theorem poisson_degAscMoment_iidPartialSum_nnreal {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω}
    {r : ℝ≥0} (hY : HasLaw Y Po(ℝ, r) μ) (hiid : iIndepFun Yseq μ)
    (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) (k n : ℕ) :
    ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq k ω) n ∂μ =
      (hetBellPoly lam n).eval ((k : ℝ) * (r : ℝ)) := by
  have hSk := hasLaw_iidPartialSum_poissonMeasure hY hiid hident k
  simpa only [degAscMoment_def, NNReal.coe_mul, NNReal.coe_natCast] using
    poisson_degAscMoment_nnreal hSk lam n

/-- For an i.i.d. sequence `Yseq` of real-valued Poisson random variables with parameter
$\alpha > 0$, $\mathbb{E}[\langle S_k \rangle_{n, \lambda}] = H_{n, \lambda}(k \alpha)$. -/
theorem poisson_degAscMoment_iidPartialSum {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) (hY : HasLaw Y Po(ℝ, α.toNNReal) μ) (hiid : iIndepFun Yseq μ)
    (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) (k n : ℕ) :
    ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq k ω) n ∂μ =
      (hetBellPoly lam n).eval ((k : ℝ) * α) := by
  rw [poisson_degAscMoment_iidPartialSum_nnreal hY hiid hident lam k n, Real.coe_toNNReal α hα.le]

/-- Explicit $k$-term partial-sum form
$\mathbb{E}[\langle \sum_{j=0}^{k-1} Y_j \rangle_{n, \lambda}] = H_{n, \lambda}(k \alpha)$ for an
i.i.d. sequence of real-valued Poisson random variables with parameter $\alpha > 0$. -/
theorem poisson_degAscMoment_sum_range {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω}
    {α : ℝ} (hα : 0 < α) (hY : HasLaw Y Po(ℝ, α.toNNReal) μ) (hiid : iIndepFun Yseq μ)
    (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) (k n : ℕ) :
    ∫ ω, degenerateAscFactorial lam (∑ j ∈ Finset.range k, Yseq j ω) n ∂μ =
      (hetBellPoly lam n).eval ((k : ℝ) * α) := by
  simp_rw [← iidPartialSum_def]
  exact poisson_degAscMoment_iidPartialSum hα hY hiid hident lam k n

/-- Concrete infinite i.i.d. $\mathrm{Po}(\mathbb{R}, 1)$ counterexample to the $n$-term partial-sum
index discrepancy: at $\alpha = 1$, $k = 2$, $n = 1$, $\lambda = 1$, all standing moment, MGF, and
independence hypotheses hold, $\mathbb{E}[\langle S_2 \rangle_{1, 1}] = H_{1, 1}(2 \cdot 1) = 2$,
and $\mathbb{E}[\langle S_1 \rangle_{1, 1}] = 1 \neq 2$. -/
theorem exists_poisson_partialSum_index_typo_counterexample :
    ∃ (μ : Measure (ℕ → ℝ)) (Yseq : ℕ → (ℕ → ℝ) → ℝ) (Y : (ℕ → ℝ) → ℝ),
      μ = Measure.infinitePi (fun _ : ℕ ↦ Po(ℝ, 1)) ∧
      IsProbabilityMeasure μ ∧
      HasLaw Y Po(ℝ, (1 : ℝ).toNNReal) μ ∧
      iIndepFun Yseq μ ∧
      (∀ j, IdentDistrib (Yseq j) Y μ μ) ∧
      (∀ r : ℕ, Integrable (fun ω ↦ Y ω ^ r) μ) ∧
      (∀ s : ℝ, Filter.Tendsto
        (fun m : ℕ ↦ |s| ^ m * (∫ ω, |Y ω| ^ m ∂μ) / (m.factorial : ℝ)) Filter.atTop (𝓝 0)) ∧
      ∫ ω, degenerateAscFactorial 1 (iidPartialSum Yseq 2 ω) 1 ∂μ =
        (hetBellPoly 1 1).eval ((2 : ℝ) * 1) ∧
      (hetBellPoly (1 : ℝ) 1).eval ((2 : ℝ) * 1) = 2 ∧
      ∫ ω, degenerateAscFactorial 1 (iidPartialSum Yseq 1 ω) 1 ∂μ = 1 ∧
      (∫ ω, degenerateAscFactorial 1 (iidPartialSum Yseq 1 ω) 1 ∂μ) ≠
        (hetBellPoly 1 1).eval ((2 : ℝ) * 1) := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Po(ℝ, 1)
  let Yseq : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let Y : (ℕ → ℝ) → ℝ := Yseq 0
  have hY : HasLaw Y Po(ℝ, (1 : ℝ).toNNReal) μ := by
    simpa only [Real.toNNReal_one] using
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Po(ℝ, 1)) 0).hasLaw
  have hiid : iIndepFun Yseq μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ Po(ℝ, 1)
  have hident : ∀ j, IdentDistrib (Yseq j) Y μ μ :=
    fun j ↦ Measure.identDistrib_eval_infinitePi Po(ℝ, 1) j 0
  have hbell2 : (hetBellPoly (1 : ℝ) 1).eval ((2 : ℝ) * 1) = 2 := by
    rw [eval_hetBellPoly, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [hetStirlingSecond_succ_succ]
  have hS1 : ∫ ω, degenerateAscFactorial 1 (iidPartialSum Yseq 1 ω) 1 ∂μ = 1 := by
    rw [poisson_degAscMoment_iidPartialSum zero_lt_one hY hiid hident 1 1 1, eval_hetBellPoly,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [hetStirlingSecond_succ_succ]
  exact ⟨μ, Yseq, Y, rfl, inferInstance, hY, hiid, hident,
    integrable_pow_of_hasLaw_poissonMeasure hY,
    tendsto_abs_moment_div_factorial_of_hasLaw_poissonMeasure hY,
    poisson_degAscMoment_iidPartialSum zero_lt_one hY hiid hident 1 2 1,
    hbell2, hS1, by rw [hS1, hbell2]; norm_num⟩

/-- Touchard--Bell polynomial expansion
$H_{n, \lambda}^Y(x) = \sum_{k=0}^{n} \phi_k(x)\, H_\lambda(n, k)\, r^k$ for a real-valued Poisson
random variable `HasLaw Y Po(ℝ, r) μ`. -/
theorem poisson_probHetBell_nnreal {Y : Ω → ℝ} {μ : Measure Ω} {r : ℝ≥0}
    (hY : HasLaw Y Po(ℝ, r) μ) (lam : ℝ) (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x =
      ∑ k ∈ Finset.range (n + 1),
        (bellPoly ℝ k).eval x * hetStirlingSecond lam n k * (r : ℝ) ^ k := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  let u : PowerSeries ℝ := PowerSeries.rescale (-1) (PowerSeries.degExp lam (-1)) - 1
  let v : PowerSeries ℝ := PowerSeries.C (r : ℝ) * u
  let a : PowerSeries ℝ := PowerSeries.C x * (PowerSeries.exp ℝ - 1)
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, PowerSeries.coeff_rescale,
      PowerSeries.coeff_degExp, PowerSeries.coeff_one]
    simp
  have hv0 : PowerSeries.constantCoeff v = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_C, hu0, mul_zero]
  have ha0 : PowerSeries.constantCoeff a = 0 := by simp [a]
  have hsub_v : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' hv0
  have hsub_a : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  have hred : PowerSeries.C x * probDegAscReducedEGF Y μ lam = PowerSeries.subst v a := by
    rw [probDegAscReducedEGF_eq_sub_one, poisson_probDegAscEGF_nnreal hY lam]
    symm
    dsimp [a]
    rw [← PowerSeries.coe_substAlgHom hsub_v, map_mul, map_sub, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_C]
    rfl
  have hcomp :
      (PowerSeries.exp ℝ).subst (PowerSeries.C x * probDegAscReducedEGF Y μ lam) =
        PowerSeries.subst v ((PowerSeries.exp ℝ).subst a) := by
    rw [hred, ← PowerSeries.subst_comp_subst_apply hsub_a hsub_v (PowerSeries.exp ℝ)]
  have hbell_u (k : ℕ) :
      incompleteBellPoly n k (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m u) =
        hetStirlingSecond lam n k := by
    rw [← factorial_mul_coeff_pow_eq_incompleteBellPoly hu0 n k]
    dsimp only [u]
    exact PowerSeries.factorial_mul_coeff_degExp_sub_one_pow lam n k
  have hbell_v (k : ℕ) :
      incompleteBellPoly n k (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m v) =
        (r : ℝ) ^ k * hetStirlingSecond lam n k := by
    have hseq :
        (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m v) =
          fun m ↦ (r : ℝ) * ((m.factorial : ℝ) * PowerSeries.coeff m u) := by
      ext m; dsimp [v]; rw [PowerSeries.coeff_C_mul]; ring
    rw [hseq, incompleteBellPoly_smul, hbell_u]
  have ha_coeff (k : ℕ) :
      (k.factorial : ℝ) * PowerSeries.coeff k ((PowerSeries.exp ℝ).subst a) =
        (bellPoly ℝ k).eval x := by
    have hdeg0 : PowerSeries.rescale (-1) (PowerSeries.degExp (0 : ℝ) (-1)) =
        PowerSeries.exp ℝ := by
      ext m; rw [PowerSeries.coeff_rescale_neg_one_degExp_neg]; simp
    have h1 := PowerSeries.factorial_mul_coeff_subst_exp_degExp_sub_one (0 : ℝ) x k
    rw [hdeg0] at h1
    simpa [a, eval_hetBellPoly, eval_bellPoly, hetStirlingSecond_zero_left] using h1
  rw [probHetBell_def, hcomp,
    factorial_mul_coeff_subst_eq_sum_incompleteBellPoly _ hv0 n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ha_coeff k, hbell_v k]
  ring

/-- Touchard--Bell polynomial expansion
$H_{n, \lambda}^Y(x) = \sum_{k=0}^{n} \phi_k(x)\, H_\lambda(n, k)\, \alpha^k$ for a real-valued
Poisson random variable with parameter $\alpha > 0$. -/
theorem poisson_probHetBell {Y : Ω → ℝ} {μ : Measure Ω} {α : ℝ} (hα : 0 < α)
    (hY : HasLaw Y Po(ℝ, α.toNNReal) μ) (lam : ℝ) (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x =
      ∑ k ∈ Finset.range (n + 1),
        (bellPoly ℝ k).eval x * hetStirlingSecond lam n k * α ^ k := by
  rw [poisson_probHetBell_nnreal hY lam n x, Real.coe_toNNReal α hα.le]

end Poisson

/-! ### Bernoulli and discrete-uniform distribution applications -/

section Bernoulli

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Every raw power moment $\mathbb{E}[Y^n]$ of a real-valued Bernoulli random variable
`HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ` is integrable. -/
theorem integrable_pow_of_hasLaw_bernoulliMeasure {Y : Ω → ℝ} {μ : Measure Ω} {p : unitInterval}
    (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ) (n : ℕ) :
    Integrable (fun ω ↦ Y ω ^ n) μ :=
  hY.integrable_fun_comp (integrable_bernoulliMeasure (1 : ℝ) (0 : ℝ) p fun x ↦ x ^ n)

/-- Exponential moment tail condition $\lim_{n \to \infty} |s|^n \mathbb{E}[|Y|^n] / n! = 0$ for
every $s \in \mathbb{R}$ when `Y` has Bernoulli law `Ber((1 : ℝ), (0 : ℝ), p)`. -/
theorem tendsto_abs_moment_div_factorial_of_hasLaw_bernoulliMeasure {Y : Ω → ℝ} {μ : Measure Ω}
    {p : unitInterval} (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ) (s : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ |s| ^ n * (∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ)) Filter.atTop (𝓝 0) :=
  tendsto_abs_moment_div_factorial_of_integrable_exp_abs
    (fun n ↦ hY.integrable_fun_comp
      (integrable_bernoulliMeasure (1 : ℝ) (0 : ℝ) p fun x ↦ |x| ^ n))
    s
    (hY.integrable_fun_comp
      (integrable_bernoulliMeasure (1 : ℝ) (0 : ℝ) p fun x ↦ Real.exp (|s| * |x|)))

/-- Positive-order degenerate rising-factorial moment
$\mathbb{E}[\langle Y \rangle_{n, \lambda}] = \langle 1 \rangle_{n, \lambda}\, p$ for $n \ge 1$ and
a Bernoulli random variable `HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ`. -/
theorem bernoulli_degAscMoment_of_pos {Y : Ω → ℝ} {μ : Measure Ω} {p : unitInterval}
    (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ) (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    degAscMoment Y μ lam n = degenerateAscFactorial lam 1 n * (p : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hmeas_deg : Measurable fun x : ℝ ↦ degenerateAscFactorial lam x (m + 1) := by
    simp_rw [degenerateAscFactorial_def]; fun_prop
  rw [degAscMoment_def, ← Function.comp_def (f := fun x : ℝ ↦ degenerateAscFactorial lam x (m + 1)),
    hY.integral_comp hmeas_deg.aestronglyMeasurable, integral_bernoulliMeasure]
  simp only [smul_eq_mul, degenerateAscFactorial_zero_arg_succ]
  ring

/-- Reduced formal exponential generating series identity
$\sum_{n=1}^{\infty} \frac{1}{n!} \mathbb{E}[\langle Y \rangle_{n, \lambda}] X^n =
p (e_\lambda^{-1}(-X) - 1)$ for `HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ`. -/
theorem bernoulli_probDegAscReducedEGF {Y : Ω → ℝ} {μ : Measure Ω} {p : unitInterval}
    (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ) (lam : ℝ) :
    probDegAscReducedEGF Y μ lam =
      PowerSeries.C (p : ℝ) * (PowerSeries.rescale (-1) (PowerSeries.degExp lam (-1)) - 1) := by
  ext (_ | m)
  · rw [coeff_probDegAscReducedEGF_zero, PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, PowerSeries.coeff_one]
    simp
  · rw [coeff_probDegAscReducedEGF_succ, bernoulli_degAscMoment_of_pos hY lam (Nat.succ_pos m),
      PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_rescale_neg_one_degExp_neg,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), sub_zero]
    simp only [map_inv₀, map_natCast]
    ring

/-- Formal exponential generating series identity
$\mathbb{E}[e_\lambda^{-Y}(-X)] = p (e_\lambda^{-1}(-X) - 1) + 1$ in
$\mathbb{R}\llbracket X \rrbracket$ for `HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ`. -/
theorem bernoulli_probDegAscEGF {Y : Ω → ℝ} {μ : Measure Ω} {p : unitInterval}
    (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ) (lam : ℝ) :
    probDegAscEGF Y μ lam =
      PowerSeries.C (p : ℝ) * (PowerSeries.rescale (-1) (PowerSeries.degExp lam (-1)) - 1) + 1 := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  rw [← bernoulli_probDegAscReducedEGF hY lam, probDegAscReducedEGF_eq_sub_one, sub_add_cancel]

/-- Explicit Bernoulli probabilistic heterogeneous Stirling evaluation
$H_\lambda^Y(n, k) = p^k H_\lambda(n, k)$ for `HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ`. -/
theorem bernoulli_probHetStirlingSecond {Y : Ω → ℝ} {μ : Measure Ω} {p : unitInterval}
    (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ) (lam : ℝ) (n k : ℕ) :
    probHetStirlingSecond Y μ lam n k = (p : ℝ) ^ k * hetStirlingSecond lam n k := by
  have hrat : ((k.factorial : ℝ)⁻¹) = algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ := by simp
  rw [probHetStirlingSecond_def, bernoulli_probDegAscReducedEGF hY lam, mul_pow,
    ← map_pow (PowerSeries.C (R := ℝ)), PowerSeries.coeff_smul, PowerSeries.coeff_C_mul,
    smul_eq_mul, ← PowerSeries.factorial_mul_coeff_degExp_sub_one_pow lam n k,
    PowerSeries.coeff_smul, smul_eq_mul, hrat]
  ring

/-- Explicit Bernoulli probabilistic heterogeneous Bell polynomial evaluation
$H_{n, \lambda}^Y(x) = H_{n, \lambda}(x p)$ for `HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ`. -/
theorem bernoulli_probHetBell {Y : Ω → ℝ} {μ : Measure Ω} {p : unitInterval}
    (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ) (lam : ℝ) (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x = (hetBellPoly lam n).eval (x * (p : ℝ)) := by
  rw [probHetBell_eq_sum_probHetStirlingSecond, eval_hetBellPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernoulli_probHetStirlingSecond hY lam n k]
  ring

/-- Degenerate rising-factorial finite sum identity (Lemma 2.19):
$\sum_{j=1}^{k} \langle j \rangle_{n, \lambda} =
\sum_{l=1}^{n} H_\lambda(n, l)\, l!\, \binom{k + 1}{l + 1}$ for $n \ge 1$. -/
theorem sum_Icc_degenerateAscFactorial_eq_sum_hetStirlingSecond
    {A : Type*} [CommRing A] (lam : A) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, degenerateAscFactorial lam (j : A) n =
      ∑ l ∈ Finset.Icc 1 n,
        hetStirlingSecond lam n l * (l.factorial : A) * ((k + 1).choose (l + 1) : A) :=
  Combinatorics.sum_Icc_degenerateAscFactorial_eq_sum_hetStirlingSecond lam hn k

/-- For a discrete-uniform random variable `Y` on $\{1, \dots, k\}$ ($k \ge 1$) and any $n \ge 1$,
$\mathbb{E}[\langle Y \rangle_{n, \lambda}] =
\frac{1}{k} \sum_{l=1}^{n} H_\lambda(n, l)\, l!\, \binom{k + 1}{l + 1}$. -/
theorem uniformOn_Icc_degAscMoment_eq_sum_hetStirlingSecond {Y : Ω → ℝ} {μ : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k)
    (hY : HasLaw Y ((uniformOn (Finset.Icc 1 k : Set ℕ)).map (Nat.cast : ℕ → ℝ)) μ)
    (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    degAscMoment Y μ lam n =
      (∑ l ∈ Finset.Icc 1 n,
        hetStirlingSecond lam n l * (l.factorial : ℝ) * ((k + 1).choose (l + 1) : ℝ)) /
        (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hmeas_deg : Measurable fun x : ℝ ↦ degenerateAscFactorial lam x n := by
    simp_rw [degenerateAscFactorial_def]; fun_prop
  have hcard : ((Finset.Icc 1 k).card : ℝ) = (k : ℝ) := by simp [Nat.card_Icc]
  rw [eq_div_iff hk_ne, degAscMoment_def,
    ← Function.comp_def (f := fun x : ℝ ↦ degenerateAscFactorial lam x n),
    hY.integral_comp hmeas_deg.aestronglyMeasurable,
    integral_map
      ((Finset.Icc 1 k).aemeasurable_uniformOn_finset (Nat.cast : ℕ → ℝ))
      hmeas_deg.aestronglyMeasurable,
    Finset.integral_uniformOn_finset, smul_eq_mul, hcard,
    sum_Icc_degenerateAscFactorial_eq_sum_hetStirlingSecond lam hn k]
  field_simp [hk_ne]

/-- Binomial-sum expectation formula
$\mathbb{E}[\langle S_k \rangle_{n, \lambda}] =
\sum_{j=0}^{n} \binom{k}{j} p^j j!\, H_\lambda(n, j)$ valid for all $n \ge 0$ for an i.i.d.
sequence `Yseq` of real-valued Bernoulli random variables with success probability `p`. -/
theorem bernoulli_degAscMoment_iidPartialSum_eq_sum_range {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    {μ : Measure Ω} {p : unitInterval} (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ)
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (k n : ℕ) :
    ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq k ω) n ∂μ =
      ∑ j ∈ Finset.range (n + 1),
        (k.choose j : ℝ) * (p : ℝ) ^ j * (j.factorial : ℝ) * hetStirlingSecond lam n j := by
  have : IsProbabilityMeasure μ := hY.isProbabilityMeasure
  let u : PowerSeries ℝ := PowerSeries.rescale (-1) (PowerSeries.degExp lam (-1)) - 1
  have hu_coeff (j : ℕ) :
      (n.factorial : ℝ) * PowerSeries.coeff n (u ^ j) =
        (j.factorial : ℝ) * hetStirlingSecond lam n j := by
    have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hrat : algebraMap ℚ ℝ (j.factorial : ℚ)⁻¹ = (j.factorial : ℝ)⁻¹ := by simp
    have hid := PowerSeries.factorial_mul_coeff_degExp_sub_one_pow lam n j
    rw [hrat, PowerSeries.coeff_smul, smul_eq_mul] at hid
    calc (n.factorial : ℝ) * PowerSeries.coeff n (u ^ j)
        = (j.factorial : ℝ) *
            ((n.factorial : ℝ) * ((j.factorial : ℝ)⁻¹ * PowerSeries.coeff n (u ^ j))) := by
          field_simp [hj_ne]
      _ = (j.factorial : ℝ) * hetStirlingSecond lam n j := by rw [hid]
  have hpow :
      (probDegAscEGF Y μ lam) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          PowerSeries.C ((k.choose j : ℝ) * (p : ℝ) ^ j) * u ^ j := by
    rw [bernoulli_probDegAscEGF hY lam, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, ← map_pow (PowerSeries.C (R := ℝ)),
      ← map_natCast (PowerSeries.C (R := ℝ)), map_mul]
    ring
  rw [degAscMoment_iidPartialSum_eq_coeff_pow hiid hident lam k
      (fun r _ ↦ integrable_pow_of_hasLaw_bernoulliMeasure hY r),
    hpow, map_sum, Finset.mul_sum]
  have hsum_k :
      ∑ j ∈ Finset.range (k + 1),
          (n.factorial : ℝ) *
            PowerSeries.coeff n (PowerSeries.C ((k.choose j : ℝ) * (p : ℝ) ^ j) * u ^ j) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (p : ℝ) ^ j * (j.factorial : ℝ) * hetStirlingSecond lam n j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, ← mul_assoc, mul_right_comm (n.factorial : ℝ), hu_coeff j]
    ring
  rw [hsum_k]
  rcases le_total k n with hkn | hnk
  · refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkn)) fun j _ hjk ↦ ?_
    have hlt : k < j := by simp only [Finset.mem_range, not_lt] at hjk; omega
    simp [Nat.choose_eq_zero_of_lt hlt]
  · symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnk)) fun j _ hjn ↦ ?_
    have hlt : n < j := by simp only [Finset.mem_range, not_lt] at hjn; omega
    simp [hetStirlingSecond_eq_zero_of_lt hlt]

/-- Positive-order binomial-sum expectation formula
$\mathbb{E}[\langle S_k \rangle_{n, \lambda}] =
\sum_{j=1}^{n} \binom{k}{j} p^j j!\, H_\lambda(n, j)$ for $n \ge 1$ and an i.i.d. sequence `Yseq`
of real-valued Bernoulli random variables with success probability `p`. -/
theorem bernoulli_degAscMoment_iidPartialSum_eq_sum_Icc {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    {μ : Measure Ω} {p : unitInterval} (hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ)
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ)
    (lam : ℝ) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq k ω) n ∂μ =
      ∑ j ∈ Finset.Icc 1 n,
        (k.choose j : ℝ) * (p : ℝ) ^ j * (j.factorial : ℝ) * hetStirlingSecond lam n j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [bernoulli_degAscMoment_iidPartialSum_eq_sum_range hY hiid hident lam k (m + 1)]
  symm
  refine Finset.sum_subset
    (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2))
    fun j hj hnot ↦ ?_
  have hj0 : j = 0 := by simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hj hnot; omega
  subst hj0
  simp [hetStirlingSecond_succ_zero]

/-- Concrete infinite i.i.d. $\mathrm{Ber}(1, 0, 1/2)$ counterexample showing that the $j = 1$
lower summation bound in $\sum_{j=1}^{n} \binom{k}{j} p^j j!\, H_\lambda(n, j)$ fails at $n = 0$:
all standing moment, MGF, and independence hypotheses hold, and at $n = 0$, $k = 1$, $\lambda = 1$
the expectation $\mathbb{E}[\langle S_1 \rangle_{0, 1}]$ equals $1$ whereas the sum over
$\mathrm{Icc}\; 1\; 0$ equals $0 \neq 1$. -/
theorem exists_bernoulli_partialSum_zero_erratum_counterexample :
    ∃ (p : unitInterval) (μ : Measure (ℕ → ℝ)) (Yseq : ℕ → (ℕ → ℝ) → ℝ) (Y : (ℕ → ℝ) → ℝ),
      (p : ℝ) = 1 / 2 ∧
      μ = Measure.infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), (0 : ℝ), p)) ∧
      IsProbabilityMeasure μ ∧
      HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ ∧
      iIndepFun Yseq μ ∧
      (∀ j, IdentDistrib (Yseq j) Y μ μ) ∧
      (∀ r : ℕ, Integrable (fun ω ↦ Y ω ^ r) μ) ∧
      (∀ s : ℝ, Filter.Tendsto
        (fun m : ℕ ↦ |s| ^ m * (∫ ω, |Y ω| ^ m ∂μ) / (m.factorial : ℝ)) Filter.atTop (𝓝 0)) ∧
      ∫ ω, degenerateAscFactorial 1 (iidPartialSum Yseq 1 ω) 0 ∂μ = 1 ∧
      ∑ j ∈ Finset.Icc 1 0,
          ((1 : ℕ).choose j : ℝ) * (p : ℝ) ^ j * (j.factorial : ℝ) * hetStirlingSecond 1 0 j = 0 ∧
      (∫ ω, degenerateAscFactorial 1 (iidPartialSum Yseq 1 ω) 0 ∂μ) ≠
        ∑ j ∈ Finset.Icc 1 0,
          ((1 : ℕ).choose j : ℝ) * (p : ℝ) ^ j * (j.factorial : ℝ) * hetStirlingSecond 1 0 j := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℝ), (0 : ℝ), p)
  let Yseq : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let Y : (ℕ → ℝ) → ℝ := Yseq 0
  have hY : HasLaw Y Ber((1 : ℝ), (0 : ℝ), p) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), (0 : ℝ), p)) 0).hasLaw
  have hiid : iIndepFun Yseq μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ Ber((1 : ℝ), (0 : ℝ), p)
  have hident : ∀ j, IdentDistrib (Yseq j) Y μ μ :=
    fun j ↦ Measure.identDistrib_eval_infinitePi Ber((1 : ℝ), (0 : ℝ), p) j 0
  have hInt : ∫ ω, degenerateAscFactorial 1 (iidPartialSum Yseq 1 ω) 0 ∂μ = 1 := by simp
  have hSum :
      ∑ j ∈ Finset.Icc 1 0,
          ((1 : ℕ).choose j : ℝ) * (p : ℝ) ^ j * (j.factorial : ℝ) * hetStirlingSecond 1 0 j =
        0 := by simp
  exact ⟨p, μ, Yseq, Y, rfl, rfl, inferInstance, hY, hiid, hident,
    integrable_pow_of_hasLaw_bernoulliMeasure hY,
    tendsto_abs_moment_div_factorial_of_hasLaw_bernoulliMeasure hY,
    hInt, hSum, by rw [hInt, hSum]; exact one_ne_zero⟩

end Bernoulli

/-! ### Joint intended-domain non-vacuity and separation witness -/

section NonVacuity

/-- Joint intended-domain non-vacuity and separation theorem exhibiting genuine infinite i.i.d.
$\mathrm{Po}(\mathbb{R}, 2)$ and $\mathrm{Ber}(1, 0, 1/3)$ product spaces satisfying all standing
measurability, integrability, exponential moment tail, MGF power-series, independence, and
non-degeneracy hypotheses simultaneously, together with explicit rational evaluations at
$(n, k, \lambda, x) = (2, 1, 2, 3)$ strictly separating `probHetStirlingSecond` from
`hetStirlingSecond` and separating `probHetBell` from both `probBell` and `probLahBell`. -/
theorem exists_poisson_and_bernoulli_intended_domain_witness :
    ∃ (α : ℝ) (p : unitInterval)
      (μP μB : Measure (ℕ → ℝ)) (YseqP YseqB : ℕ → (ℕ → ℝ) → ℝ) (YP YB : (ℕ → ℝ) → ℝ),
      α = 2 ∧ 0 < α ∧ (p : ℝ) = 1 / 3 ∧
      μP = Measure.infinitePi (fun _ : ℕ ↦ Po(ℝ, α.toNNReal)) ∧
      μB = Measure.infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), (0 : ℝ), p)) ∧
      IsProbabilityMeasure μP ∧ IsProbabilityMeasure μB ∧
      HasLaw YP Po(ℝ, α.toNNReal) μP ∧ HasLaw YB Ber((1 : ℝ), (0 : ℝ), p) μB ∧
      Var[YP; μP] = 2 ∧ Var[YB; μB] = 2 / 9 ∧
      iIndepFun YseqP μP ∧ (∀ j, IdentDistrib (YseqP j) YP μP μP) ∧
      iIndepFun YseqB μB ∧ (∀ j, IdentDistrib (YseqB j) YB μB μB) ∧
      (∀ r : ℕ, Integrable (fun ω ↦ YP ω ^ r) μP) ∧
      (∀ r : ℕ, Integrable (fun ω ↦ YB ω ^ r) μB) ∧
      (∀ s : ℝ, Filter.Tendsto
        (fun m : ℕ ↦ |s| ^ m * (∫ ω, |YP ω| ^ m ∂μP) / (m.factorial : ℝ)) Filter.atTop (𝓝 0)) ∧
      (∀ s : ℝ, Filter.Tendsto
        (fun m : ℕ ↦ |s| ^ m * (∫ ω, |YB ω| ^ m ∂μB) / (m.factorial : ℝ)) Filter.atTop (𝓝 0)) ∧
      (∀ t : ℝ, mgf YP μP t = ∑' m : ℕ, t ^ m / (m.factorial : ℝ) * moment YP m μP) ∧
      (∀ t : ℝ, mgf YB μB t = ∑' m : ℕ, t ^ m / (m.factorial : ℝ) * moment YB m μB) ∧
      probHetStirlingSecond YP μP 2 2 1 = 10 ∧
      probHetStirlingSecond YB μB 2 2 1 = 1 ∧
      hetStirlingSecond (2 : ℝ) 2 1 = 3 ∧
      probHetStirlingSecond YP μP 2 2 1 ≠ hetStirlingSecond (2 : ℝ) 2 1 ∧
      probHetStirlingSecond YB μB 2 2 1 ≠ hetStirlingSecond (2 : ℝ) 2 1 ∧
      probHetBell YP μP 2 2 3 = 66 ∧ probBell YP μP 2 3 = 54 ∧ probLahBell YP μP 2 3 = 60 ∧
      probHetBell YP μP 2 2 3 ≠ probBell YP μP 2 3 ∧
      probHetBell YP μP 2 2 3 ≠ probLahBell YP μP 2 3 ∧
      probHetBell YB μB 2 2 3 = 4 ∧ probBell YB μB 2 3 = 2 ∧ probLahBell YB μB 2 3 = 3 ∧
      probHetBell YB μB 2 2 3 ≠ probBell YB μB 2 3 ∧
      probHetBell YB μB 2 2 3 ≠ probLahBell YB μB 2 3 := by
  let α : ℝ := 2
  have hα : 0 < α := by norm_num [α]
  let p : unitInterval := ⟨1 / 3, by norm_num⟩
  let μP : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Po(ℝ, α.toNNReal)
  let μB : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℝ), (0 : ℝ), p)
  let YseqP : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let YseqB : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let YP : (ℕ → ℝ) → ℝ := YseqP 0
  let YB : (ℕ → ℝ) → ℝ := YseqB 0
  have hYP : HasLaw YP Po(ℝ, α.toNNReal) μP :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Po(ℝ, α.toNNReal)) 0).hasLaw
  have hYB : HasLaw YB Ber((1 : ℝ), (0 : ℝ), p) μB :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), (0 : ℝ), p)) 0).hasLaw
  have hiidP : iIndepFun YseqP μP :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ Po(ℝ, α.toNNReal)
  have hidentP : ∀ j, IdentDistrib (YseqP j) YP μP μP :=
    fun j ↦ Measure.identDistrib_eval_infinitePi Po(ℝ, α.toNNReal) j 0
  have hiidB : iIndepFun YseqB μB :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ Ber((1 : ℝ), (0 : ℝ), p)
  have hidentB : ∀ j, IdentDistrib (YseqB j) YB μB μB :=
    fun j ↦ Measure.identDistrib_eval_infinitePi Ber((1 : ℝ), (0 : ℝ), p) j 0
  have hpowP := integrable_pow_of_hasLaw_poissonMeasure hYP
  have hpowB := integrable_pow_of_hasLaw_bernoulliMeasure hYB
  have hlimP := tendsto_abs_moment_div_factorial_of_hasLaw_poissonMeasure hYP
  have hlimB := tendsto_abs_moment_div_factorial_of_hasLaw_bernoulliMeasure hYB
  have hmgfP (t : ℝ) : mgf YP μP t = ∑' m : ℕ, t ^ m / (m.factorial : ℝ) * moment YP m μP :=
    mgf_eq_tsum_moment_div_factorial hYP.aemeasurable
      (forall_integrable_pow_iff_aemeasurable_and_integrable_abs_pow.mp hpowP).2
      (r := |t| + 1) (fun s _ ↦ hlimP s) (by linarith)
  have hmgfB (t : ℝ) : mgf YB μB t = ∑' m : ℕ, t ^ m / (m.factorial : ℝ) * moment YB m μB :=
    mgf_eq_tsum_moment_div_factorial hYB.aemeasurable
      (forall_integrable_pow_iff_aemeasurable_and_integrable_abs_pow.mp hpowB).2
      (r := |t| + 1) (fun s _ ↦ hlimB s) (by linarith)
  have hvarP : Var[YP; μP] = 2 := by
    rw [TauCeti.Probability.variance_of_hasLaw_map_cast_poissonMeasure hYP,
      Real.coe_toNNReal α hα.le]
  have hvarB : Var[YB; μB] = 2 / 9 := by
    rw [TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure hYB]
    norm_num [p]
  have hH221 : hetStirlingSecond (2 : ℝ) 2 1 = 3 := by norm_num [hetStirlingSecond_succ_succ]
  have hSP : probHetStirlingSecond YP μP 2 2 1 = 10 := by
    rw [probHetStirlingSecond_one_right YP μP 2 (by decide), poisson_degAscMoment hα hYP 2 2,
      eval_hetBellPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [α, hetStirlingSecond_succ_succ]
  have hSB : probHetStirlingSecond YB μB 2 2 1 = 1 := by
    rw [bernoulli_probHetStirlingSecond hYB 2 2 1, hH221]
    norm_num [p]
  have hbell_eval (k : ℕ) :
      (k = 0 → (bellPoly ℝ 0).eval (3 : ℝ) = 1) ∧
      (k = 1 → (bellPoly ℝ 1).eval (3 : ℝ) = 3) ∧
      (k = 2 → (bellPoly ℝ 2).eval (3 : ℝ) = 12) := by
    refine ⟨fun _ ↦ by simp, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [eval_bellPoly, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.stirlingSecond]
    · rw [eval_bellPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [Nat.stirlingSecond]
  have hBP2 : probHetBell YP μP 2 2 3 = 66 := by
    rw [poisson_probHetBell hα hYP 2 2 3, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, (hbell_eval 0).1 rfl, (hbell_eval 1).2.1 rfl, (hbell_eval 2).2.2 rfl]
    norm_num [α, hetStirlingSecond_succ_succ]
  have hBP0 : probBell YP μP 2 3 = 54 := by
    rw [← probHetBell_zero_lam, poisson_probHetBell hα hYP 0 2 3, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, (hbell_eval 0).1 rfl, (hbell_eval 1).2.1 rfl,
      (hbell_eval 2).2.2 rfl]
    norm_num [α, Nat.stirlingSecond]
  have hBP1 : probLahBell YP μP 2 3 = 60 := by
    rw [← probHetBell_one_lam, poisson_probHetBell hα hYP 1 2 3, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, (hbell_eval 0).1 rfl, (hbell_eval 1).2.1 rfl,
      (hbell_eval 2).2.2 rfl]
    norm_num [α, Nat.lahNumber_succ_succ]
  have hBB2 : probHetBell YB μB 2 2 3 = 4 := by
    rw [bernoulli_probHetBell hYB 2 2 3, eval_hetBellPoly, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [p, hetStirlingSecond_succ_succ]
  have hBB0 : probBell YB μB 2 3 = 2 := by
    rw [← probHetBell_zero_lam, bernoulli_probHetBell hYB 0 2 3, eval_hetBellPoly,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [p, Nat.stirlingSecond]
  have hBB1 : probLahBell YB μB 2 3 = 3 := by
    rw [← probHetBell_one_lam, bernoulli_probHetBell hYB 1 2 3, eval_hetBellPoly,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [p, Nat.lahNumber_succ_succ]
  exact ⟨α, p, μP, μB, YseqP, YseqB, YP, YB, rfl, hα, rfl, rfl, rfl, inferInstance, inferInstance,
    hYP, hYB, hvarP, hvarB, hiidP, hidentP, hiidB, hidentB, hpowP, hpowB, hlimP, hlimB, hmgfP,
    hmgfB, hSP, hSB, hH221, by rw [hSP, hH221]; norm_num, by rw [hSB, hH221]; norm_num,
    hBP2, hBP0, hBP1, by rw [hBP2, hBP0]; norm_num, by rw [hBP2, hBP1]; norm_num,
    hBB2, hBB0, hBB1, by rw [hBB2, hBB0]; norm_num, by rw [hBB2, hBB1]; norm_num⟩

end NonVacuity

end Papers.arxiv_2601_09964
