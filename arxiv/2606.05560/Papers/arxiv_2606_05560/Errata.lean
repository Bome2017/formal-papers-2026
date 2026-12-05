module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Peiwen Jiang, Minh-Ngoc
   Tran, Wilson Ye Chen, "Wasserstein Exponential Smoothing for Distributional Time Series
   Forecasting", arXiv:2606.05560 (v2), https://arxiv.org/abs/2606.05560. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05560.PathProperties
public import Papers.arxiv_2606_05560.PointwiseConvergence
public import Papers.arxiv_2606_05560.SimulationModels

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Formalization Counterexamples and Technical Notes

Formal counterexamples on genuine carriers under `WesStandingAssumption`, documenting
discrepancies in `arXiv:2606.05560v2` (`{main.tex,appendix.tex}`) and confirming the necessity
of the formalization's hypotheses:

1. **Non-square-integrability of monotone pushforward maps with respect to Lebesgue measure**:
   `not_integrable_sq_id`, `not_integrable_sq_shiftMap`, and `not_integrable_sq_sineMap` prove
   that $\int_{\mathbb{R}} \mathcal{E}(x)^2\,dx = \infty$ for the identity map, all translation
   maps `shiftMap b`, and all simplex-weighted `sineMap a w c` maps with $|a| \le 1$, confirming
   why the v2 Random Pushforward Map definition (Section 3.4) does not impose $L^2(\mathbb{R}, dx)$
   and why `RandomPushforwardMap` instead requires $\mathcal{E}_t(\omega) - \mathrm{id} \in
   L^2(\mu_{t-1}(\omega))$ a.s.
2. **Sign discrepancy in Residual Autocovariance (Proposition 3, Section 4.1, and Appendix C.3)**:
   `erratum_residual_autocovariance_sign` evaluates `WesStandingAssumption.residual_autocovariance`
   on `stdShiftStandingAssumption` at $\mu_0^\theta = \mu_0 = \mathrm{Normal}(0, 1)$,
   $\theta_* = 1/4$, $\theta = 3/4$, $s = 0$, $t = 1$, obtaining $-1/2$ rather than the paper's
   printed $+1/2$.
3. **Necessity of the Cesàro limit and positivity condition (Assumption 1; leftover proof prose
   in Appendices C.4.1 and C.4.3)**:
   `erratum_zero_variance_limit_not_pos` shows $A_\infty(\theta) = 0$ when $\sigma_t = 0$, and
   `erratum_cesaro_variance_diverges` constructs a bounded variance sequence
   `alternatingDyadicBlockSeq` ($0 \le \sigma_t \le 1$) satisfying `WesStandingAssumption` via
   `gaussianShiftStandingAssumption` whose Cesàro variance averages diverge. In v2, Assumption 1
   explicitly assumes $(1/T)\sum_{t=1}^T \sigma_t^2 \to \bar{\sigma}^2 > 0$, while leftover prose
   in Appendices C.4.1 and C.4.3 still asserts that uniform boundedness alone implies Cesàro
   convergence.
4. **Exponent and derivative sign discrepancy in continuity proof (Appendix C.5.3,
   `\label{apx:limiting_con}`)**: `erratum_m_theta_exponent_and_deriv` shows that the true
   $m_t^\theta$ has exponent $2(t - i)$ and negative derivative in $\theta$, whereas the paper's
   `f_T` formulas write exponent $(t - i)$ and an unsigned positive derivative.
5. **Simultaneous pointwise quantile identity for discontinuous non-decreasing maps
   (Section 3.5, `\label{def:quantile_residual}`, and Appendix A.1)**:
   `erratum_simultaneous_quantile_identity_fails` constructs the stochastic-rounding random
   pushforward map $\mathcal{E}_t(x) = \lfloor x - U_t \rfloor + U_t + 1/2$
   ($U_t \sim \mathrm{Uniform}(0, 1)$) satisfying every `WesStandingAssumption` hypothesis
   ($\sigma_t^2 = 1/12$, $\kappa_t = 1/80$), and shows for $\mu_0 = \mathrm{Uniform}(0, 1)$ that at
   $q = U_1(\omega) \in (0, 1)$,
   $V_1(\omega)(q) = q - 1/2 \ne q + 1/2 = \mathcal{E}_1(\omega)(U_0(\omega)(q))$ almost surely.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_05560

/-! ### 1. Erratum 1: Literal $L^2(\mathbb{R}, dx)$ Condition Fails (`main.tex:316-318`) -/

private lemma not_integrable_sq_of_eventually_ge_one {f : ℝ → ℝ} (a : ℝ)
    (hge : ∀ x : ℝ, a ≤ x → 1 ≤ f x ^ 2) :
    ¬ Integrable (fun x : ℝ ↦ f x ^ 2) volume := by
  intro hint
  have hlt : volume {x : ℝ | 1 ≤ f x ^ 2} < ⊤ := hint.measure_ge_lt_top zero_lt_one
  have hsub : Ici a ⊆ {x : ℝ | 1 ≤ f x ^ 2} := fun x hx ↦ hge x hx
  have hfin : volume (Ici a) < ⊤ := (measure_mono hsub).trans_lt hlt
  have hinf : volume (Ici a) = ⊤ := Real.volume_Ici
  exact hfin.ne hinf

/-- The identity map is not in $L^2(\mathbb{R}, dx)$. -/
theorem not_integrable_sq_id : ¬ Integrable (fun x : ℝ ↦ x ^ 2) volume :=
  not_integrable_sq_of_eventually_ge_one 1 fun x hx ↦ by nlinarith

/-- Every translation map `shiftMap b` ($x \mapsto x + b$) fails $\int_{\mathbb{R}} (x + b)^2\,dx
< \infty$. -/
theorem not_integrable_sq_shiftMap (b : ℝ) :
    ¬ Integrable (fun x : ℝ ↦ shiftMap b x ^ 2) volume := by
  refine not_integrable_sq_of_eventually_ge_one (|b| + 1) fun x hx ↦ ?_
  rw [shiftMap_apply]
  have hneg : -b ≤ |b| := neg_le_abs b
  have h1 : 1 ≤ x + b := by linarith
  nlinarith

/-- Every simplex-weighted random sine map `sineMap a w c` with $|a| \le 1$ fails
$\int_{\mathbb{R}} \mathcal{E}^{\mathrm{Sine}}(x)^2\,dx < \infty$. -/
theorem not_integrable_sq_sineMap {k : ℕ} {a : ℝ} (ha : |a| ≤ 1) {w : Fin k → ℝ}
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j : Fin k, w j = 1) (c : Fin k → ℝ) :
    ¬ Integrable (fun x : ℝ ↦ sineMap a w c x ^ 2) volume := by
  refine not_integrable_sq_of_eventually_ge_one 2 fun x hx ↦ ?_
  have hdiff : |sineMap a w c x - x| ≤ 1 := by
    rw [sineMap_sub_self a hw1 c x, abs_mul, abs_neg, abs_div, abs_of_pos Real.pi_pos]
    have hsum_le : |∑ j : Fin k, w j * Real.sin (Real.pi * (x - c j))| ≤ 1 := by
      calc |∑ j : Fin k, w j * Real.sin (Real.pi * (x - c j))|
          ≤ ∑ j : Fin k, |w j * Real.sin (Real.pi * (x - c j))| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin k, w j * |Real.sin (Real.pi * (x - c j))| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw0 j)]
        _ ≤ ∑ j : Fin k, w j * 1 := by
            refine Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (hw0 j)
        _ = 1 := by simpa using hw1
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have ha_div : |a| / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 (ha.trans hpi)
    exact (mul_le_mul ha_div hsum_le (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h1 : 1 ≤ sineMap a w c x := by linarith [(abs_le.1 hdiff).1]
  nlinarith

/-! ### 2. Erratum 2: Sign Discrepancy in Residual Autocovariance
(`main.tex:539`, `appendix.tex:449, 482`) -/

/-- Counterexample to the `+` sign printed in `\label{prop:residual_autocovariance}`
(`main.tex:539`, `appendix.tex:449, 482`): on `stdShiftMeasure` with $\mu_0 = \mu_0^\theta =
\mathrm{Normal}(0, 1)$, $\theta_* = 1/4$, $\theta = 3/4$, $s = 0$, $t = 1$, the actual residual
autocovariance equals $-1/2$, whereas the paper's printed `+` formula gives $+1/2 \ne -1/2$. -/
theorem erratum_residual_autocovariance_sign :
    let hE := stdShiftStandingAssumption
    let μ₀ := stdNormalWasserstein
    let R : ℕ → (ℕ → ℝ) → QuantileL2 := fun k ω ↦
      TauCeti.WassersteinSpace.quantileLp
          (wesFilter μ₀ (3 / 4 : ℝ) (fun j ↦ wesObservable stdShiftMaps (1 / 4 : ℝ) μ₀ j ω) k) -
        TauCeti.WassersteinSpace.quantileLp (wesObservable stdShiftMaps (1 / 4 : ℝ) μ₀ (k + 1) ω)
    let printedFormula : ℝ :=
      (1 - (3 / 4 : ℝ)) ^ (1 + 0) *
          ‖TauCeti.WassersteinSpace.quantileLp μ₀ - TauCeti.WassersteinSpace.quantileLp μ₀‖ ^ 2 +
        ((3 / 4 : ℝ) - 1 / 4) ^ 2 * (1 - (3 / 4 : ℝ)) ^ (1 - 0) *
          residualCumulativeSecondMoment hE.σ (3 / 4 : ℝ) 0 +
        (((3 / 4 : ℝ) - 1 / 4) / (1 - (3 / 4 : ℝ))) * (1 - (3 / 4 : ℝ)) ^ (1 - 0) *
          hE.σ (0 + 1) ^ 2
    ∫ ω, @inner ℝ QuantileL2 _ (R 1 ω) (R 0 ω) ∂stdShiftMeasure = -(1 / 2 : ℝ) ∧
      printedFormula = (1 / 2 : ℝ) ∧
      ∫ ω, @inner ℝ QuantileL2 _ (R 1 ω) (R 0 ω) ∂stdShiftMeasure ≠ printedFormula := by
  have hcov := stdShiftStandingAssumption.residual_autocovariance
    (θ_star := 1 / 4) (θ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    stdNormalWasserstein stdNormalWasserstein (s := 0) (t := 1) (by norm_num)
  dsimp only at hcov
  have hm0 : residualCumulativeSecondMoment stdShiftStandingAssumption.σ (3 / 4 : ℝ) 0 = 0 :=
    residualCumulativeSecondMoment_zero _ _
  have hσ1 : stdShiftStandingAssumption.σ (0 + 1) = 1 := stdShiftStandingAssumption_σ 1
  have hval : ∫ ω, @inner ℝ QuantileL2 _
      (TauCeti.WassersteinSpace.quantileLp
          (wesFilter stdNormalWasserstein (3 / 4 : ℝ)
            (fun j ↦ wesObservable stdShiftMaps (1 / 4 : ℝ) stdNormalWasserstein j ω) 1) -
        TauCeti.WassersteinSpace.quantileLp
          (wesObservable stdShiftMaps (1 / 4 : ℝ) stdNormalWasserstein (1 + 1) ω))
      (TauCeti.WassersteinSpace.quantileLp
          (wesFilter stdNormalWasserstein (3 / 4 : ℝ)
            (fun j ↦ wesObservable stdShiftMaps (1 / 4 : ℝ) stdNormalWasserstein j ω) 0) -
        TauCeti.WassersteinSpace.quantileLp
          (wesObservable stdShiftMaps (1 / 4 : ℝ) stdNormalWasserstein (0 + 1) ω))
      ∂stdShiftMeasure = -(1 / 2 : ℝ) := by
    rw [hcov, sub_self, norm_zero, hm0, hσ1]
    norm_num
  have hprint :
      (1 - (3 / 4 : ℝ)) ^ (1 + 0) *
          ‖TauCeti.WassersteinSpace.quantileLp stdNormalWasserstein -
            TauCeti.WassersteinSpace.quantileLp stdNormalWasserstein‖ ^ 2 +
        ((3 / 4 : ℝ) - 1 / 4) ^ 2 * (1 - (3 / 4 : ℝ)) ^ (1 - 0) *
          residualCumulativeSecondMoment stdShiftStandingAssumption.σ (3 / 4 : ℝ) 0 +
        (((3 / 4 : ℝ) - 1 / 4) / (1 - (3 / 4 : ℝ))) * (1 - (3 / 4 : ℝ)) ^ (1 - 0) *
          stdShiftStandingAssumption.σ (0 + 1) ^ 2 = (1 / 2 : ℝ) := by
    rw [sub_self, norm_zero, hm0, hσ1]
    norm_num
  refine ⟨hval, hprint, ?_⟩
  rw [hval, hprint]
  norm_num

/-! ### 3. Erratum 3: Omitted Cesàro Existence and Positivity Hypotheses
(`main.tex:566-568`, `appendix.tex:561-563, 722-725`) -/

/-- Counterexample showing `WesStandingAssumption` alone does not imply strict positivity of
$A_\infty(\theta)$ or $C_\infty > 0$: for the zero-variance Gaussian shift ($\sigma_t = 0$),
$C_\infty = 0$ and $A_\infty(\theta) = 0$. -/
theorem erratum_zero_variance_limit_not_pos :
    let hE := gaussianShiftStandingAssumption (s := fun _ ↦ (0 : ℝ)) (σBound := 0)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2) atTop (nhds 0) ∧
      (0 : ℝ) / ((1 / 2 : ℝ) * (2 - (1 / 2 : ℝ))) = 0 ∧
      wesLimitLoss 0 (1 / 2 : ℝ) (1 / 2 : ℝ) = 0 := by
  refine ⟨?_, by norm_num, by rw [wesLimitLoss_def]; norm_num⟩
  have hzero : (fun T : ℕ ↦ (1 / (T : ℝ)) *
      ∑ i ∈ Finset.Icc 1 T,
        (gaussianShiftStandingAssumption (s := fun _ ↦ (0 : ℝ)) (σBound := 0)
          (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).σ i ^ 2) = fun _ ↦ 0 := by
    ext T
    simp [gaussianShiftStandingAssumption_σ]
  rw [hzero]
  exact tendsto_const_nhds

/-- Bounded sequence in $[0, 1]$ alternating between $1$ and $0$ on exponential base-4 blocks
$[4^k, 4^{k+1})$. -/
def alternatingDyadicBlockSeq (t : ℕ) : ℝ :=
  if Even (Nat.log 4 t) then 1 else 0

theorem alternatingDyadicBlockSeq_nonneg (t : ℕ) : 0 ≤ alternatingDyadicBlockSeq t := by
  unfold alternatingDyadicBlockSeq
  split_ifs <;> norm_num

theorem alternatingDyadicBlockSeq_le_one (t : ℕ) : alternatingDyadicBlockSeq t ≤ 1 := by
  unfold alternatingDyadicBlockSeq
  split_ifs <;> norm_num

private lemma nat_log_four_eq_of_mem {k i : ℕ} (hlo : 4 ^ k ≤ i) (hhi : i < 4 ^ (k + 1)) :
    Nat.log 4 i = k := by
  have hi0 : i ≠ 0 := by
    have : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    omega
  have hle1 : k ≤ Nat.log 4 i := by
    calc k = Nat.log 4 (4 ^ k) := (Nat.log_pow (by norm_num) k).symm
      _ ≤ Nat.log 4 i := Nat.log_mono_right hlo
  have hlt1 : Nat.log 4 i < k + 1 := by
    by_contra! hge
    have hpow : 4 ^ (k + 1) ≤ 4 ^ Nat.log 4 i := Nat.pow_le_pow_right (by norm_num) hge
    have hself := Nat.pow_log_le_self 4 hi0
    omega
  omega

/-- Counterexample showing `WesStandingAssumption` alone does not guarantee existence of the
Cesàro limit $\lim_{T \to \infty} \frac{1}{T}\sum_{t=1}^T \sigma_t^2$:
`gaussianShiftStandingAssumption` with `σ = alternatingDyadicBlockSeq` satisfies all standing
hypotheses ($\sigma_t \in [0, 1]$), yet its Cesàro variance averages oscillate infinitely often
between $\ge 3/4$ and $\le 1/3$. -/
theorem erratum_cesaro_variance_diverges :
    let hE := gaussianShiftStandingAssumption (s := alternatingDyadicBlockSeq) (σBound := 1)
      alternatingDyadicBlockSeq_nonneg alternatingDyadicBlockSeq_le_one
    ¬ ∃ C_inf : ℝ,
      Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, hE.σ i ^ 2)
        atTop (nhds C_inf) := by
  dsimp only
  rw [gaussianShiftStandingAssumption_σ]
  rintro ⟨C_inf, hlim⟩
  let avg : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, alternatingDyadicBlockSeq i ^ 2
  have hge_34 : ∀ k : ℕ, 1 ≤ k → (3 / 4 : ℝ) ≤ avg (4 ^ (2 * k + 1) - 1) := by
    intro k hk
    let T := 4 ^ (2 * k + 1) - 1
    let A := 4 ^ (2 * k)
    have hA_pos : 1 ≤ A := Nat.one_le_pow (2 * k) 4 (by norm_num)
    have hpow_rel : 4 ^ (2 * k + 1) = 4 * A := by
      dsimp only [A]
      rw [pow_succ']
    have hT_pos : 0 < T := by
      dsimp only [T]
      omega
    have hsub : Finset.Icc A T ⊆ Finset.Icc 1 T := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi ⊢
      exact ⟨hA_pos.trans hi.1, hi.2⟩
    have hblock : ∀ i ∈ Finset.Icc A T, alternatingDyadicBlockSeq i ^ 2 = 1 := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hhi : i < 4 ^ (2 * k + 1) := by
        dsimp only [T] at hi
        omega
      have hlog : Nat.log 4 i = 2 * k := nat_log_four_eq_of_mem hi.1 hhi
      simp [alternatingDyadicBlockSeq, hlog]
    have hsum_ge : (3 * (A : ℝ)) ≤ ∑ i ∈ Finset.Icc 1 T, alternatingDyadicBlockSeq i ^ 2 := by
      have h1 : (∑ i ∈ Finset.Icc A T, alternatingDyadicBlockSeq i ^ 2) ≤
          ∑ i ∈ Finset.Icc 1 T, alternatingDyadicBlockSeq i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      have h2 : ∑ i ∈ Finset.Icc A T, alternatingDyadicBlockSeq i ^ 2 = (3 * (A : ℝ)) := by
        rw [Finset.sum_congr rfl hblock, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have hcard : T + 1 - A = 3 * A := by
          dsimp only [T]
          omega
        rw [hcard]
        push_cast
        ring
      linarith
    have hT_lt : (T : ℝ) < 4 * (A : ℝ) := by
      have hT_nat : T < 4 * A := by
        dsimp only [T]
        omega
      exact_mod_cast hT_nat
    have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT_pos
    have hA_posR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.2 (by omega)
    dsimp only [avg]
    calc (3 / 4 : ℝ) = (3 * (A : ℝ)) / (4 * (A : ℝ)) := by field_simp
      _ ≤ (3 * (A : ℝ)) / (T : ℝ) := by gcongr
      _ = (1 / (T : ℝ)) * (3 * (A : ℝ)) := by ring
      _ ≤ (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, alternatingDyadicBlockSeq i ^ 2 := by gcongr
  have hle_13 : ∀ k : ℕ, 1 ≤ k → avg (4 ^ (2 * k + 2) - 1) ≤ (1 / 3 : ℝ) := by
    intro k hk
    let T := 4 ^ (2 * k + 2) - 1
    let B := 4 ^ (2 * k + 1)
    have hB_ge : 4 ≤ B := by
      calc 4 = 4 ^ 1 := (pow_one 4).symm
        _ ≤ 4 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_rel : 4 ^ (2 * k + 2) = 4 * B := by
      dsimp only [B]
      rw [pow_succ']
    have hT_pos : 0 < T := by
      dsimp only [T]
      omega
    have hsplit : Finset.Icc 1 T = Finset.Icc 1 (B - 1) ∪ Finset.Icc B T := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (B - 1)) (Finset.Icc B T) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_Icc] at hi1 hi2
      omega
    have hzero : ∑ i ∈ Finset.Icc B T, alternatingDyadicBlockSeq i ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hhi : i < 4 ^ (2 * k + 2) := by
        dsimp only [T] at hi
        omega
      have hlog : Nat.log 4 i = 2 * k + 1 := nat_log_four_eq_of_mem hi.1 hhi
      have hnot : ¬ Even (2 * k + 1) := by simp
      simp [alternatingDyadicBlockSeq, hlog, hnot]
    have hsum_le : ∑ i ∈ Finset.Icc 1 T, alternatingDyadicBlockSeq i ^ 2 ≤ (B - 1 : ℕ) := by
      rw [hsplit, Finset.sum_union hdisj, hzero, add_zero]
      calc ∑ i ∈ Finset.Icc 1 (B - 1), alternatingDyadicBlockSeq i ^ 2
          ≤ ∑ _i ∈ Finset.Icc 1 (B - 1), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have h0 := alternatingDyadicBlockSeq_nonneg i
              have h1 := alternatingDyadicBlockSeq_le_one i
              nlinarith
        _ = ((B - 1 : ℕ) : ℝ) := by simp
    have hT_posR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT_pos
    have hT_ge : 3 * ((B - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by
      have hT_nat : 3 * (B - 1) ≤ T := by
        dsimp only [T]
        omega
      exact_mod_cast hT_nat
    dsimp only [avg]
    calc (1 / (T : ℝ)) * ∑ i ∈ Finset.Icc 1 T, alternatingDyadicBlockSeq i ^ 2
        ≤ (1 / (T : ℝ)) * ((B - 1 : ℕ) : ℝ) := by gcongr
      _ = ((B - 1 : ℕ) : ℝ) / (T : ℝ) := by ring
      _ ≤ ((B - 1 : ℕ) : ℝ) / (3 * ((B - 1 : ℕ) : ℝ)) := by
          by_cases hB1 : B - 1 = 0
          · omega
          · have hposB : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hB1)
            exact div_le_div_of_nonneg_left hposB.le (by positivity) hT_ge
      _ = 1 / 3 := by
          have hne : ((B - 1 : ℕ) : ℝ) ≠ 0 := by
            have : B - 1 ≠ 0 := by omega
            exact Nat.cast_ne_zero.2 this
          field_simp
  have ht1 : Tendsto (fun k : ℕ ↦ 4 ^ (2 * k + 1) - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun k hk ↦ ?_⟩
    have hlin : 2 * k + 1 ≥ k + 1 := by omega
    have hpow : 4 ^ (2 * k + 1) ≥ 2 * k + 2 := by
      calc 4 ^ (2 * k + 1) ≥ 2 ^ (2 * k + 1) := Nat.pow_le_pow_left (by norm_num) _
        _ ≥ (2 * k + 1) + 1 := Nat.lt_two_pow_self
    omega
  have ht2 : Tendsto (fun k : ℕ ↦ 4 ^ (2 * k + 2) - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun k hk ↦ ?_⟩
    have hpow : 4 ^ (2 * k + 2) ≥ 2 * k + 3 := by
      calc 4 ^ (2 * k + 2) ≥ 2 ^ (2 * k + 2) := Nat.pow_le_pow_left (by norm_num) _
        _ ≥ (2 * k + 2) + 1 := Nat.lt_two_pow_self
    omega
  have hC_ge : (3 / 4 : ℝ) ≤ C_inf :=
    ge_of_tendsto (hlim.comp ht1) (eventually_atTop.2 ⟨1, hge_34⟩)
  have hC_le : C_inf ≤ (1 / 3 : ℝ) :=
    le_of_tendsto (hlim.comp ht2) (eventually_atTop.2 ⟨1, hle_13⟩)
  linarith

/-! ### 4. Erratum 4: Exponent and Derivative Sign Discrepancy in Continuity Proof
(`appendix.tex:916, 921, 932, 941, 945`) -/

/-- Counterexample to the exponent `(t - i)` and unsigned derivative formula printed for
`f_T(θ)` in `\label{apx:limiting_con}` (`appendix.tex:916, 921, 932, 941, 945`): for constant
$\sigma_i = 1$ and $\theta = 1/2$, the true $m_2^\theta$ equals $5/4 \ne 3/2$ (printed
exponent $t - i$), and the true derivative of $\frac{1}{3}\sum_{t=0}^2 m_t^\theta$ at
$\theta = 1/2$ is $-1/3 < 0$, whereas the printed derivative expression evaluates to $+1/3 > 0$. -/
theorem erratum_m_theta_exponent_and_deriv :
    let σ : ℕ → ℝ := fun _ ↦ 1
    let trueF3 : ℝ → ℝ := fun θ ↦
      (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, residualCumulativeSecondMoment σ θ t
    let printedM2 : ℝ := ∑ i ∈ Finset.Icc 1 2, (1 - (1 / 2 : ℝ)) ^ (2 - i) * σ i ^ 2
    let printedDeriv3 : ℝ :=
      (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, ∑ i ∈ Finset.Icc 1 t,
        ((t - i : ℕ) : ℝ) * (1 - (1 / 2 : ℝ)) ^ (t - i - 1) * σ i ^ 2
    residualCumulativeSecondMoment σ (1 / 2 : ℝ) 2 = 5 / 4 ∧
      printedM2 = 3 / 2 ∧
      residualCumulativeSecondMoment σ (1 / 2 : ℝ) 2 ≠ printedM2 ∧
      deriv trueF3 (1 / 2 : ℝ) = -(1 / 3 : ℝ) ∧
      printedDeriv3 = 1 / 3 ∧
      deriv trueF3 (1 / 2 : ℝ) ≠ printedDeriv3 := by
  have hm2 : residualCumulativeSecondMoment (fun _ : ℕ ↦ (1 : ℝ)) (1 / 2 : ℝ) 2 = 5 / 4 := by
    simp only [residualCumulativeSecondMoment_succ, residualCumulativeSecondMoment_zero]
    norm_num
  have hpm2 : (∑ i ∈ Finset.Icc 1 2, (1 - (1 / 2 : ℝ)) ^ (2 - i) * (1 : ℝ) ^ 2) = 3 / 2 := by
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2)]
    simp
    norm_num
  have htrue_eq : (fun θ : ℝ ↦
      (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3,
        residualCumulativeSecondMoment (fun _ : ℕ ↦ (1 : ℝ)) θ t) =
      fun θ : ℝ ↦ (1 / 3 : ℝ) * (2 + (1 - θ) ^ 2) := by
    ext θ
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      residualCumulativeSecondMoment_zero, residualCumulativeSecondMoment_succ]
    ring
  have hderiv : deriv (fun θ : ℝ ↦
      (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3,
        residualCumulativeSecondMoment (fun _ : ℕ ↦ (1 : ℝ)) θ t) (1 / 2 : ℝ) =
      -(1 / 3 : ℝ) := by
    rw [htrue_eq]
    have hlin : HasDerivAt (fun θ : ℝ ↦ 1 - θ) (-1) (1 / 2 : ℝ) := by
      simpa using (hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (1 / 2 : ℝ))
    have hsq : HasDerivAt (fun θ : ℝ ↦ 2 + (1 - θ) ^ 2) (2 * (1 - 1 / 2 : ℝ) * -1)
        (1 / 2 : ℝ) := by
      have hp := hlin.pow 2
      simpa using (hasDerivAt_const (1 / 2 : ℝ) (2 : ℝ)).fun_add hp
    have hfull := hsq.const_mul (1 / 3 : ℝ)
    rw [hfull.deriv]
    norm_num
  have hpderiv :
      (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, ∑ i ∈ Finset.Icc 1 t,
        ((t - i : ℕ) : ℝ) * (1 - (1 / 2 : ℝ)) ^ (t - i - 1) * (1 : ℝ) ^ 2 = 1 / 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 1)]
    rw [Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2)]
    norm_num
  refine ⟨hm2, hpm2, ?_, hderiv, hpderiv, ?_⟩
  · rw [hm2, hpm2]
    norm_num
  · rw [hderiv, hpderiv]
    norm_num

/-! ### 5. Erratum 5: Simultaneous Pointwise Quantile Identity Fails at Jumps
(`main.tex:395, 402`, `appendix.tex:84, 88`) -/

/-- Stochastic rounding map $g_u(x) = \lfloor x - u \rfloor + u + 1/2$, which is monotone
non-decreasing and discontinuous on $\mathbb{R}$. -/
def stochasticRoundMap (u x : ℝ) : ℝ :=
  (Int.floor (x - u) : ℝ) + u + 1 / 2

theorem stochasticRoundMap_def (u x : ℝ) :
    stochasticRoundMap u x = (Int.floor (x - u) : ℝ) + u + 1 / 2 := by
  unfold stochasticRoundMap
  rfl

theorem monotone_stochasticRoundMap (u : ℝ) : Monotone (stochasticRoundMap u) := by
  intro x y hxy
  simp only [stochasticRoundMap_def]
  gcongr

theorem abs_stochasticRoundMap_sub_le (u x : ℝ) : |stochasticRoundMap u x - x| ≤ 1 / 2 := by
  rw [stochasticRoundMap_def, abs_le]
  have hlo : x - u - 1 < (Int.floor (x - u) : ℝ) := Int.sub_one_lt_floor (x - u)
  have hhi : (Int.floor (x - u) : ℝ) ≤ x - u := Int.floor_le (x - u)
  exact ⟨by linarith, by linarith⟩

private lemma stochasticRoundMap_piece_lo {x u : ℝ} (hu : u ∈ Ioc (0 : ℝ) (Int.fract x)) :
    stochasticRoundMap u x - x = u - (Int.fract x - 1 / 2) := by
  have hfl : (Int.floor x : ℝ) + Int.fract x = x := by
    rw [add_comm]
    exact Int.fract_add_floor x
  have hsub : x - u = (Int.floor x : ℝ) + (Int.fract x - u) := by linarith
  have h0 : 0 ≤ Int.fract x - u := sub_nonneg.2 hu.2
  have h1 : Int.fract x - u < 1 := by linarith [hu.1, Int.fract_lt_one x]
  have hfl0 : Int.floor (Int.fract x - u) = 0 := Int.floor_eq_zero_iff.2 ⟨h0, h1⟩
  have hfl_tot : Int.floor (x - u) = Int.floor x := by
    rw [hsub, Int.floor_intCast_add, hfl0, add_zero]
  rw [stochasticRoundMap_def, hfl_tot]
  linarith

private lemma stochasticRoundMap_piece_hi {x u : ℝ} (hu : u ∈ Ioc (Int.fract x) 1) :
    stochasticRoundMap u x - x = u - (Int.fract x + 1 / 2) := by
  have hfl : (Int.floor x : ℝ) + Int.fract x = x := by
    rw [add_comm]
    exact Int.fract_add_floor x
  have hsub : x - u = (Int.floor x : ℝ) + (Int.fract x - u) := by linarith
  have hm1 : ((-1 : ℤ) : ℝ) ≤ Int.fract x - u := by
    push_cast
    linarith [Int.fract_nonneg x, hu.2]
  have h0 : Int.fract x - u < ((-1 : ℤ) : ℝ) + 1 := by
    push_cast
    linarith [hu.1]
  have hflm1 : Int.floor (Int.fract x - u) = -1 := Int.floor_eq_iff.2 ⟨hm1, h0⟩
  have hfl_tot : Int.floor (x - u) = Int.floor x - 1 := by
    rw [hsub, Int.floor_intCast_add, hflm1]
    ring
  rw [stochasticRoundMap_def, hfl_tot]
  push_cast
  linarith

private lemma intervalIntegral_sub_const_pow (a b c : ℝ) (n : ℕ) :
    ∫ u in a..b, (u - c) ^ n = ((b - c) ^ (n + 1) - (a - c) ^ (n + 1)) / ((n : ℝ) + 1) := by
  let F : ℝ → ℝ := fun u ↦ (u - c) ^ (n + 1) / ((n : ℝ) + 1)
  have hderiv : ∀ u ∈ uIcc a b, HasDerivAt F ((u - c) ^ n) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - c) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (u - c) ^ n * 1) u :=
      ((hasDerivAt_id u).sub_const c).pow (n + 1)
    have h2 : HasDerivAt F ((((n + 1 : ℕ) : ℝ) * (u - c) ^ n * 1) / ((n : ℝ) + 1)) u :=
      h1.div_const ((n : ℝ) + 1)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    convert h2 using 1
    push_cast
    field_simp
  have hint : IntervalIntegrable (fun u : ℝ ↦ (u - c) ^ n) volume a b :=
    (by fun_prop : Continuous fun u : ℝ ↦ (u - c) ^ n).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

theorem integral_stochasticRoundMap_sub_pow (n : ℕ) (x : ℝ) :
    ∫ u, (stochasticRoundMap u x - x) ^ n ∂TauCeti.Probability.uniformMeasure 0 1 =
      ((1 / 2 : ℝ) ^ (n + 1) - (-(1 / 2 : ℝ)) ^ (n + 1)) / ((n : ℝ) + 1) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [sub_zero, inv_one, one_smul]
  let f : ℝ := Int.fract x
  have hf0 : 0 ≤ f := Int.fract_nonneg x
  have hf1 : f ≤ 1 := (Int.fract_lt_one x).le
  have heq1 : Set.EqOn (fun u ↦ (stochasticRoundMap u x - x) ^ n)
      (fun u ↦ (u - (f - 1 / 2)) ^ n) (Ioc 0 f) := fun u hu ↦ by
    dsimp only
    rw [stochasticRoundMap_piece_lo hu]
  have heq2 : Set.EqOn (fun u ↦ (stochasticRoundMap u x - x) ^ n)
      (fun u ↦ (u - (f + 1 / 2)) ^ n) (Ioc f 1) := fun u hu ↦ by
    dsimp only
    rw [stochasticRoundMap_piece_hi hu]
  have hint1_cont : IntervalIntegrable (fun u : ℝ ↦ (u - (f - 1 / 2)) ^ n) volume 0 f :=
    (by fun_prop : Continuous fun u : ℝ ↦ (u - (f - 1 / 2)) ^ n).intervalIntegrable 0 f
  have hint2_cont : IntervalIntegrable (fun u : ℝ ↦ (u - (f + 1 / 2)) ^ n) volume f 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (u - (f + 1 / 2)) ^ n).intervalIntegrable f 1
  have hint1 : IntervalIntegrable (fun u ↦ (stochasticRoundMap u x - x) ^ n) volume 0 f := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hf0] at hint1_cont ⊢
    exact hint1_cont.congr_fun heq1.symm measurableSet_Ioc
  have hint2 : IntervalIntegrable (fun u ↦ (stochasticRoundMap u x - x) ^ n) volume f 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hf1] at hint2_cont ⊢
    exact hint2_cont.congr_fun heq2.symm measurableSet_Ioc
  have hval1 : ∫ u in (0 : ℝ)..f, (stochasticRoundMap u x - x) ^ n =
      ((1 / 2 : ℝ) ^ (n + 1) - (1 / 2 - f) ^ (n + 1)) / ((n : ℝ) + 1) := by
    rw [intervalIntegral.integral_of_le hf0, setIntegral_congr_fun measurableSet_Ioc heq1,
      ← intervalIntegral.integral_of_le hf0, intervalIntegral_sub_const_pow]
    ring
  have hval2 : ∫ u in f..1, (stochasticRoundMap u x - x) ^ n =
      ((1 / 2 - f) ^ (n + 1) - (-(1 / 2 : ℝ)) ^ (n + 1)) / ((n : ℝ) + 1) := by
    rw [intervalIntegral.integral_of_le hf1, setIntegral_congr_fun measurableSet_Ioc heq2,
      ← intervalIntegral.integral_of_le hf1, intervalIntegral_sub_const_pow]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, hval1, hval2]
  ring

/-- Infinite-product sample space of i.i.d. $\mathrm{Uniform}(0, 1)$ shifts for stochastic
rounding. -/
def stochasticRoundMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)

scoped instance instIsProbabilityMeasureStochasticRound :
    IsProbabilityMeasure stochasticRoundMeasure := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  unfold stochasticRoundMeasure
  infer_instance

/-- Stochastic-rounding random pushforward maps
$\mathcal{E}_t(\omega)(x) = \lfloor x - U_t(\omega) \rfloor + U_t(\omega) + 1/2$ on
`stochasticRoundMeasure`. -/
def stochasticRoundMaps (t : ℕ) : RandomPushforwardMap stochasticRoundMeasure where
  σAlg := MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω t) inferInstance
  σAlg_le := (measurable_pi_apply t).comap_le
  map ω x := stochasticRoundMap (ω t) x
  measurable_map := by
    let m : MeasurableSpace (ℕ → ℝ) := MeasurableSpace.comap (fun ω ↦ ω t) inferInstance
    have hcoord : @Measurable (ℕ → ℝ) ℝ m inferInstance (fun ω ↦ ω t) :=
      measurable_iff_comap_le.2 le_rfl
    have hωt : @Measurable ((ℕ → ℝ) × ℝ) ℝ (m.prod inferInstance) inferInstance
        (fun p ↦ p.1 t) :=
      @Measurable.comp ((ℕ → ℝ) × ℝ) (ℕ → ℝ) ℝ (m.prod inferInstance) m inferInstance
        (fun ω ↦ ω t) Prod.fst hcoord (@measurable_fst (ℕ → ℝ) ℝ m inferInstance)
    have hx : @Measurable ((ℕ → ℝ) × ℝ) ℝ (m.prod inferInstance) inferInstance Prod.snd :=
      @measurable_snd (ℕ → ℝ) ℝ m inferInstance
    have hfl : @Measurable ((ℕ → ℝ) × ℝ) ℝ (m.prod inferInstance) inferInstance
        (fun p ↦ (Int.floor (p.2 - p.1 t) : ℝ)) :=
      @Measurable.comp ((ℕ → ℝ) × ℝ) ℤ ℝ (m.prod inferInstance) inferInstance inferInstance
        Int.cast (fun p ↦ Int.floor (p.2 - p.1 t)) measurable_from_top
        (Int.measurable_floor.comp (hx.sub hωt))
    exact (hfl.add hωt).add (@measurable_const ℝ ((ℕ → ℝ) × ℝ) _ (m.prod inferInstance) (1 / 2))
  ae_monotone := Eventually.of_forall fun ω ↦ monotone_stochasticRoundMap (ω t)

@[simp]
theorem stochasticRoundMaps_apply (t : ℕ) (ω : ℕ → ℝ) (x : ℝ) :
    stochasticRoundMaps t ω x = stochasticRoundMap (ω t) x := by
  unfold stochasticRoundMaps
  rfl

/-- All hypotheses of `WesStandingAssumption` hold for `stochasticRoundMaps` with
$\sigma_t = 1/\sqrt{12}$ and $\kappa_t = 1/80$. -/
def stochasticRoundStandingAssumption :
    WesStandingAssumption stochasticRoundMeasure stochasticRoundMaps := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmap : ∀ t : ℕ,
      stochasticRoundMeasure.map (fun ω ↦ ω t) = TauCeti.Probability.uniformMeasure 0 1 :=
    fun t ↦ by
      rw [stochasticRoundMeasure,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) t]
  have hpow : ∀ (t n : ℕ) (x : ℝ),
      ∫ ω, (stochasticRoundMaps t ω x - x) ^ n ∂stochasticRoundMeasure =
        ((1 / 2 : ℝ) ^ (n + 1) - (-(1 / 2 : ℝ)) ^ (n + 1)) / ((n : ℝ) + 1) := by
    intro t n x
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ (stochasticRoundMap u x - x) ^ n)
        (stochasticRoundMeasure.map (fun ω ↦ ω t)) := by
      rw [hmap t]
      have hm1 : Measurable (fun u : ℝ ↦ (Int.floor (x - u) : ℝ) + u + 1 / 2 - x) :=
        (((measurable_from_top.comp (Int.measurable_floor.comp
          (measurable_const.sub measurable_id))).add measurable_id).add measurable_const).sub
          measurable_const
      exact (hm1.pow_const n).aestronglyMeasurable
    have hint_eq : ∫ u, (stochasticRoundMap u x - x) ^ n
        ∂(stochasticRoundMeasure.map (fun ω ↦ ω t)) =
        ∫ ω, (stochasticRoundMaps t ω x - x) ^ n ∂stochasticRoundMeasure := by
      rw [integral_map (measurable_pi_apply t).aemeasurable hmeas]
      rfl
    calc ∫ ω, (stochasticRoundMaps t ω x - x) ^ n ∂stochasticRoundMeasure
        = ∫ u, (stochasticRoundMap u x - x) ^ n ∂(stochasticRoundMeasure.map (fun ω ↦ ω t)) :=
          hint_eq.symm
      _ = ∫ u, (stochasticRoundMap u x - x) ^ n ∂TauCeti.Probability.uniformMeasure 0 1 := by
          rw [hmap t]
      _ = ((1 / 2 : ℝ) ^ (n + 1) - (-(1 / 2 : ℝ)) ^ (n + 1)) / ((n : ℝ) + 1) :=
          integral_stochasticRoundMap_sub_pow n x
  exact
    { σ := fun _ ↦ Real.sqrt (1 / 12)
      σBound := Real.sqrt (1 / 12)
      κ := fun _ ↦ 1 / 80
      κBound := 1 / 80
      σ_nonneg := fun _ ↦ Real.sqrt_nonneg _
      σ_le_σBound := fun _ ↦ le_rfl
      κ_le_κBound := fun _ ↦ le_rfl
      indep := (ProbabilityTheory.iIndepFun_infinitePi
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)).iIndep
      mean_sub_eq_zero := fun t _ x ↦ by
        simpa using hpow t 1 x
      sq_sub_eq := fun t _ x ↦ by
        rw [hpow t 2 x, Real.sq_sqrt (by norm_num)]
        norm_num
      integrable_pow_four := fun t _ x ↦ by
        have hm : AEStronglyMeasurable (fun ω ↦ (stochasticRoundMaps t ω x - x) ^ 4)
            stochasticRoundMeasure :=
          ((((stochasticRoundMaps t).measurable_eval x).sub measurable_const).pow_const
            4).aestronglyMeasurable
        refine Integrable.of_bound hm 1 (Eventually.of_forall fun ω ↦ ?_)
        have hle : |stochasticRoundMaps t ω x - x| ≤ 1 :=
          (abs_stochasticRoundMap_sub_le (ω t) x).trans (by norm_num)
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) hle
      pow_four_le := fun t _ x ↦ by
        rw [hpow t 4 x]
        norm_num }

theorem hasFiniteMoment_two_uniform_zero_one :
    TauCeti.HasFiniteMoment 2 (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded 0 (Metric.isBounded_Ioc 0 1)
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure

scoped instance instIsProbabilityMeasureUniformZeroOne :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Standard uniform initial distribution $\mathrm{Uniform}(0, 1)$ in
`TauCeti.WassersteinSpace 2 ℝ`. -/
def stdUniformWasserstein : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk
    ⟨TauCeti.Probability.uniformMeasure 0 1, inferInstance⟩
    hasFiniteMoment_two_uniform_zero_one

@[simp]
theorem coe_stdUniformWasserstein_probabilityMeasure :
    (stdUniformWasserstein : ProbabilityMeasure ℝ) =
      ⟨TauCeti.Probability.uniformMeasure 0 1, inferInstance⟩ := by
  unfold stdUniformWasserstein
  exact TauCeti.WassersteinSpace.coe_mk _ _

theorem coe_stdUniformWasserstein :
    ((stdUniformWasserstein : ProbabilityMeasure ℝ) : Measure ℝ) =
      TauCeti.Probability.uniformMeasure 0 1 := by
  rw [coe_stdUniformWasserstein_probabilityMeasure]
  rfl

theorem quantile_stdUniformWasserstein {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    ((stdUniformWasserstein : ProbabilityMeasure ℝ) : Measure ℝ).quantile q = q := by
  rw [coe_stdUniformWasserstein, TauCeti.Probability.quantile_uniformMeasure zero_lt_one hq]
  ring

private lemma uniformMeasure_pushforward_stochasticRound_cdf {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf ((TauCeti.Probability.uniformMeasure 0 1).map (stochasticRoundMap u)) (u - 1 / 2) = u ∧
      ∀ y : ℝ, y < u - 1 / 2 →
        cdf ((TauCeti.Probability.uniformMeasure 0 1).map (stochasticRoundMap u)) y = 0 := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hm_eq : ∀ {y : ℝ},
      cdf ((TauCeti.Probability.uniformMeasure 0 1).map (stochasticRoundMap u)) y =
        (TauCeti.Probability.uniformMeasure 0 1).real ((stochasticRoundMap u) ⁻¹' Iic y) := by
    intro y
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.map_apply (monotone_stochasticRoundMap u).measurable measurableSet_Iic,
      ← measureReal_def]
  have h1 :
      (stochasticRoundMap u ⁻¹' Iic (u - 1 / 2)) ∩ Ioc 0 1 = Ioo 0 u := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_Ioo, stochasticRoundMap_def]
    constructor
    · rintro ⟨hxle, hx0, _⟩
      have hfl : Int.floor (x - u) ≤ -1 := by
        have hcast : (Int.floor (x - u) : ℝ) ≤ (-1 : ℤ) := by
          push_cast
          linarith
        exact Int.cast_le.1 hcast
      have hxu : x - u < 0 := by
        by_contra! hnn
        have : 0 ≤ Int.floor (x - u) := Int.floor_nonneg.2 hnn
        omega
      exact ⟨hx0, by linarith⟩
    · rintro ⟨hx0, hxu⟩
      have hxu1 : x ≤ 1 := hxu.le.trans hu.2.le
      have hm1 : ((-1 : ℤ) : ℝ) ≤ x - u := by
        push_cast
        linarith [hu.2]
      have h0 : x - u < ((-1 : ℤ) : ℝ) + 1 := by
        push_cast
        linarith
      have hfl : Int.floor (x - u) = -1 := Int.floor_eq_iff.2 ⟨hm1, h0⟩
      rw [hfl]
      push_cast
      exact ⟨by linarith, hx0, hxu1⟩
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [hm_eq, measureReal_def, TauCeti.Probability.uniformMeasure_apply, h1, sub_zero,
      ENNReal.ofReal_one, inv_one, one_mul, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hu.1.le]
  · have hempty : (stochasticRoundMap u ⁻¹' Iic y) ∩ Ioc 0 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false,
        not_and, stochasticRoundMap_def]
      intro hxle hx0 _
      have hm1 : ((-1 : ℤ) : ℝ) ≤ x - u := by
        push_cast
        linarith [hu.2]
      have hfl : (-1 : ℤ) ≤ Int.floor (x - u) := Int.le_floor.2 hm1
      have hflR : (-1 : ℝ) ≤ (Int.floor (x - u) : ℝ) := by exact_mod_cast hfl
      linarith
    rw [hm_eq, measureReal_def, TauCeti.Probability.uniformMeasure_apply, hempty]
    simp

/-- **Counterexample to simultaneous `V_1(ω)(q) = E_1(ω)(U_0(ω)(q))` (`main.tex:395, 402`)**:
for the stochastic-rounding process `stochasticRoundMaps` (which satisfies every field of
`WesStandingAssumption`) with $\mu_0 = \mathrm{Uniform}(0, 1)$, for `P`-almost every $\omega$
the point $q = U_1(\omega) \in (0, 1)$ witnesses $V_1(\omega)(q) = q - 1/2 \ne q + 1/2 =
\mathcal{E}_1(\omega)(U_0(\omega)(q))$, so both `V_1(ω)(q) = E_1(ω)(U_0(ω)(q))` and
`F_1(ω)(q) = E_1(ω)(U_0(ω)(q)) - U_0(ω)(q)` fail almost surely at $q = U_1(\omega)$. -/
theorem erratum_simultaneous_quantile_identity_fails (θ_star : ℝ) :
    ∀ᵐ ω ∂stochasticRoundMeasure,
      let q := ω 1
      q ∈ Ioo (0 : ℝ) 1 ∧
        ((wesObservable stochasticRoundMaps θ_star stdUniformWasserstein 1 ω :
            ProbabilityMeasure ℝ) : Measure ℝ).quantile q = q - 1 / 2 ∧
        stochasticRoundMaps 1 ω
          (((wesPredictor stochasticRoundMaps θ_star stdUniformWasserstein 0 ω :
              ProbabilityMeasure ℝ) : Measure ℝ).quantile q) = q + 1 / 2 ∧
        ((wesObservable stochasticRoundMaps θ_star stdUniformWasserstein 1 ω :
            ProbabilityMeasure ℝ) : Measure ℝ).quantile q ≠
          stochasticRoundMaps 1 ω
            (((wesPredictor stochasticRoundMaps θ_star stdUniformWasserstein 0 ω :
                ProbabilityMeasure ℝ) : Measure ℝ).quantile q) ∧
        quantileResidual (wesPredictor stochasticRoundMaps θ_star stdUniformWasserstein)
          (wesObservable stochasticRoundMaps θ_star stdUniformWasserstein) 1 ω q ≠
          stochasticRoundMaps 1 ω
            (((wesPredictor stochasticRoundMaps θ_star stdUniformWasserstein 0 ω :
                ProbabilityMeasure ℝ) : Measure ℝ).quantile q) -
            ((wesPredictor stochasticRoundMaps θ_star stdUniformWasserstein 0 ω :
                ProbabilityMeasure ℝ) : Measure ℝ).quantile q := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hIoo_ae : ∀ᵐ ω ∂stochasticRoundMeasure, ω 1 ∈ Ioo (0 : ℝ) 1 := by
    have hmap : stochasticRoundMeasure.map (fun ω ↦ ω 1) =
        TauCeti.Probability.uniformMeasure 0 1 := by
      rw [stochasticRoundMeasure,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) 1]
    have hprob_u : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 (Ioo 0 1) = 1 := by
      rw [TauCeti.Probability.uniformMeasure_apply,
        show Ioo (0 : ℝ) 1 ∩ Ioc 0 1 = Ioo 0 1 from inter_eq_left.2 Ioo_subset_Ioc_self]
      simp [Real.volume_Ioo]
    have hae_u : ∀ᵐ u ∂TauCeti.Probability.uniformMeasure (0 : ℝ) 1, u ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      have hc : TauCeti.Probability.uniformMeasure (0 : ℝ) 1 (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [measure_compl measurableSet_Ioo (measure_ne_top _ _), measure_univ, hprob_u]
        simp
      exact hc
    exact (ae_map_iff (measurable_pi_apply 1).aemeasurable measurableSet_Ioo).1
      (hmap.symm ▸ hae_u)
  have hlp : ∀ ω : ℕ → ℝ, MemLp (fun x ↦ stochasticRoundMaps 1 ω x - x) 2
      ((stdUniformWasserstein : ProbabilityMeasure ℝ) : Measure ℝ) := by
    intro ω
    have hmeas : AEStronglyMeasurable (fun x ↦ stochasticRoundMaps 1 ω x - x)
        ((stdUniformWasserstein : ProbabilityMeasure ℝ) : Measure ℝ) :=
      (((stochasticRoundMaps 1).measurable_apply ω).sub measurable_id).aestronglyMeasurable
    exact MemLp.of_bound hmeas (1 / 2)
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs, stochasticRoundMaps_apply] using
          abs_stochasticRoundMap_sub_le (ω 1) x)
  filter_upwards [hIoo_ae] with ω hω
  dsimp only
  have hU0 : ((wesPredictor stochasticRoundMaps θ_star stdUniformWasserstein 0 ω :
      ProbabilityMeasure ℝ) : Measure ℝ).quantile (ω 1) = ω 1 := by
    rw [wesPredictor_zero, quantile_stdUniformWasserstein hω]
  have hE1 : stochasticRoundMaps 1 ω
      (((wesPredictor stochasticRoundMaps θ_star stdUniformWasserstein 0 ω :
          ProbabilityMeasure ℝ) : Measure ℝ).quantile (ω 1)) = ω 1 + 1 / 2 := by
    rw [hU0, stochasticRoundMaps_apply, stochasticRoundMap_def, sub_self, Int.floor_zero]
    push_cast
    ring
  have hobs1 : wesObservable stochasticRoundMaps θ_star stdUniformWasserstein 1 ω =
      safeWassersteinPushforward stdUniformWasserstein (stochasticRoundMaps 1 ω) := rfl
  have hV_coe : ((wesObservable stochasticRoundMaps θ_star stdUniformWasserstein 1 ω :
      ProbabilityMeasure ℝ) : Measure ℝ) =
      (TauCeti.Probability.uniformMeasure 0 1).map (stochasticRoundMap (ω 1)) := by
    rw [hobs1, safeWassersteinPushforward_of_memLp _ (hlp ω),
      MeasureTheory.coe_wassersteinPushforward, coe_stdUniformWasserstein]
    rfl
  obtain ⟨hcdf_at, hcdf_zero⟩ := uniformMeasure_pushforward_stochasticRound_cdf hω
  have hV_le : ((wesObservable stochasticRoundMaps θ_star stdUniformWasserstein 1 ω :
      ProbabilityMeasure ℝ) : Measure ℝ).quantile (ω 1) ≤ ω 1 - 1 / 2 := by
    rw [hV_coe, Measure.quantile_le_iff _ hω.1 hω.2, hcdf_at]
  have hV_ge : ω 1 - 1 / 2 ≤ ((wesObservable stochasticRoundMaps θ_star stdUniformWasserstein 1 ω :
      ProbabilityMeasure ℝ) : Measure ℝ).quantile (ω 1) := by
    by_contra! hlt
    rw [hV_coe] at hlt
    have hle_cdf := Measure.le_cdf_quantile
      ((TauCeti.Probability.uniformMeasure 0 1).map (stochasticRoundMap (ω 1))) hω.2
    rw [hcdf_zero _ hlt] at hle_cdf
    linarith [hω.1]
  have hV1 : ((wesObservable stochasticRoundMaps θ_star stdUniformWasserstein 1 ω :
      ProbabilityMeasure ℝ) : Measure ℝ).quantile (ω 1) = ω 1 - 1 / 2 :=
    le_antisymm hV_le hV_ge
  refine ⟨hω, hV1, hE1, ?_, ?_⟩
  · rw [hV1, hE1]
    linarith
  · rw [quantileResidual_apply, Nat.sub_self, hV1, hE1, hU0]
    linarith

/-- Negation of the simultaneous almost-sure pointwise identity
$\forall q \in (0, 1),\; V_1(\omega)(q) = \mathcal{E}_1(\omega)(U_0(\omega)(q))$ under
`stochasticRoundStandingAssumption`. -/
theorem erratum_not_ae_forall_quantile_identity (θ_star : ℝ) :
    ¬ (∀ᵐ ω ∂stochasticRoundMeasure, ∀ q ∈ Ioo (0 : ℝ) 1,
      ((wesObservable stochasticRoundMaps θ_star stdUniformWasserstein 1 ω :
          ProbabilityMeasure ℝ) : Measure ℝ).quantile q =
        stochasticRoundMaps 1 ω
          (((wesPredictor stochasticRoundMaps θ_star stdUniformWasserstein 0 ω :
              ProbabilityMeasure ℝ) : Measure ℝ).quantile q)) := by
  intro hall
  have hcontra : ∀ᵐ ω ∂stochasticRoundMeasure, False := by
    filter_upwards [hall, erratum_simultaneous_quantile_identity_fails θ_star]
      with ω h1 ⟨hq, _, _, hne, _⟩
    exact hne (h1 (ω 1) hq)
  exact hcontra.exists.choose_spec

end Papers.arxiv_2606_05560

