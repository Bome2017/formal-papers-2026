module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Irene Sabadini, and
Daniele C. Struppa, "On the approximation of Weierstrass function via superoscillations",
arXiv:2603.05580 (v1), https://arxiv.org/abs/2603.05580.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_05580.CarnotEstimate

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Joint Convergence Theorem and Stability Regimes

Formalization of Section 4 (`The Joint Convergence Theorem`) and Section 4.1
(`Interpretation of the Stability Limit`) of Colombo, Sabadini, and Struppa
(arXiv:2603.05580v1), *On the approximation of Weierstrass function via superoscillations*.

## Main declarations

- `jointErrorConst`, `norm_superWeierstrassApprox_sub_weierstrassFn_le`:
  explicit combined error constant and bound
  $\lVert \mathcal{W}_{N,n}(x) - W(x) \rVert \le C \frac{(a b^3)^N}{n} + \frac{a^{N+1}}{1 - a}$
  on $[-M, M]$ for $0 < a < 1 < b$, $1 < ab$, $M > 0$, and $n \ge \max(1, 4M/\pi, K(\alpha_N))$.
- `tendstoUniformlyOn_superWeierstrassApprox_joint`,
  `tendsto_sSup_superWeierstrassApprox_joint`,
  `tendsto_sSup_superWeierstrassApprox_joint_weierstrass`,
  `tendsto_sSup_superWeierstrassApprox_joint_weierstrass_pnat`:
  the Joint Convergence Theorem establishing uniform convergence $\mathcal{W}_{N, n_N} \to W$
  on $[-M, M]$ whenever $(a b^3)^N / n_N \to 0$ as $N \to \infty$, both for $0 < a < 1 < b$
  with $1 < ab$ and under the standing Weierstrass assumptions (for $\mathbb{N}$ and
  $\mathbb{N}_+$-valued sequences).
- `stabilityRatio`, `supercriticalScaleSeq_pos`, `tendsto_stabilityRatio_supercriticalScaleSeq`,
  `tendsto_stabilityRatio_ceil_mul_pow`,
  `tendstoUniformlyOn_superWeierstrassApprox_supercritical`:
  the stability ratio $R_N = (a b^3)^N / n_N$, verification that both
  $n_N = \lceil (N + 1)(a b^3)^N \rceil$ and $n_N = \lceil N (a b^3)^N \rceil$ satisfy
  $R_N \to 0$, and the resulting uniform convergence theorem.
- `subcritical_scale_o_pow`, `critical_regime_error_bound`,
  `critical_regime_sup_error_eventually_le`:
  asymptotic characterizations of the sub-critical regime ($R_N \to \infty$, where
  $n_N / (a b^3)^N \to 0$) and the critical regime ($R_N \to C > 0$, where both the upper
  error bound and the actual sup-norm error on $[-M, M]$ remain uniformly bounded).
- `witness_joint_convergence_weierstrass`:
  unconditional non-degenerate witness verifying all joint hypotheses at $(a, b, M) = (1/2, 15, 1)$
  with $n_N = \lceil (N + 1)(a b^3)^N \rceil$.
- `not_tendstoUniformlyOn_superWeierstrassApprox_counterexample`:
  counterexample showing that without $1 < ab$ (or $1 \le a b^3$), $0 < a < 1$ and odd $b > 1$
  with $(a b^3)^N / n_N \to 0$ do not imply convergence ($a = 1/54$, $b = 3$, $M = 1$, $n_N = 1$).

## Source correspondence

- Section 4:
  `norm_superWeierstrassApprox_sub_weierstrassFn_le`,
  `tendstoUniformlyOn_superWeierstrassApprox_joint`,
  `tendsto_sSup_superWeierstrassApprox_joint`,
  `tendsto_sSup_superWeierstrassApprox_joint_weierstrass`,
  `tendsto_sSup_superWeierstrassApprox_joint_weierstrass_pnat`.
- Section 4.1 (`\label{eq:experiment_condition}`, stability regimes):
  `stabilityRatio`, `supercriticalScaleSeq_pos`, `tendsto_stabilityRatio_supercriticalScaleSeq`,
  `tendsto_stabilityRatio_ceil_mul_pow`,
  `tendstoUniformlyOn_superWeierstrassApprox_supercritical`,
  `subcritical_scale_o_pow`, `critical_regime_error_bound`,
  `critical_regime_sup_error_eventually_le`, `witness_joint_convergence_weierstrass`,
  `not_tendstoUniformlyOn_superWeierstrassApprox_counterexample`.

## Formalization notes

- In `arXiv:2603.05580v1`, the statement of the Joint Convergence Theorem (`Section 4`, lines
  497--506) states only $0 < a < 1$ and $b > 1$ odd, whereas its proof invokes the paper's
  standing Weierstrass assumption $ab > 1 + \frac{3}{2}\pi$ (yielding $ab > 1$ and
  $(a b^3)^N \ge 1$) to apply the closed-form bounds for $\mathcal{S}_1(N)$ and $\mathcal{S}_2(N)$
  and to deduce that $(a b^3)^N / n_N \to 0$ forces $n_N \to \infty$ faster than $K(\alpha_N)$.
  Without a lower bound ensuring $a b^3 \ge 1$, the example $a = 1/54$, $b = 3$, $n_N = 1$
  satisfies $(a b^3)^N / n_N = 2^{-N} \to 0$ while $\mathcal{W}_{N, 1}(1)$ fails to converge
  to $W(1)$, as witnessed by `not_tendstoUniformlyOn_superWeierstrassApprox_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2603_05580

open Complex Filter Finset
open scoped Topology

/-! ### 1. Combined error estimate and Joint Convergence Theorem -/

/-- Stability ratio $R_N = \frac{(a b^3)^N}{n_N}$ governing the phase transition in Section 4.1. -/
noncomputable def stabilityRatio (a b : ℝ) (n : ℕ → ℕ) (N : ℕ) : ℝ :=
  (a * b ^ 3) ^ N / (n N : ℝ)

lemma stabilityRatio_def (a b : ℝ) (n : ℕ → ℕ) (N : ℕ) :
    stabilityRatio a b n N = (a * b ^ 3) ^ N / (n N : ℝ) :=
  rfl

/-- Combined error constant
$C(a, b, M) = e \frac{M^2 \pi^2 a b^2}{2(a b^2 - 1)} +
\sqrt{e} \frac{2 M^3 \pi^3 a b^3}{a b^3 - 1}$ from Section 4. -/
noncomputable def jointErrorConst (a b M : ℝ) : ℝ :=
  Real.exp 1 * (M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1))) +
    Real.sqrt (Real.exp 1) * (2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1))

lemma jointErrorConst_def (a b M : ℝ) :
    jointErrorConst a b M =
      Real.exp 1 * (M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1))) +
        Real.sqrt (Real.exp 1) * (2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1)) :=
  rfl

private lemma jointErrorConst_pos {a b M : ℝ} (ha : 0 < a) (hb : 1 < b) (hab : 1 < a * b)
    (hM : 0 < M) :
    0 < jointErrorConst a b M := by
  have hab2 : 1 < a * b ^ 2 := by nlinarith
  have hab3 : 1 < a * b ^ 3 := by nlinarith [sq_nonneg b]
  rw [jointErrorConst_def]
  positivity

/-- Explicit combined error estimate
$\lVert \mathcal{W}_{N,n}(x) - W(x) \rVert \le C \frac{(a b^3)^N}{n} + \frac{a^{N+1}}{1 - a}$
on $[-M, M]$ for $0 < a < 1 < b$, $1 < ab$, $M > 0$, and $n \ge \max(1, 4M/\pi, K(\alpha_N))$. -/
theorem norm_superWeierstrassApprox_sub_weierstrassFn_le {a b M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hab : 1 < a * b) (hM : 0 < M) (N n : ℕ) (hn1 : 1 ≤ n)
    (hn : max (4 * M / Real.pi) (carnotModConst M (weierstrassFreq b N)) ≤ n)
    {x : ℝ} (hx : |x| ≤ M) :
    ‖superWeierstrassApprox a b N n x - weierstrassFn a b x‖ ≤
      jointErrorConst a b M * ((a * b ^ 3) ^ N / (n : ℝ)) + a ^ (N + 1) / (1 - a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hab2 : 1 < a * b ^ 2 := by nlinarith
  have hab3 : 1 < a * b ^ 3 := by nlinarith [sq_nonneg b]
  have hS1_nn : 0 ≤ globalErrorS1 a b M N := globalErrorS1_nonneg ha0.le ha1 hb hab M N
  have hS2_nn : 0 ≤ globalErrorS2 a b M N := globalErrorS2_nonneg ha0.le hb hab hM.le N
  have hS1_le := globalErrorS1_le ha0.le ha1 hb hab M N
  have hS2_le := globalErrorS2_le hb hab hM.le N
  have hpow_le : (a * b ^ 2) ^ N ≤ (a * b ^ 3) ^ N := by
    refine pow_le_pow_left₀ (by positivity) ?_ N
    nlinarith [sq_nonneg b]
  have hinv_sq_le : 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) hn_pos]
    nlinarith
  have hC1_nn : 0 ≤ M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1)) := by
    have : 0 < a * b ^ 2 - 1 := by linarith
    positivity
  have hC2_nn : 0 ≤ 2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1) := by
    have : 0 < a * b ^ 3 - 1 := by linarith
    positivity
  have hterm1 :
      Real.exp 1 / (n : ℝ) * globalErrorS1 a b M N ≤
        Real.exp 1 * (M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1))) *
          ((a * b ^ 3) ^ N / (n : ℝ)) := by
    calc
      Real.exp 1 / (n : ℝ) * globalErrorS1 a b M N
          ≤ Real.exp 1 / (n : ℝ) *
              (M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1)) * (a * b ^ 2) ^ N) := by
            gcongr
      _ ≤ Real.exp 1 / (n : ℝ) *
              (M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1)) * (a * b ^ 3) ^ N) := by
            gcongr
      _ = Real.exp 1 * (M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1))) *
            ((a * b ^ 3) ^ N / (n : ℝ)) := by ring
  have hterm2 :
      Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * globalErrorS2 a b M N ≤
        Real.sqrt (Real.exp 1) * (2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1)) *
          ((a * b ^ 3) ^ N / (n : ℝ)) := by
    calc
      Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * globalErrorS2 a b M N
          ≤ Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 *
              (2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1) * (a * b ^ 3) ^ N) := by
            gcongr
      _ = (1 / (n : ℝ) ^ 2) *
            (Real.sqrt (Real.exp 1) * (2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1)) *
              (a * b ^ 3) ^ N) := by ring
      _ ≤ (1 / (n : ℝ)) *
            (Real.sqrt (Real.exp 1) * (2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1)) *
              (a * b ^ 3) ^ N) := by
            gcongr
      _ = Real.sqrt (Real.exp 1) * (2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1)) *
            ((a * b ^ 3) ^ N / (n : ℝ)) := by ring
  have hE1 :
      ‖superWeierstrassApprox a b N n x - truncatedWeierstrass a b N x‖ ≤
        jointErrorConst a b M * ((a * b ^ 3) ^ N / (n : ℝ)) := by
    rw [norm_sub_rev]
    calc
      ‖truncatedWeierstrass a b N x - superWeierstrassApprox a b N n x‖
          ≤ Real.exp 1 / (n : ℝ) * globalErrorS1 a b M N +
              Real.sqrt (Real.exp 1) / (n : ℝ) ^ 2 * globalErrorS2 a b M N :=
            norm_truncatedWeierstrass_sub_superWeierstrassApprox_le ha0.le ha1 hb hab hM N n hn hx
      _ ≤ Real.exp 1 * (M ^ 2 * Real.pi ^ 2 * (a * b ^ 2) / (2 * (a * b ^ 2 - 1))) *
              ((a * b ^ 3) ^ N / (n : ℝ)) +
            Real.sqrt (Real.exp 1) * (2 * M ^ 3 * Real.pi ^ 3 * (a * b ^ 3) / (a * b ^ 3 - 1)) *
              ((a * b ^ 3) ^ N / (n : ℝ)) :=
            add_le_add hterm1 hterm2
      _ = jointErrorConst a b M * ((a * b ^ 3) ^ N / (n : ℝ)) := by
            rw [jointErrorConst_def]
            ring
  have hE2 :
      ‖truncatedWeierstrass a b N x - weierstrassFn a b x‖ ≤ a ^ (N + 1) / (1 - a) :=
    norm_truncatedWeierstrass_sub_weierstrassFn_le ha0.le ha1 b N x
  calc
    ‖superWeierstrassApprox a b N n x - weierstrassFn a b x‖
        ≤ ‖superWeierstrassApprox a b N n x - truncatedWeierstrass a b N x‖ +
            ‖truncatedWeierstrass a b N x - weierstrassFn a b x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ jointErrorConst a b M * ((a * b ^ 3) ^ N / (n : ℝ)) + a ^ (N + 1) / (1 - a) :=
          add_le_add hE1 hE2

private lemma eventually_scale_ge_threshold {a b M : ℝ} (hb : 1 < b)
    (hab : 1 < a * b) (hM : 0 < M) {n : ℕ → ℕ} (hn_pos : ∀ᶠ N in atTop, 0 < n N)
    {B_ratio : ℝ} (hB_ratio : 0 < B_ratio)
    (hgrowth : ∀ᶠ N in atTop, stabilityRatio a b n N ≤ B_ratio) :
    ∀ᶠ N in atTop,
      1 ≤ n N ∧ max (4 * M / Real.pi) (carnotModConst M (weierstrassFreq b N)) ≤ (n N : ℝ) := by
  have ha0 : 0 < a := by nlinarith
  have hab3 : 1 < a * b ^ 3 := by nlinarith [sq_nonneg b]
  set B : ℝ := max 1 (4 * M / Real.pi)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set CK : ℝ := M ^ 2 * Real.pi ^ 2 / 2
  have hCK_pos : 0 < CK := by positivity
  have hev1 : ∀ᶠ N in atTop, B * B_ratio ≤ (a * b ^ 3) ^ N :=
    (tendsto_pow_atTop_atTop_of_one_lt hab3).eventually (eventually_ge_atTop (B * B_ratio))
  have hev2 : ∀ᶠ N in atTop, CK * B_ratio ≤ (a * b) ^ N :=
    (tendsto_pow_atTop_atTop_of_one_lt hab).eventually (eventually_ge_atTop (CK * B_ratio))
  refine (hn_pos.and (hgrowth.and (hev1.and hev2))).mono fun N ⟨hposN, hratio, hpow3, hpow1⟩ ↦ ?_
  have hnR_pos : (0 : ℝ) < (n N : ℝ) := by exact_mod_cast hposN
  rw [stabilityRatio_def, div_le_iff₀ hnR_pos] at hratio
  have hB_le : B ≤ (n N : ℝ) := by
    have hmul : B * B_ratio ≤ (n N : ℝ) * B_ratio := by linarith
    exact le_of_mul_le_mul_right hmul hB_ratio
  have hK_le : carnotModConst M (weierstrassFreq b N) ≤ (n N : ℝ) := by
    have hK_eq := carnotModConst_weierstrassFreq_eq hb.le M N
    have hK_bound : carnotModConst M (weierstrassFreq b N) ≤ CK * (b ^ 2) ^ N := by
      rw [hK_eq]
      dsimp [CK]
      have hM_nonneg : 0 ≤ M ^ 2 / 2 := by positivity
      nlinarith [sq_nonneg M, sq_nonneg Real.pi]
    have hK_mul : CK * (b ^ 2) ^ N * B_ratio ≤ (n N : ℝ) * B_ratio := by
      have hb2_nn : 0 ≤ (b ^ 2) ^ N := by positivity
      calc
        CK * (b ^ 2) ^ N * B_ratio = (CK * B_ratio) * (b ^ 2) ^ N := by ring
        _ ≤ (a * b) ^ N * (b ^ 2) ^ N := mul_le_mul_of_nonneg_right hpow1 hb2_nn
        _ = (a * b ^ 3) ^ N := by
          rw [← mul_pow]
          congr 1
          ring
        _ ≤ (n N : ℝ) * B_ratio := by linarith
    exact hK_bound.trans (le_of_mul_le_mul_right hK_mul hB_ratio)
  refine ⟨hposN, max_le ((le_max_right 1 (4 * M / Real.pi)).trans hB_le) hK_le⟩

/-- Joint Convergence Theorem (uniform convergence formulation): for $0 < a < 1 < b$ with
$1 < ab$, $M > 0$, and any eventually positive sequence $n_N$ satisfying
$\lim_{N \to \infty} \frac{(a b^3)^N}{n_N} = 0$, the superoscillating approximants
$\mathcal{W}_{N, n_N}(x)$ converge uniformly to $W(x)$ on $[-M, M]$. -/
theorem tendstoUniformlyOn_superWeierstrassApprox_joint {a b M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hab : 1 < a * b) (hM : 0 < M) {n : ℕ → ℕ} (hn_pos : ∀ᶠ N in atTop, 0 < n N)
    (hgrowth : Tendsto (fun N ↦ (a * b ^ 3) ^ N / (n N : ℝ)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun N x ↦ superWeierstrassApprox a b N (n N) x)
      (weierstrassFn a b) atTop (Set.Icc (-M) M) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set C : ℝ := jointErrorConst a b M
  have hC_pos : 0 < C := jointErrorConst_pos ha0 hb hab hM
  have hbound_tendsto :
      Tendsto (fun N : ℕ ↦ C * ((a * b ^ 3) ^ N / (n N : ℝ)) + a ^ (N + 1) / (1 - a))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ C * ((a * b ^ 3) ^ N / (n N : ℝ))) atTop (𝓝 (C * 0)) :=
      hgrowth.const_mul C
    have h2 : Tendsto (fun N : ℕ ↦ a ^ (N + 1) / (1 - a)) atTop (𝓝 (0 / (1 - a))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).comp
        (tendsto_add_atTop_nat 1)).div_const (1 - a)
    simpa using h1.add h2
  have hev_eps :
      ∀ᶠ N : ℕ in atTop, C * ((a * b ^ 3) ^ N / (n N : ℝ)) + a ^ (N + 1) / (1 - a) < ε :=
    hbound_tendsto (gt_mem_nhds hε)
  have hev_scale :=
    eventually_scale_ge_threshold hb hab hM hn_pos zero_lt_one
      (hgrowth.eventually (ge_mem_nhds zero_lt_one))
  refine (hev_scale.and hev_eps).mono fun N ⟨⟨hn1, hn_ge⟩, hlt⟩ x hx ↦ ?_
  rw [dist_eq_norm, norm_sub_rev]
  exact (norm_superWeierstrassApprox_sub_weierstrassFn_le ha0 ha1 hb hab hM N (n N) hn1 hn_ge
    (abs_le.mpr hx)).trans_lt hlt

/-- Joint Convergence Theorem (sup-norm formulation): under $0 < a < 1 < b$, $1 < ab$,
$M > 0$, and an eventually positive sequence $n_N$ with
$\lim_{N \to \infty} \frac{(a b^3)^N}{n_N} = 0$, we have
$\lim_{N \to \infty} \sup_{x \in [-M, M]} \lVert \mathcal{W}_{N, n_N}(x) - W(x) \rVert = 0$. -/
theorem tendsto_sSup_superWeierstrassApprox_joint {a b M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hab : 1 < a * b) (hM : 0 < M) {n : ℕ → ℕ} (hn_pos : ∀ᶠ N in atTop, 0 < n N)
    (hgrowth : Tendsto (fun N ↦ (a * b ^ 3) ^ N / (n N : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦
        sSup ((fun x ↦ ‖superWeierstrassApprox a b N (n N) x - weierstrassFn a b x‖) ''
          Set.Icc (-M) M))
      atTop (𝓝 0) := by
  set C : ℝ := jointErrorConst a b M
  have hbound_tendsto :
      Tendsto (fun N : ℕ ↦ C * ((a * b ^ 3) ^ N / (n N : ℝ)) + a ^ (N + 1) / (1 - a))
        atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ C * ((a * b ^ 3) ^ N / (n N : ℝ))) atTop (𝓝 (C * 0)) :=
      hgrowth.const_mul C
    have h2 : Tendsto (fun N : ℕ ↦ a ^ (N + 1) / (1 - a)) atTop (𝓝 (0 / (1 - a))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).comp
        (tendsto_add_atTop_nat 1)).div_const (1 - a)
    simpa using h1.add h2
  have hev_scale :=
    eventually_scale_ge_threshold hb hab hM hn_pos zero_lt_one
      (hgrowth.eventually (ge_mem_nhds zero_lt_one))
  refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_) ?_ hbound_tendsto
  · exact Real.sSup_nonneg fun y ⟨x, _, hy⟩ ↦ hy ▸ norm_nonneg _
  · refine hev_scale.mono fun N ⟨hn1, hn_ge⟩ ↦ ?_
    refine csSup_le ⟨_, 0, ⟨by linarith, by linarith⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact norm_superWeierstrassApprox_sub_weierstrassFn_le ha0 ha1 hb hab hM N (n N) hn1 hn_ge
      (abs_le.mpr hx)

/-- Joint Convergence Theorem under the standing Weierstrass assumptions: for $0 < a < 1$,
$b$ an odd integer, $ab > 1 + \frac{3}{2}\pi$, $M > 0$, and an eventually positive sequence
$n_N$ with $\lim_{N \to \infty} \frac{(a b^3)^N}{n_N} = 0$, we have
$\lim_{N \to \infty} \sup_{x \in [-M, M]} \lVert \mathcal{W}_{N, n_N}(x) - W(x) \rVert = 0$. -/
theorem tendsto_sSup_superWeierstrassApprox_joint_weierstrass {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {b : ℤ} (hb_odd : Odd b) (hab : 1 + 3 / 2 * Real.pi < a * b) {M : ℝ} (hM : 0 < M)
    {n : ℕ → ℕ} (hn_pos : ∀ᶠ N in atTop, 0 < n N)
    (hgrowth : Tendsto (fun N ↦ (a * (b : ℝ) ^ 3) ^ N / (n N : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦
        sSup ((fun x ↦ ‖superWeierstrassApprox a b N (n N) x - weierstrassFn a b x‖) ''
          Set.Icc (-M) M))
      atTop (𝓝 0) := by
  have hab_gt1 : 1 < a * (b : ℝ) := by linarith [Real.pi_pos]
  obtain ⟨k, rfl⟩ := hb_odd
  have hk_pos : (1 : ℤ) ≤ k := by
    by_contra hk_le
    have hk_le0 : k ≤ 0 := by omega
    have hb_le1 : ((2 * k + 1 : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : 2 * k + 1 ≤ 1)
    have hmul_le : a * ((2 * k + 1 : ℤ) : ℝ) ≤ a * 1 :=
      mul_le_mul_of_nonneg_left hb_le1 ha0.le
    linarith
  have hb_gt1 : (1 : ℝ) < ((2 * k + 1 : ℤ) : ℝ) := by
    exact_mod_cast (by omega : (1 : ℤ) < 2 * k + 1)
  exact tendsto_sSup_superWeierstrassApprox_joint ha0 ha1 hb_gt1 hab_gt1 hM hn_pos hgrowth

/-- Positive-integer order variant ($\{n_N\}_{N \in \mathbb{N}} \subset \mathbb{N}_+$) of the
Joint Convergence Theorem under the standing Weierstrass assumptions. -/
theorem tendsto_sSup_superWeierstrassApprox_joint_weierstrass_pnat {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {b : ℤ} (hb_odd : Odd b) (hab : 1 + 3 / 2 * Real.pi < a * b) {M : ℝ}
    (hM : 0 < M) {n : ℕ → ℕ+}
    (hgrowth : Tendsto (fun N ↦ (a * (b : ℝ) ^ 3) ^ N / (n N : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun N ↦
        sSup ((fun x ↦ ‖superWeierstrassApprox a b N (n N : ℕ) x - weierstrassFn a b x‖) ''
          Set.Icc (-M) M))
      atTop (𝓝 0) :=
  tendsto_sSup_superWeierstrassApprox_joint_weierstrass ha0 ha1 hb_odd hab hM
    (Eventually.of_forall fun N ↦ (n N).pos) hgrowth

/-! ### 2. Supercritical scaling sequence and stability regimes (Section 4.1) -/

/-- Positivity of the supercritical scaling sequence $n_N = \lceil (N + 1)(a b^3)^N \rceil$
whenever $a > 0$ and $b \ge 1$. -/
theorem supercriticalScaleSeq_pos {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (N : ℕ) :
    0 < supercriticalScaleSeq a b N := by
  rw [supercriticalScaleSeq_def, Nat.ceil_pos]
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  positivity

/-- For $a > 0$ and $b \ge 1$, the supercritical scaling $n_N = \lceil (N + 1)(a b^3)^N \rceil$
satisfies $\lim_{N \to \infty} \frac{(a b^3)^N}{n_N} = 0$. -/
theorem tendsto_stabilityRatio_supercriticalScaleSeq {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b) :
    Tendsto (stabilityRatio a b (supercriticalScaleSeq a b)) atTop (𝓝 0) := by
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hinv_tendsto : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) hinv_tendsto
  · rw [stabilityRatio_def]
    positivity
  · rw [stabilityRatio_def, supercriticalScaleSeq_def]
    have hpow_pos : 0 < (a * b ^ 3) ^ N := by positivity
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hceil :
        ((N : ℝ) + 1) * (a * b ^ 3) ^ N ≤
          (Nat.ceil (((N : ℝ) + 1) * (a * b ^ 3) ^ N) : ℝ) :=
      Nat.le_ceil _
    have hceil_pos : (0 : ℝ) < (Nat.ceil (((N : ℝ) + 1) * (a * b ^ 3) ^ N) : ℝ) :=
      lt_of_lt_of_le (mul_pos hN1_pos hpow_pos) hceil
    rw [div_le_div_iff₀ hceil_pos hN1_pos]
    nlinarith

/-- For $a > 0$ and $b > 0$, the ceiling scaling $n_N = \lceil N (a b^3)^N \rceil$
(corresponding to Eq. (38) in Section 4.1) satisfies
$\lim_{N \to \infty} \frac{(a b^3)^N}{n_N} = 0$. -/
theorem tendsto_stabilityRatio_ceil_mul_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (stabilityRatio a b (fun N : ℕ ↦ Nat.ceil ((N : ℝ) * (a * b ^ 3) ^ N)))
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun N ↦ ?_)
    ((eventually_ge_atTop 1).mono fun N hN1 ↦ ?_)
    tendsto_one_div_atTop_nhds_zero_nat
  · rw [stabilityRatio_def]
    positivity
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hpow_pos : 0 < (a * b ^ 3) ^ N := by positivity
    have hceil :
        (N : ℝ) * (a * b ^ 3) ^ N ≤ (Nat.ceil ((N : ℝ) * (a * b ^ 3) ^ N) : ℝ) :=
      Nat.le_ceil _
    have hceil_pos : (0 : ℝ) < (Nat.ceil ((N : ℝ) * (a * b ^ 3) ^ N) : ℝ) :=
      lt_of_lt_of_le (mul_pos hN_pos hpow_pos) hceil
    rw [stabilityRatio_def, div_le_div_iff₀ hceil_pos hN_pos]
    nlinarith

/-- Uniform convergence $\mathcal{W}_{N, n_N} \to W$ on $[-M, M]$ for the explicit supercritical
scaling $n_N = \lceil (N + 1)(a b^3)^N \rceil$ from Section 4.1. -/
theorem tendstoUniformlyOn_superWeierstrassApprox_supercritical {a b M : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) (hb : 1 < b) (hab : 1 < a * b) (hM : 0 < M) :
    TendstoUniformlyOn
      (fun N x ↦ superWeierstrassApprox a b N (supercriticalScaleSeq a b N) x)
      (weierstrassFn a b) atTop (Set.Icc (-M) M) :=
  tendstoUniformlyOn_superWeierstrassApprox_joint ha0 ha1 hb hab hM
    (Eventually.of_forall (supercriticalScaleSeq_pos ha0 hb.le))
    (tendsto_stabilityRatio_supercriticalScaleSeq ha0 hb.le)

/-- Sub-critical regime ($R_N \to \infty$): if $n_N > 0$ eventually and the stability ratio
$R_N = (a b^3)^N / n_N$ diverges to $+\infty$, then $n_N / (a b^3)^N \to 0$. -/
theorem subcritical_scale_o_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {n : ℕ → ℕ}
    (hn_pos : ∀ᶠ N in atTop, 0 < n N)
    (hsub : Tendsto (stabilityRatio a b n) atTop atTop) :
    Tendsto (fun N ↦ (n N : ℝ) / (a * b ^ 3) ^ N) atTop (𝓝 0) := by
  have hinv := tendsto_inv_atTop_zero.comp hsub
  refine hinv.congr' (hn_pos.mono fun N hposN ↦ ?_)
  have hnR_ne : (n N : ℝ) ≠ 0 := by exact_mod_cast hposN.ne'
  have hpow_ne : (a * b ^ 3) ^ N ≠ 0 := pow_ne_zero N (by positivity)
  simp [stabilityRatio_def, inv_div]

/-- Critical regime ($R_N \to C > 0$): if $0 < a < 1 < b$, $1 < ab$, $M > 0$, $C > 0$, and
$R_N = (a b^3)^N / n_N \to C$, then the combined error upper bound
$C_{\mathrm{err}} R_N + \frac{a^{N+1}}{1 - a}$ converges to the finite positive limit
$C_{\mathrm{err}} C$. -/
theorem critical_regime_error_bound {a b M C : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hab : 1 < a * b) (hM : 0 < M) (hC : 0 < C) {n : ℕ → ℕ}
    (hcrit : Tendsto (stabilityRatio a b n) atTop (𝓝 C)) :
    ∃ K_err : ℝ, 0 < K_err ∧ 0 < K_err * C ∧
      Tendsto (fun N : ℕ ↦ K_err * stabilityRatio a b n N + a ^ (N + 1) / (1 - a))
        atTop (𝓝 (K_err * C)) := by
  have hK_pos := jointErrorConst_pos ha0 hb hab hM
  refine ⟨jointErrorConst a b M, hK_pos, mul_pos hK_pos hC, ?_⟩
  have h1 := hcrit.const_mul (jointErrorConst a b M)
  have h2 : Tendsto (fun N : ℕ ↦ a ^ (N + 1) / (1 - a)) atTop (𝓝 (0 / (1 - a))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - a)
  simpa using h1.add h2

/-- Critical regime sup-norm boundedness (Section 4.1): if $0 < a < 1 < b$, $1 < ab$, $M > 0$,
$C > 0$, $n_N > 0$ eventually, and $R_N = (a b^3)^N / n_N \to C$, then eventually
$\sup_{x \in [-M, M]} \lVert \mathcal{W}_{N, n_N}(x) - W(x) \rVert \le C_{\mathrm{err}} C + 1$. -/
theorem critical_regime_sup_error_eventually_le {a b M C : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb : 1 < b) (hab : 1 < a * b) (hM : 0 < M) (hC : 0 < C) {n : ℕ → ℕ}
    (hn_pos : ∀ᶠ N in atTop, 0 < n N)
    (hcrit : Tendsto (stabilityRatio a b n) atTop (𝓝 C)) :
    ∀ᶠ N in atTop,
      sSup ((fun x ↦ ‖superWeierstrassApprox a b N (n N) x - weierstrassFn a b x‖) ''
        Set.Icc (-M) M) ≤ jointErrorConst a b M * C + 1 := by
  have hC1_pos : 0 < C + 1 := by linarith
  have hev_ratio : ∀ᶠ N in atTop, stabilityRatio a b n N ≤ C + 1 :=
    hcrit.eventually (ge_mem_nhds (by linarith))
  have hev_scale := eventually_scale_ge_threshold hb hab hM hn_pos hC1_pos hev_ratio
  have hlim :
      Tendsto (fun N : ℕ ↦ jointErrorConst a b M * stabilityRatio a b n N + a ^ (N + 1) / (1 - a))
        atTop (𝓝 (jointErrorConst a b M * C)) := by
    have h1 := hcrit.const_mul (jointErrorConst a b M)
    have h2 : Tendsto (fun N : ℕ ↦ a ^ (N + 1) / (1 - a)) atTop (𝓝 (0 / (1 - a))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).comp
        (tendsto_add_atTop_nat 1)).div_const (1 - a)
    simpa using h1.add h2
  have hev_bound :
      ∀ᶠ N in atTop,
        jointErrorConst a b M * stabilityRatio a b n N + a ^ (N + 1) / (1 - a) ≤
          jointErrorConst a b M * C + 1 :=
    hlim.eventually (ge_mem_nhds (by linarith))
  refine (hev_scale.and hev_bound).mono fun N ⟨⟨hn1, hn_ge⟩, hbound⟩ ↦ ?_
  refine csSup_le ⟨_, 0, ⟨by linarith, by linarith⟩, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (norm_superWeierstrassApprox_sub_weierstrassFn_le ha0 ha1 hb hab hM N (n N) hn1 hn_ge
    (abs_le.mpr hx)).trans hbound

/-- Unconditional non-degenerate joint-hypothesis witness showing that the standing Weierstrass
hypotheses of `tendsto_sSup_superWeierstrassApprox_joint_weierstrass` and
`tendstoUniformlyOn_superWeierstrassApprox_supercritical` are jointly satisfied on the concrete
parameters $(a, b, M) = (1/2, 15, 1)$ with the explicit supercritical scaling sequence
$n_N = \lceil (N + 1)(a b^3)^N \rceil$. -/
theorem witness_joint_convergence_weierstrass :
    (0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ Odd (15 : ℤ) ∧
      1 + 3 / 2 * Real.pi < (1 / 2 : ℝ) * ((15 : ℤ) : ℝ) ∧ (0 : ℝ) < 1 ∧
      (∀ N : ℕ, 0 < supercriticalScaleSeq (1 / 2) ((15 : ℤ) : ℝ) N) ∧
      Tendsto
        (fun N : ℕ ↦
          ((1 / 2 : ℝ) * ((15 : ℤ) : ℝ) ^ 3) ^ N /
            (supercriticalScaleSeq (1 / 2) ((15 : ℤ) : ℝ) N : ℝ))
        atTop (𝓝 0)) ∧
    ((1 : ℝ) < ((15 : ℤ) : ℝ) ∧ (1 : ℝ) < (1 / 2 : ℝ) * ((15 : ℤ) : ℝ)) := by
  have hab_weierstrass : 1 + 3 / 2 * Real.pi < (1 / 2 : ℝ) * ((15 : ℤ) : ℝ) := by
    have hpi := Real.pi_lt_four
    norm_num at *
    linarith
  refine ⟨⟨by norm_num, by norm_num, ⟨7, by norm_num⟩, hab_weierstrass, by norm_num,
    supercriticalScaleSeq_pos (by norm_num) (by norm_num),
    tendsto_stabilityRatio_supercriticalScaleSeq (by norm_num) (by norm_num)⟩,
    ⟨by norm_num, by norm_num⟩⟩

/-- Counterexample showing that without $1 < ab$ (or $1 \le a b^3$), the conditions
$0 < a < 1$, odd $b > 1$, $M > 0$, and $\lim_{N \to \infty} (a b^3)^N / n_N = 0$ do not imply
convergence of $\mathcal{W}_{N, n_N}$ to $W$ on $[-M, M]$: at $a = 1/54$, $b = 3$, $M = 1$, and
$n_N = 1$, we have $(a b^3)^N / n_N = (1/2)^N \to 0$, yet $\mathcal{W}_{N, 1}(1)$ converges to
$\frac{54}{53}(\cos 1 + 3 i \pi \sin 1)$ whose real part differs from
$\mathrm{Re}(W(1)) = -\frac{54}{53}$. -/
theorem not_tendstoUniformlyOn_superWeierstrassApprox_counterexample :
    (0 < (1 / 54 : ℝ) ∧ (1 / 54 : ℝ) < 1 ∧ Odd (3 : ℤ) ∧ (1 : ℝ) < ((3 : ℤ) : ℝ) ∧
      (0 : ℝ) < 1 ∧ (∀ N : ℕ, 0 < (fun _ : ℕ ↦ (1 : ℕ)) N) ∧
      Tendsto (fun N : ℕ ↦ ((1 / 54 : ℝ) * ((3 : ℤ) : ℝ) ^ 3) ^ N / ((1 : ℕ) : ℝ))
        atTop (𝓝 0)) ∧
    ¬ Tendsto (fun N : ℕ ↦ superWeierstrassApprox (1 / 54) ((3 : ℤ) : ℝ) N 1 1)
      atTop (𝓝 (weierstrassFn (1 / 54) ((3 : ℤ) : ℝ) 1)) := by
  have hhyps :
      0 < (1 / 54 : ℝ) ∧ (1 / 54 : ℝ) < 1 ∧ Odd (3 : ℤ) ∧ (1 : ℝ) < ((3 : ℤ) : ℝ) ∧
        (0 : ℝ) < 1 ∧ (∀ N : ℕ, 0 < (fun _ : ℕ ↦ (1 : ℕ)) N) ∧
        Tendsto (fun N : ℕ ↦ ((1 / 54 : ℝ) * ((3 : ℤ) : ℝ) ^ 3) ^ N / ((1 : ℕ) : ℝ))
          atTop (𝓝 0) := by
    refine ⟨by norm_num, by norm_num, ⟨1, by norm_num⟩, by norm_num, by norm_num,
      fun _ ↦ Nat.one_pos, ?_⟩
    have hfun :
        (fun N : ℕ ↦ ((1 / 54 : ℝ) * ((3 : ℤ) : ℝ) ^ 3) ^ N / ((1 : ℕ) : ℝ)) =
          fun N : ℕ ↦ (1 / 2 : ℝ) ^ N := by
      ext N
      norm_num
    rw [hfun]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨hhyps, fun htend ↦ ?_⟩
  have hre_W : (weierstrassFn (1 / 54) ((3 : ℤ) : ℝ) 1).re = -(54 / 53) := by
    rw [weierstrassFn_def, re_tsum (summable_weierstrassTerm (by norm_num) (by norm_num) _ _)]
    have hterm :
        (fun m : ℕ ↦ (weierstrassTerm (1 / 54) ((3 : ℤ) : ℝ) 1 m).re) =
          fun m : ℕ ↦ -((1 / 54 : ℝ) ^ m) := by
      ext m
      rw [weierstrassTerm_def, weierstrassFreq_def]
      have harg : I * ((((3 : ℤ) : ℝ) ^ m * Real.pi : ℝ) : ℂ) * (((1 : ℝ) : ℂ)) =
          ((((3 : ℤ) : ℝ) ^ m * Real.pi : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [harg, ← ofReal_pow, re_ofReal_mul, exp_ofReal_mul_I_re]
      have hcos : Real.cos (((3 : ℤ) : ℝ) ^ m * Real.pi) = -1 := by
        have hnat : ((3 : ℤ) : ℝ) ^ m * Real.pi = ((3 ^ m : ℕ) : ℝ) * Real.pi := by
          push_cast
          ring
        rw [hnat, Real.cos_nat_mul_pi]
        exact (Odd.pow ⟨1, by norm_num⟩).neg_one_pow
      rw [hcos]
      ring
    rw [hterm, tsum_neg, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hre_approx :
      Tendsto (fun N : ℕ ↦ (superWeierstrassApprox (1 / 54) ((3 : ℤ) : ℝ) N 1 1).re)
        atTop (𝓝 ((54 / 53 : ℝ) * Real.cos 1)) := by
    have hgeom :
        Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (N + 1), (1 / 54 : ℝ) ^ m)
          atTop (𝓝 (54 / 53 : ℝ)) := by
      have hhas := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 54)
        (by norm_num : (1 / 54 : ℝ) < 1)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      have hlim : (1 - (1 / 54 : ℝ))⁻¹ = 54 / 53 := by norm_num
      rwa [hlim] at hhas
    have hfun :
        (fun N : ℕ ↦ (superWeierstrassApprox (1 / 54) ((3 : ℤ) : ℝ) N 1 1).re) =
          fun N : ℕ ↦ (∑ m ∈ Finset.range (N + 1), (1 / 54 : ℝ) ^ m) * Real.cos 1 := by
      ext N
      rw [superWeierstrassApprox_def, re_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [superoscillatingSeq_def]
      simp only [Nat.cast_one, div_one, pow_one, ← ofReal_pow, add_re, ofReal_re, mul_re, I_re,
        zero_mul, I_im, ofReal_im, mul_zero, sub_zero, add_zero]
    rw [hfun]
    exact hgeom.mul_const (Real.cos 1)
  have hre_lim :
      Tendsto (fun N : ℕ ↦ (superWeierstrassApprox (1 / 54) ((3 : ℤ) : ℝ) N 1 1).re)
        atTop (𝓝 ((weierstrassFn (1 / 54) ((3 : ℤ) : ℝ) 1).re)) :=
    (Complex.continuous_re.tendsto _).comp htend
  have heq : (54 / 53 : ℝ) * Real.cos 1 = -(54 / 53) :=
    tendsto_nhds_unique hre_approx hre_lim ▸ hre_W
  have hcos_pos : 0 < Real.cos 1 := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [Real.pi_gt_three]
  linarith

end Papers.arxiv_2603_05580
