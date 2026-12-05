module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Kobayashi, Masakiyo Miyazawa,
   Yutaka Sakuma, "Diffusion limit for the stationary distribution of a history-dependent
   two-level M/M/1 queue", arXiv:2601.02705, https://arxiv.org/abs/2601.02705. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02705.DiffusionLimit

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Mean Convergence, Asymptotics, and Practical Approximation

This module formalizes Section 5 of `arXiv:2601.02705v1` under standard Lean axioms:

- **Lemma 5.1 (`lem:mean dif`)**: convergence of the scaled stationary mean queue length
  $\mathbb{E}[L^{(n)} / \sqrt{n}] \to \int_0^\infty x \, \nu(dx)$, together with the uniform
  integrability tail estimate $\lim_{\alpha \to \infty} \sup_{n \ge 1} \mathbb{E}[(L^{(n)}/\sqrt{n})
  \mathbf{1}_{\{L^{(n)}/\sqrt{n} \ge \alpha\}}] = 0$.
- **Corollary 5.1 (`cor:asy Ln`)**: $\pi^{(n)}(0, 1) \mathbb{E}[L^{(n)}] \to C_0 (b_1
  (e^{b_1(\widetilde{\ell}_u - \widetilde{\ell}_d)} - 1)\mathbf{1}_{b_1 \neq 0} +
  \mathbf{1}_{b_1 = 0}) \int_0^\infty x \, \nu(dx)$.
- **Approximation `\eqn{Ln sqrtn app}`**: asymptotic equivalence
  $\mathbb{E}[L^{(n)}] / ((-b_2 / (1 - \rho_2^{(n)})) \int_0^\infty x \, \nu(dx)) \to 1$.
- **Joint intended-domain non-vacuity**: concrete inhabiting queueing systems for the Section 5
  numerical setup `\eqn{set}` ($b_1 = 1, b_2 = -1, \widetilde{\ell}_d = 3, \widetilde{\ell}_u = 10,
  \rho_{12}^{(n)} = 0.8 - 1/\sqrt{n}$) and for the critical $b_1 = 0$ regime, jointly satisfying
  `IsHeavyTraffic`, Theorem 3.1, Lemma 5.1, Corollary 5.1, and the approximation limit.

## Main declarations

- `Papers.arxiv_2601_02705.expectedQueueLength`: stationary expected queue length $\mathbb{E}[L]$.
- `Papers.arxiv_2601_02705.integral_id_limitNu_pos`: strict positivity
  $0 < \int_0^\infty x \, \nu(dx)$.
- `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_integral_id_scaledQueueLengthMeasure`,
  `IsHeavyTraffic.tendsto_expectedQueueLength_div_sqrt`: Lemma 5.1 (`lem:mean dif`).
- `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_iSup_setIntegral_Ici_scaledQueueLengthMeasure`:
  uniform integrability tail bound from the proof of Lemma 5.1.
- `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_piZero_mul_expectedQueueLength`:
  Corollary 5.1 (`cor:asy Ln`).
- `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_expectedQueueLength_div_approx`:
  asymptotic ratio limit justifying `\eqn{Ln sqrtn app}`.
- `Papers.arxiv_2601_02705.section5Example_joint_main_theorems`,
  `Papers.arxiv_2601_02705.criticalExample_joint_main_theorems`: joint non-vacuity witnesses.

## Source correspondence

* `main_all_2026_1_6_arxiv.tex` (`arXiv:2601.02705v1`):
  - Section 5 (`lem:mean dif`, `cor:asy Ln`, `\eqn{Ln sqrtn app}`, `\eqn{set}`, lines 695–814).

## Formalization notes

In the proof of Lemma 5.1 (lines 718–727 of `arXiv:2601.02705v1`), the closed-form display for
$\pi^{(n)}(\ell, 2)$ and the tail sum calculation inherit the exponent shift from Remark 2.1
(disproved in `Errata.lean`). The Lean proof of Lemma 5.1 here avoids those displayed intermediate
lines by applying Curtiss's MGF-to-mean theorem
(`ProbabilityTheory.tendsto_integral_id_of_tendsto_mgf`) directly, and independently proves the
uniform integrability tail bound via the convergent exponential moment $\varphi^{(n)}(c)$ for
$0 < c < -b_2$.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2601_02705

/-! ### 1. Expected queue length and positivity of the limiting mean -/

/-- Stationary expected queue length $\mathbb{E}[L] = \int x.\mathrm{level} \, d\pi$. -/
def expectedQueueLength (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) : ℝ :=
  ∫ x : QueueState ℓd ℓu, (x.level : ℝ) ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2)

lemma expectedQueueLength_def (ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    expectedQueueLength ℓd ℓu lam1 lam2 mu1 mu2 =
      ∫ x : QueueState ℓd ℓu, (x.level : ℝ) ∂(stationaryMeasure ℓd ℓu lam1 lam2 mu1 mu2) := rfl

lemma expectedQueueLength_div_sqrt_eq (n ℓd ℓu : ℕ) (lam1 lam2 mu1 mu2 : ℝ) :
    expectedQueueLength ℓd ℓu lam1 lam2 mu1 mu2 / Real.sqrt n =
      ∫ y : ℝ, y ∂(scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2) :=
  (integral_id_scaledQueueLengthMeasure n ℓd ℓu lam1 lam2 mu1 mu2).symm

private lemma integral_f22_pos_aux {ld lu b1 b2 r12 : ℝ} (hld : 0 < ld) (hlu : ld < lu)
    (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < ∫ x, f22 ld lu b1 b2 r12 x := by
  rw [integral_f22 hb2]
  have hC0 := limitC0_pos hld hlu hb2 hr12 (b1 := b1)
  have hpre : 0 < -(limitC0 ld lu b1 b2 r12 * r12 / b2) :=
    neg_pos.mpr (div_neg_of_pos_of_neg (mul_pos hC0 hr12) hb2)
  have hmid : 0 < (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * lu) else (lu - ld)⁻¹) := by
    by_cases hb1 : b1 = 0
    · rw [ite_eq_right (not_not.mpr hb1)]; exact inv_pos.mpr (sub_pos.mpr hlu)
    · rw [ite_eq_left hb1]; exact mul_pos (sq_pos_of_ne_zero hb1) (Real.exp_pos _)
  have htail : 0 < (Real.exp (b2 * (lu - ld)) - 1) / b2 :=
    div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos hb2 (sub_pos.mpr hlu)))) hb2
  exact mul_pos (mul_pos hpre hmid) htail

/-- Strict positivity $0 < \int_0^\infty x \, \nu(dx)$ under the standing limiting parameters. -/
theorem integral_id_limitNu_pos {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < ∫ x : ℝ, x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) := by
  rw [integral_id_limitNu_eq_integral_mul]
  have hlu_pos : 0 < lu := hld.trans hlu
  have hle1 : ∀ x : ℝ, lu * f22 ld lu b1 b2 r12 x ≤ x * f22 ld lu b1 b2 r12 x := by
    intro x
    by_cases hx : x ∈ Set.Ioi lu
    · exact mul_le_mul_of_nonneg_right (Set.mem_Ioi.mp hx).le
        (f22_nonneg hld hlu hb2 hr12 x)
    · simp [f22_of_notMem hx]
  have hle2 : ∀ x : ℝ, x * f22 ld lu b1 b2 r12 x ≤ x * limitDensity ld lu b1 b2 r12 x := by
    intro x
    by_cases hx : x ∈ Set.Ioi lu
    · have hxpos : 0 < x := hlu_pos.trans (Set.mem_Ioi.mp hx)
      refine mul_le_mul_of_nonneg_left ?_ hxpos.le
      rw [limitDensity_def]
      linarith [f11_nonneg (b1 := b1) hld hlu hb2 hr12 x,
        f21_nonneg (b1 := b1) hld hlu hb2 hr12 x, f12_nonneg (b1 := b1) hld hlu hb2 hr12 x]
    · rw [f22_of_notMem hx, mul_zero]
      rcases le_or_gt 0 x with hnn | hneg
      · exact mul_nonneg hnn (limitDensity_nonneg hld hlu hb2 hr12 x)
      · rw [limitDensity_eq_zero_of_lt_zero hld hlu hneg, mul_zero]
  have hint_lu : 0 < ∫ x, lu * f22 ld lu b1 b2 r12 x := by
    rw [integral_const_mul]
    exact mul_pos hlu_pos (integral_f22_pos_aux hld hlu hb2 hr12)
  have hint_le1 : ∫ x, lu * f22 ld lu b1 b2 r12 x ≤ ∫ x, x * f22 ld lu b1 b2 r12 x :=
    integral_mono ((integrable_f22 hb2).const_mul lu) (integrable_mul_f22 hlu_pos.le hb2) hle1
  have hint_le2 : ∫ x, x * f22 ld lu b1 b2 r12 x ≤ ∫ x, x * limitDensity ld lu b1 b2 r12 x :=
    integral_mono (integrable_mul_f22 hlu_pos.le hb2) (integrable_mul_limitDensity hld hlu hb2) hle2
  linarith

/-- Strict positivity of the half-line limiting mean $\int_0^\infty x \, \nu(dx)$. -/
theorem setIntegral_Ioi_id_limitNu_pos {ld lu b1 b2 r12 : ℝ}
    (hld : 0 < ld) (hlu : ld < lu) (hb2 : b2 < 0) (hr12 : 0 < r12) :
    0 < ∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu ld lu b1 b2 r12 hld hlu hb2 hr12 : Measure ℝ) := by
  rw [← integral_id_limitNu_eq_setIntegral_Ioi]
  exact integral_id_limitNu_pos hld hlu hb2 hr12

/-! ### 2. Lemma 5.1 (`lem:mean dif`) and uniform integrability tail bound -/

section MeanConvergence

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

/-- Convergence of the scaled first moment $\int_{\mathbb{R}} x \, \nu^{(n)}(dx) \to
\int_{\mathbb{R}} x \, \nu(dx)$ under heavy-traffic scaling. -/
theorem IsHeavyTraffic.tendsto_integral_id_scaledQueueLengthMeasure_full
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, y ∂(scaledQueueLengthMeasure n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n)))
      atTop (𝓝 (∫ x : ℝ, x ∂(limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
        h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ))) := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun n ↦
    scaledQueueLengthProbMeasure (n + 1) (ℓd (n + 1)) (ℓu (n + 1))
      (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1))
      (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n)))
  let ν : ProbabilityMeasure ℝ := limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
    h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos
  have hshift : Tendsto (fun n : ℕ ↦ ∫ y : ℝ, y ∂(μ n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ∂(ν : Measure ℝ))) := by
    refine tendsto_integral_id_of_tendsto_mgf (δ := mgfIntervalRadius b1 b2)
      (mgfIntervalRadius_pos h.b2_neg)
      (fun t ht ↦ integrable_exp_mul_limitNu (b1 := b1) h.ldTil_pos h.ldTil_lt_luTil h.b2_neg
        h.rho12Til_pos (mem_Ioo_mgfIntervalRadius ht).1)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · obtain ⟨N, hN⟩ := eventually_atTop.mp
        (h.eventually_integrable_exp_scaledQueueLengthMeasure (mem_Ioo_mgfIntervalRadius ht).1)
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩
    · have hmem := mem_Ioo_mgfIntervalRadius ht
      have hmgf := (tendsto_add_atTop_iff_nat 1).mpr (h.tendsto_varphiTotal hmem.1 hmem.2)
      dsimp only [ν]
      rw [mgf_id_limitNu_eq_integral (b1 := b1) h.ldTil_pos h.ldTil_lt_luTil h.b2_neg
        h.rho12Til_pos]
      change Tendsto _ atTop
        (𝓝 (∫ x, Real.exp (t * x) * limitDensity ldTil luTil b1 b2 (rho12 lam1Til mu2Til) x))
        at hmgf
      simpa only [μ, coe_scaledQueueLengthProbMeasure, varphiTotal_def] using hmgf
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Half-line form of scaled first-moment convergence:
$\int_{\mathbb{R}} y \, \nu^{(n)}(dy) \to \int_0^\infty x \, \nu(dx)$. -/
theorem IsHeavyTraffic.tendsto_integral_id_scaledQueueLengthMeasure
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ ∫ y : ℝ, y ∂(scaledQueueLengthMeasure n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n)))
      atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
        h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ))) := by
  rw [← integral_id_limitNu_eq_setIntegral_Ioi]
  exact h.tendsto_integral_id_scaledQueueLengthMeasure_full

/-- Convergence of the scaled expected queue length
$\mathbb{E}[L^{(n)} / \sqrt{n}] \to \int_0^\infty x \, \nu(dx)$ under heavy-traffic scaling. -/
theorem IsHeavyTraffic.tendsto_expectedQueueLength_div_sqrt
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ expectedQueueLength (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n) / Real.sqrt n)
      atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
        h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ))) :=
  h.tendsto_integral_id_scaledQueueLengthMeasure.congr fun n ↦
    (expectedQueueLength_div_sqrt_eq n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)).symm

private lemma setIntegral_Ici_scaledQueueLengthMeasure_nonneg
    (_h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {n : ℕ} (_hn : 1 ≤ n) (α : ℝ) :
    0 ≤ ∫ x in Set.Ici α, x ∂(scaledQueueLengthMeasure n (ℓd n) (ℓu n)
      (lam1 n) (lam2 n) (mu1 n) (mu2 n)) := by
  let μ := scaledQueueLengthMeasure n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)
  have hae : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [hsub]
    exact scaledQueueLengthMeasure_Iio_zero n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)
  exact integral_nonneg_of_ae (ae_restrict_of_ae hae)

private lemma tendsto_setIntegral_Ici_zero_single
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun α : ℝ ↦ ∫ x in Set.Ici α, x ∂(scaledQueueLengthMeasure n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n))) atTop (𝓝 0) := by
  let μ := scaledQueueLengthMeasure n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)
  have hint : Integrable (fun x : ℝ ↦ x) μ :=
    integrable_id_scaledQueueLengthMeasure n (h.ld_pos hn) (h.ld_lt_lu hn)
      (h.lam1_pos hn) (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn)
  have hdom : Tendsto (fun α : ℝ ↦ ∫ x, (Set.Ici α).indicator (fun y : ℝ ↦ y) x ∂μ)
      atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ ‖x‖)
      (Eventually.of_forall fun α ↦ aestronglyMeasurable_id.indicator measurableSet_Ici)
      (Eventually.of_forall fun α ↦ Eventually.of_forall fun x ↦
        norm_indicator_le_norm_self (fun y : ℝ ↦ y) x)
      hint.norm (Eventually.of_forall fun x ↦ ?_)
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop x).mono fun α hα ↦ ?_)
    dsimp only
    rw [Set.indicator_of_notMem (Set.mem_Ici.not.mpr (not_le_of_gt hα))]
  simp only [integral_zero] at hdom
  exact hdom.congr fun α ↦ integral_indicator measurableSet_Ici

/-- Uniform integrability tail bound for the scaled queue-length sequence:
$\lim_{\alpha \to \infty} \sup_{n \ge 1} \mathbb{E}\!\left[\frac{L^{(n)}}{\sqrt{n}}
\mathbf{1}_{\{L^{(n)}/\sqrt{n} \ge \alpha\}}\right] = 0$. -/
theorem IsHeavyTraffic.tendsto_iSup_setIntegral_Ici_scaledQueueLengthMeasure
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun α : ℝ ↦ ⨆ n : ℕ, ∫ x in Set.Ici α, x ∂(scaledQueueLengthMeasure (n + 1)
        (ℓd (n + 1)) (ℓu (n + 1)) (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1))))
      atTop (𝓝 0) := by
  let μ : ℕ → Measure ℝ := fun n ↦
    scaledQueueLengthMeasure (n + 1) (ℓd (n + 1)) (ℓu (n + 1))
      (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1))
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ∀ n : ℕ,
      ∫ x in Set.Ici α, x ∂(μ n) ≤ ε := by
    intro ε hε
    let c : ℝ := mgfIntervalRadius b1 b2 / 2
    have hrad : 0 < mgfIntervalRadius b1 b2 := mgfIntervalRadius_pos h.b2_neg
    have hc_pos : 0 < c := half_pos hrad
    have hc_mem : c ∈ Set.Ioo (-mgfIntervalRadius b1 b2) (mgfIntervalRadius b1 b2) :=
      ⟨by linarith, half_lt_self hrad⟩
    have hc_b2 : c < -b2 := (mem_Ioo_mgfIntervalRadius hc_mem).1
    have hmgf := h.tendsto_varphiTotal hc_b2 (mem_Ioo_mgfIntervalRadius hc_mem).2
    let L : ℝ := limitTotalPhi ldTil luTil b1 b2 (rho12 lam1Til mu2Til) c
    have hmgf_le : ∀ᶠ n in atTop,
        Integrable (fun x : ℝ ↦ Real.exp (c * x)) (μ n) ∧
          ∫ x : ℝ, Real.exp (c * x) ∂(μ n) ≤ L + 1 := by
      have hev_int := h.eventually_integrable_exp_scaledQueueLengthMeasure hc_b2
      have hev_le := hmgf.eventually (ge_mem_nhds (lt_add_one L))
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hev_int.and hev_le)
      refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
      simpa only [μ, varphiTotal_def, mgf, id_eq] using hN₁ (n + 1) (by omega)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hmgf_le
    let K : ℝ := (2 / c) * (|L| + 1)
    have hK_pos : 0 < K := by positivity
    have htail_lim : Tendsto (fun α : ℝ ↦ K * Real.exp (-(c / 2) * α)) atTop (𝓝 0) := by
      have harg : Tendsto (fun α : ℝ ↦ -(c / 2) * α) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul K
    obtain ⟨α_tail, hα_tail⟩ := eventually_atTop.mp (htail_lim.eventually (ge_mem_nhds hε))
    have hfin : ∀ k : ℕ, ∃ αk : ℝ, ∀ α : ℝ, αk ≤ α →
        ∫ x in Set.Ici α, x ∂(μ k) ≤ ε := fun k ↦
      eventually_atTop.mp ((tendsto_setIntegral_Ici_zero_single h
        (Nat.succ_le_succ (Nat.zero_le k))).eventually (ge_mem_nhds hε))
    choose α_k hα_k using hfin
    let α_fin : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ α_k
    refine ⟨max α_fin α_tail, fun α hα n ↦ ?_⟩
    by_cases hn : n < N
    · exact hα_k n α (le_trans (Finset.le_sup' α_k
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))) (le_trans (le_max_left _ _) hα))
    · have hnN : N ≤ n := Nat.le_of_not_lt hn
      have hint_exp := (hN n hnN).1
      have h_int_exp_le : ∫ x : ℝ, Real.exp (c * x) ∂(μ n) ≤ |L| + 1 :=
        (hN n hnN).2.trans (by linarith [le_abs_self L])
      have hint_id : Integrable (fun x : ℝ ↦ x) (μ n) :=
        integrable_id_scaledQueueLengthMeasure (n + 1)
          (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
          (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n)))
      let M_α : ℝ := (2 / c) * Real.exp (-(c / 2) * α)
      have hM_nn : 0 ≤ M_α := by positivity
      have hpt : ∀ x ∈ Set.Ici α, x ≤ M_α * Real.exp (c * x) := by
        intro x hx
        have hax : α ≤ x := Set.mem_Ici.mp hx
        have h1 : (c / 2) * x + 1 ≤ Real.exp ((c / 2) * x) := Real.add_one_le_exp _
        have h2 : x ≤ (2 / c) * Real.exp ((c / 2) * x) := by
          have : (c / 2) * x ≤ Real.exp ((c / 2) * x) := by linarith
          calc x = (2 / c) * ((c / 2) * x) := by field_simp [hc_pos.ne']
            _ ≤ (2 / c) * Real.exp ((c / 2) * x) :=
                mul_le_mul_of_nonneg_left this (by positivity)
        have h3 : (1 : ℝ) ≤ Real.exp (-(c / 2) * α) * Real.exp ((c / 2) * x) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        calc x = x * 1 := (mul_one x).symm
          _ ≤ ((2 / c) * Real.exp ((c / 2) * x)) *
              (Real.exp (-(c / 2) * α) * Real.exp ((c / 2) * x)) :=
              mul_le_mul h2 h3 zero_le_one (by positivity)
          _ = M_α * (Real.exp ((c / 2) * x) * Real.exp ((c / 2) * x)) := by
              dsimp only [M_α]; ring
          _ = M_α * Real.exp (c * x) := by
              rw [← Real.exp_add]; congr 2; ring
      have hmono : ∫ x in Set.Ici α, x ∂(μ n) ≤ ∫ x in Set.Ici α, M_α * Real.exp (c * x) ∂(μ n) :=
        setIntegral_mono_on hint_id.integrableOn (hint_exp.const_mul M_α).integrableOn
          measurableSet_Ici hpt
      have hset : ∫ x in Set.Ici α, M_α * Real.exp (c * x) ∂(μ n) ≤
          M_α * (|L| + 1) := by
        rw [integral_const_mul]
        have hle_tot : ∫ x in Set.Ici α, Real.exp (c * x) ∂(μ n) ≤
            ∫ x, Real.exp (c * x) ∂(μ n) :=
          setIntegral_le_integral hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        exact mul_le_mul_of_nonneg_left (hle_tot.trans h_int_exp_le) hM_nn
      have hKM : M_α * (|L| + 1) = K * Real.exp (-(c / 2) * α) := by
        dsimp only [M_α, K]; ring
      exact (hmono.trans hset).trans (by
        rw [hKM]; exact hα_tail α (le_trans (le_max_right _ _) hα))
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨α₀, hα₀⟩ := hbound (ε / 2) (half_pos hε)
  refine ⟨α₀, fun α hα ↦ ?_⟩
  have hnonneg : 0 ≤ ⨆ n : ℕ, ∫ x in Set.Ici α, x ∂(μ n) := by
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ ∫ x in Set.Ici α, x ∂(μ n)) :=
      ⟨ε / 2, fun _ ⟨n, hn⟩ ↦ hn ▸ hα₀ α hα n⟩
    exact (setIntegral_Ici_scaledQueueLengthMeasure_nonneg h
      (Nat.succ_le_succ (Nat.zero_le 0)) α).trans (le_ciSup hbdd 0)
  have hsup_le : ⨆ n : ℕ, ∫ x in Set.Ici α, x ∂(μ n) ≤ ε / 2 :=
    ciSup_le fun n ↦ hα₀ α hα n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-! ### 3. Corollary 5.1 (`cor:asy Ln`) and practical approximation `\eqn{Ln sqrtn app}` -/

/-- Asymptotic limit of the product of idle probability and expected queue length:
$\lim_{n \to \infty} \pi^{(n)}(0, 1) \mathbb{E}[L^{(n)}] = C_0 (b_1
(e^{b_1(\widetilde{\ell}_u - \widetilde{\ell}_d)} - 1)\mathbf{1}_{b_1 \neq 0} +
\mathbf{1}_{b_1 = 0}) \int_0^\infty x \, \nu(dx)$. -/
theorem IsHeavyTraffic.tendsto_piZero_mul_expectedQueueLength
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) *
        expectedQueueLength (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n))
      atTop (𝓝 (limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
        (if b1 ≠ 0 then b1 * (Real.exp (b1 * (luTil - ldTil)) - 1) else 1) *
        ∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
          h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ))) := by
  have hprod := h.tendsto_sqrt_mul_piZero.mul h.tendsto_expectedQueueLength_div_sqrt
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  field_simp [hsq]

/-- Asymptotic ratio convergence of the expected queue length relative to its traffic-intensity
approximation:
$\mathbb{E}[L^{(n)}] / ((-b_2 / (1 - \rho_2^{(n)})) \int_0^\infty x \, \nu(dx)) \to 1$. -/
theorem IsHeavyTraffic.tendsto_expectedQueueLength_div_approx
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦
        expectedQueueLength (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) /
          ((-b2 / (1 - rho2 (lam2 n) (mu2 n))) *
            ∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
              h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ)))
      atTop (𝓝 1) := by
  let μ_int : ℝ := ∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
    h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ)
  have hμ_pos : 0 < μ_int :=
    setIntegral_Ioi_id_limitNu_pos h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos
  have hden : Tendsto (fun n : ℕ ↦
      (-b2 / (Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n)))) * μ_int)
      atTop (𝓝 ((-b2 / (-b2)) * μ_int)) :=
    ((tendsto_const_nhds.div h.tendsto_sqrt_mul_one_sub_rho2
      (neg_ne_zero.mpr h.b2_neg.ne)).mul_const μ_int).congr fun _ ↦ rfl
  have hdiv := (h.tendsto_expectedQueueLength_div_sqrt.div hden (by
    rw [div_self (neg_ne_zero.mpr h.b2_neg.ne), one_mul]
    exact hμ_pos.ne')).congr fun _ ↦ rfl
  rw [div_self (neg_ne_zero.mpr h.b2_neg.ne), one_mul, div_self hμ_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hsq : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hr2 : 1 - rho2 (lam2 n) (mu2 n) ≠ 0 := (sub_pos.mpr (h.rho2_lt_one hn)).ne'
  have hb2 : (-b2 : ℝ) ≠ 0 := neg_ne_zero.mpr h.b2_neg.ne
  dsimp only [Pi.div_apply, μ_int]
  field_simp [hsq, hr2, hb2, hμ_pos.ne']

end MeanConvergence

/-! ### 4. Joint intended-domain non-vacuity witnesses (`\eqn{set}` and critical $b_1 = 0$) -/

section JointNonVacuity

/-- Lower threshold sequence $\ell_d^{(n)} = \lfloor 3\sqrt{n} \rfloor + 1$ for the
$b_1 = 1, b_2 = -1$ numerical regime. -/
def section5Ld (n : ℕ) : ℕ := Nat.floor (3 * Real.sqrt n) + 1

/-- Upper threshold sequence $\ell_u^{(n)} = \lfloor 10\sqrt{n} \rfloor + 2$ for the
$b_1 = 1, b_2 = -1$ numerical regime. -/
def section5Lu (n : ℕ) : ℕ := Nat.floor (10 * Real.sqrt n) + 2

/-- Arrival rate $\lambda_1^{(n)}$ realizing $\rho_{12}^{(n)} = 0.8 - 1/\sqrt{n}$ for $n \ge 2$
(guarded at $n < 2$ to stay positive). -/
def section5Lam1 (n : ℕ) : ℝ := if 2 ≤ n then 4 / 5 - 1 / Real.sqrt n else 4 / 5

/-- Service rate $\mu_1^{(n)}$ realizing $\rho_1^{(n)} = 1 + 1/\sqrt{n}$ ($b_1 = 1$). -/
def section5Mu1 (n : ℕ) : ℝ := section5Lam1 n / (1 + 1 / Real.sqrt n)

/-- Arrival rate $\lambda_2^{(n)}$ realizing $\rho_2^{(n)} = 1 - 1/\sqrt{n}$ for $n \ge 2$
($b_2 = -1$, guarded at $n < 2$ to stay positive). -/
def section5Lam2 (n : ℕ) : ℝ := if 2 ≤ n then 1 - 1 / Real.sqrt n else 1 / 2

/-- Service rate $\mu_2^{(n)} = 1$ for the $b_1 = 1, b_2 = -1$ numerical regime. -/
def section5Mu2 (_ : ℕ) : ℝ := 1

private lemma one_div_sqrt_lt_four_fifths {n : ℕ} (hn : 2 ≤ n) :
    1 / Real.sqrt n < 4 / 5 := by
  have hsq_gt : (5 / 4 : ℝ) < Real.sqrt n := by
    rw [Real.lt_sqrt (by norm_num)]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsq_pos : (0 : ℝ) < Real.sqrt n := by linarith
  rw [div_lt_div_iff₀ hsq_pos (by norm_num)]
  linarith

private lemma one_div_sqrt_lt_one {n : ℕ} (hn : 2 ≤ n) :
    1 / Real.sqrt n < 1 :=
  (one_div_sqrt_lt_four_fifths hn).trans (by norm_num)

/-- The concrete parameter family ($b_1 = 1, b_2 = -1, \widetilde{\ell}_d = 3,
\widetilde{\ell}_u = 10, \rho_{12}^{(n)} = 0.8 - 1/\sqrt{n}$ for $n \ge 2$) inhabits
`IsHeavyTraffic`. -/
theorem section5Example_isHeavyTraffic :
    IsHeavyTraffic section5Ld section5Lu section5Lam1 section5Lam2 section5Mu1 section5Mu2
      (4 / 5) 1 (4 / 5) 1 3 10 1 (-1) := by
  rw [isHeavyTraffic_iff_tendsto]
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_sqrt : Tendsto (fun n : ℕ ↦ 1 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_atTop
  have hev_sq_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < Real.sqrt n :=
    (eventually_ge_atTop 1).mono fun _ hn ↦ Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hev_sq_ne : ∀ᶠ n : ℕ in atTop, Real.sqrt n ≠ 0 := hev_sq_pos.mono fun _ h ↦ h.ne'
  have hld_tend : Tendsto (fun n : ℕ ↦ (section5Ld n : ℝ) / Real.sqrt n) atTop (𝓝 3) := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        (3 : ℝ) ≤ (section5Ld n : ℝ) / Real.sqrt n ∧
          (section5Ld n : ℝ) / Real.sqrt n ≤ 3 + 1 / Real.sqrt n := by
      filter_upwards [hev_sq_pos] with n hsq
      have hfl1 := Nat.lt_floor_add_one (3 * Real.sqrt n)
      have hfl2 := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hsq.le)
      have hcast : (section5Ld n : ℝ) = (Nat.floor (3 * Real.sqrt n) : ℝ) + 1 := by
        simp [section5Ld]
      rw [hcast]
      exact ⟨(le_div_iff₀ hsq).mpr hfl1.le, (div_le_iff₀ hsq).mpr (by
        rw [add_mul, one_div_mul_cancel hsq.ne']; linarith)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hinv_sqrt)
      (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
  have hlu_tend : Tendsto (fun n : ℕ ↦ (section5Lu n : ℝ) / Real.sqrt n) atTop (𝓝 10) := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        (10 : ℝ) ≤ (section5Lu n : ℝ) / Real.sqrt n ∧
          (section5Lu n : ℝ) / Real.sqrt n ≤ 10 + 2 / Real.sqrt n := by
      filter_upwards [hev_sq_pos] with n hsq
      have hfl1 := Nat.lt_floor_add_one (10 * Real.sqrt n)
      have hfl2 := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) hsq.le)
      have hcast : (section5Lu n : ℝ) = (Nat.floor (10 * Real.sqrt n) : ℝ) + 2 := by
        simp [section5Lu]
      rw [hcast]
      refine ⟨(le_div_iff₀ hsq).mpr (by linarith), (div_le_iff₀ hsq).mpr ?_⟩
      have hmul : (2 / Real.sqrt n) * Real.sqrt n = 2 := by field_simp [hsq.ne']
      linarith
    have h2div : Tendsto (fun n : ℕ ↦ 2 / Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add h2div)
      (h1.mono fun _ h ↦ h.1) (h1.mono fun _ h ↦ h.2)
  have hlam1_tend : Tendsto section5Lam1 atTop (𝓝 (4 / 5)) := by
    have hraw : Tendsto (fun n : ℕ ↦ 4 / 5 - 1 / Real.sqrt n) atTop (𝓝 (4 / 5)) := by
      simpa using tendsto_const_nhds.sub hinv_sqrt
    exact hraw.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by simp [section5Lam1, hn])
  have hlam2_tend : Tendsto section5Lam2 atTop (𝓝 1) := by
    have hraw : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.sqrt n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv_sqrt
    exact hraw.congr' ((eventually_ge_atTop 2).mono fun n hn ↦ by simp [section5Lam2, hn])
  have hmu1_tend : Tendsto section5Mu1 atTop (𝓝 (4 / 5)) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 + 1 / Real.sqrt n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv_sqrt
    have hraw : Tendsto (fun n : ℕ ↦ section5Lam1 n / (1 + 1 / Real.sqrt n))
        atTop (𝓝 (4 / 5 / 1)) := (hlam1_tend.div hden one_ne_zero).congr fun _ ↦ rfl
    rw [div_one] at hraw
    exact hraw
  refine ⟨?_, ?_, by norm_num, ⟨hlam1_tend, hlam2_tend, hmu1_tend, tendsto_const_nhds⟩,
    by norm_num, hld_tend, hlu_tend, by norm_num, ?_, ?_⟩
  · intro n hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hmono : Nat.floor (3 * Real.sqrt n) ≤ Nat.floor (10 * Real.sqrt n) :=
      Nat.floor_mono (by linarith)
    have hlam1_pos : 0 < section5Lam1 n := by
      dsimp only [section5Lam1]
      split_ifs with hn2
      · linarith [one_div_sqrt_lt_four_fifths hn2]
      · norm_num
    have hlam2_pos : 0 < section5Lam2 n := by
      dsimp only [section5Lam2]
      split_ifs with hn2
      · linarith [one_div_sqrt_lt_one hn2]
      · norm_num
    have hmu1_pos : 0 < section5Mu1 n := by
      dsimp only [section5Mu1]
      exact div_pos hlam1_pos (by positivity)
    exact ⟨Nat.succ_pos _, by dsimp only [section5Ld, section5Lu]; omega,
      hlam1_pos, hlam2_pos, hmu1_pos, one_pos⟩
  · intro n hn
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [rho2_apply]
    dsimp only [section5Lam2, section5Mu2]
    rw [div_one]
    split_ifs with hn2
    · linarith [div_pos one_pos hsq]
    · norm_num
  · have hneg1 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 (-1)) := tendsto_const_nhds
    refine hneg1.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hev_sq_ne] with n hn hsq
    have hlam1_pos : 0 < section5Lam1 n := by
      simp only [section5Lam1, hn, ↓reduceIte]; linarith [one_div_sqrt_lt_four_fifths hn]
    have hden_ne : (1 : ℝ) + 1 / Real.sqrt n ≠ 0 := by positivity
    rw [rho1_apply, section5Mu1, div_div_eq_mul_div, mul_div_cancel_left₀ _ hlam1_pos.ne']
    field_simp [hsq]
    ring
  · have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (-(-1 : ℝ))) := by
      simp
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hev_sq_ne] with n hn hsq
    rw [rho2_apply]
    simp only [section5Lam2, section5Mu2, hn, ↓reduceIte, div_one]
    field_simp [hsq]
    ring

/-- Joint non-vacuity witness for the $b_1 = 1 \neq 0, b_2 = -1$ parameter family: simultaneously
establishes `IsHeavyTraffic`, exact $\rho_{12}^{(n)} = 0.8 - 1/\sqrt{n}$ for $n \ge 2$,
weak convergence in `ProbabilityMeasure ℝ` and `TendstoInDistribution`, the uniform integrability
tail bound, scaled expected queue-length convergence, idle-probability mean scaling, and the
traffic-intensity mean approximation ratio limit. -/
theorem section5Example_joint_main_theorems :
    IsHeavyTraffic section5Ld section5Lu section5Lam1 section5Lam2 section5Mu1 section5Mu2
      (4 / 5) 1 (4 / 5) 1 3 10 1 (-1) ∧
    (∀ n, 2 ≤ n → rho12 (section5Lam1 n) (section5Mu2 n) = 4 / 5 - 1 / Real.sqrt n) ∧
    Tendsto (fun n : ℕ ↦
        scaledQueueLengthProbMeasure (n + 1) (section5Ld (n + 1)) (section5Lu (n + 1))
          (section5Lam1 (n + 1)) (section5Lam2 (n + 1))
          (section5Mu1 (n + 1)) (section5Mu2 (n + 1))
          (section5Example_isHeavyTraffic.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (section5Example_isHeavyTraffic.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
          (section5Example_isHeavyTraffic.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (section5Example_isHeavyTraffic.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (section5Example_isHeavyTraffic.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (section5Example_isHeavyTraffic.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (section5Example_isHeavyTraffic.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n))))
      atTop (𝓝 (limitNu 3 10 1 (-1) (rho12 (4 / 5) 1)
        section5Example_isHeavyTraffic.ldTil_pos
        section5Example_isHeavyTraffic.ldTil_lt_luTil
        section5Example_isHeavyTraffic.b2_neg
        section5Example_isHeavyTraffic.rho12Til_pos)) ∧
    TendstoInDistribution
      (fun n : ℕ ↦ scaledQueueLengthRV (n + 1) (ℓd := section5Ld (n + 1))
        (ℓu := section5Lu (n + 1)))
      atTop (id : ℝ → ℝ)
      (fun n : ℕ ↦ (stationaryProbMeasure (section5Ld (n + 1)) (section5Lu (n + 1))
        (section5Lam1 (n + 1)) (section5Lam2 (n + 1))
        (section5Mu1 (n + 1)) (section5Mu2 (n + 1))
        (section5Example_isHeavyTraffic.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (section5Example_isHeavyTraffic.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
        (section5Example_isHeavyTraffic.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (section5Example_isHeavyTraffic.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (section5Example_isHeavyTraffic.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (section5Example_isHeavyTraffic.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (section5Example_isHeavyTraffic.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n))) :
        Measure (QueueState (section5Ld (n + 1)) (section5Lu (n + 1)))))
      (limitNu 3 10 1 (-1) (rho12 (4 / 5) 1)
        section5Example_isHeavyTraffic.ldTil_pos
        section5Example_isHeavyTraffic.ldTil_lt_luTil
        section5Example_isHeavyTraffic.b2_neg
        section5Example_isHeavyTraffic.rho12Til_pos : Measure ℝ) ∧
    Tendsto (fun α : ℝ ↦ ⨆ n : ℕ, ∫ x in Set.Ici α, x ∂(scaledQueueLengthMeasure (n + 1)
        (section5Ld (n + 1)) (section5Lu (n + 1)) (section5Lam1 (n + 1))
        (section5Lam2 (n + 1)) (section5Mu1 (n + 1)) (section5Mu2 (n + 1))))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ expectedQueueLength (section5Ld n) (section5Lu n)
        (section5Lam1 n) (section5Lam2 n) (section5Mu1 n) (section5Mu2 n) / Real.sqrt n)
      atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu 3 10 1 (-1) (rho12 (4 / 5) 1)
        section5Example_isHeavyTraffic.ldTil_pos
        section5Example_isHeavyTraffic.ldTil_lt_luTil
        section5Example_isHeavyTraffic.b2_neg
        section5Example_isHeavyTraffic.rho12Til_pos : Measure ℝ))) ∧
    Tendsto (fun n : ℕ ↦
        piZero (section5Ld n) (section5Lu n)
          (section5Lam1 n) (section5Lam2 n) (section5Mu1 n) (section5Mu2 n) *
        expectedQueueLength (section5Ld n) (section5Lu n)
          (section5Lam1 n) (section5Lam2 n) (section5Mu1 n) (section5Mu2 n))
      atTop (𝓝 (limitC0 3 10 1 (-1) (rho12 (4 / 5) 1) *
        (1 * (Real.exp (1 * (10 - 3)) - 1)) *
        ∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu 3 10 1 (-1) (rho12 (4 / 5) 1)
          section5Example_isHeavyTraffic.ldTil_pos
          section5Example_isHeavyTraffic.ldTil_lt_luTil
          section5Example_isHeavyTraffic.b2_neg
          section5Example_isHeavyTraffic.rho12Til_pos : Measure ℝ))) ∧
    Tendsto (fun n : ℕ ↦
        expectedQueueLength (section5Ld n) (section5Lu n)
          (section5Lam1 n) (section5Lam2 n) (section5Mu1 n) (section5Mu2 n) /
          ((-(-1 : ℝ) / (1 - rho2 (section5Lam2 n) (section5Mu2 n))) *
            ∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu 3 10 1 (-1) (rho12 (4 / 5) 1)
              section5Example_isHeavyTraffic.ldTil_pos
              section5Example_isHeavyTraffic.ldTil_lt_luTil
              section5Example_isHeavyTraffic.b2_neg
              section5Example_isHeavyTraffic.rho12Til_pos : Measure ℝ)))
      atTop (𝓝 1) := by
  have h := section5Example_isHeavyTraffic
  refine ⟨h, fun n hn ↦ ?_, h.tendsto_scaledQueueLengthProbMeasure,
    h.tendstoInDistribution_scaledQueueLengthRV,
    h.tendsto_iSup_setIntegral_Ici_scaledQueueLengthMeasure,
    h.tendsto_expectedQueueLength_div_sqrt, ?_, h.tendsto_expectedQueueLength_div_approx⟩
  · simp [rho12_apply, section5Lam1, section5Mu2, hn]
  · simpa using h.tendsto_piZero_mul_expectedQueueLength

/-- Joint non-vacuity witness for the critical heavy-traffic regime ($b_1 = 0, b_2 = -1,
\widetilde{\ell}_d = 3, \widetilde{\ell}_u = 10$): confirms that scaled expected queue-length
convergence, idle-probability mean scaling, and the traffic-intensity approximation ratio limit
are jointly inhabited in the $b_1 = 0$ case. -/
theorem criticalExample_joint_main_theorems :
    ∃ (ℓd ℓu : ℕ → ℕ) (lam1 lam2 mu1 mu2 : ℕ → ℝ)
      (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 1 1 1 1 3 10 0 (-1)),
      Tendsto (fun n : ℕ ↦ expectedQueueLength (ℓd n) (ℓu n)
          (lam1 n) (lam2 n) (mu1 n) (mu2 n) / Real.sqrt n)
        atTop (𝓝 (∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu 3 10 0 (-1) (rho12 1 1)
          h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ))) ∧
      Tendsto (fun n : ℕ ↦ piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) *
          expectedQueueLength (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n))
        atTop (𝓝 (limitC0 3 10 0 (-1) (rho12 1 1) * 1 *
          ∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu 3 10 0 (-1) (rho12 1 1)
            h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ))) ∧
      Tendsto (fun n : ℕ ↦
          expectedQueueLength (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) /
            ((-(-1 : ℝ) / (1 - rho2 (lam2 n) (mu2 n))) *
              ∫ x in Set.Ioi (0 : ℝ), x ∂(limitNu 3 10 0 (-1) (rho12 1 1)
                h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ)))
        atTop (𝓝 1) := by
  obtain ⟨ℓd, ℓu, lam1, lam2, mu1, mu2, h⟩ :=
    exists_isHeavyTraffic (b1 := 0) (b2 := -1) (ldTil := 3) (luTil := 10)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ℓd, ℓu, lam1, lam2, mu1, mu2, h, h.tendsto_expectedQueueLength_div_sqrt, ?_,
    h.tendsto_expectedQueueLength_div_approx⟩
  simpa using h.tendsto_piZero_mul_expectedQueueLength

end JointNonVacuity

end Papers.arxiv_2601_02705

end
