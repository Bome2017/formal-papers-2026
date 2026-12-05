module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Jonker, Kexue Zhang, "Comment on
   "Event-Triggered Stabilization of Linear Time-Delay Systems via Halanay-Type Inequality"",
   arXiv:2608.30885, https://arxiv.org/abs/2608.30885. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Halanay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Corrected Proof and Gap Analysis for the Perturbed Halanay-Type Inequality

This module formalizes the mathematical content of Luke Jonker and Kexue Zhang, *Comment on
"Event-Triggered Stabilization of Linear Time-Delay Systems via Halanay-Type Inequality"*
(`arXiv:2608.30885`), under standard Lean axioms.

Given positive parameters $a, b, \alpha, \beta, r > 0$ satisfying $a > b + \alpha$ and a continuous
nonnegative trajectory $v : [-r, \infty) \to [0, \infty)$ whose upper right Dini derivative obeys
$$D^+ v(t) \le -a v(t) + b \sup_{-r \le s \le 0} v(t + s) + \alpha \|v_0\|_r e^{-\beta t}$$
for $t \ge 0$, where $\|v_0\|_r = \sup_{-r \le s \le 0} v(s)$, the trajectory satisfies the global
exponential convergence estimate
$$v(t) \le \|v_0\|_r e^{-\min\{\lambda, \beta\} t}, \qquad t \ge 0,$$
where $\lambda > 0$ is the unique solution of $a = b e^{\lambda r} + \lambda + \alpha$.

We formalize Jonker and Zhang's step-by-step barrier argument directly:
1. Perturbing $a$ to $a - \varepsilon > b + \alpha$ produces a strictly positive perturbed
   characteristic root $\lambda_\varepsilon > 0$ and sub-rate
   $\eta_\varepsilon = \min\{\lambda_\varepsilon, \beta\} > 0$, with inverse-continuity convergence
   $\lambda_\varepsilon \to \lambda$ and $\eta_\varepsilon \to \min\{\lambda, \beta\}$ as
   $\varepsilon \to 0$.
2. For any $\xi > 0$, the comparison barrier
   $w(t) = v(t) - (\|v_0\|_r + \xi) e^{-\eta_\varepsilon t}$ is strictly negative on $[-r, 0]$; if
   it ever became nonnegative at some $t_1 > 0$, its first contact time $t^* > 0$ would yield a
   non-strict delay-window bound on $[0, t^*]$ together with a continuity lower bound for the
   normalized quotient $q(t) = v(t) / ((\|v_0\|_r + \xi) e^{-\eta_\varepsilon t})$ on a left
   neighborhood $(t^* - \delta, t^*) \subseteq (0, \infty)$.
3. Retaining the exponentially decaying forcing term yields $D^+ w(t) \le 0$ throughout the open
   interval $(t^* - \delta, t^*)$, so Dini antitonicity forces $w(t^*) \le w(t^* - \delta) < 0$,
   contradicting $w(t^*) = 0$. Passing to the limit first as $\varepsilon \to 0^+$ and then as
   $\xi \to 0^+$ establishes the sharp decay bound.
4. We formalize both technical issues identified in the earlier proof of `[KZ2023]` — failure of
   pointwise strict inequality in the delay window at $s = 0$, and the explicit counterexample
   $w(t) = -|t|$ showing that $D^+ w(0) = -1 < 0$ does not imply local antitonicity around $0$ —
   together with concrete intended-domain witnesses confirming sharpness of the retained rate
   $\min\{\lambda, \beta\}$.

## Main declarations

* `Papers.arxiv_2608_30885.perturbedDecayRate`: perturbed decay rate
  $\eta_\varepsilon = \min\{\lambda_\varepsilon, \beta\}$, with
  `existsUnique_pos_perturbed_char_root`, `halanayCharFun_perturbed_rate`, `perturbedDecayRate_pos`,
  `continuous_halanayRate_first`, `tendsto_halanayRate_sub_nhds`, `tendsto_perturbedDecayRate_nhds`,
  and `tendsto_perturbedDecayRate_nhdsGT`.
* `Papers.arxiv_2608_30885.halanayBarrier`, `Papers.arxiv_2608_30885.barrierRatio`: comparison
  barrier $w(t)$ and normalized quotient $q(t)$, with `halanayBarrier_zero_le_neg`,
  `halanayBarrier_lt_zero_on_Icc`, `exists_first_contact_time`, `delayWindowSup_exp_barrier_eq`,
  `delayWindowSup_le_on_Icc_contact`, and `exists_left_interval_lower_bound`.
* `Papers.arxiv_2608_30885.antitoneOn_Icc_of_continuousOn_of_upperRightDini_nonpos_Ioo`,
  `upperRightDini_halanayBarrier_le_key1`, `forcing_term_le_barrier`,
  `upperRightDini_halanayBarrier_le_key2`, `upperRightDini_halanayBarrier_nonpos`,
  `halanayBarrier_lt_zero_of_pos_eps`, `lt_perturbed_exp_bound`: left-interval Dini estimates,
  Dini antitonicity, and strict $(\varepsilon, \xi)$-barrier bound.
* `Papers.arxiv_2608_30885.perturbed_halanay_inequality`,
  `perturbed_halanay_inequality_Ioi`, `perturbed_halanay_inequality_of_char_root`: main perturbed
  Halanay-type delay differential inequality in `ODE.halanayRate`, open-ray `Set.Ioi 0`, and
  explicit characteristic-root `sSup` forms.
* `Papers.arxiv_2608_30885.contact_pointwise_eq_at_zero_shift`,
  `upperRightDini_neg_abs_zero`, `strictMonoOn_neg_abs_Iic`, `strictMonoOn_neg_abs_Iio`,
  `kz2023_dini_sign_counterexample`: formalization of the two proof gaps in `[KZ2023]` and the
  $w(t) = -|t|$ counterexample.
* `Papers.arxiv_2608_30885.forcing_rate_retention_sharpness`,
  `characteristic_rate_limited_witness`: concrete intended-domain witnesses demonstrating both
  regimes $\lambda > \beta$ (where omitting $\beta$ is false) and $\lambda < \beta$.

## Source correspondence

Source file: `On_a_Halanay-Type_Inequality.tex` (`arXiv:2608.30885`).

* Lemma 1:
  `perturbed_halanay_inequality`, `perturbed_halanay_inequality_Ioi`,
  `perturbed_halanay_inequality_of_char_root`.
* Perturbed characteristic root and inverse-continuity limit: `perturbedDecayRate`,
  `exists_perturbed_eps_of_lt`,
  `existsUnique_pos_perturbed_char_root`, `halanayCharFun_perturbed_rate`, `perturbedDecayRate_pos`,
  `continuous_halanayRate_first`, `tendsto_halanayRate_sub_nhds`, `tendsto_perturbedDecayRate_nhds`,
  `tendsto_perturbedDecayRate_nhdsGT`.
* Comparison barrier, first contact time, window supremum, and ratio lower bound:
  `halanayBarrier`, `barrierRatio`,
  `barrierRatio_eq_one_of_halanayBarrier_eq_zero`, `halanayBarrier_zero_le_neg`,
  `halanayBarrier_lt_zero_on_Icc`, `exists_first_contact_time`, `delayWindowSup_exp_barrier_eq`,
  `delayWindowSup_le_on_Icc_contact`, `exists_left_interval_lower_bound`.
* Left-interval upper Dini estimates, forcing retention, and $(\varepsilon, \xi)$-bound:
  `antitoneOn_Icc_of_continuousOn_of_upperRightDini_nonpos_Ioo`,
  `upperRightDini_halanayBarrier_le_key1`, `forcing_term_le_barrier`,
  `upperRightDini_halanayBarrier_le_key2`, `upperRightDini_halanayBarrier_nonpos`,
  `halanayBarrier_lt_zero_of_pos_eps`, `lt_perturbed_exp_bound`.
* Discussion of technical proof gaps in `[KZ2023]` and $w(t) = -|t|$ counterexample:
  `contact_pointwise_eq_at_zero_shift`, `upperRightDini_neg_abs_zero`, `strictMonoOn_neg_abs_Iic`,
  `strictMonoOn_neg_abs_Iio`, `kz2023_dini_sign_counterexample`.
* Rate-retention sharpness (`\min\{\lambda, \beta\}`): `forcing_rate_retention_sharpness`,
  `characteristic_rate_limited_witness`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2608_30885

/-! ### Part 1: Perturbed Characteristic Equation and Inverse-Continuity Rate Limit -/

/-- The perturbed exponential decay rate $\eta_\varepsilon = \min\{\lambda_\varepsilon, \beta\}$,
where $\lambda_\varepsilon$ is the Halanay characteristic rate associated with the reduced decay
coefficient $a - \varepsilon$. -/
noncomputable def perturbedDecayRate (a b r α β ε : ℝ) : ℝ :=
  min (ODE.halanayRate (a - ε) b r α) β

/-- Definitional expansion of `perturbedDecayRate`. -/
theorem perturbedDecayRate_def (a b r α β ε : ℝ) :
    perturbedDecayRate a b r α β ε = min (ODE.halanayRate (a - ε) b r α) β := by
  rfl

/-- At zero perturbation $\varepsilon = 0$, `perturbedDecayRate` reduces to
$\min\{\lambda, \beta\}$. -/
@[simp, grind =]
theorem perturbedDecayRate_zero (a b r α β : ℝ) :
    perturbedDecayRate a b r α β 0 = min (ODE.halanayRate a b r α) β := by
  rw [perturbedDecayRate_def, sub_zero]

/-- Whenever $b + \alpha < a$, there exists $\varepsilon > 0$ such that
$b + \alpha < a - \varepsilon$. -/
theorem exists_perturbed_eps_of_lt {a b α : ℝ} (habα : b + α < a) :
    ∃ ε > 0, b + α < a - ε :=
  ⟨(a - (b + α)) / 2, by linarith, by linarith⟩

/-- For $0 \le b$, $0 \le r$, and $b + \alpha < a - \varepsilon$, there exists a unique strictly
positive root $\lambda_\varepsilon > 0$ solving the perturbed characteristic equation
$b e^{\lambda_\varepsilon r} + \lambda_\varepsilon + \alpha = a - \varepsilon$. -/
theorem existsUnique_pos_perturbed_char_root {a b r α ε : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hbaε : b + α < a - ε) :
    ∃! lam : ℝ, 0 < lam ∧ ODE.halanayCharFun b r α lam = a - ε :=
  ODE.existsUnique_pos_halanayCharFun_eq hb hr hbaε

/-- For $0 \le b$ and $0 \le r$, `ODE.halanayRate (a - ε) b r α` solves the perturbed
characteristic equation
$b e^{\lambda_\varepsilon r} + \lambda_\varepsilon + \alpha = a - \varepsilon$. -/
theorem halanayCharFun_perturbed_rate {a b r α ε : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ODE.halanayCharFun b r α (ODE.halanayRate (a - ε) b r α) = a - ε :=
  ODE.halanayCharFun_halanayRate hb hr

/-- Under $0 \le b$, $0 \le r$, $0 < \beta$, and $b + \alpha < a - \varepsilon$, the perturbed
decay rate $\eta_\varepsilon = \min\{\lambda_\varepsilon, \beta\}$ is strictly positive. -/
theorem perturbedDecayRate_pos {a b r α β ε : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hβ : 0 < β) (hbaε : b + α < a - ε) :
    0 < perturbedDecayRate a b r α β ε := by
  rw [perturbedDecayRate_def]
  exact lt_min (ODE.halanayRate_pos hb hr hbaε) hβ

/-- Continuity of the inverse characteristic map $a' \mapsto \lambda(a', b, r, \alpha)$ for
$0 \le b$ and $0 \le r$, proved from strict monotonicity of
$x \mapsto b e^{x r} + x + \alpha$. -/
theorem continuous_halanayRate_first {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (α : ℝ) :
    Continuous (fun a' : ℝ ↦ ODE.halanayRate a' b r α) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff]
  intro δ hδ
  let F : ℝ → ℝ := ODE.halanayCharFun b r α
  let lam : ℝ := ODE.halanayRate a b r α
  have hstrict : StrictMono F := ODE.strictMono_halanayCharFun hb hr α
  have hFlam : F lam = a := ODE.halanayCharFun_halanayRate hb hr
  have hleft : F (lam - δ) < a := hFlam ▸ hstrict (by linarith)
  have hright : a < F (lam + δ) := hFlam.symm ▸ hstrict (by linarith)
  refine ⟨min (a - F (lam - δ)) (F (lam + δ) - a), lt_min (sub_pos.mpr hleft) (sub_pos.mpr hright),
    fun {a'} ha' ↦ ?_⟩
  rw [Real.dist_eq] at ha' ⊢
  obtain ⟨hl, hu⟩ := abs_lt.mp ha'
  have hlt1 : F (lam - δ) < F (ODE.halanayRate a' b r α) := by
    dsimp only [F]
    rw [ODE.halanayCharFun_halanayRate hb hr]
    linarith [min_le_left (a - F (lam - δ)) (F (lam + δ) - a)]
  have hlt2 : F (ODE.halanayRate a' b r α) < F (lam + δ) := by
    dsimp only [F]
    rw [ODE.halanayCharFun_halanayRate hb hr]
    linarith [min_le_right (a - F (lam - δ)) (F (lam + δ) - a)]
  have hm1 : lam - δ < ODE.halanayRate a' b r α := hstrict.lt_iff_lt.mp hlt1
  have hm2 : ODE.halanayRate a' b r α < lam + δ := hstrict.lt_iff_lt.mp hlt2
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- As $\varepsilon \to 0$, the perturbed characteristic root
$\lambda_\varepsilon = \mathrm{halanayRate}(a - \varepsilon, b, r, \alpha)$ converges to
$\lambda = \mathrm{halanayRate}(a, b, r, \alpha)$ whenever $0 \le b$ and $0 \le r$. -/
theorem tendsto_halanayRate_sub_nhds {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (a α : ℝ) :
    Tendsto (fun ε : ℝ ↦ ODE.halanayRate (a - ε) b r α) (𝓝 0) (𝓝 (ODE.halanayRate a b r α)) := by
  have hcont : Continuous (fun ε : ℝ ↦ ODE.halanayRate (a - ε) b r α) :=
    (continuous_halanayRate_first hb hr α).comp (continuous_const.sub continuous_id)
  simpa only [sub_zero] using hcont.tendsto 0

/-- Two-sided limit $\eta_\varepsilon \to \min\{\lambda, \beta\}$ as $\varepsilon \to 0$ for
$0 \le b$ and $0 \le r$. -/
theorem tendsto_perturbedDecayRate_nhds {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (a α β : ℝ) :
    Tendsto (perturbedDecayRate a b r α β) (𝓝 0) (𝓝 (min (ODE.halanayRate a b r α) β)) := by
  rw [funext (perturbedDecayRate_def a b r α β)]
  exact (tendsto_halanayRate_sub_nhds hb hr a α).min tendsto_const_nhds

/-- Right-hand limit $\eta_\varepsilon \to \min\{\lambda, \beta\}$ as $\varepsilon \to 0^+$ for
$0 \le b$ and $0 \le r$. -/
theorem tendsto_perturbedDecayRate_nhdsGT {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (a α β : ℝ) :
    Tendsto (perturbedDecayRate a b r α β) (𝓝[>] 0) (𝓝 (min (ODE.halanayRate a b r α) β)) :=
  (tendsto_perturbedDecayRate_nhds hb hr a α β).mono_left nhdsWithin_le_nhds

/-! ### Part 2: Barrier Function, Normalized Quotient, First Contact, and Window Bounds -/

/-- The exponential comparison barrier
$w(t) = v(t) - (\|v_0\|_r + \xi) e^{-\eta t}$, where $\|v_0\|_r = \sup_{s \in [-r, 0]} v(s)$. -/
noncomputable def halanayBarrier (v : ℝ → ℝ) (r η ξ t : ℝ) : ℝ :=
  v t - (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t)

/-- Definitional expansion of `halanayBarrier`. -/
theorem halanayBarrier_def (v : ℝ → ℝ) (r η ξ t : ℝ) :
    halanayBarrier v r η ξ t = v t - (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t) := by
  rfl

/-- At initial time $t = 0$, $w(0) = v(0) - (\|v_0\|_r + \xi)$. -/
@[simp, grind =]
theorem halanayBarrier_zero_time (v : ℝ → ℝ) (r η ξ : ℝ) :
    halanayBarrier v r η ξ 0 = v 0 - (ODE.delayWindowSup v r 0 + ξ) := by
  rw [halanayBarrier_def, mul_zero, Real.exp_zero, mul_one]

/-- The normalized barrier quotient
$q(t) = \frac{v(t)}{(\|v_0\|_r + \xi) e^{-\eta t}}$ used to obtain a positive lower bound for
$v(t)$ on a left neighborhood of a contact time. -/
noncomputable def barrierRatio (v : ℝ → ℝ) (r η ξ t : ℝ) : ℝ :=
  v t / ((ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t))

/-- Definitional expansion of `barrierRatio`. -/
theorem barrierRatio_def (v : ℝ → ℝ) (r η ξ t : ℝ) :
    barrierRatio v r η ξ t = v t / ((ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t)) := by
  rfl

/-- Whenever `0 < ODE.delayWindowSup v r 0 + ξ` and `halanayBarrier v r η ξ t = 0`, the normalized
quotient `barrierRatio v r η ξ t` equals `1`. -/
theorem barrierRatio_eq_one_of_halanayBarrier_eq_zero {v : ℝ → ℝ} {r η ξ t : ℝ}
    (hB : 0 < ODE.delayWindowSup v r 0 + ξ) (hw : halanayBarrier v r η ξ t = 0) :
    barrierRatio v r η ξ t = 1 := by
  rw [halanayBarrier_def, sub_eq_zero] at hw
  rw [barrierRatio_def, hw, div_self (mul_pos hB (Real.exp_pos _)).ne']

private lemma continuousOn_halanayBarrier {v : ℝ → ℝ} {r : ℝ}
    (hv_cont : ContinuousOn v (Set.Ici (-r))) (η ξ : ℝ) :
    ContinuousOn (halanayBarrier v r η ξ) (Set.Ici (-r)) := by
  rw [funext (halanayBarrier_def v r η ξ)]
  exact hv_cont.sub (continuousOn_const.mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)))

private lemma initialSup_nonneg {v : ℝ → ℝ} {r : ℝ}
    (hv_nonneg : ∀ t ∈ Set.Ici (-r), 0 ≤ v t) :
    0 ≤ ODE.delayWindowSup v r 0 :=
  ODE.delayWindowSup_nonneg fun s hs ↦ by
    simpa only [zero_add] using hv_nonneg s (Icc_subset_Ici_self hs)

/-- At $t = 0$, continuity of $v$ on $[-r, \infty)$ with $0 \le r$ yields
$w(0) \le -\xi$. -/
theorem halanayBarrier_zero_le_neg {v : ℝ → ℝ} {r η ξ : ℝ}
    (hr : 0 ≤ r) (hv_cont : ContinuousOn v (Set.Ici (-r))) :
    halanayBarrier v r η ξ 0 ≤ -ξ := by
  have hcont0 : ContinuousOn v (Set.Icc (0 - r) 0) := by
    simpa only [zero_sub] using hv_cont.mono Icc_subset_Ici_self
  have hv0 : v 0 ≤ ODE.delayWindowSup v r 0 := ODE.self_le_delayWindowSup hr hcont0
  rw [halanayBarrier_zero_time]
  linarith

/-- On the initial delay interval $[-r, 0]$, for $0 \le r$, $0 \le \eta$, $0 < \xi$, and a
continuous nonnegative function $v$ on $[-r, \infty)$, the shifted initial bound
$B = \|v_0\|_r + \xi$ is strictly positive, $w(t) < 0$ for all $t \in [-r, 0]$, and
$w(0) \le -\xi$. -/
theorem halanayBarrier_lt_zero_on_Icc {v : ℝ → ℝ} {r η ξ : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hξ : 0 < ξ)
    (hv_cont : ContinuousOn v (Set.Ici (-r)))
    (hv_nonneg : ∀ t ∈ Set.Ici (-r), 0 ≤ v t) :
    0 < ODE.delayWindowSup v r 0 + ξ ∧
      (∀ t ∈ Set.Icc (-r) 0, halanayBarrier v r η ξ t < 0) ∧
      halanayBarrier v r η ξ 0 ≤ -ξ := by
  have hM₀ : 0 ≤ ODE.delayWindowSup v r 0 := initialSup_nonneg hv_nonneg
  have hB : 0 < ODE.delayWindowSup v r 0 + ξ := by linarith
  refine ⟨hB, fun t ht ↦ ?_, halanayBarrier_zero_le_neg hr hv_cont⟩
  have hcont0 : ContinuousOn v (Set.Icc (0 - r) 0) := by
    simpa only [zero_sub] using hv_cont.mono Icc_subset_Ici_self
  have hvt : v t ≤ ODE.delayWindowSup v r 0 := by
    simpa only [zero_add] using ODE.le_delayWindowSup hcont0 ht
  have hexp : 1 ≤ Real.exp (-η * t) :=
    Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hη) ht.2)
  have hBle : ODE.delayWindowSup v r 0 + ξ ≤
      (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hB.le
  rw [halanayBarrier_def]
  linarith

/-- If the barrier $w(t)$ becomes nonnegative at some $t_1 > 0$ while $0 \le r$, $0 \le \eta$,
$0 < \xi$, and $v$ is continuous and nonnegative on $[-r, \infty)$, then the first-contact time
$t^* = \inf \{t \ge 0 : w(t) \ge 0\}$ satisfies $t^* > 0$, $w(t^*) = 0$,
$v(t^*) = (\|v_0\|_r + \xi) e^{-\eta t^*}$, $w(t) < 0$ on $[0, t^*)$, and
$v(t) \le (\|v_0\|_r + \xi) e^{-\eta t}$ on $[-r, t^*]$. -/
theorem exists_first_contact_time {v : ℝ → ℝ} {r η ξ : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hξ : 0 < ξ)
    (hv_cont : ContinuousOn v (Set.Ici (-r)))
    (hv_nonneg : ∀ t ∈ Set.Ici (-r), 0 ≤ v t)
    (hex : ∃ t₁ > 0, 0 ≤ halanayBarrier v r η ξ t₁) :
    let tStar : ℝ := sInf {t : ℝ | 0 ≤ t ∧ 0 ≤ halanayBarrier v r η ξ t}
    0 < tStar ∧
      halanayBarrier v r η ξ tStar = 0 ∧
      v tStar = (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * tStar) ∧
      (∀ t ∈ Set.Ico 0 tStar, halanayBarrier v r η ξ t < 0) ∧
      (∀ t ∈ Set.Icc (-r) tStar,
        v t ≤ (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t)) := by
  intro tStar
  obtain ⟨t₁, ht₁_pos, ht₁_ge⟩ := hex
  obtain ⟨-, hw_Icc, hw0_le⟩ := halanayBarrier_lt_zero_on_Icc hr hη hξ hv_cont hv_nonneg
  have hw0_lt : halanayBarrier v r η ξ 0 < 0 := by linarith
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ 0 ≤ halanayBarrier v r η ξ t}
  have hS_eq : S = Set.Ici 0 ∩ halanayBarrier v r η ξ ⁻¹' Set.Ici 0 := rfl
  have hS_ne : S.Nonempty := ⟨t₁, ht₁_pos.le, ht₁_ge⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
  have hw_cont_Ici : ContinuousOn (halanayBarrier v r η ξ) (Set.Ici 0) :=
    (continuousOn_halanayBarrier hv_cont η ξ).mono (Ici_subset_Ici.mpr (neg_nonpos.mpr hr))
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact hw_cont_Ici.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_mem.1 fun hzero ↦
    not_lt_of_ge (hzero ▸ htStar_mem.2) hw0_lt
  have hw_lt_Ico : ∀ t ∈ Set.Ico 0 tStar, halanayBarrier v r η ξ t < 0 := by
    intro t ⟨ht0, htt⟩
    by_contra! hge
    exact not_le_of_gt htt (csInf_le hS_bdd ⟨ht0, hge⟩)
  have hw_tStar_le : halanayBarrier v r η ξ tStar ≤ 0 := by
    have htend : Tendsto (halanayBarrier v r η ξ) (𝓝[<] tStar)
        (𝓝 (halanayBarrier v r η ξ tStar)) :=
      (hw_cont_Ici tStar htStar_mem.1).mono_left <| nhdsWithin_le_iff.mpr <|
        mem_of_superset (Ioo_mem_nhdsLT htStar_pos) fun t ht ↦ ht.1.le
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT htStar_pos] with t ht
    exact (hw_lt_Ico t ⟨ht.1.le, ht.2⟩).le
  have hw_tStar : halanayBarrier v r η ξ tStar = 0 := le_antisymm hw_tStar_le htStar_mem.2
  have hv_tStar : v tStar = (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * tStar) := by
    rw [halanayBarrier_def] at hw_tStar; linarith
  refine ⟨htStar_pos, hw_tStar, hv_tStar, hw_lt_Ico, fun t ht ↦ ?_⟩
  rcases le_or_gt t 0 with ht_nonpos | ht_pos
  · have hlt := hw_Icc t ⟨ht.1, ht_nonpos⟩
    rw [halanayBarrier_def] at hlt; linarith
  · rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
    · have hlt := hw_lt_Ico t ⟨ht_pos.le, ht_lt⟩
      rw [halanayBarrier_def] at hlt; linarith
    · exact hv_tStar.le

/-- Exact evaluation of the delay-window supremum of an exponential profile: for $0 \le B$,
$0 \le \eta$, and $0 \le r$,
$\sup_{-r \le s \le 0} B e^{-\eta (t + s)} = e^{\eta r} B e^{-\eta t}$. -/
theorem delayWindowSup_exp_barrier_eq {B η r : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hr : 0 ≤ r)
    (t : ℝ) :
    ODE.delayWindowSup (fun s ↦ B * Real.exp (-η * s)) r t =
      Real.exp (η * r) * B * Real.exp (-η * t) := by
  apply le_antisymm
  · refine ODE.delayWindowSup_le hr fun s hs ↦ ?_
    have hexp : Real.exp (-η * (t + s)) ≤ Real.exp (η * r) * Real.exp (-η * t) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hs.1])
    calc
      B * Real.exp (-η * (t + s))
        ≤ B * (Real.exp (η * r) * Real.exp (-η * t)) := mul_le_mul_of_nonneg_left hexp hB
      _ = Real.exp (η * r) * B * Real.exp (-η * t) := by ring
  · have hcont : ContinuousOn (fun s : ℝ ↦ B * Real.exp (-η * s)) (Set.Icc (t - r) t) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
    have hle := ODE.le_delayWindowSup hcont (left_mem_Icc.mpr (neg_nonpos.mpr hr))
    have heq : B * Real.exp (-η * (t + -r)) = Real.exp (η * r) * B * Real.exp (-η * t) := by
      rw [show -η * (t + -r) = η * r + -η * t by ring, Real.exp_add]
      ring
    rwa [heq] at hle

/-- Whenever $v(s) \le (\|v_0\|_r + \xi) e^{-\eta s}$ holds on $[-r, t^*]$ with $0 \le r$,
$0 \le \eta$, and $0 \le \|v_0\|_r + \xi$, the delay-window supremum satisfies
$\sup_{-r \le s \le 0} v(t + s) \le e^{\eta r} (\|v_0\|_r + \xi) e^{-\eta t}$ for every
$t \in [0, t^*]$. -/
theorem delayWindowSup_le_on_Icc_contact {v : ℝ → ℝ} {r η ξ tStar : ℝ}
    (hr : 0 ≤ r) (hη : 0 ≤ η) (hB : 0 ≤ ODE.delayWindowSup v r 0 + ξ)
    (hv_le : ∀ s ∈ Set.Icc (-r) tStar,
      v s ≤ (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * s)) :
    ∀ t ∈ Set.Icc 0 tStar,
      ODE.delayWindowSup v r t ≤
        Real.exp (η * r) * (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t) := by
  intro t ht
  let B : ℝ := ODE.delayWindowSup v r 0 + ξ
  have hcont : ContinuousOn (fun u : ℝ ↦ B * Real.exp (-η * u)) (Set.Icc (t - r) t) :=
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  calc
    ODE.delayWindowSup v r t
      ≤ ODE.delayWindowSup (fun u ↦ B * Real.exp (-η * u)) r t :=
        ODE.delayWindowSup_mono hr hcont fun s hs ↦
          hv_le (t + s) ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    _ = Real.exp (η * r) * B * Real.exp (-η * t) :=
        delayWindowSup_exp_barrier_eq hB hη hr t

/-- At a contact time $t^* > 0$ where $w(t^*) = 0$, continuity of the normalized quotient $q(t)$
on $[-r, \infty)$ for $0 < \varepsilon < a$ produces $\delta > 0$ with $t^* - \delta \ge 0$ such
that $v(t) \ge (1 - \varepsilon / a) (\|v_0\|_r + \xi) e^{-\eta t}$ for all
$t \in (t^* - \delta, t^*)$. -/
theorem exists_left_interval_lower_bound {v : ℝ → ℝ} {r η ξ a ε tStar : ℝ}
    (hr : 0 ≤ r) (ha : 0 < a) (hε_pos : 0 < ε) (hε_lt : ε < a)
    (hB : 0 < ODE.delayWindowSup v r 0 + ξ)
    (hv_cont : ContinuousOn v (Set.Ici (-r)))
    (htStar_pos : 0 < tStar)
    (hw_tStar : halanayBarrier v r η ξ tStar = 0) :
    (0 < 1 - ε / a ∧ 1 - ε / a < 1) ∧
      barrierRatio v r η ξ tStar = 1 ∧
      ContinuousOn (barrierRatio v r η ξ) (Set.Ici (-r)) ∧
      ∃ δ > 0, 0 ≤ tStar - δ ∧
        ∀ t ∈ Set.Ioo (tStar - δ) tStar,
          (1 - ε / a) * (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t) ≤ v t := by
  have h1_pos : 0 < 1 - ε / a := sub_pos.mpr ((div_lt_one ha).mpr hε_lt)
  have h1_lt : 1 - ε / a < 1 := sub_lt_self 1 (div_pos hε_pos ha)
  have hq_tStar : barrierRatio v r η ξ tStar = 1 :=
    barrierRatio_eq_one_of_halanayBarrier_eq_zero hB hw_tStar
  have hq_cont : ContinuousOn (barrierRatio v r η ξ) (Set.Ici (-r)) := by
    rw [funext (barrierRatio_def v r η ξ)]
    refine hv_cont.div (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id))) ?_
    intro t _
    exact (mul_pos hB (Real.exp_pos _)).ne'
  refine ⟨⟨h1_pos, h1_lt⟩, hq_tStar, hq_cont, ?_⟩
  have htStar_mem : tStar ∈ Set.Ici (-r) := by
    rw [mem_Ici]; linarith [neg_nonpos.mpr hr]
  have hlt_q : 1 - ε / a < barrierRatio v r η ξ tStar := hq_tStar.symm ▸ h1_lt
  have hnhds : {t : ℝ | 1 - ε / a < barrierRatio v r η ξ t} ∈ 𝓝[Set.Ici (-r)] tStar :=
    (hq_cont tStar htStar_mem).eventually (lt_mem_nhds hlt_q)
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let δ : ℝ := min δ₀ tStar
  have hδ_pos : 0 < δ := lt_min hδ₀_pos htStar_pos
  have hδ_le : 0 ≤ tStar - δ := sub_nonneg.mpr (min_le_right _ _)
  refine ⟨δ, hδ_pos, hδ_le, fun t ht ↦ ?_⟩
  have ht_ball : t ∈ Metric.ball tStar δ₀ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    linarith [ht.1, min_le_left δ₀ tStar]
  have ht_Ici : t ∈ Set.Ici (-r) := by
    rw [mem_Ici]; linarith [neg_nonpos.mpr hr, ht.1]
  have hq_ge : 1 - ε / a ≤ barrierRatio v r η ξ t := (hball ⟨ht_ball, ht_Ici⟩).le
  rw [barrierRatio_def, le_div_iff₀ (mul_pos hB (Real.exp_pos (-η * t)))] at hq_ge
  simpa only [mul_assoc] using hq_ge

/-! ### Part 3: Left-Interval Upper Dini Estimates, Monotonicity, and Sub-Rate Bound -/

/-- If `w : ℝ → ℝ` is continuous on `[t₀, t₁]` and its upper right Dini derivative is nonpositive
throughout the open interval `(t₀, t₁)`, then `w` is nonincreasing (`AntitoneOn`) on `[t₀, t₁]`. -/
theorem antitoneOn_Icc_of_continuousOn_of_upperRightDini_nonpos_Ioo {w : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hw : ContinuousOn w (Set.Icc t₀ t₁))
    (hd : ∀ t ∈ Set.Ioo t₀ t₁, Real.upperRightDini w t ≤ 0) :
    AntitoneOn w (Set.Icc t₀ t₁) := by
  have hE : ({t₀, t₁} : Set ℝ).Countable := (Set.countable_singleton t₁).insert t₀
  refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc t₀ t₁) hw hE
    fun t ⟨htIcc, ht_ne⟩ ↦ (Real.lowerRightDini_le_upperRightDini w t).trans (hd t ⟨?_, ?_⟩)
  · exact lt_of_le_of_ne htIcc.1 fun h ↦ ht_ne (Or.inl h.symm)
  · exact lt_of_le_of_ne htIcc.2 fun h ↦ ht_ne (Or.inr h)

private lemma hasDerivAt_barrier_exp (B η t : ℝ) :
    HasDerivAt (fun s ↦ B * Real.exp (-η * s)) (-η * B * Real.exp (-η * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ -η * s) (-η) t := by
    simpa using (hasDerivAt_id t).const_mul (-η)
  convert h1.exp.const_mul B using 1
  ring

/-- Pointwise upper right Dini estimate combining the differential inequality on $v$, the
delay-window bound, and the $(1 - \varepsilon / a)$ lower bound:
$D^+ w(t) \le (-a + \varepsilon + b e^{\eta r} + \eta) (\|v_0\|_r + \xi) e^{-\eta t}
+ \alpha \|v_0\|_r e^{-\beta t}$. -/
theorem upperRightDini_halanayBarrier_le_key1 {v : ℝ → ℝ} {a b r α β η ε ξ t : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b)
    (hdini_t : Real.upperRightDini v t ≤
      ((-a * v t + b * ODE.delayWindowSup v r t +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal))
    (hsup_t : ODE.delayWindowSup v r t ≤
      Real.exp (η * r) * (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t))
    (hlow_t : (1 - ε / a) * (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t) ≤ v t) :
    Real.upperRightDini (halanayBarrier v r η ξ) t ≤
      (((-a + ε + b * Real.exp (η * r) + η) *
          (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t) +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal) := by
  let B : ℝ := ODE.delayWindowSup v r 0 + ξ
  have hw_eq : halanayBarrier v r η ξ = fun s ↦ v s - B * Real.exp (-η * s) := by
    ext s; exact halanayBarrier_def v r η ξ s
  have hdini_w : Real.upperRightDini (halanayBarrier v r η ξ) t =
      Real.upperRightDini v t - ((-η * B * Real.exp (-η * t) : ℝ) : EReal) := by
    rw [hw_eq]
    exact Real.upperRightDini_sub_of_hasDerivWithinAt
      (hasDerivAt_barrier_exp B η t).hasDerivWithinAt
  have hstep1 : Real.upperRightDini (halanayBarrier v r η ξ) t ≤
      ((-a * v t + b * ODE.delayWindowSup v r t +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) -
        (-η * B * Real.exp (-η * t)) : ℝ) : EReal) := by
    rw [hdini_w, EReal.coe_sub]
    exact EReal.sub_le_sub hdini_t le_rfl
  refine hstep1.trans (EReal.coe_le_coe_iff.mpr ?_)
  have ha_mul : (a - ε) * B * Real.exp (-η * t) ≤ a * v t := by
    have hmul := mul_le_mul_of_nonneg_left hlow_t ha.le
    have hident : a * ((1 - ε / a) * B * Real.exp (-η * t)) =
        (a - ε) * B * Real.exp (-η * t) := by
      have hdiv : a * (ε / a) = ε := mul_div_cancel₀ ε ha.ne'
      calc
        a * ((1 - ε / a) * B * Real.exp (-η * t))
          = (a - a * (ε / a)) * B * Real.exp (-η * t) := by ring
        _ = (a - ε) * B * Real.exp (-η * t) := by rw [hdiv]
    rwa [hident] at hmul
  have hb_mul : b * ODE.delayWindowSup v r t ≤
      b * (Real.exp (η * r) * B * Real.exp (-η * t)) :=
    mul_le_mul_of_nonneg_left hsup_t hb
  dsimp only [B] at ha_mul hb_mul ⊢
  linarith

/-- Retention bound for the exponentially decaying forcing term: when $0 \le \alpha$, $0 \le \xi$,
$0 \le t$, and $0 \le \|v_0\|_r$, the inequality $\eta_\varepsilon \le \beta$ implies
$\alpha \|v_0\|_r e^{-\beta t} \le \alpha (\|v_0\|_r + \xi) e^{-\eta_\varepsilon t}$. -/
theorem forcing_term_le_barrier {v : ℝ → ℝ} {a b r α β ε ξ t : ℝ}
    (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (ht : 0 ≤ t) (hM₀ : 0 ≤ ODE.delayWindowSup v r 0) :
    α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) ≤
      α * (ODE.delayWindowSup v r 0 + ξ) *
        Real.exp (-perturbedDecayRate a b r α β ε * t) := by
  let η_ε : ℝ := perturbedDecayRate a b r α β ε
  have hη_le_β : η_ε ≤ β := by
    dsimp only [η_ε]
    rw [perturbedDecayRate_def]
    exact min_le_right _ _
  have hexp : Real.exp (-β * t) ≤ Real.exp (-η_ε * t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h1 : ODE.delayWindowSup v r 0 * Real.exp (-β * t) ≤
      ODE.delayWindowSup v r 0 * Real.exp (-η_ε * t) :=
    mul_le_mul_of_nonneg_left hexp hM₀
  have h2 : ODE.delayWindowSup v r 0 * Real.exp (-η_ε * t) ≤
      (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η_ε * t) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h1.trans h2) hα

/-- Combining `upperRightDini_halanayBarrier_le_key1` with `forcing_term_le_barrier` yields
$D^+ w(t) \le (-a + \varepsilon + b e^{\eta_\varepsilon r} + \eta_\varepsilon + \alpha)
(\|v_0\|_r + \xi) e^{-\eta_\varepsilon t}$. -/
theorem upperRightDini_halanayBarrier_le_key2 {v : ℝ → ℝ} {a b r α β ε ξ t : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hα : 0 ≤ α) (hξ : 0 ≤ ξ) (ht : 0 ≤ t)
    (hM₀ : 0 ≤ ODE.delayWindowSup v r 0)
    (hdini_t : Real.upperRightDini v t ≤
      ((-a * v t + b * ODE.delayWindowSup v r t +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal))
    (hsup_t : ODE.delayWindowSup v r t ≤
      Real.exp (perturbedDecayRate a b r α β ε * r) *
        (ODE.delayWindowSup v r 0 + ξ) *
        Real.exp (-perturbedDecayRate a b r α β ε * t))
    (hlow_t : (1 - ε / a) * (ODE.delayWindowSup v r 0 + ξ) *
        Real.exp (-perturbedDecayRate a b r α β ε * t) ≤ v t) :
    Real.upperRightDini (halanayBarrier v r (perturbedDecayRate a b r α β ε) ξ) t ≤
      (((-a + ε + b * Real.exp (perturbedDecayRate a b r α β ε * r) +
          perturbedDecayRate a b r α β ε + α) *
        (ODE.delayWindowSup v r 0 + ξ) *
        Real.exp (-perturbedDecayRate a b r α β ε * t) : ℝ) : EReal) := by
  refine (upperRightDini_halanayBarrier_le_key1 ha hb hdini_t hsup_t hlow_t).trans
    (EReal.coe_le_coe_iff.mpr ?_)
  have hforc := forcing_term_le_barrier (v := v) (a := a) (b := b) (β := β) (ε := ε) hα hξ ht hM₀
  linarith

/-- Throughout the left contact neighborhood $(t^* - \delta, t^*)$ (with $t^* - \delta \ge 0$),
monotonicity of $x \mapsto b e^{x r} + x + \alpha$ and $\eta_\varepsilon \le \lambda_\varepsilon$
imply $D^+ w(t) \le 0$. -/
theorem upperRightDini_halanayBarrier_nonpos {v : ℝ → ℝ} {a b r α β ε ξ tStar δ : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hα : 0 ≤ α) (hξ : 0 ≤ ξ)
    (hM₀ : 0 ≤ ODE.delayWindowSup v r 0)
    (hδ_le : 0 ≤ tStar - δ)
    (hdini : ∀ t ∈ Set.Ioi (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * ODE.delayWindowSup v r t +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal))
    (hsup : ∀ t ∈ Set.Icc 0 tStar,
      ODE.delayWindowSup v r t ≤
        Real.exp (perturbedDecayRate a b r α β ε * r) *
          (ODE.delayWindowSup v r 0 + ξ) *
          Real.exp (-perturbedDecayRate a b r α β ε * t))
    (hlow : ∀ t ∈ Set.Ioo (tStar - δ) tStar,
      (1 - ε / a) * (ODE.delayWindowSup v r 0 + ξ) *
        Real.exp (-perturbedDecayRate a b r α β ε * t) ≤ v t) :
    ∀ t ∈ Set.Ioo (tStar - δ) tStar,
      Real.upperRightDini (halanayBarrier v r (perturbedDecayRate a b r α β ε) ξ) t ≤ 0 := by
  intro t ht
  have ht_pos : 0 < t := lt_of_le_of_lt hδ_le ht.1
  have ht_Icc : t ∈ Set.Icc 0 tStar := ⟨ht_pos.le, ht.2.le⟩
  have hkey2 := upperRightDini_halanayBarrier_le_key2 ha hb hα hξ ht_pos.le hM₀
    (hdini t ht_pos) (hsup t ht_Icc) (hlow t ht)
  refine hkey2.trans (EReal.coe_nonpos.mpr ?_)
  have hη_le_lam : perturbedDecayRate a b r α β ε ≤ ODE.halanayRate (a - ε) b r α := by
    rw [perturbedDecayRate_def]; exact min_le_left _ _
  have hchar : ODE.halanayCharFun b r α (perturbedDecayRate a b r α β ε) ≤ a - ε :=
    ODE.halanayCharFun_le_of_le_halanayRate hb hr hη_le_lam
  rw [ODE.halanayCharFun_def] at hchar
  have hcoeff_nonpos : -a + ε + b * Real.exp (perturbedDecayRate a b r α β ε * r) +
      perturbedDecayRate a b r α β ε + α ≤ 0 := by linarith
  have hpos_factor : 0 ≤ (ODE.delayWindowSup v r 0 + ξ) *
      Real.exp (-perturbedDecayRate a b r α β ε * t) :=
    mul_nonneg (add_nonneg hM₀ hξ) (Real.exp_pos _).le
  simpa only [mul_assoc] using mul_nonpos_of_nonpos_of_nonneg hcoeff_nonpos hpos_factor

/-- For every $\varepsilon \in (0, a - (b + \alpha))$ and $\xi > 0$, the comparison barrier
$w(t) = v(t) - (\|v_0\|_r + \xi) e^{-\eta_\varepsilon t}$ remains strictly negative for all
$t \ge 0$ (requiring the Dini differential inequality only on the open ray $(0, \infty)$). -/
theorem halanayBarrier_lt_zero_of_pos_eps {a b α β r ε ξ : ℝ} {v : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (hε_pos : 0 < ε) (hε_lt : ε < a - (b + α)) (hξ : 0 < ξ)
    (hv_cont : ContinuousOn v (Set.Ici (-r)))
    (hv_nonneg : ∀ t ∈ Set.Ici (-r), 0 ≤ v t)
    (hdini : ∀ t ∈ Set.Ioi (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * ODE.delayWindowSup v r t +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      halanayBarrier v r (perturbedDecayRate a b r α β ε) ξ t < 0 := by
  let η_ε : ℝ := perturbedDecayRate a b r α β ε
  have hbaε : b + α < a - ε := by linarith
  have hε_lt_a : ε < a := hε_lt.trans (sub_lt_self a (add_pos hb hα))
  have hη_pos : 0 < η_ε := perturbedDecayRate_pos hb.le hr.le hβ hbaε
  have hM₀ : 0 ≤ ODE.delayWindowSup v r 0 := initialSup_nonneg hv_nonneg
  obtain ⟨hB_pos, hw_Icc, -⟩ := halanayBarrier_lt_zero_on_Icc hr.le hη_pos.le hξ hv_cont hv_nonneg
  have hnot_ex : ¬ ∃ t₁ > 0, 0 ≤ halanayBarrier v r η_ε ξ t₁ := by
    intro hex
    obtain ⟨htStar_pos, hw_tStar, -, hw_lt_Ico, hv_le_Icc⟩ :=
      exists_first_contact_time hr.le hη_pos.le hξ hv_cont hv_nonneg hex
    let tStar : ℝ := sInf {t : ℝ | 0 ≤ t ∧ 0 ≤ halanayBarrier v r η_ε ξ t}
    have hsup := delayWindowSup_le_on_Icc_contact hr.le hη_pos.le hB_pos.le hv_le_Icc
    obtain ⟨-, -, -, δ, hδ_pos, hδ_le, hlow⟩ :=
      exists_left_interval_lower_bound hr.le ha hε_pos hε_lt_a hB_pos hv_cont htStar_pos hw_tStar
    have hd_nonpos := upperRightDini_halanayBarrier_nonpos ha hb.le hr.le hα.le hξ.le hM₀ hδ_le
      hdini hsup hlow
    have hw_cont_sub : ContinuousOn (halanayBarrier v r η_ε ξ) (Set.Icc (tStar - δ) tStar) :=
      (continuousOn_halanayBarrier hv_cont η_ε ξ).mono fun s hs ↦ by
        rw [mem_Ici]; linarith [neg_nonpos.mpr hr.le, hδ_le, hs.1]
    have hanti := antitoneOn_Icc_of_continuousOn_of_upperRightDini_nonpos_Ioo hw_cont_sub hd_nonpos
    have hle_left : halanayBarrier v r η_ε ξ tStar ≤ halanayBarrier v r η_ε ξ (tStar - δ) :=
      hanti (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
    have hlt_zero : halanayBarrier v r η_ε ξ (tStar - δ) < 0 :=
      hw_lt_Ico (tStar - δ) ⟨hδ_le, by linarith⟩
    linarith [hw_tStar]
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
  · exact hw_Icc 0 ⟨neg_nonpos.mpr hr.le, le_rfl⟩
  · by_contra! hge
    exact hnot_ex ⟨t, ht_pos, hge⟩

/-- Strict perturbed exponential decay bound: for every $\varepsilon \in (0, a - (b + \alpha))$
and $\xi > 0$,
$v(t) < (\|v_0\|_r + \xi) e^{-\eta_\varepsilon t}$ for all $t \ge 0$. -/
theorem lt_perturbed_exp_bound {a b α β r ε ξ : ℝ} {v : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (hε_pos : 0 < ε) (hε_lt : ε < a - (b + α)) (hξ : 0 < ξ)
    (hv_cont : ContinuousOn v (Set.Ici (-r)))
    (hv_nonneg : ∀ t ∈ Set.Ici (-r), 0 ≤ v t)
    (hdini : ∀ t ∈ Set.Ioi (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * ODE.delayWindowSup v r t +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      v t < (ODE.delayWindowSup v r 0 + ξ) *
        Real.exp (-perturbedDecayRate a b r α β ε * t) := by
  intro t ht
  have hlt := halanayBarrier_lt_zero_of_pos_eps ha hb hα hβ hr hε_pos hε_lt hξ
    hv_cont hv_nonneg hdini t ht
  rwa [halanayBarrier_def, sub_lt_zero] at hlt

/-! ### Part 4: Main Perturbed Halanay-Type Delay Differential Inequality -/

/-- **Perturbed Halanay-type delay differential inequality (open-ray Dini hypothesis)**: for
positive constants $a, b, \alpha, \beta, r > 0$ with $b + \alpha < a$ and a continuous nonnegative
function $v : [-r, \infty) \to [0, \infty)$ satisfying
$D^+ v(t) \le -a v(t) + b \sup_{-r \le s \le 0} v(t + s) + \alpha \|v_0\|_r e^{-\beta t}$ for all
$t > 0$, one has $v(t) \le \|v_0\|_r e^{-\min\{\lambda, \beta\} t}$ for all $t \ge 0$, proved by
letting first $\varepsilon \to 0^+$ and then $\xi \to 0^+$. -/
theorem perturbed_halanay_inequality_Ioi {a b α β r : ℝ} {v : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (habα : b + α < a)
    (hv_cont : ContinuousOn v (Set.Ici (-r)))
    (hv_nonneg : ∀ t ∈ Set.Ici (-r), 0 ≤ v t)
    (hdini : ∀ t ∈ Set.Ioi (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * ODE.delayWindowSup v r t +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      v t ≤ ODE.delayWindowSup v r 0 *
        Real.exp (-min (ODE.halanayRate a b r α) β * t) := by
  intro t ht
  let η : ℝ := min (ODE.halanayRate a b r α) β
  have hξ_step : ∀ ξ : ℝ, 0 < ξ →
      v t ≤ (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t) := by
    intro ξ hξ
    have htend_ε : Tendsto
        (fun ε : ℝ ↦ (ODE.delayWindowSup v r 0 + ξ) *
          Real.exp (-perturbedDecayRate a b r α β ε * t))
        (𝓝[>] 0)
        (𝓝 ((ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t))) := by
      have hmap : Continuous (fun μ : ℝ ↦ (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-μ * t)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
      exact (hmap.tendsto η).comp (tendsto_perturbedDecayRate_nhdsGT hb.le hr.le a α β)
    refine ge_of_tendsto htend_ε ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr habα)] with ε hε
    exact (lt_perturbed_exp_bound ha hb hα hβ hr hε.1 hε.2 hξ hv_cont hv_nonneg hdini t ht).le
  have htend_ξ : Tendsto
      (fun ξ : ℝ ↦ (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t))
      (𝓝[>] 0)
      (𝓝 (ODE.delayWindowSup v r 0 * Real.exp (-η * t))) := by
    have hcont : Continuous (fun ξ : ℝ ↦ (ODE.delayWindowSup v r 0 + ξ) * Real.exp (-η * t)) :=
      (continuous_const.add continuous_id).mul continuous_const
    simpa only [add_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend_ξ ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  exact hξ_step ξ hξ

/-- **Perturbed Halanay-type delay differential inequality**: let $a, b, \alpha, \beta, r > 0$
satisfy $b + \alpha < a$, and let $v : [-r, \infty) \to [0, \infty)$ be continuous on $[-r, \infty)$
and satisfy
$D^+ v(t) \le -a v(t) + b \sup_{-r \le s \le 0} v(t + s) + \alpha \|v_0\|_r e^{-\beta t}$ for all
$t \ge 0$, where $\|v_0\|_r = \sup_{-r \le s \le 0} v(s)$. Then
$v(t) \le \|v_0\|_r e^{-\min\{\lambda, \beta\} t}$ for all $t \ge 0$, where $\lambda > 0$ is the
unique root of $a = b e^{\lambda r} + \lambda + \alpha$. -/
theorem perturbed_halanay_inequality {a b α β r : ℝ} {v : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (habα : b + α < a)
    (hv_cont : ContinuousOn v (Set.Ici (-r)))
    (hv_nonneg : ∀ t ∈ Set.Ici (-r), 0 ≤ v t)
    (hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * ODE.delayWindowSup v r t +
        α * ODE.delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t ∈ Set.Ici (0 : ℝ),
      v t ≤ ODE.delayWindowSup v r 0 *
        Real.exp (-min (ODE.halanayRate a b r α) β * t) :=
  perturbed_halanay_inequality_Ioi ha hb hα hβ hr habα hv_cont hv_nonneg
    fun s hs ↦ hdini s (Ioi_subset_Ici_self hs)

/-- **Perturbed Halanay-type delay differential inequality (explicit characteristic-root and `sSup`
form)**: if $a, b, \alpha, \beta, r > 0$ satisfy $b + \alpha < a$, $\lambda \in \mathbb{R}$ solves
$b e^{\lambda r} + \lambda + \alpha = a$, and $v$ is continuous and nonnegative on $[-r, \infty)$
with
$D^+ v(t) \le -a v(t) + b \sup_{s \in [-r, 0]} v(t + s) + \alpha (\sup_{s \in [-r, 0]} v(s))
e^{-\beta t}$ for all $t \ge 0$, then $\lambda > 0$ and
$v(t) \le (\sup_{s \in [-r, 0]} v(s)) e^{-\min\{\lambda, \beta\} t}$ for all $t \ge 0$. -/
theorem perturbed_halanay_inequality_of_char_root {a b α β r lam : ℝ} {v : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r)
    (habα : b + α < a)
    (hlam : b * Real.exp (lam * r) + lam + α = a)
    (hv_cont : ContinuousOn v (Set.Ici (-r)))
    (hv_nonneg : ∀ t ∈ Set.Ici (-r), 0 ≤ v t)
    (hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * sSup ((fun s ↦ v (t + s)) '' Set.Icc (-r) 0) +
        α * sSup (v '' Set.Icc (-r) 0) * Real.exp (-β * t) : ℝ) : EReal)) :
    0 < lam ∧ ∀ t ∈ Set.Ici (0 : ℝ),
      v t ≤ sSup (v '' Set.Icc (-r) 0) * Real.exp (-min lam β * t) := by
  have hchar : ODE.halanayCharFun b r α lam = a := by
    rw [ODE.halanayCharFun_def]; exact hlam
  have hrate : ODE.halanayRate a b r α = lam := ODE.halanayRate_eq_of_eq hb.le hr.le hchar
  have hlam_pos : 0 < lam := hrate ▸ ODE.halanayRate_pos hb.le hr.le habα
  refine ⟨hlam_pos, fun t ht ↦ ?_⟩
  have hmain := perturbed_halanay_inequality ha hb hα hβ hr habα hv_cont hv_nonneg
    (fun u hu ↦ by
      rw [ODE.delayWindowSup_def, ODE.delayWindowSup_zero_time]
      exact hdini u hu) t ht
  rwa [ODE.delayWindowSup_zero_time, hrate] at hmain

/-! ### Part 5: Clarification of Technical Proof Gaps in `[KZ2023]` -/

/-- **First proof-gap clarification**: at any contact time $t^*$ where
$v(t^*) = c e^{-\eta t^*}$ (with $0 \le r$), the shift $s = 0 \in [-r, 0]$ attains pointwise
equality $v(t^* + 0) = c e^{-\eta (t^* + 0)}$, so pointwise strict domination across $[-r, 0]$
cannot hold. -/
theorem contact_pointwise_eq_at_zero_shift {v : ℝ → ℝ} {r c η tStar : ℝ}
    (hr : 0 ≤ r) (hv : v tStar = c * Real.exp (-η * tStar)) :
    (0 : ℝ) ∈ Set.Icc (-r) 0 ∧
      v (tStar + 0) = c * Real.exp (-η * (tStar + 0)) ∧
      ¬ ∀ s ∈ Set.Icc (-r) 0, v (tStar + s) < c * Real.exp (-η * (tStar + s)) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) 0 := right_mem_Icc.mpr (neg_nonpos.mpr hr)
  have heq0 : v (tStar + 0) = c * Real.exp (-η * (tStar + 0)) := by
    simpa only [add_zero] using hv
  exact ⟨h0_mem, heq0, fun hlt ↦ lt_irrefl _ (heq0 ▸ hlt 0 h0_mem)⟩

/-- For $w(t) = -|t|$, the upper right Dini derivative at $t = 0$ equals $-1$. -/
theorem upperRightDini_neg_abs_zero :
    Real.upperRightDini (fun t : ℝ ↦ -|t|) 0 = (-1 : EReal) := by
  have hderiv : HasDerivWithinAt (fun t : ℝ ↦ -|t|) (-1 : ℝ) (Set.Ioi 0) 0 :=
    (hasDerivWithinAt_id (0 : ℝ) (Set.Ioi 0)).neg.congr
      (fun t (ht : 0 < t) ↦ by simp [abs_of_pos ht]) (by simp)
  exact Real.upperRightDini_eq_of_hasDerivWithinAt_Ioi hderiv

/-- The function $w(t) = -|t|$ is strictly increasing on $(-\infty, 0]$. -/
theorem strictMonoOn_neg_abs_Iic : StrictMonoOn (fun t : ℝ ↦ -|t|) (Set.Iic 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  dsimp only
  rw [abs_of_nonpos ht₁, abs_of_nonpos ht₂, neg_neg, neg_neg]
  exact hlt

/-- The function $w(t) = -|t|$ is strictly increasing on $(-\infty, 0)$. -/
theorem strictMonoOn_neg_abs_Iio : StrictMonoOn (fun t : ℝ ↦ -|t|) (Set.Iio 0) :=
  strictMonoOn_neg_abs_Iic.mono Iio_subset_Iic_self

/-- **Second proof-gap counterexample ($w(t) = -|t|$)**: $w(t) = -|t|$ is continuous on
$\mathbb{R}$, satisfies $w(0) = 0$, $w(t) < 0$ for all $t < 0$, and $D^+ w(0) = -1 < 0$, yet $w$ is
strictly increasing on $(-\infty, 0)$ and fails to be nonincreasing on $(-\delta, \delta)$ for
every $\delta > 0$. -/
theorem kz2023_dini_sign_counterexample :
    let w : ℝ → ℝ := fun t ↦ -|t|
    Continuous w ∧
      w 0 = 0 ∧
      (∀ t < 0, w t < 0) ∧
      Real.upperRightDini w 0 = (-1 : EReal) ∧
      StrictMonoOn w (Set.Iio 0) ∧
      ∀ δ > 0, ¬ AntitoneOn w (Set.Ioo (-δ) δ) := by
  intro w
  refine ⟨continuous_abs.neg, by simp [w], fun t ht ↦ ?_, upperRightDini_neg_abs_zero,
    strictMonoOn_neg_abs_Iio, fun δ hδ hanti ↦ ?_⟩
  · simp only [w, neg_lt_zero, abs_pos]
    exact ht.ne
  · have hmem₁ : -δ / 2 ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have hmem₂ : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have hle := hanti hmem₁ hmem₂ (by linarith)
    have hw_neg : w (-δ / 2) = -δ / 2 := by
      dsimp only [w]
      rw [abs_of_neg (by linarith)]
      ring
    have hw0 : w 0 = 0 := by simp [w]
    linarith

/-! ### Part 6: Non-Degenerate Intended-Domain Witnesses and Rate-Retention Sharpness -/

/-- **Decay-rate retention sharpness witness**: for $a = 6$, $b = 1$, $\alpha = 2$, $\beta = 1$,
$r = 1$, and $v(t) = e^{-t}$, all hypotheses of `perturbed_halanay_inequality` hold simultaneously,
$\|v_0\|_1 > 0$, $\lambda = \mathrm{halanayRate}(6, 1, 1, 2) > 1 = \beta$ so
$\min\{\lambda, \beta\} = 1$, $v(t) \le \|v_0\|_1 e^{-\min\{\lambda, \beta\} t}$ holds for all
$t \ge 0$, yet there exists $t \ge 0$ with $\|v_0\|_1 e^{-\lambda t} < v(t)$, demonstrating that
the forcing decay rate $\beta$ cannot be dropped from $\min\{\lambda, \beta\}$. -/
theorem forcing_rate_retention_sharpness :
    let v : ℝ → ℝ := fun t ↦ Real.exp (-t)
    ContinuousOn v (Set.Ici (-1)) ∧
      (∀ t ∈ Set.Ici (-1 : ℝ), 0 ≤ v t) ∧
      0 < ODE.delayWindowSup v 1 0 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
        ((-6 * v t + 1 * ODE.delayWindowSup v 1 t +
          2 * ODE.delayWindowSup v 1 0 * Real.exp (-1 * t) : ℝ) : EReal)) ∧
      1 < ODE.halanayRate 6 1 1 2 ∧
      min (ODE.halanayRate 6 1 1 2) 1 = 1 ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        v t ≤ ODE.delayWindowSup v 1 0 * Real.exp (-min (ODE.halanayRate 6 1 1 2) 1 * t)) ∧
      ∃ t ∈ Set.Ici (0 : ℝ),
        ODE.delayWindowSup v 1 0 * Real.exp (-ODE.halanayRate 6 1 1 2 * t) < v t := by
  intro v
  have hv_cont : ContinuousOn v (Set.Ici (-1)) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hv_nonneg : ∀ t ∈ Set.Ici (-1 : ℝ), 0 ≤ v t := fun t _ ↦ (Real.exp_pos (-t)).le
  have hv_form : v = fun s ↦ 1 * Real.exp (-1 * s) := by ext s; simp [v]
  have hsup : ∀ t : ℝ, ODE.delayWindowSup v 1 t = Real.exp 1 * Real.exp (-t) := by
    intro t
    rw [hv_form, delayWindowSup_exp_barrier_eq zero_le_one zero_le_one zero_le_one t]
    simp only [one_mul, mul_one, neg_mul]
  have hsup0 : ODE.delayWindowSup v 1 0 = Real.exp 1 := by simpa using hsup 0
  have hsup0_pos : 0 < ODE.delayWindowSup v 1 0 := hsup0 ▸ Real.exp_pos 1
  have hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-6 * v t + 1 * ODE.delayWindowSup v 1 t +
        2 * ODE.delayWindowSup v 1 0 * Real.exp (-1 * t) : ℝ) : EReal) := by
    intro t _
    have hd : HasDerivAt v (-Real.exp (-t)) t := by simpa using (hasDerivAt_id t).neg.exp
    rw [Real.upperRightDini_eq_of_hasDerivAt hd, hsup t, hsup0, EReal.coe_le_coe_iff]
    have hexp1_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    dsimp only [v]
    simp only [neg_mul, one_mul]
    nlinarith
  have hrate_gt : 1 < ODE.halanayRate 6 1 1 2 := by
    rw [← (ODE.strictMono_halanayCharFun zero_le_one zero_le_one 2).lt_iff_lt,
      ODE.halanayCharFun_halanayRate zero_le_one zero_le_one, ODE.halanayCharFun_def]
    simp only [one_mul]
    linarith [Real.exp_one_lt_three]
  have hmin : min (ODE.halanayRate 6 1 1 2) 1 = 1 := min_eq_right hrate_gt.le
  have hbound := perturbed_halanay_inequality (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hv_cont hv_nonneg hdini
  refine ⟨hv_cont, hv_nonneg, hsup0_pos, hdini, hrate_gt, hmin, hbound, ?_⟩
  let lam : ℝ := ODE.halanayRate 6 1 1 2
  have hdiff_pos : 0 < lam - 1 := sub_pos.mpr hrate_gt
  let t₁ : ℝ := 2 / (lam - 1)
  have ht₁_pos : 0 < t₁ := div_pos zero_lt_two hdiff_pos
  refine ⟨t₁, ht₁_pos.le, ?_⟩
  have hmul : (lam - 1) * t₁ = 2 := mul_div_cancel₀ 2 hdiff_pos.ne'
  have hexp_lt : Real.exp (1 + -lam * t₁) < Real.exp (-t₁) :=
    Real.exp_lt_exp.mpr (by linarith)
  rwa [hsup0, ← Real.exp_add]

/-- **Characteristic-rate-limited witness**: for $a = 4$, $b = 1$, $\alpha = 1$, $\beta = 2$,
$r = 1$, and $v(t) = e^{-4 t}$, all hypotheses of `perturbed_halanay_inequality` hold
simultaneously with $0 < \lambda = \mathrm{halanayRate}(4, 1, 1, 1) < 2 = \beta$, so the active
decay rate is $\min\{\lambda, \beta\} = \lambda$. -/
theorem characteristic_rate_limited_witness :
    let v : ℝ → ℝ := fun t ↦ Real.exp (-4 * t)
    ContinuousOn v (Set.Ici (-1)) ∧
      (∀ t ∈ Set.Ici (-1 : ℝ), 0 ≤ v t) ∧
      0 < ODE.delayWindowSup v 1 0 ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
        ((-4 * v t + 1 * ODE.delayWindowSup v 1 t +
          1 * ODE.delayWindowSup v 1 0 * Real.exp (-2 * t) : ℝ) : EReal)) ∧
      0 < ODE.halanayRate 4 1 1 1 ∧
      ODE.halanayRate 4 1 1 1 < 2 ∧
      min (ODE.halanayRate 4 1 1 1) 2 = ODE.halanayRate 4 1 1 1 ∧
      (∀ t ∈ Set.Ici (0 : ℝ),
        v t ≤ ODE.delayWindowSup v 1 0 * Real.exp (-min (ODE.halanayRate 4 1 1 1) 2 * t)) := by
  intro v
  have hv_cont : ContinuousOn v (Set.Ici (-1)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hv_nonneg : ∀ t ∈ Set.Ici (-1 : ℝ), 0 ≤ v t := fun t _ ↦ (Real.exp_pos (-4 * t)).le
  have hv_form : v = fun s ↦ 1 * Real.exp (-4 * s) := by ext s; simp [v]
  have hsup : ∀ t : ℝ, ODE.delayWindowSup v 1 t = Real.exp 4 * Real.exp (-4 * t) := by
    intro t
    rw [hv_form, delayWindowSup_exp_barrier_eq zero_le_one (by norm_num) zero_le_one t]
    simp only [mul_one]
  have hsup0 : ODE.delayWindowSup v 1 0 = Real.exp 4 := by simpa using hsup 0
  have hsup0_pos : 0 < ODE.delayWindowSup v 1 0 := hsup0 ▸ Real.exp_pos 4
  have hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-4 * v t + 1 * ODE.delayWindowSup v 1 t +
        1 * ODE.delayWindowSup v 1 0 * Real.exp (-2 * t) : ℝ) : EReal) := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -4 * s) (-4) t := by
      simpa using (hasDerivAt_id t).const_mul (-4)
    have hd : HasDerivAt v (-4 * Real.exp (-4 * t)) t := by
      convert h1.exp using 1; ring
    rw [Real.upperRightDini_eq_of_hasDerivAt hd, hsup t, hsup0, EReal.coe_le_coe_iff]
    have hpos1 : 0 < Real.exp 4 * Real.exp (-4 * t) := mul_pos (Real.exp_pos 4) (Real.exp_pos _)
    have hpos2 : 0 < Real.exp 4 * Real.exp (-2 * t) := mul_pos (Real.exp_pos 4) (Real.exp_pos _)
    dsimp only [v]
    linarith
  have hrate_pos : 0 < ODE.halanayRate 4 1 1 1 :=
    ODE.halanayRate_pos zero_le_one zero_le_one (by norm_num)
  have hrate_lt : ODE.halanayRate 4 1 1 1 < 2 := by
    rw [← (ODE.strictMono_halanayCharFun zero_le_one zero_le_one 1).lt_iff_lt,
      ODE.halanayCharFun_halanayRate zero_le_one zero_le_one, ODE.halanayCharFun_def]
    have hexp2 : 1 < Real.exp (2 * 1) := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hmin : min (ODE.halanayRate 4 1 1 1) 2 = ODE.halanayRate 4 1 1 1 :=
    min_eq_left hrate_lt.le
  have hbound := perturbed_halanay_inequality (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hv_cont hv_nonneg hdini
  exact ⟨hv_cont, hv_nonneg, hsup0_pos, hdini, hrate_pos, hrate_lt, hmin, hbound⟩

end Papers.arxiv_2608_30885

end
