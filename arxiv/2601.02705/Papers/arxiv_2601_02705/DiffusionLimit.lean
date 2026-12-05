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

public import PaperLib.Probability.CentralLimitTheorem.MgfConvergence
public import Papers.arxiv_2601_02705.LimitDensity
public import Papers.arxiv_2601_02705.Mgf

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Heavy-Traffic Diffusion Limit for the Stationary Distribution

This module proves the main diffusion limit theorem (`Theorem 3.1` of `arXiv:2601.02705v1`) in
standard Lean axioms: convergence of the scaled component and total moment-generating
functions $\varphi_{i,j}^{(n)}(\theta) \to \varphi_{i,j}(\theta)$ and
$\varphi^{(n)}(\theta) \to \varphi(\theta)$ on an open neighborhood of $0$, and weak convergence
of the scaled stationary queue-length law $\nu^{(n)} \Rightarrow \nu$.

## Main declarations

- `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_varphiComp11`,
  `tendsto_varphiComp21`, `tendsto_varphiComp12`, `tendsto_varphiComp22`,
  `tendsto_varphiTotal`: componentwise and total MGF convergence under diffusion scaling.
- `Papers.arxiv_2601_02705.mgfIntervalRadius`: open radius $\delta > 0$ around $0$ for MGF
  convergence.
- `Papers.arxiv_2601_02705.IsHeavyTraffic.tendsto_scaledQueueLengthProbMeasure`,
  `tendstoInDistribution_scaledQueueLengthRV`,
  `tendsto_integral_scaledQueueLengthMeasure`,
  `tendsto_scaledQueueLengthMeasure_of_null_frontier`: Theorem 3.1 (`thr:main`) — weak
  convergence of $\nu^{(n)}$ to the limiting density law $\nu$.

## Source correspondence

* `main_all_2026_1_6_arxiv.tex` (`arXiv:2601.02705v1`):
  - Section 3 (`thr:main`, `rem:exp uni`): `tendsto_scaledQueueLengthProbMeasure`,
    `tendstoInDistribution_scaledQueueLengthRV`.
  - Section 4 (`\eqn{varphi n 11}`, `\eqn{comp 21}`–`\eqn{comp 22}`): component MGF convergence.
  - Appendix B (`app:det comp`): `tendsto_varphiComp21`.

## Formalization notes

In Section 4 of `arXiv:2601.02705v1`, `\eqn{varphi n 11}` (line 533) writes exponent
$\ell_d^{(n)} + 1$ instead of $\ell_d^{(n)}$ (see `Errata.lean`), and `\eqn{lim nu i,j}`
(lines 520 and 678) states Borel setwise convergence rather than continuity-set convergence
(formalized in `ComponentConvergence.lean`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2601_02705

/-! ### 1. Basic parameter and heavy-traffic helper lemmas -/

lemma diffLimitNormConst_eq_limitC0 (lam1Til mu2Til ldTil luTil b1 b2 : ℝ) :
    diffLimitNormConst lam1Til mu2Til ldTil luTil b1 b2 =
      limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) := rfl

private lemma eventually_sqrt_pos_loc : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < Real.sqrt n :=
  (eventually_ge_atTop 1).mono fun _ hn ↦ Real.sqrt_pos.mpr (by exact_mod_cast hn)

private lemma eventually_sqrt_ne_zero_loc : ∀ᶠ n : ℕ in atTop, Real.sqrt n ≠ 0 :=
  eventually_sqrt_pos_loc.mono fun _ h ↦ h.ne'

private lemma tendsto_sqrt_atTop_loc : Tendsto (fun n : ℕ ↦ Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma tendsto_one_div_sqrt_zero_loc :
    Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.sqrt n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_sqrt_atTop_loc

private lemma tendsto_ite_const_loc {α β : Type*} {l : Filter α} [TopologicalSpace β]
    {P : α → Prop} [DecidablePred P] {f g : α → β} {L : β}
    (hf : Tendsto f l (𝓝 L)) (hg : Tendsto g l (𝓝 L)) :
    Tendsto (fun x ↦ if P x then f x else g x) l (𝓝 L) := by
  rw [tendsto_nhds] at hf hg ⊢
  intro s hs hLs
  filter_upwards [hf s hs hLs, hg s hs hLs] with x hfx hgx
  by_cases hP : P x
  · simpa [hP] using hfx
  · simpa [hP] using hgx

section HelperLimits

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

/-- Convergence of $\sqrt{n}\,\pi^{(n)}(0, 1)$ directly for `Stationary.piZero`. -/
theorem IsHeavyTraffic.tendsto_sqrt_mul_piZero
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n))
      atTop (𝓝 (limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
        (if b1 ≠ 0 then b1 * (Real.exp (b1 * (luTil - ldTil)) - 1) else 1))) := by
  rw [← diffLimitNormConst_eq_limitC0]
  refine h.tendsto_sqrt_mul_piZeroClosed.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only
  rw [piZero_eq_piZeroClosed (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn) (h.mu1_pos hn)
    (h.rho2_lt_one hn)]

lemma IsHeavyTraffic.tendsto_ld_add_one_div_sqrt
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ ((ℓd n + 1 : ℕ) : ℝ) / Real.sqrt n) atTop (𝓝 ldTil) := by
  simpa using (h.tendsto_ld_div_sqrt.add tendsto_one_div_sqrt_zero_loc).congr fun n ↦ by ring

lemma IsHeavyTraffic.tendsto_ld_sub_one_div_sqrt
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ ((ℓd n - 1 : ℕ) : ℝ) / Real.sqrt n) atTop (𝓝 ldTil) := by
  have hlim : Tendsto (fun n : ℕ ↦ (ℓd n : ℝ) / Real.sqrt n - 1 / Real.sqrt n) atTop
      (𝓝 ldTil) := by
    simpa using h.tendsto_ld_div_sqrt.sub tendsto_one_div_sqrt_zero_loc
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  dsimp only; rw [Nat.cast_sub (h.ld_pos hn), Nat.cast_one]; ring

lemma IsHeavyTraffic.tendsto_lu_add_two_div_sqrt
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ ((ℓu n + 2 : ℕ) : ℝ) / Real.sqrt n) atTop (𝓝 luTil) := by
  simpa using (h.tendsto_lu_div_sqrt.add
    (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop_loc :
      Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt n) atTop (𝓝 0))).congr fun n ↦ by
    ring

lemma IsHeavyTraffic.tendsto_lu_sub_ld_add_one_div_sqrt
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦ ((ℓu n - ℓd n + 1 : ℕ) : ℝ) / Real.sqrt n) atTop
      (𝓝 (luTil - ldTil)) := by
  have hlim : Tendsto (fun n : ℕ ↦ ((ℓu n - ℓd n + 2 : ℕ) : ℝ) / Real.sqrt n - 1 / Real.sqrt n)
      atTop (𝓝 (luTil - ldTil)) := by
    simpa using h.tendsto_lu_sub_ld_add_two_div_sqrt.sub tendsto_one_div_sqrt_zero_loc
  refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have := h.ld_lt_lu hn
  rw [show ℓu n - ℓd n + 2 = (ℓu n - ℓd n + 1) + 1 by omega, Nat.cast_add, Nat.cast_one]
  ring

lemma IsHeavyTraffic.tendsto_sqrt_mul_one_sub_exp_div_sqrt (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - Real.exp (θ / Real.sqrt n))) atTop (𝓝 (-θ)) := by
  simpa [mul_sub, neg_sub] using (tendsto_sqrt_mul_exp_div_sqrt_sub_one θ).neg

lemma IsHeavyTraffic.tendsto_sqrt_mul_one_sub_rho1_mul_exp
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - rho1 (lam1 n) (mu1 n) * Real.exp (θ / Real.sqrt n)))
      atTop (𝓝 (-(θ + b1))) := by
  have hsum := h.tendsto_sqrt_mul_one_sub_rho1.sub
    (h.tendsto_rho1.mul (tendsto_sqrt_mul_exp_div_sqrt_sub_one θ))
  rw [one_mul, show -b1 - θ = -(θ + b1) by ring] at hsum
  exact hsum.congr fun n ↦ by ring

lemma IsHeavyTraffic.tendsto_sqrt_mul_one_sub_rho2_mul_exp
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (θ : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n)))
      atTop (𝓝 (-(θ + b2))) := by
  have hsum := h.tendsto_sqrt_mul_one_sub_rho2.sub
    (h.tendsto_rho2.mul (tendsto_sqrt_mul_exp_div_sqrt_sub_one θ))
  rw [one_mul, show -b2 - θ = -(θ + b2) by ring] at hsum
  exact hsum.congr fun n ↦ by ring

/-- Eventually $\rho_2^{(n)} e^{\theta / \sqrt{n}} < 1$ whenever $\theta < -b_2$. -/
theorem IsHeavyTraffic.eventually_rho2_mul_exp_div_sqrt_lt_one
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθ : θ < -b2) :
    ∀ᶠ n in atTop, rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n) < 1 := by
  have hpos : 0 < -(θ + b2) := by linarith
  have hev := (h.tendsto_sqrt_mul_one_sub_rho2_mul_exp θ).eventually (lt_mem_nhds hpos)
  filter_upwards [hev, eventually_sqrt_pos_loc] with n hn hsq
  have hsub : 0 < 1 - rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n) :=
    pos_of_mul_pos_right hn hsq.le
  linarith

/-- Eventually $\rho_1^{(n)} e^{\theta / \sqrt{n}} \neq 1$ whenever $\theta + b_1 \neq 0$. -/
theorem IsHeavyTraffic.eventually_rho1_mul_exp_div_sqrt_ne_one
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθ : θ + b1 ≠ 0) :
    ∀ᶠ n in atTop, rho1 (lam1 n) (mu1 n) * Real.exp (θ / Real.sqrt n) ≠ 1 := by
  have hne := (h.tendsto_sqrt_mul_one_sub_rho1_mul_exp θ).eventually_ne (neg_ne_zero.mpr hθ)
  filter_upwards [hne] with n hn heq
  exact hn (by rw [heq, sub_self, mul_zero])

/-- Eventually $\rho_2^{(n)} e^{\theta / \sqrt{n}} \neq 1$ whenever $\theta + b_2 \neq 0$. -/
theorem IsHeavyTraffic.eventually_rho2_mul_exp_div_sqrt_ne_one
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθ : θ + b2 ≠ 0) :
    ∀ᶠ n in atTop, rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n) ≠ 1 := by
  have hne := (h.tendsto_sqrt_mul_one_sub_rho2_mul_exp θ).eventually_ne (neg_ne_zero.mpr hθ)
  filter_upwards [hne] with n hn heq
  exact hn (by rw [heq, sub_self, mul_zero])

/-- Eventually $e^{\theta / \sqrt{n}}$ satisfies the exponential-moment integrability condition
for `scaledQueueLengthMeasure n` whenever $\theta < -b_2$. -/
theorem IsHeavyTraffic.eventually_integrable_exp_scaledQueueLengthMeasure
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθ : θ < -b2) :
    ∀ᶠ n in atTop,
      Integrable (fun y : ℝ ↦ Real.exp (θ * y))
        (scaledQueueLengthMeasure n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)) := by
  filter_upwards [eventually_ge_atTop 1, h.eventually_rho2_mul_exp_div_sqrt_lt_one hθ]
    with n hn hr2e
  exact (integrable_exp_scaledQueueLengthMeasure_iff n (h.ld_pos hn) (h.ld_lt_lu hn)
    (h.lam1_pos hn) (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) θ).mpr hr2e

/-- Asymptotic limit of $\sqrt{n}\,(\rho_1^{(n)})^{\ell_u^{(n)}} / \phi_n(\ell_u^{(n)} -
\ell_d^{(n)} + 1) \cdot \sqrt{n}\,\pi^{(n)}(0, 1)$, shared by $\varphi_{1,2}^{(n)}$ and
$\varphi_{2,2}^{(n)}$. -/
lemma IsHeavyTraffic.tendsto_n_mul_rho1_pow_div_phiAux_mul_piZero
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦
        Real.sqrt n * (rho1 (lam1 n) (mu1 n) ^ ℓu n /
          phiAux (rho1 (lam1 n) (mu1 n)) (ℓu n - ℓd n + 1)) *
        (Real.sqrt n * piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)))
      atTop (𝓝 (limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * luTil) else (luTil - ldTil)⁻¹))) := by
  have hd : 0 < luTil - ldTil := sub_pos.mpr h.ldTil_lt_luTil
  by_cases hb1 : b1 = 0
  · subst hb1
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    let r1 : ℕ → ℝ := fun n ↦ rho1 (lam1 n) (mu1 n)
    let g : ℕ → ℝ := fun n ↦ r1 n - 1
    let M : ℕ → ℕ := fun n ↦ ℓu n - ℓd n + 2
    let eM : ℕ → ℝ := fun n ↦ binomErrOne (g n) (M n)
    have hg_littleO : g =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
      simpa [g, r1] using h.isLittleO_rho1
    have hg_M : g =o[atTop] (fun n ↦ (1 : ℝ) / (M n : ℝ)) := by
      refine hg_littleO.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨2 * (luTil - ldTil), ?_⟩)
      filter_upwards [eventually_ge_atTop 1, eventually_sqrt_pos_loc,
        h.tendsto_lu_sub_ld_add_two_div_sqrt.eventually_le_const
          (by linarith : luTil - ldTil < 2 * (luTil - ldTil))] with n hn hsq hle
      have hMpos : (0 : ℝ) < (M n : ℝ) := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsq),
        abs_of_pos (div_pos one_pos hMpos)]
      calc
        1 / Real.sqrt n = (M n : ℝ) / Real.sqrt n * (1 / (M n : ℝ)) := by
          field_simp [hsq.ne', hMpos.ne']
        _ ≤ 2 * (luTil - ldTil) * (1 / (M n : ℝ)) := by gcongr
    have heM : Tendsto eM atTop (𝓝 0) := tendsto_binomErrOne
      ((eventually_ge_atTop 1).mono fun n hn ↦ by have := h.ld_lt_lu hn; dsimp [M]; omega) hg_M
    have hL_ratio : Tendsto (fun n : ℕ ↦
        r1 n ^ ℓu n / (((M n : ℝ) / Real.sqrt n) * (1 + eM n)))
        atTop (𝓝 ((luTil - ldTil)⁻¹)) := by
      have hraw : Tendsto (fun n : ℕ ↦
          rho1 (lam1 n) (mu1 n) ^ ℓu n /
            (((ℓu n - ℓd n + 2 : ℕ) : ℝ) / Real.sqrt n * (1 + eM n)))
          atTop (𝓝 (Real.exp (0 * luTil) / ((luTil - ldTil) * (1 + 0)))) :=
        (h.tendsto_rho1_pow_lu.div
          (h.tendsto_lu_sub_ld_add_two_div_sqrt.mul (heM.const_add 1))
          (mul_ne_zero hd.ne' (by norm_num : (1 + 0 : ℝ) ≠ 0))).congr fun _ ↦ rfl
      simpa [r1, M, zero_mul, Real.exp_zero, mul_one, one_div] using hraw
    have hL_eq : Tendsto (fun n : ℕ ↦ r1 n ^ ℓu n / ((M n : ℝ) / Real.sqrt n))
        atTop (𝓝 ((luTil - ldTil)⁻¹)) := by
      have hraw : Tendsto (fun n : ℕ ↦
          rho1 (lam1 n) (mu1 n) ^ ℓu n / (((ℓu n - ℓd n + 2 : ℕ) : ℝ) / Real.sqrt n))
          atTop (𝓝 (Real.exp (0 * luTil) / (luTil - ldTil))) :=
        (h.tendsto_rho1_pow_lu.div h.tendsto_lu_sub_ld_add_two_div_sqrt
          hd.ne').congr fun _ ↦ rfl
      simpa [r1, M, zero_mul, Real.exp_zero, one_div] using hraw
    have hpref : Tendsto (fun n : ℕ ↦
        Real.sqrt n * (r1 n ^ ℓu n / phiAux (r1 n) (ℓu n - ℓd n + 1)))
        atTop (𝓝 ((luTil - ldTil)⁻¹)) := by
      refine (tendsto_ite_const_loc (P := fun n ↦ r1 n ≠ 1) hL_ratio hL_eq).congr' ?_
      filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero_loc,
        (heM.const_add 1).eventually_ne (by norm_num : (1 + 0 : ℝ) ≠ 0)] with n hn hsq he1
      have hMpos : (0 : ℝ) < (M n : ℝ) := by positivity
      split_ifs with hr1
      · have hg0 : g n ≠ 0 := sub_ne_zero.mpr hr1
        have h1r1 : 1 - r1 n = -g n := by dsimp [g]; ring
        have hM_exp : 1 - r1 n ^ M n = -g n * (M n : ℝ) * (1 + eM n) := by
          rw [show r1 n = 1 + g n by dsimp [g]; ring,
            pow_one_add_eq_expand_one (g n) (by have := h.ld_lt_lu hn; dsimp [M]; omega)]
          dsimp [eM]; ring
        rw [phiAux_eq_closed, ite_eq_left hr1, show ℓu n - ℓd n + 1 + 1 = M n from rfl,
          hM_exp, h1r1]
        field_simp [hg0, hMpos.ne', he1, hsq]
      · push Not at hr1
        rw [phiAux_eq_closed, ite_eq_right (not_not.mpr hr1),
          show ((ℓu n - ℓd n + 1 : ℕ) : ℝ) + 1 = (M n : ℝ) by dsimp [M]; push_cast; ring]
        field_simp [hMpos.ne', hsq]
    have htot := hpref.mul h.tendsto_sqrt_mul_piZero
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, mul_one] at htot
    rwa [mul_comm (luTil - ldTil)⁻¹ (limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til))] at htot
  · simp only [ne_eq, hb1, not_false_eq_true, ↓reduceIte]
    have hexp_ne : 1 - Real.exp (b1 * (luTil - ldTil)) ≠ 0 := by
      intro h0
      have heq : Real.exp (b1 * (luTil - ldTil)) = 1 := by linarith
      rw [Real.exp_eq_one_iff] at heq
      rcases mul_eq_zero.mp heq with hz | hz <;> [exact hb1 hz; exact hd.ne' hz]
    have hpref : Tendsto (fun n : ℕ ↦
        Real.sqrt n * (rho1 (lam1 n) (mu1 n) ^ ℓu n /
          phiAux (rho1 (lam1 n) (mu1 n)) (ℓu n - ℓd n + 1)))
        atTop (𝓝 (Real.exp (b1 * luTil) * (-b1) / (1 - Real.exp (b1 * (luTil - ldTil))))) := by
      have hraw := (h.tendsto_rho1_pow_lu.mul h.tendsto_sqrt_mul_one_sub_rho1).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h.tendsto_rho1_pow_lu_sub_ld_add_two) hexp_ne
      refine hraw.congr' ?_
      filter_upwards [eventually_ge_atTop 1, h.rho1_ne_one_eventually hb1] with n hn hr1
      have h1r1 : 1 - rho1 (lam1 n) (mu1 n) ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
      dsimp only [Pi.div_apply]
      rw [phiAux_eq_closed, ite_eq_left hr1, show ℓu n - ℓd n + 1 + 1 = ℓu n - ℓd n + 2 by omega]
      field_simp [h1r1]
    have htot := hpref.mul h.tendsto_sqrt_mul_piZero
    have hlim_eq : (Real.exp (b1 * luTil) * (-b1) / (1 - Real.exp (b1 * (luTil - ldTil)))) *
        (limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
          (if b1 ≠ 0 then b1 * (Real.exp (b1 * (luTil - ldTil)) - 1) else 1)) =
        limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) * (b1 ^ 2 * Real.exp (b1 * luTil)) := by
      rw [ite_eq_left hb1]
      field_simp [hexp_ne]
      ring
    rwa [hlim_eq] at htot

end HelperLimits

/-! ### 2. Component and total MGF convergence $\varphi_{i,j}^{(n)} \to \varphi_{i,j}$ -/

section MgfConvergence

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

/-- Convergence of $\varphi_{1,1}^{(n)}(\theta) \to \varphi_{1,1}(\theta)$ whenever
$\theta + b_1 \neq 0$ or $\theta = 0$. -/
theorem IsHeavyTraffic.tendsto_varphiComp11
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθ : θ + b1 ≠ 0 ∨ θ = 0) :
    Tendsto (fun n ↦ varphiComp11 n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) θ)
      atTop (𝓝 (limitComponentPhi11 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) θ)) := by
  by_cases hθb1 : θ + b1 = 0
  · have hθ0 : θ = 0 := hθ.resolve_left (not_not.mpr hθb1)
    subst hθ0
    have hb1 : b1 = 0 := by linarith
    subst hb1
    let r1 : ℕ → ℝ := fun n ↦ rho1 (lam1 n) (mu1 n)
    let g : ℕ → ℝ := fun n ↦ r1 n - 1
    let eD : ℕ → ℝ := fun n ↦ binomErrOne (g n) (ℓd n)
    have hg_littleO : g =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
      simpa [g, r1] using h.isLittleO_rho1
    have hg_D : g =o[atTop] (fun n ↦ (1 : ℝ) / (ℓd n : ℝ)) := by
      refine hg_littleO.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨2 * ldTil, ?_⟩)
      filter_upwards [eventually_ge_atTop 1, eventually_sqrt_pos_loc,
        h.tendsto_ld_div_sqrt.eventually_le_const
          (by linarith [h.ldTil_pos] : ldTil < 2 * ldTil)] with n hn hsq hle
      have hDpos : (0 : ℝ) < (ℓd n : ℝ) := by exact_mod_cast h.ld_pos hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsq),
        abs_of_pos (div_pos one_pos hDpos)]
      calc
        1 / Real.sqrt n = (ℓd n : ℝ) / Real.sqrt n * (1 / (ℓd n : ℝ)) := by
          field_simp [hsq.ne', hDpos.ne']
        _ ≤ 2 * ldTil * (1 / (ℓd n : ℝ)) := by gcongr
    have heD : Tendsto eD atTop (𝓝 0) :=
      tendsto_binomErrOne ((eventually_ge_atTop 1).mono fun n hn ↦ h.ld_pos hn) hg_D
    have hL_ne : Tendsto (fun n : ℕ ↦
        ((ℓd n : ℝ) / Real.sqrt n * (1 + eD n)) *
          (Real.sqrt n * piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)))
        atTop (𝓝 (limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) * ldTil)) := by
      have hraw := (h.tendsto_ld_div_sqrt.mul (heD.const_add 1)).mul h.tendsto_sqrt_mul_piZero
      simpa [mul_comm, mul_assoc] using hraw
    have hL_eq : Tendsto (fun n : ℕ ↦
        ((ℓd n : ℝ) / Real.sqrt n) *
          (Real.sqrt n * piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)))
        atTop (𝓝 (limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) * ldTil)) := by
      have hraw := h.tendsto_ld_div_sqrt.mul h.tendsto_sqrt_mul_piZero
      simpa [mul_comm, mul_assoc] using hraw
    have hphi : limitComponentPhi11 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) 0 =
        limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) * ldTil := by
      have h0 : limitComponentPhi11 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) 0 =
          ∫ x, Real.exp ((0 : ℝ) * x) * f11 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) x := rfl
      rw [h0]
      simp [integral_f11 h.ldTil_pos.le]
    rw [hphi]
    refine (tendsto_ite_const_loc (P := fun n ↦ r1 n ≠ 1) hL_ne hL_eq).congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero_loc] with n hn hsq
    rw [varphiComp11_eq_psiComp11, zero_div,
      psiComp11_zero (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn) (h.lam2_pos hn)
        (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn)]
    split_ifs with hr1
    · have hg0 : g n ≠ 0 := sub_ne_zero.mpr hr1
      have h1r1 : 1 - r1 n = -g n := by dsimp [g]; ring
      have hD_exp : 1 - r1 n ^ ℓd n = -g n * (ℓd n : ℝ) * (1 + eD n) := by
        rw [show r1 n = 1 + g n by dsimp [g]; ring,
          pow_one_add_eq_expand_one (g n) (h.ld_pos hn)]
        dsimp [eD]; ring
      change ((ℓd n : ℝ) / Real.sqrt n * (1 + eD n)) * (Real.sqrt n * _) = _
      rw [hD_exp, h1r1]
      field_simp [hg0, hsq]
    · field_simp [hsq]
  · have hpow : Tendsto (fun n : ℕ ↦
        (rho1 (lam1 n) (mu1 n) * Real.exp (θ / Real.sqrt n)) ^ (ℓd n))
        atTop (𝓝 (Real.exp ((b1 + θ) * ldTil))) :=
      tendsto_mul_exp_pow_of_tendsto_sqrt_mul θ h.tendsto_sqrt_mul_rho1_sub_one
        h.tendsto_ld_div_sqrt
    have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div
      (h.tendsto_sqrt_mul_one_sub_rho1_mul_exp θ) (neg_ne_zero.mpr hθb1)).mul
      h.tendsto_sqrt_mul_piZero
    rw [limitComponentPhi11_eq h.ldTil_pos.le hθb1]
    have hlim_eq : ((1 - Real.exp ((b1 + θ) * ldTil)) / -(θ + b1)) *
        (limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
          (if b1 ≠ 0 then b1 * (Real.exp (b1 * (luTil - ldTil)) - 1) else 1)) =
        limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
          (if b1 ≠ 0 then b1 * (Real.exp (b1 * (luTil - ldTil)) - 1) else 1) *
          ((Real.exp ((θ + b1) * ldTil) - 1) / (θ + b1)) := by
      rw [show (b1 + θ) * ldTil = (θ + b1) * ldTil by ring]
      field_simp [hθb1]; ring
    rw [hlim_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero_loc,
      h.eventually_rho1_mul_exp_div_sqrt_ne_one hθb1] with n hn hsq hre
    dsimp only [Pi.div_apply]
    rw [varphiComp11_eq_psiComp11,
      psiComp11_eq_of_mul_exp_ne_one (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn)
        (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) hre]
    field_simp [hsq]

/-- Convergence of $\varphi_{2,2}^{(n)}(\theta) \to \varphi_{2,2}(\theta)$ for every
$\theta < -b_2$. -/
theorem IsHeavyTraffic.tendsto_varphiComp22
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθ : θ < -b2) :
    Tendsto (fun n ↦ varphiComp22 n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) θ)
      atTop (𝓝 (limitComponentPhi22 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) θ)) := by
  have hθb2_ne : θ + b2 ≠ 0 := by linarith
  have hb2_ne : b2 ≠ 0 := h.b2_neg.ne
  have hpow_u : Tendsto (fun n : ℕ ↦ Real.exp ((θ / Real.sqrt n) * ((ℓu n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (Real.exp (θ * luTil))) := by
    have hlim := tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_lu_add_one_div_sqrt
    refine hlim.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm ((ℓu n + 1 : ℕ) : ℝ) (θ / Real.sqrt n)]
  have hfac := (((h.tendsto_n_mul_rho1_pow_div_phiAux_mul_piZero.mul
      (((tendsto_const_nhds (x := (1 : ℝ))).sub h.tendsto_rho2_pow_lu_sub_ld_add_two).div
        h.tendsto_sqrt_mul_one_sub_rho2 (neg_ne_zero.mpr hb2_ne))).mul
      h.tendsto_rho12).mul hpow_u).div
      (h.tendsto_sqrt_mul_one_sub_rho2_mul_exp θ) (neg_ne_zero.mpr hθb2_ne)
  rw [limitComponentPhi22_eq hθ]
  have hlim_eq : limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
        (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * luTil) else (luTil - ldTil)⁻¹) *
        ((1 - Real.exp (b2 * (luTil - ldTil))) / -b2) *
        rho12 lam1Til mu2Til * Real.exp (θ * luTil) / -(θ + b2) =
      if b1 ≠ 0 then
        limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) * rho12 lam1Til mu2Til / b2 * b1 ^ 2 *
          Real.exp (b1 * luTil) * (1 - Real.exp (b2 * (luTil - ldTil))) *
          (Real.exp (θ * luTil) / (θ + b2))
      else
        limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) * rho12 lam1Til mu2Til /
          (b2 * (luTil - ldTil)) * (1 - Real.exp (b2 * (luTil - ldTil))) *
          (Real.exp (θ * luTil) / (θ + b2)) := by
    by_cases hb1 : b1 = 0
    · rw [ite_eq_right (not_not.mpr hb1), ite_eq_right (not_not.mpr hb1)]
      have hld_ne : luTil - ldTil ≠ 0 := (sub_pos.mpr h.ldTil_lt_luTil).ne'
      field_simp [hb2_ne, hθb2_ne, hld_ne]
    · rw [ite_eq_left hb1, ite_eq_left hb1]
      field_simp [hb2_ne, hθb2_ne]
  rw [hlim_eq] at hfac
  refine hfac.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero_loc,
    h.eventually_rho2_mul_exp_div_sqrt_lt_one hθ] with n hn hsq hr2e
  dsimp only [Pi.div_apply]
  rw [varphiComp22_eq_psiComp22,
    psiComp22_eq_tsum (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn) (h.lam2_pos hn)
      (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) hr2e]
  have hr2_nn : 0 ≤ rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n) :=
    mul_nonneg (h.rho2_pos hn).le (Real.exp_pos _).le
  rw [tsum_geometric_of_lt_one hr2_nn hr2e]
  have h1r2 : 1 - rho2 (lam2 n) (mu2 n) ≠ 0 := (sub_pos.mpr (h.rho2_lt_one hn)).ne'
  have h1r2e : 1 - rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n) ≠ 0 :=
    (sub_pos.mpr hr2e).ne'
  field_simp [hsq, h1r2, h1r2e]

private lemma psiComp12_eq_of_ne_zero {ℓd ℓu : ℕ} (hℓd : 0 < ℓd) (hℓ : ℓd < ℓu)
    {lam1 lam2 mu1 mu2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    (hmu1 : 0 < mu1) (hmu2 : 0 < mu2) (hr2 : rho2 lam2 mu2 < 1)
    {θ : ℝ} (hθ : θ ≠ 0) (hr2e : rho2 lam2 mu2 * Real.exp θ ≠ 1) :
    psiComp12 ℓd ℓu lam1 lam2 mu1 mu2 θ =
      (rho1 lam1 mu1 ^ ℓu / phiAux (rho1 lam1 mu1) (ℓu - ℓd + 1)) *
        (rho12 lam1 mu2 / (1 - rho2 lam2 mu2)) *
        ((Real.exp (θ * (ℓd : ℝ)) - Real.exp (θ * ((ℓu + 1 : ℕ) : ℝ))) / (1 - Real.exp θ) -
          Real.exp (θ * ((ℓd - 1 : ℕ) : ℝ)) *
            ((rho2 lam2 mu2 * Real.exp θ - (rho2 lam2 mu2 * Real.exp θ) ^ (ℓu - ℓd + 2)) /
              (1 - rho2 lam2 mu2 * Real.exp θ))) *
        piZero ℓd ℓu lam1 lam2 mu1 mu2 := by
  by_cases hr1 : rho1 lam1 mu1 = 1
  · rw [psiComp12_eq_of_rho1_eq_one hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hr1 hθ hr2e, hr1, one_pow,
      phiAux_eq_closed, ite_eq_right (not_not.mpr rfl)]
    have hden : ((ℓu - ℓd + 1 : ℕ) : ℝ) + 1 = ((ℓu - ℓd + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hden, div_mul_div_comm, one_mul]
  · rw [psiComp12_eq_of_rho1_ne_one hℓd hℓ hlam1 hlam2 hmu1 hmu2 hr2 hr1 hθ hr2e,
      phiAux_eq_closed, ite_eq_left hr1, show ℓu - ℓd + 1 + 1 = ℓu - ℓd + 2 by omega]
    have hpow_eq : rho1 lam1 mu1 ^ ℓu * (1 - rho1 lam1 mu1) =
        rho1 lam1 mu1 ^ ℓu - rho1 lam1 mu1 ^ (ℓu + 1) := by rw [pow_succ]; ring
    rw [div_div_eq_mul_div, div_mul_div_comm, hpow_eq,
      mul_comm (rho1 lam1 mu1 ^ ℓu - rho1 lam1 mu1 ^ (ℓu + 1)) (rho12 lam1 mu2)]

/-- Convergence of $\varphi_{1,2}^{(n)}(\theta) \to \varphi_{1,2}(\theta)$ for every
$\theta$ with $\theta + b_2 \neq 0$. -/
theorem IsHeavyTraffic.tendsto_varphiComp12
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθ : θ + b2 ≠ 0) :
    Tendsto (fun n ↦ varphiComp12 n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) θ)
      atTop (𝓝 (limitComponentPhi12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) θ)) := by
  have hb2_ne : b2 ≠ 0 := h.b2_neg.ne
  have hθb2_ne : θ + b2 ≠ 0 := hθ
  have hd : 0 < luTil - ldTil := sub_pos.mpr h.ldTil_lt_luTil
  by_cases hθ0 : θ = 0
  · subst hθ0
    have h2 : Tendsto (fun n : ℕ ↦ (rho2 (lam2 n) (mu2 n) -
          rho2 (lam2 n) (mu2 n) ^ (ℓu n - ℓd n + 2)) /
          (Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n))))
        atTop (𝓝 ((1 - Real.exp (b2 * (luTil - ldTil))) / (-b2))) :=
      (h.tendsto_rho2.sub h.tendsto_rho2_pow_lu_sub_ld_add_two).div
        h.tendsto_sqrt_mul_one_sub_rho2 (neg_ne_zero.mpr hb2_ne)
    have hmid : Tendsto (fun n : ℕ ↦
        (((ℓu n - ℓd n + 1 : ℕ) : ℝ) / Real.sqrt n -
          (rho2 (lam2 n) (mu2 n) - rho2 (lam2 n) (mu2 n) ^ (ℓu n - ℓd n + 2)) /
            (Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n)))) /
          (Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n))))
        atTop (𝓝 (((luTil - ldTil) - (1 - Real.exp (b2 * (luTil - ldTil))) / (-b2)) / (-b2))) :=
      (h.tendsto_lu_sub_ld_add_one_div_sqrt.sub h2).div
        h.tendsto_sqrt_mul_one_sub_rho2 (neg_ne_zero.mpr hb2_ne)
    have htot := (h.tendsto_n_mul_rho1_pow_div_phiAux_mul_piZero.mul hmid).mul h.tendsto_rho12
    have hphi : limitComponentPhi12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) 0 =
        (limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) * rho12 lam1Til mu2Til / b2) *
          (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * luTil) else (luTil - ldTil)⁻¹) *
          ((Real.exp (b2 * (luTil - ldTil)) - 1) / b2 - (luTil - ldTil)) := by
      have h0 : limitComponentPhi12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) 0 =
          ∫ x, Real.exp ((0 : ℝ) * x) * f12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) x := rfl
      rw [h0]
      simpa using integral_f12 h.ldTil_lt_luTil h.b2_neg
        (b1 := b1) (r12 := rho12 lam1Til mu2Til)
    rw [hphi]
    have hlim_eq : limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
          (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * luTil) else (luTil - ldTil)⁻¹) *
          ((luTil - ldTil - (1 - Real.exp (b2 * (luTil - ldTil))) / -b2) / -b2) *
          rho12 lam1Til mu2Til =
        limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) * rho12 lam1Til mu2Til / b2 *
          (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * luTil) else (luTil - ldTil)⁻¹) *
          ((Real.exp (b2 * (luTil - ldTil)) - 1) / b2 - (luTil - ldTil)) := by
      field_simp [hb2_ne]; ring
    rw [hlim_eq] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero_loc] with n hn hsq
    rw [varphiComp12_eq_psiComp12, zero_div,
      psiComp12_zero (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn) (h.lam2_pos hn)
        (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn)]
    have h1r2 : 1 - rho2 (lam2 n) (mu2 n) ≠ 0 := (sub_pos.mpr (h.rho2_lt_one hn)).ne'
    field_simp [hsq, h1r2]
  · have he_ld : Tendsto (fun n : ℕ ↦ Real.exp ((θ / Real.sqrt n) * (ℓd n : ℝ)))
        atTop (𝓝 (Real.exp (θ * ldTil))) := by
      have hlim := tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_ld_div_sqrt
      refine hlim.congr fun n ↦ ?_
      rw [← Real.exp_nat_mul, mul_comm (ℓd n : ℝ) (θ / Real.sqrt n)]
    have he_ld1 : Tendsto (fun n : ℕ ↦ Real.exp ((θ / Real.sqrt n) * ((ℓd n - 1 : ℕ) : ℝ)))
        atTop (𝓝 (Real.exp (θ * ldTil))) := by
      have hlim := tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_ld_sub_one_div_sqrt
      refine hlim.congr fun n ↦ ?_
      rw [← Real.exp_nat_mul, mul_comm ((ℓd n - 1 : ℕ) : ℝ) (θ / Real.sqrt n)]
    have he_lu1 : Tendsto (fun n : ℕ ↦ Real.exp ((θ / Real.sqrt n) * ((ℓu n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (Real.exp (θ * luTil))) := by
      have hlim := tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_lu_add_one_div_sqrt
      refine hlim.congr fun n ↦ ?_
      rw [← Real.exp_nat_mul, mul_comm ((ℓu n + 1 : ℕ) : ℝ) (θ / Real.sqrt n)]
    have hr2e_pow : Tendsto (fun n : ℕ ↦
        (rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n)) ^ (ℓu n - ℓd n + 2))
        atTop (𝓝 (Real.exp ((b2 + θ) * (luTil - ldTil)))) :=
      tendsto_mul_exp_pow_of_tendsto_sqrt_mul θ h.tendsto_sqrt_mul_rho2_sub_one
        h.tendsto_lu_sub_ld_add_two_div_sqrt
    have hterm1 : Tendsto (fun n : ℕ ↦
        (Real.exp ((θ / Real.sqrt n) * (ℓd n : ℝ)) -
          Real.exp ((θ / Real.sqrt n) * ((ℓu n + 1 : ℕ) : ℝ))) /
          (Real.sqrt n * (1 - Real.exp (θ / Real.sqrt n))))
        atTop (𝓝 ((Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / (-θ))) :=
      (he_ld.sub he_lu1).div (tendsto_sqrt_mul_one_sub_exp_div_sqrt θ) (neg_ne_zero.mpr hθ0)
    have hterm2 : Tendsto (fun n : ℕ ↦
        Real.exp ((θ / Real.sqrt n) * ((ℓd n - 1 : ℕ) : ℝ)) *
          ((rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n) -
            (rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n)) ^ (ℓu n - ℓd n + 2)) /
            (Real.sqrt n * (1 - rho2 (lam2 n) (mu2 n) * Real.exp (θ / Real.sqrt n)))))
        atTop (𝓝 (Real.exp (θ * ldTil) *
          ((1 - Real.exp ((b2 + θ) * (luTil - ldTil))) / (-(θ + b2))))) := by
      have hexp_one : Tendsto (fun n : ℕ ↦ Real.exp (θ / Real.sqrt n)) atTop (𝓝 1) := by
        simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp
          (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop_loc :
            Tendsto (fun n : ℕ ↦ θ / Real.sqrt n) atTop (𝓝 0))
      have hraw := he_ld1.mul (((h.tendsto_rho2.mul hexp_one).sub hr2e_pow).div
        (h.tendsto_sqrt_mul_one_sub_rho2_mul_exp θ) (neg_ne_zero.mpr hθb2_ne))
      simpa only [Pi.div_apply, one_mul] using hraw
    have htot := ((h.tendsto_n_mul_rho1_pow_div_phiAux_mul_piZero.mul
      (h.tendsto_rho12.div h.tendsto_sqrt_mul_one_sub_rho2 (neg_ne_zero.mpr hb2_ne))).mul
      (hterm1.sub hterm2))
    rw [limitComponentPhi12_eq h.ldTil_lt_luTil hθ0 hθb2_ne]
    have hexp_merge : Real.exp (θ * ldTil) * Real.exp ((b2 + θ) * (luTil - ldTil)) =
        Real.exp (θ * luTil + b2 * (luTil - ldTil)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlim_eq : limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
          (if b1 ≠ 0 then b1 ^ 2 * Real.exp (b1 * luTil) else (luTil - ldTil)⁻¹) *
          (rho12 lam1Til mu2Til / -b2) *
          ((Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / -θ -
            Real.exp (θ * ldTil) * ((1 - Real.exp ((b2 + θ) * (luTil - ldTil))) / -(θ + b2))) =
        if b1 ≠ 0 then
          limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) * rho12 lam1Til mu2Til / b2 * b1 ^ 2 *
            Real.exp (b1 * luTil) *
            ((Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / θ +
              (Real.exp (θ * luTil + b2 * (luTil - ldTil)) - Real.exp (θ * ldTil)) / (θ + b2))
        else
          limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) * rho12 lam1Til mu2Til /
            (b2 * (luTil - ldTil)) *
            ((Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / θ +
              (Real.exp (θ * luTil + b2 * (luTil - ldTil)) - Real.exp (θ * ldTil)) / (θ + b2)) := by
      have hmid_eq : (Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / -θ -
            Real.exp (θ * ldTil) * ((1 - Real.exp ((b2 + θ) * (luTil - ldTil))) / -(θ + b2)) =
          -((Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / θ +
            (Real.exp (θ * luTil + b2 * (luTil - ldTil)) - Real.exp (θ * ldTil)) / (θ + b2)) := by
        rw [← hexp_merge]; field_simp [hθ0, hθb2_ne]; ring
      rw [hmid_eq]
      by_cases hb1 : b1 = 0
      · rw [ite_eq_right (not_not.mpr hb1), ite_eq_right (not_not.mpr hb1)]
        field_simp [hb2_ne, hd.ne']
      · rw [ite_eq_left hb1, ite_eq_left hb1]
        field_simp [hb2_ne]
    rw [hlim_eq] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero_loc,
      h.eventually_rho2_mul_exp_div_sqrt_ne_one hθ] with n hn hsq hr2e
    have hθn : θ / Real.sqrt n ≠ 0 := div_ne_zero hθ0 hsq
    have h1r2 : 1 - rho2 (lam2 n) (mu2 n) ≠ 0 := (sub_pos.mpr (h.rho2_lt_one hn)).ne'
    dsimp only [Pi.div_apply]
    rw [varphiComp12_eq_psiComp12,
      psiComp12_eq_of_ne_zero (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn) (h.lam2_pos hn)
        (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) hθn hr2e]
    field_simp [hsq, h1r2]

/-- Convergence of $\varphi_{2,1}^{(n)}(\theta) \to \varphi_{2,1}(\theta)$ whenever
$\theta \neq 0$ and $\theta + b_1 \neq 0$. -/
lemma IsHeavyTraffic.tendsto_varphiComp21_of_ne_zero
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθ : θ ≠ 0) (hθb1 : θ + b1 ≠ 0) :
    Tendsto (fun n ↦ varphiComp21 n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) θ)
      atTop (𝓝 (limitComponentPhi21 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) θ)) := by
  have hd : 0 < luTil - ldTil := sub_pos.mpr h.ldTil_lt_luTil
  have he_ld : Tendsto (fun n : ℕ ↦ Real.exp ((θ / Real.sqrt n) * (ℓd n : ℝ)))
      atTop (𝓝 (Real.exp (θ * ldTil))) := by
    have hlim := tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_ld_div_sqrt
    refine hlim.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm (ℓd n : ℝ) (θ / Real.sqrt n)]
  have he_lu1 : Tendsto (fun n : ℕ ↦ Real.exp ((θ / Real.sqrt n) * ((ℓu n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (Real.exp (θ * luTil))) := by
    have hlim := tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_lu_add_one_div_sqrt
    refine hlim.congr fun n ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm ((ℓu n + 1 : ℕ) : ℝ) (θ / Real.sqrt n)]
  by_cases hb1 : b1 = 0
  · subst hb1
    let r1 : ℕ → ℝ := fun n ↦ rho1 (lam1 n) (mu1 n)
    let g : ℕ → ℝ := fun n ↦ r1 n - 1
    let M : ℕ → ℕ := fun n ↦ ℓu n - ℓd n + 2
    let eD : ℕ → ℝ := fun n ↦ binomErrOne (g n) (ℓd n)
    let eU1 : ℕ → ℝ := fun n ↦ binomErrOne (g n) (ℓu n + 1)
    let eM : ℕ → ℝ := fun n ↦ binomErrOne (g n) (M n)
    have hg_littleO : g =o[atTop] (fun n : ℕ ↦ 1 / Real.sqrt n) := by
      simpa [g, r1] using h.isLittleO_rho1
    have hg_D : g =o[atTop] (fun n ↦ (1 : ℝ) / (ℓd n : ℝ)) := by
      refine hg_littleO.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨2 * ldTil, ?_⟩)
      filter_upwards [eventually_ge_atTop 1, eventually_sqrt_pos_loc,
        h.tendsto_ld_div_sqrt.eventually_le_const
          (by linarith [h.ldTil_pos] : ldTil < 2 * ldTil)] with n hn hsq hle
      have hDpos : (0 : ℝ) < (ℓd n : ℝ) := by exact_mod_cast h.ld_pos hn
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsq),
        abs_of_pos (div_pos one_pos hDpos)]
      calc
        1 / Real.sqrt n = (ℓd n : ℝ) / Real.sqrt n * (1 / (ℓd n : ℝ)) := by
          field_simp [hsq.ne', hDpos.ne']
        _ ≤ 2 * ldTil * (1 / (ℓd n : ℝ)) := by gcongr
    have hg_U1 : g =o[atTop] (fun n ↦ (1 : ℝ) / ((ℓu n + 1 : ℕ) : ℝ)) := by
      refine hg_littleO.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨2 * luTil, ?_⟩)
      filter_upwards [eventually_sqrt_pos_loc,
        h.tendsto_lu_add_one_div_sqrt.eventually_le_const
          (by linarith [h.ldTil_pos] : luTil < 2 * luTil)] with n hsq hle
      have hUpos : (0 : ℝ) < ((ℓu n + 1 : ℕ) : ℝ) := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsq),
        abs_of_pos (div_pos one_pos hUpos)]
      calc
        1 / Real.sqrt n = ((ℓu n + 1 : ℕ) : ℝ) / Real.sqrt n * (1 / ((ℓu n + 1 : ℕ) : ℝ)) := by
          field_simp [hsq.ne', hUpos.ne']
        _ ≤ 2 * luTil * (1 / ((ℓu n + 1 : ℕ) : ℝ)) := by gcongr
    have hg_M : g =o[atTop] (fun n ↦ (1 : ℝ) / (M n : ℝ)) := by
      refine hg_littleO.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨2 * (luTil - ldTil), ?_⟩)
      filter_upwards [eventually_ge_atTop 1, eventually_sqrt_pos_loc,
        h.tendsto_lu_sub_ld_add_two_div_sqrt.eventually_le_const
          (by linarith : luTil - ldTil < 2 * (luTil - ldTil))] with n hn hsq hle
      have hMpos : (0 : ℝ) < (M n : ℝ) := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hsq),
        abs_of_pos (div_pos one_pos hMpos)]
      calc
        1 / Real.sqrt n = (M n : ℝ) / Real.sqrt n * (1 / (M n : ℝ)) := by
          field_simp [hsq.ne', hMpos.ne']
        _ ≤ 2 * (luTil - ldTil) * (1 / (M n : ℝ)) := by gcongr
    have heD : Tendsto eD atTop (𝓝 0) :=
      tendsto_binomErrOne ((eventually_ge_atTop 1).mono fun n hn ↦ h.ld_pos hn) hg_D
    have heU1 : Tendsto eU1 atTop (𝓝 0) :=
      tendsto_binomErrOne (Eventually.of_forall fun _ ↦ Nat.le_add_left 1 _) hg_U1
    have heM : Tendsto eM atTop (𝓝 0) := tendsto_binomErrOne
      ((eventually_ge_atTop 1).mono fun n hn ↦ by have := h.ld_lt_lu hn; dsimp [M]; omega) hg_M
    have he_d_pow : Tendsto (fun n : ℕ ↦ Real.exp (θ / Real.sqrt n) ^ (ℓd n))
        atTop (𝓝 (Real.exp (θ * ldTil))) :=
      tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_ld_div_sqrt
    have he_d1_pow : Tendsto (fun n : ℕ ↦ Real.exp (θ / Real.sqrt n) ^ (ℓd n + 1))
        atTop (𝓝 (Real.exp (θ * ldTil))) :=
      tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_ld_add_one_div_sqrt
    have he_u1_pow : Tendsto (fun n : ℕ ↦ Real.exp (θ / Real.sqrt n) ^ (ℓu n + 1))
        atTop (𝓝 (Real.exp (θ * luTil))) :=
      tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_lu_add_one_div_sqrt
    have he_u2_pow : Tendsto (fun n : ℕ ↦ Real.exp (θ / Real.sqrt n) ^ (ℓu n + 2))
        atTop (𝓝 (Real.exp (θ * luTil))) :=
      tendsto_exp_div_sqrt_pow_of_tendsto θ h.tendsto_lu_add_two_div_sqrt
    have heθ_one : Tendsto (fun n : ℕ ↦ Real.exp (θ / Real.sqrt n)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp
        (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop_loc :
          Tendsto (fun n : ℕ ↦ θ / Real.sqrt n) atTop (𝓝 0))
    have hC0 : Tendsto (fun n : ℕ ↦
        Real.sqrt n * piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n))
        atTop (𝓝 (limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til))) := by
      simpa using h.tendsto_sqrt_mul_piZero
    have hL_ne : Tendsto (fun n : ℕ ↦
        ((((((ℓu n + 1 : ℕ) : ℝ) / Real.sqrt n * (1 + eU1 n) -
            (ℓd n : ℝ) / Real.sqrt n * (1 + eD n)) *
            Real.exp (θ / Real.sqrt n) ^ (ℓd n) *
            (Real.sqrt n * (1 - Real.exp (θ / Real.sqrt n)))) -
          r1 n ^ (ℓu n + 1) *
            (Real.exp (θ / Real.sqrt n) ^ (ℓd n) - Real.exp (θ / Real.sqrt n) ^ (ℓu n + 1)) *
            Real.exp (θ / Real.sqrt n)) /
        (((M n : ℝ) / Real.sqrt n * (1 + eM n)) *
          (Real.sqrt n * (1 - r1 n * Real.exp (θ / Real.sqrt n))) *
          (Real.sqrt n * (1 - Real.exp (θ / Real.sqrt n))))) *
        (Real.sqrt n * piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)))
        atTop (𝓝 (limitComponentPhi21 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) θ)) := by
      have hnum1 := (((h.tendsto_lu_add_one_div_sqrt.mul (heU1.const_add 1)).sub
        (h.tendsto_ld_div_sqrt.mul (heD.const_add 1))).mul he_d_pow).mul
        (tendsto_sqrt_mul_one_sub_exp_div_sqrt θ)
      have hrho1_succ : Tendsto (fun n : ℕ ↦ r1 n ^ (ℓu n + 1)) atTop (𝓝 (Real.exp (0 * luTil))) :=
        h.tendsto_rho1_pow_lu_succ
      have hnum2 := (hrho1_succ.mul (he_d_pow.sub he_u1_pow)).mul heθ_one
      have hden := ((h.tendsto_lu_sub_ld_add_two_div_sqrt.mul (heM.const_add 1)).mul
        (h.tendsto_sqrt_mul_one_sub_rho1_mul_exp θ)).mul
        (tendsto_sqrt_mul_one_sub_exp_div_sqrt θ)
      have hden_ne : (luTil - ldTil) * (1 + 0) * (-(θ + 0)) * (-θ) ≠ 0 := by
        simp only [add_zero, mul_one]
        exact mul_ne_zero (mul_ne_zero hd.ne' (neg_ne_zero.mpr hθ)) (neg_ne_zero.mpr hθ)
      have hraw := ((hnum1.sub hnum2).div hden hden_ne).mul hC0
      rw [limitComponentPhi21_eq h.ldTil_lt_luTil hθ hθb1, ite_eq_right (not_not.mpr rfl)]
      have hlim_eq : (((luTil * (1 + 0) - ldTil * (1 + 0)) * Real.exp (θ * ldTil) * (-θ) -
            Real.exp (0 * luTil) * (Real.exp (θ * ldTil) - Real.exp (θ * luTil)) * 1) /
            ((luTil - ldTil) * (1 + 0) * -(θ + 0) * -θ)) *
          limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) =
          limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) *
            ((θ * Real.exp (θ * ldTil) * (ldTil - luTil) + Real.exp (θ * luTil) -
              Real.exp (θ * ldTil)) / (θ ^ 2 * (luTil - ldTil))) := by
        simp only [zero_mul, Real.exp_zero, add_zero, mul_one, one_mul]
        field_simp [hθ, hd.ne']; ring
      rwa [hlim_eq] at hraw
    have hL_eq : Tendsto (fun n : ℕ ↦
        ((((ℓu n - ℓd n + 1 : ℕ) : ℝ) / Real.sqrt n *
            Real.exp (θ / Real.sqrt n) ^ (ℓd n) -
          (Real.exp (θ / Real.sqrt n) ^ (ℓd n + 1) -
            Real.exp (θ / Real.sqrt n) ^ (ℓu n + 2)) /
            (Real.sqrt n * (1 - Real.exp (θ / Real.sqrt n)))) /
        (((M n : ℝ) / Real.sqrt n) *
          (Real.sqrt n * (1 - Real.exp (θ / Real.sqrt n))))) *
        (Real.sqrt n * piZero (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n)))
        atTop (𝓝 (limitComponentPhi21 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) θ)) := by
      have hnum := (h.tendsto_lu_sub_ld_add_one_div_sqrt.mul he_d_pow).sub
        ((he_d1_pow.sub he_u2_pow).div (tendsto_sqrt_mul_one_sub_exp_div_sqrt θ)
          (neg_ne_zero.mpr hθ))
      have hden := h.tendsto_lu_sub_ld_add_two_div_sqrt.mul
        (tendsto_sqrt_mul_one_sub_exp_div_sqrt θ)
      have hden_ne : (luTil - ldTil) * (-θ) ≠ 0 := mul_ne_zero hd.ne' (neg_ne_zero.mpr hθ)
      have hraw := (hnum.div hden hden_ne).mul hC0
      rw [limitComponentPhi21_eq h.ldTil_lt_luTil hθ hθb1, ite_eq_right (not_not.mpr rfl)]
      have hlim_eq : (((luTil - ldTil) * Real.exp (θ * ldTil) -
            (Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / -θ) / ((luTil - ldTil) * -θ)) *
          limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) =
          limitC0 ldTil luTil 0 b2 (rho12 lam1Til mu2Til) *
            ((θ * Real.exp (θ * ldTil) * (ldTil - luTil) + Real.exp (θ * luTil) -
              Real.exp (θ * ldTil)) / (θ ^ 2 * (luTil - ldTil))) := by
        field_simp [hθ, hd.ne']; ring
      rwa [hlim_eq] at hraw
    refine (tendsto_ite_const_loc (P := fun n ↦ r1 n ≠ 1) hL_ne hL_eq).congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero_loc,
      h.eventually_rho1_mul_exp_div_sqrt_ne_one hθb1,
      (heM.const_add 1).eventually_ne (by norm_num : (1 + 0 : ℝ) ≠ 0)] with n hn hsq hre he1
    have hθn : θ / Real.sqrt n ≠ 0 := div_ne_zero hθ hsq
    have h1eθ : 1 - Real.exp (θ / Real.sqrt n) ≠ 0 := sub_ne_zero.mpr (fun heq ↦ by
      have heq' : Real.exp (θ / Real.sqrt n) = 1 := heq.symm
      rw [Real.exp_eq_one_iff] at heq'
      exact hθn heq')
    have h1re : 1 - r1 n * Real.exp (θ / Real.sqrt n) ≠ 0 := sub_ne_zero.mpr (Ne.symm hre)
    have hMpos : (0 : ℝ) < (M n : ℝ) := by positivity
    rw [varphiComp21_eq_psiComp21]
    split_ifs with hr1
    · have hg0 : g n ≠ 0 := sub_ne_zero.mpr hr1
      have h1rM : 1 - r1 n ^ M n ≠ 0 := by
        intro h0
        have hpow : r1 n ^ M n = 1 := by linarith
        rcases lt_or_gt_of_ne hr1 with hlt | hgt
        · linarith [pow_lt_one₀ (h.rho1_pos hn).le hlt (by dsimp [M]; omega : M n ≠ 0)]
        · linarith [one_lt_pow₀ hgt (by dsimp [M]; omega : M n ≠ 0)]
      rw [psiComp21_eq_of_rho1_ne_one (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn)
        (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) hr1 hθn hre]
      have hnum_rew :
          ((r1 n * Real.exp (θ / Real.sqrt n)) ^ ℓd n -
              (r1 n * Real.exp (θ / Real.sqrt n)) ^ (ℓu n + 1)) /
              (1 - r1 n * Real.exp (θ / Real.sqrt n)) -
            r1 n ^ (ℓu n + 1) *
              (Real.exp ((θ / Real.sqrt n) * (ℓd n : ℝ)) -
                Real.exp ((θ / Real.sqrt n) * ((ℓu n + 1 : ℕ) : ℝ))) /
              (1 - Real.exp (θ / Real.sqrt n)) =
          ((r1 n ^ ℓd n - r1 n ^ (ℓu n + 1)) * Real.exp (θ / Real.sqrt n) ^ ℓd n *
              (1 - Real.exp (θ / Real.sqrt n)) -
            r1 n ^ (ℓu n + 1) *
              (Real.exp (θ / Real.sqrt n) ^ ℓd n - Real.exp (θ / Real.sqrt n) ^ (ℓu n + 1)) *
              Real.exp (θ / Real.sqrt n) * (1 - r1 n)) /
            ((1 - r1 n * Real.exp (θ / Real.sqrt n)) * (1 - Real.exp (θ / Real.sqrt n))) := by
        rw [mul_comm (θ / Real.sqrt n) (ℓd n : ℝ), Real.exp_nat_mul,
          mul_comm (θ / Real.sqrt n) ((ℓu n + 1 : ℕ) : ℝ), Real.exp_nat_mul]
        have hsplit := psiComp21_num_split (r1 n) (Real.exp (θ / Real.sqrt n)) (ℓd n) (ℓu n)
        field_simp [h1re, h1eθ]
        linear_combination hsplit.symm
      have hr_diff : r1 n ^ ℓd n - r1 n ^ (ℓu n + 1) =
          -g n * (((ℓu n + 1 : ℕ) : ℝ) * (1 + eU1 n) - (ℓd n : ℝ) * (1 + eD n)) := by
        rw [show r1 n = 1 + g n by dsimp [g]; ring,
          pow_one_add_eq_expand_one (g n) (h.ld_pos hn),
          pow_one_add_eq_expand_one (g n) (Nat.le_add_left 1 _)]
        dsimp [eD, eU1]; ring
      have h1r1 : 1 - r1 n = -g n := by dsimp [g]; ring
      have hM_exp : 1 - r1 n ^ M n = -g n * (M n : ℝ) * (1 + eM n) := by
        rw [show r1 n = 1 + g n by dsimp [g]; ring,
          pow_one_add_eq_expand_one (g n) (by have := h.ld_lt_lu hn; dsimp [M]; omega)]
        dsimp [eM]; ring
      rw [mul_div_assoc', hnum_rew, show ℓu n - ℓd n + 2 = M n from rfl, hM_exp, hr_diff, h1r1]
      field_simp [hg0, hMpos.ne', he1, h1re, h1eθ, hsq]
      ring
    · push Not at hr1
      rw [psiComp21_eq_of_rho1_eq_one (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn)
        (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) hr1 hθn]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        mul_comm (ℓd n : ℝ) (θ / Real.sqrt n),
        mul_comm ((ℓd n + 1 : ℕ) : ℝ) (θ / Real.sqrt n),
        mul_comm ((ℓu n + 2 : ℕ) : ℝ) (θ / Real.sqrt n)]
      change _ = _
      rw [show (ℓu n - ℓd n + 2 : ℕ) = M n from rfl]
      field_simp [hMpos.ne', h1eθ, hsq]
  · have hexp_ne : 1 - Real.exp (b1 * (luTil - ldTil)) ≠ 0 := by
      intro h0
      have heq : Real.exp (b1 * (luTil - ldTil)) = 1 := by linarith
      rw [Real.exp_eq_one_iff] at heq
      rcases mul_eq_zero.mp heq with hz | hz <;> [exact hb1 hz; exact hd.ne' hz]
    have hpow_d : Tendsto (fun n : ℕ ↦
        (rho1 (lam1 n) (mu1 n) * Real.exp (θ / Real.sqrt n)) ^ (ℓd n))
        atTop (𝓝 (Real.exp ((b1 + θ) * ldTil))) :=
      tendsto_mul_exp_pow_of_tendsto_sqrt_mul θ h.tendsto_sqrt_mul_rho1_sub_one
        h.tendsto_ld_div_sqrt
    have hpow_u1 : Tendsto (fun n : ℕ ↦
        (rho1 (lam1 n) (mu1 n) * Real.exp (θ / Real.sqrt n)) ^ (ℓu n + 1))
        atTop (𝓝 (Real.exp ((b1 + θ) * luTil))) :=
      tendsto_mul_exp_pow_of_tendsto_sqrt_mul θ h.tendsto_sqrt_mul_rho1_sub_one
        h.tendsto_lu_add_one_div_sqrt
    have hterm1 := (hpow_d.sub hpow_u1).div
      (h.tendsto_sqrt_mul_one_sub_rho1_mul_exp θ) (neg_ne_zero.mpr hθb1)
    have hterm2 := h.tendsto_rho1_pow_lu_succ.mul
      ((he_ld.sub he_lu1).div (tendsto_sqrt_mul_one_sub_exp_div_sqrt θ) (neg_ne_zero.mpr hθ))
    have htot := ((hterm1.sub hterm2).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h.tendsto_rho1_pow_lu_sub_ld_add_two) hexp_ne).mul
      h.tendsto_sqrt_mul_piZero
    rw [limitComponentPhi21_eq h.ldTil_lt_luTil hθ hθb1, ite_eq_left hb1]
    have hlim_eq : (((Real.exp ((b1 + θ) * ldTil) - Real.exp ((b1 + θ) * luTil)) / -(θ + b1) -
            Real.exp (b1 * luTil) * ((Real.exp (θ * ldTil) - Real.exp (θ * luTil)) / -θ)) /
            (1 - Real.exp (b1 * (luTil - ldTil)))) *
          (limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) *
            (if b1 ≠ 0 then b1 * (Real.exp (b1 * (luTil - ldTil)) - 1) else 1)) =
        limitC0 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) * b1 *
          ((Real.exp ((θ + b1) * ldTil) - Real.exp ((θ + b1) * luTil)) / (θ + b1) +
            Real.exp (b1 * luTil) * ((Real.exp (θ * luTil) - Real.exp (θ * ldTil)) / θ)) := by
      rw [ite_eq_left hb1, show (b1 + θ) * ldTil = (θ + b1) * ldTil by ring,
        show (b1 + θ) * luTil = (θ + b1) * luTil by ring]
      field_simp [hexp_ne, hθb1, hθ]; ring
    rw [hlim_eq] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 1, eventually_sqrt_ne_zero_loc,
      h.rho1_ne_one_eventually hb1, h.eventually_rho1_mul_exp_div_sqrt_ne_one hθb1]
      with n hn hsq hr1 hre
    have hθn : θ / Real.sqrt n ≠ 0 := div_ne_zero hθ hsq
    dsimp only [Pi.div_apply]
    rw [varphiComp21_eq_psiComp21,
      psiComp21_eq_of_rho1_ne_one (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn) (h.lam2_pos hn)
        (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) hr1 hθn hre]
    field_simp [hsq]

/-- Convergence of $\varphi_{2,1}^{(n)}(\theta) \to \varphi_{2,1}(\theta)$ for every
$\theta$ with $\theta + b_1 \neq 0$, or at $\theta = 0$. -/
theorem IsHeavyTraffic.tendsto_varphiComp21
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθb1 : θ + b1 ≠ 0 ∨ θ = 0) :
    Tendsto (fun n ↦ varphiComp21 n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) θ)
      atTop (𝓝 (limitComponentPhi21 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) θ)) := by
  by_cases hθ0 : θ = 0
  · subst hθ0
    have h11 := h.tendsto_varphiComp11 (Or.inr rfl)
    have h12 := h.tendsto_varphiComp12 (by linarith [h.b2_neg] : (0 : ℝ) + b2 ≠ 0)
    have h22 := h.tendsto_varphiComp22 (by linarith [h.b2_neg] : (0 : ℝ) < -b2)
    have hsum1 : limitTotalPhi ldTil luTil b1 b2 (rho12 lam1Til mu2Til) 0 = 1 :=
      limitTotalPhi_zero h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos
    rw [limitTotalPhi_eq_sum (by linarith [h.b2_neg] : (0 : ℝ) < -b2)] at hsum1
    have h21_eq : limitComponentPhi21 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) 0 =
        1 - (limitComponentPhi11 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) 0 +
          limitComponentPhi12 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) 0 +
          limitComponentPhi22 ldTil luTil b1 b2 (rho12 lam1Til mu2Til) 0) := by linarith
    rw [h21_eq]
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub ((h11.add h12).add h22)
    refine hlim.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have := isProbabilityMeasure_scaledQueueLengthMeasure n (h.ld_pos hn) (h.ld_lt_lu hn)
      (h.lam1_pos hn) (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn)
    have hpart := scaledQueueLengthMeasure_real_eq_sum_comp n (h.ld_pos hn) (h.ld_lt_lu hn)
      (h.lam1_pos hn) (h.lam2_pos hn) (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn)
      Set.univ
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hpart
    dsimp only
    rw [varphiComp11_zero, varphiComp21_zero, varphiComp12_zero, varphiComp22_zero]
    simp only [measureReal_def]
    linarith
  · exact h.tendsto_varphiComp21_of_ne_zero hθ0 (hθb1.resolve_right hθ0)

/-- Convergence of the total MGF $\varphi^{(n)}(\theta) \to \varphi(\theta)$ for every
$\theta < -b_2$ with $\theta + b_1 \neq 0$, as well as at $\theta = 0$. -/
theorem IsHeavyTraffic.tendsto_varphiTotal
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {θ : ℝ} (hθb2 : θ < -b2) (hθb1 : θ + b1 ≠ 0 ∨ θ = 0) :
    Tendsto (fun n ↦ varphiTotal n (ℓd n) (ℓu n) (lam1 n) (lam2 n) (mu1 n) (mu2 n) θ)
      atTop (𝓝 (limitTotalPhi ldTil luTil b1 b2 (rho12 lam1Til mu2Til) θ)) := by
  rw [limitTotalPhi_eq_sum hθb2]
  have hsum := ((h.tendsto_varphiComp11 hθb1).add (h.tendsto_varphiComp21 hθb1)).add
    (h.tendsto_varphiComp12 (by linarith : θ + b2 ≠ 0)) |>.add (h.tendsto_varphiComp22 hθb2)
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1, h.eventually_rho2_mul_exp_div_sqrt_lt_one hθb2]
    with n hn hr2e
  exact (varphiTotal_eq_sum n (h.ld_pos hn) (h.ld_lt_lu hn) (h.lam1_pos hn) (h.lam2_pos hn)
    (h.mu1_pos hn) (h.mu2_pos hn) (h.rho2_lt_one hn) hr2e).symm

end MgfConvergence

/-! ### 3. Main diffusion limit theorem (Theorem 3.1) -/

section DiffusionLimitTheorem

variable {ℓd ℓu : ℕ → ℕ} {lam1 lam2 mu1 mu2 : ℕ → ℝ}
  {lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2 : ℝ}

/-- Open radius $\delta > 0$ around $0$ on which $\theta < -b_2$ and $\theta + b_1 \neq 0$
for $\theta \neq 0$. -/
def mgfIntervalRadius (b1 b2 : ℝ) : ℝ :=
  if b1 = 0 then (-b2) / 2 else min (-b2) |b1| / 2

lemma mgfIntervalRadius_pos {b1 b2 : ℝ} (hb2 : b2 < 0) : 0 < mgfIntervalRadius b1 b2 := by
  dsimp [mgfIntervalRadius]
  split_ifs with hb1
  · linarith
  · have h1 : 0 < -b2 := neg_pos.mpr hb2
    have h2 : 0 < |b1| := abs_pos.mpr hb1
    positivity

lemma mem_Ioo_mgfIntervalRadius {b1 b2 θ : ℝ} (hθ : θ ∈ Set.Ioo (-mgfIntervalRadius b1 b2)
    (mgfIntervalRadius b1 b2)) :
    θ < -b2 ∧ (θ + b1 ≠ 0 ∨ θ = 0) := by
  dsimp [mgfIntervalRadius] at hθ
  by_cases hb1 : b1 = 0
  · subst hb1
    simp only [↓reduceIte, Set.mem_Ioo] at hθ
    have hb2p : 0 < -b2 := by linarith
    refine ⟨by linarith, ?_⟩
    by_cases h0 : θ = 0
    · exact Or.inr h0
    · exact Or.inl (by simpa using h0)
  · simp only [hb1, ↓reduceIte, Set.mem_Ioo] at hθ
    have hlt1 : θ < -b2 := hθ.2.trans_le (by
      have := min_le_left (-b2) |b1|
      linarith [abs_pos.mpr hb1])
    have habs : |θ| < |b1| := abs_lt.mpr
      ⟨by linarith [min_le_right (-b2) |b1|, abs_pos.mpr hb1],
       by linarith [min_le_right (-b2) |b1|, abs_pos.mpr hb1]⟩
    have hne : θ + b1 ≠ 0 := fun h0 ↦ by
      have : θ = -b1 := by linarith
      rw [this, abs_neg] at habs
      exact lt_irrefl _ habs
    exact ⟨hlt1, Or.inl hne⟩

/-- Under `IsHeavyTraffic`, the sequence of scaled stationary queue-length probability measures
$\nu^{(n + 1)}$ converges weakly in `ProbabilityMeasure ℝ` to `limitNu`. -/
theorem IsHeavyTraffic.tendsto_scaledQueueLengthProbMeasure
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    Tendsto (fun n : ℕ ↦
        scaledQueueLengthProbMeasure (n + 1) (ℓd (n + 1)) (ℓu (n + 1))
          (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1))
          (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
          (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
          (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n))))
      atTop (𝓝 (limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
        h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos)) := by
  refine tendsto_probabilityMeasure_of_tendsto_mgf (δ := mgfIntervalRadius b1 b2)
    (mgfIntervalRadius_pos h.b2_neg)
    (fun t ht ↦ integrable_exp_mul_limitNu (b1 := b1) h.ldTil_pos h.ldTil_lt_luTil h.b2_neg
      h.rho12Til_pos (mem_Ioo_mgfIntervalRadius ht).1)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h.eventually_integrable_exp_scaledQueueLengthMeasure (mem_Ioo_mgfIntervalRadius ht).1)
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩
  · have hmem := mem_Ioo_mgfIntervalRadius ht
    have hmgf := (tendsto_add_atTop_iff_nat 1).mpr (h.tendsto_varphiTotal hmem.1 hmem.2)
    rw [mgf_id_limitNu_eq_integral (b1 := b1) h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos]
    change Tendsto _ atTop
      (𝓝 (∫ x, Real.exp (t * x) * limitDensity ldTil luTil b1 b2 (rho12 lam1Til mu2Til) x))
      at hmgf
    simpa only [coe_scaledQueueLengthProbMeasure, varphiTotal_def] using hmgf

/-- Convergence in distribution (`TendstoInDistribution`) of the scaled stationary queue-length
random variables $\frac{1}{\sqrt{n + 1}} L^{(n + 1)}$ to `limitNu`. -/
theorem IsHeavyTraffic.tendstoInDistribution_scaledQueueLengthRV
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2) :
    TendstoInDistribution
      (fun n : ℕ ↦ scaledQueueLengthRV (n + 1) (ℓd := ℓd (n + 1)) (ℓu := ℓu (n + 1)))
      atTop (id : ℝ → ℝ)
      (fun n : ℕ ↦ (stationaryProbMeasure (ℓd (n + 1)) (ℓu (n + 1))
        (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1))
        (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
        (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n))) :
        Measure (QueueState (ℓd (n + 1)) (ℓu (n + 1)))))
      (limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
        h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ) := by
  refine ⟨fun n ↦ (measurable_scaledQueueLengthRV (n + 1) _ _).aemeasurable,
    aemeasurable_id, ?_⟩
  have heq : (fun n : ℕ ↦ (⟨(stationaryProbMeasure (ℓd (n + 1)) (ℓu (n + 1))
      (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1))
      (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
      (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n))) :
      Measure (QueueState (ℓd (n + 1)) (ℓu (n + 1)))).map
      (scaledQueueLengthRV (n + 1)), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n : ℕ ↦ scaledQueueLengthProbMeasure (n + 1) (ℓd (n + 1)) (ℓu (n + 1))
        (lam1 (n + 1)) (lam2 (n + 1)) (mu1 (n + 1)) (mu2 (n + 1))
        (h.ld_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.ld_lt_lu (Nat.succ_le_succ (Nat.zero_le n)))
        (h.lam1_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.lam2_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.mu1_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.mu2_pos (Nat.succ_le_succ (Nat.zero_le n)))
        (h.rho2_lt_one (Nat.succ_le_succ (Nat.zero_le n))) := by
    ext n; rfl
  have hlim : (⟨(limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
      h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ).map id,
      inferInstance⟩ : ProbabilityMeasure ℝ) =
      limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
        h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  rw [heq, hlim]
  exact h.tendsto_scaledQueueLengthProbMeasure

/-- Bounded-continuous-function test integral convergence: for every $f \in C_b(\mathbb{R})$,
$\int f\,d\nu^{(n)} \to \int f\,d\nu$. -/
theorem IsHeavyTraffic.tendsto_integral_scaledQueueLengthMeasure
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂(scaledQueueLengthMeasure n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n)))
      atTop (𝓝 (∫ x, f x ∂(limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
        h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ))) := by
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    h.tendsto_scaledQueueLengthProbMeasure f
  exact (tendsto_add_atTop_iff_nat 1).mp hweak

/-- Continuity-set convergence for the scaled queue-length measure: for every set $E \subseteq
\mathbb{R}$ satisfying $\nu(\partial E) = 0$, $\nu^{(n)}(E) \to \nu(E)$. -/
theorem IsHeavyTraffic.tendsto_scaledQueueLengthMeasure_of_null_frontier
    (h : IsHeavyTraffic ℓd ℓu lam1 lam2 mu1 mu2 lam1Til lam2Til mu1Til mu2Til ldTil luTil b1 b2)
    {E : Set ℝ}
    (hE : (limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
      h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ) (frontier E) = 0) :
    Tendsto (fun n : ℕ ↦ scaledQueueLengthMeasure n (ℓd n) (ℓu n)
        (lam1 n) (lam2 n) (mu1 n) (mu2 n) E)
      atTop (𝓝 ((limitNu ldTil luTil b1 b2 (rho12 lam1Til mu2Til)
        h.ldTil_pos h.ldTil_lt_luTil h.b2_neg h.rho12Til_pos : Measure ℝ) E)) := by
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto_scaledQueueLengthProbMeasure hE
  exact (tendsto_add_atTop_iff_nat 1).mp hport

end DiffusionLimitTheorem

end Papers.arxiv_2601_02705

end
