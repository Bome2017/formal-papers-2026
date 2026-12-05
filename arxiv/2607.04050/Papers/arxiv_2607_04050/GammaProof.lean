module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Matthias Beck,
   "Bergeron's conjecture & a tale of two binomial coefficients", arXiv:2607.04050,
   https://arxiv.org/abs/2607.04050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.GammaBinomial
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Convex.Slope

/-!
# Gamma-Function Proof of the Binomial Inequality

This module formalizes Section 3 ("Second Proof: the effect of $\Gamma$") of Tewodros Amdeberhan
and Matthias Beck, *"Bergeron's conjecture & a tale of two binomial coefficients"*
(`arXiv:2607.04050`), establishing monotonicity of the logarithmic Gamma-binomial function
$F(x) = \log \binom{x + \theta / x}{x}_\Gamma$ on $(0, \sqrt{\theta}]$ via concavity of the
digamma function $\psi = \Gamma' / \Gamma$, and deducing the $q = 1$ case of Bergeron's
conjecture under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_04050.logGammaBinom`, `Papers.arxiv_2607_04050.logGammaBinom_def`,
  `Papers.arxiv_2607_04050.gammaChoose_add_div_pos`,
  `Papers.arxiv_2607_04050.logGammaBinom_eq_log_Gamma`: logarithmic Gamma-binomial function,
  positivity of its argument, and log-Gamma decomposition for $\theta > 0$, $x > 0$.
* `Papers.arxiv_2607_04050.hasDerivAt_logGammaBinom`,
  `Papers.arxiv_2607_04050.deriv_logGammaBinom_eq`,
  `Papers.arxiv_2607_04050.digamma_secant_slope_lt`,
  `Papers.arxiv_2607_04050.digamma_secant_slope_le`,
  `Papers.arxiv_2607_04050.deriv_logGammaBinom_nonneg`,
  `Papers.arxiv_2607_04050.deriv_logGammaBinom_pos`: digamma derivative formula, secant-slope
  concavity comparison from `Real.strictConcaveOn_digamma_Ioi`, and derivative sign on
  $(0, \sqrt{\theta}]$ and $(0, \sqrt{\theta})$.
* `Papers.arxiv_2607_04050.monotoneOn_logGammaBinom_Ioc`,
  `Papers.arxiv_2607_04050.strictMonoOn_logGammaBinom_Ioc`,
  `Papers.arxiv_2607_04050.monotoneOn_gammaChoose_add_div_Ioc`,
  `Papers.arxiv_2607_04050.strictMonoOn_gammaChoose_add_div_Ioc`: monotonicity and strict
  monotonicity on $(0, \sqrt{\theta}]$.
* `Papers.arxiv_2607_04050.choose_add_ge_of_mul_eq_via_gamma`,
  `Papers.arxiv_2607_04050.choose_add_gt_of_mul_eq_via_gamma`,
  `Papers.arxiv_2607_04050.int_choose_add_ge_of_mul_eq_via_gamma`,
  `Papers.arxiv_2607_04050.int_choose_add_gt_of_mul_eq_via_gamma`: second proof of the
  $q = 1$ binomial inequality for natural numbers and integers.

## Source correspondence

Source file: `bergeron.tex` (Section 3, lines 209–213 & 271–307):
* Lines 209–213 & 287–288: `logGammaBinom`, `gammaChoose_add_div_pos`, `logGammaBinom_eq_log_Gamma`.
* Lines 289–305: `hasDerivAt_logGammaBinom`, `continuousOn_logGammaBinom_Ioi`,
  `deriv_logGammaBinom_eq`, `digamma_secant_slope_lt`, `digamma_secant_slope_le`,
  `le_div_iff_sq_le`, `lt_div_iff_sq_lt`, `sq_le_iff_le_sqrt`, `sq_lt_iff_lt_sqrt`,
  `le_div_iff_le_sqrt`, `lt_div_iff_lt_sqrt`, `deriv_logGammaBinom_nonneg`,
  `deriv_logGammaBinom_pos`.
* `\label{q=1_thr_gamma}` (lines 273–277): `monotoneOn_logGammaBinom_Ioc`,
  `strictMonoOn_logGammaBinom_Ioc`, `monotoneOn_gammaChoose_add_div_Ioc`,
  `strictMonoOn_gammaChoose_add_div_Ioc`.
* `\label{thm:q=1_case}` (lines 280–284): `le_sqrt_mul_iff_le`, `lt_sqrt_mul_iff_lt`,
  `choose_add_ge_of_mul_eq_via_gamma`, `choose_add_gt_of_mul_eq_via_gamma`,
  `int_choose_add_ge_of_mul_eq_via_gamma`, `int_choose_add_gt_of_mul_eq_via_gamma`.

## Formalization Notes

None.
-/

public section

open Filter Set

namespace Papers.arxiv_2607_04050

/-! ### Logarithmic Gamma-binomial function -/

/-- The logarithmic Gamma-binomial function
$F(x) = \log \binom{x + \theta / x}{x}_\Gamma$. -/
noncomputable def logGammaBinom (θ x : ℝ) : ℝ :=
  Real.log (Real.gammaChoose (x + θ / x) x)

/-- Definitional expansion of `logGammaBinom`. -/
theorem logGammaBinom_def (θ x : ℝ) :
    logGammaBinom θ x = Real.log (Real.gammaChoose (x + θ / x) x) :=
  (rfl)

/-- Positivity of the Gamma-binomial coefficient $\binom{x + \theta / x}{x}_\Gamma$ for
$\theta > 0$ and $x > 0$. -/
theorem gammaChoose_add_div_pos {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    0 < Real.gammaChoose (x + θ / x) x :=
  Real.gammaChoose_add_left_pos (by linarith) (div_nonneg hθ.le hx.le)

/-- Log-Gamma decomposition of `logGammaBinom`: for $\theta > 0$ and $x > 0$,
$\log \binom{x + \theta / x}{x}_\Gamma = \log \Gamma(x + \theta / x + 1) - \log \Gamma(x + 1)
  - \log \Gamma(\theta / x + 1)$. -/
theorem logGammaBinom_eq_log_Gamma {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    logGammaBinom θ x =
      Real.log (Real.Gamma (x + θ / x + 1)) - Real.log (Real.Gamma (x + 1)) -
        Real.log (Real.Gamma (θ / x + 1)) := by
  have hy_pos : 0 < θ / x := div_pos hθ hx
  have hΓz : 0 < Real.Gamma (x + θ / x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓx : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓy : 0 < Real.Gamma (θ / x + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [logGammaBinom_def, Real.gammaChoose_add_left_eq,
    Real.log_div hΓz.ne' (mul_pos hΓx hΓy).ne', Real.log_mul hΓx.ne' hΓy.ne']
  ring

/-! ### Digamma derivative and concavity secant-slope estimate -/

private theorem ne_neg_nat_of_pos {u : ℝ} (hu : 0 < u) : ∀ m : ℕ, u ≠ -(m : ℝ) := by
  intro m hm
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- Derivative of `logGammaBinom θ` at any $x > 0$ for $\theta > 0$, expressed via
`Real.digamma`. -/
theorem hasDerivAt_logGammaBinom {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (logGammaBinom θ)
      ((1 - (θ / x) / x) * Real.digamma (x + θ / x + 1) - Real.digamma (x + 1) +
        ((θ / x) / x) * Real.digamma (θ / x + 1)) x := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ θ / t) (-θ / x ^ 2) x := by
    simpa only [div_eq_mul_inv] using (hasDerivAt_inv hx.ne').const_mul θ |>.congr_deriv (by ring)
  have hz_arg : HasDerivAt (fun t : ℝ ↦ t + θ / t + 1) (1 + -θ / x ^ 2) x :=
    ((hasDerivAt_id x).add hdiv).add_const 1
  have hy_arg : HasDerivAt (fun t : ℝ ↦ θ / t + 1) (-θ / x ^ 2) x := hdiv.add_const 1
  have hx_arg : HasDerivAt (fun t : ℝ ↦ t + 1) 1 x := (hasDerivAt_id x).add_const 1
  have hy_pos : 0 < θ / x := div_pos hθ hx
  have hΓz : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (x + θ / x + 1)) (x + θ / x + 1) :=
    Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (by linarith))
  have hΓx : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (x + 1)) (x + 1) :=
    Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (by linarith))
  have hΓy : HasDerivAt (Real.log ∘ Real.Gamma) (Real.digamma (θ / x + 1)) (θ / x + 1) :=
    Real.hasDerivAt_log_Gamma (ne_neg_nat_of_pos (by linarith))
  let hcomb := ((hΓz.comp x hz_arg).sub (hΓx.comp x hx_arg)).sub (hΓy.comp x hy_arg)
  have hev : logGammaBinom θ =ᶠ[nhds x]
      (((Real.log ∘ Real.Gamma) ∘ fun t : ℝ ↦ t + θ / t + 1) -
        (Real.log ∘ Real.Gamma) ∘ fun t : ℝ ↦ t + 1) -
        (Real.log ∘ Real.Gamma) ∘ fun t : ℝ ↦ θ / t + 1 := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact logGammaBinom_eq_log_Gamma hθ ht
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hx.ne']
  ring

/-- Continuity of `logGammaBinom θ` on $(0, \infty)$ for $\theta > 0$. -/
theorem continuousOn_logGammaBinom_Ioi {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (logGammaBinom θ) (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_logGammaBinom hθ hx).continuousAt.continuousWithinAt

/-- Secant-slope rearrangement of the derivative of `logGammaBinom θ` at any $x > 0$ for
$\theta > 0$. -/
theorem deriv_logGammaBinom_eq {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    deriv (logGammaBinom θ) x =
      (θ / x) * ((Real.digamma (x + θ / x + 1) - Real.digamma (x + 1)) / (θ / x) -
        (Real.digamma (x + θ / x + 1) - Real.digamma (θ / x + 1)) / x) := by
  rw [(hasDerivAt_logGammaBinom hθ hx).deriv]
  have hy_ne : θ / x ≠ 0 := (div_pos hθ hx).ne'
  field_simp [hx.ne', hy_ne]
  ring

/-- Strict secant-slope monotonicity for `Real.digamma` from strict concavity on $(0, \infty)$:
for $0 < u_1 < u_2 < z$, the slope from $u_2$ to $z$ is strictly less than the slope from $u_1$
to $z$. -/
theorem digamma_secant_slope_lt {u₁ u₂ z : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂z : u₂ < z) :
    (Real.digamma z - Real.digamma u₂) / (z - u₂) <
      (Real.digamma z - Real.digamma u₁) / (z - u₁) := by
  have h := Real.strictConcaveOn_digamma_Ioi.secant_strict_mono
    (a := z) (x := u₁) (y := u₂) (by exact (hu₁.trans hu₁₂).trans hu₂z) hu₁
    (hu₁.trans hu₁₂) (hu₁₂.trans hu₂z).ne hu₂z.ne hu₁₂
  rwa [← neg_div_neg_eq (Real.digamma u₂ - Real.digamma z) (u₂ - z),
    ← neg_div_neg_eq (Real.digamma u₁ - Real.digamma z) (u₁ - z),
    neg_sub, neg_sub, neg_sub, neg_sub] at h

/-- Weak secant-slope monotonicity for `Real.digamma` from strict concavity on $(0, \infty)$:
for $0 < u_1 \le u_2 < z$, the slope from $u_2$ to $z$ is at most the slope from $u_1$ to $z$. -/
theorem digamma_secant_slope_le {u₁ u₂ z : ℝ} (hu₁ : 0 < u₁) (hu₁₂ : u₁ ≤ u₂) (hu₂z : u₂ < z) :
    (Real.digamma z - Real.digamma u₂) / (z - u₂) ≤
      (Real.digamma z - Real.digamma u₁) / (z - u₁) := by
  rcases hu₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (digamma_secant_slope_lt hu₁ hlt hu₂z).le

/-- Equivalence $x \le \theta / x \iff x^2 \le \theta$ for $x > 0$. -/
theorem le_div_iff_sq_le {θ x : ℝ} (hx : 0 < x) : x ≤ θ / x ↔ x ^ 2 ≤ θ := by
  rw [le_div_iff₀ hx, sq]

/-- Strict equivalence $x < \theta / x \iff x^2 < \theta$ for $x > 0$. -/
theorem lt_div_iff_sq_lt {θ x : ℝ} (hx : 0 < x) : x < θ / x ↔ x ^ 2 < θ := by
  rw [lt_div_iff₀ hx, sq]

/-- Equivalence $x^2 \le \theta \iff x \le \sqrt{\theta}$ for $\theta \ge 0$ and $x \ge 0$. -/
theorem sq_le_iff_le_sqrt {θ x : ℝ} (hθ : 0 ≤ θ) (hx : 0 ≤ x) : x ^ 2 ≤ θ ↔ x ≤ Real.sqrt θ :=
  ⟨fun h ↦ Real.le_sqrt_of_sq_le h, fun h ↦ by
    calc
      x ^ 2 ≤ (Real.sqrt θ) ^ 2 := by gcongr
      _ = θ := Real.sq_sqrt hθ⟩

/-- Strict equivalence $x^2 < \theta \iff x < \sqrt{\theta}$ for $\theta > 0$ and $x \ge 0$. -/
theorem sq_lt_iff_lt_sqrt {θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) : x ^ 2 < θ ↔ x < Real.sqrt θ := by
  constructor
  · intro h
    rw [← Real.sqrt_sq hx]
    exact Real.sqrt_lt_sqrt (sq_nonneg x) h
  · intro h
    calc
      x ^ 2 < (Real.sqrt θ) ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hθ]) h
      _ = θ := Real.sq_sqrt hθ.le

/-- Equivalence $x \le \theta / x \iff x \le \sqrt{\theta}$ for $\theta > 0$ and $x > 0$. -/
theorem le_div_iff_le_sqrt {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) : x ≤ θ / x ↔ x ≤ Real.sqrt θ :=
  (le_div_iff_sq_le hx).trans (sq_le_iff_le_sqrt hθ.le hx.le)

/-- Strict equivalence $x < \theta / x \iff x < \sqrt{\theta}$ for $\theta > 0$ and $x > 0$. -/
theorem lt_div_iff_lt_sqrt {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) : x < θ / x ↔ x < Real.sqrt θ :=
  (lt_div_iff_sq_lt hx).trans (sq_lt_iff_lt_sqrt hθ hx.le)

/-- Nonnegativity of the derivative of `logGammaBinom θ` on $(0, \sqrt{\theta}]$ for
$\theta > 0$. -/
theorem deriv_logGammaBinom_nonneg {θ x : ℝ} (hθ : 0 < θ) (hx : x ∈ Ioc 0 (Real.sqrt θ)) :
    0 ≤ deriv (logGammaBinom θ) x := by
  have hxy : x ≤ θ / x := (le_div_iff_le_sqrt hθ hx.1).mpr hx.2
  have hsl := digamma_secant_slope_le (u₁ := x + 1) (u₂ := θ / x + 1) (z := x + θ / x + 1)
    (by linarith [hx.1]) (by linarith) (by linarith [hx.1])
  have hz1 : x + θ / x + 1 - (x + 1) = θ / x := by ring
  have hz2 : x + θ / x + 1 - (θ / x + 1) = x := by ring
  rw [hz1, hz2] at hsl
  rw [deriv_logGammaBinom_eq hθ hx.1]
  exact mul_nonneg (div_pos hθ hx.1).le (sub_nonneg.mpr hsl)

/-- Strict positivity of the derivative of `logGammaBinom θ` on $(0, \sqrt{\theta})$ for
$\theta > 0$. -/
theorem deriv_logGammaBinom_pos {θ x : ℝ} (hθ : 0 < θ) (hx : x ∈ Ioo 0 (Real.sqrt θ)) :
    0 < deriv (logGammaBinom θ) x := by
  have hxy : x < θ / x := (lt_div_iff_lt_sqrt hθ hx.1).mpr hx.2
  have hsl := digamma_secant_slope_lt (u₁ := x + 1) (u₂ := θ / x + 1) (z := x + θ / x + 1)
    (by linarith [hx.1]) (by linarith) (by linarith [hx.1])
  have hz1 : x + θ / x + 1 - (x + 1) = θ / x := by ring
  have hz2 : x + θ / x + 1 - (θ / x + 1) = x := by ring
  rw [hz1, hz2] at hsl
  rw [deriv_logGammaBinom_eq hθ hx.1]
  exact mul_pos (div_pos hθ hx.1) (sub_pos.mpr hsl)

/-! ### Monotonicity of the logarithmic and unlogged Gamma-binomial functions -/

/-- Strict monotonicity of `logGammaBinom θ` on $(0, \sqrt{\theta}]$ for $\theta > 0$. -/
theorem strictMonoOn_logGammaBinom_Ioc {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (logGammaBinom θ) (Ioc 0 (Real.sqrt θ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 (Real.sqrt θ)) ?_ ?_
  · exact (continuousOn_logGammaBinom_Ioi hθ).mono fun _ hx ↦ hx.1
  · intro x hx
    rw [interior_Ioc] at hx
    exact deriv_logGammaBinom_pos hθ hx

/-- Monotonicity of `logGammaBinom θ` on $(0, \sqrt{\theta}]$ for $\theta > 0$. -/
theorem monotoneOn_logGammaBinom_Ioc {θ : ℝ} (hθ : 0 < θ) :
    MonotoneOn (logGammaBinom θ) (Ioc 0 (Real.sqrt θ)) :=
  (strictMonoOn_logGammaBinom_Ioc hθ).monotoneOn

/-- Strict monotonicity of $x \mapsto \binom{x + \theta / x}{x}_\Gamma$ on $(0, \sqrt{\theta}]$
for $\theta > 0$. -/
theorem strictMonoOn_gammaChoose_add_div_Ioc {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (fun x : ℝ ↦ Real.gammaChoose (x + θ / x) x) (Ioc 0 (Real.sqrt θ)) := by
  intro x hx y hy hxy
  have hlog := strictMonoOn_logGammaBinom_Ioc hθ hx hy hxy
  exact (Real.log_lt_log_iff (gammaChoose_add_div_pos hθ hx.1)
    (gammaChoose_add_div_pos hθ hy.1)).mp hlog

/-- Monotonicity of $x \mapsto \binom{x + \theta / x}{x}_\Gamma$ on $(0, \sqrt{\theta}]$ for
$\theta > 0$. -/
theorem monotoneOn_gammaChoose_add_div_Ioc {θ : ℝ} (hθ : 0 < θ) :
    MonotoneOn (fun x : ℝ ↦ Real.gammaChoose (x + θ / x) x) (Ioc 0 (Real.sqrt θ)) :=
  (strictMonoOn_gammaChoose_add_div_Ioc hθ).monotoneOn

/-! ### Second proof of the binomial inequality -/

/-- Equivalence $u \le \sqrt{u v} \iff u \le v$ for $u > 0$ and $v \ge 0$. -/
theorem le_sqrt_mul_iff_le {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    u ≤ Real.sqrt (u * v) ↔ u ≤ v := by
  rw [← sq_le_iff_le_sqrt (mul_nonneg hu.le hv) hu.le, sq]
  exact mul_le_mul_iff_right₀ hu

/-- Strict equivalence $u < \sqrt{u v} \iff u < v$ for $u > 0$. -/
theorem lt_sqrt_mul_iff_lt {u v : ℝ} (hu : 0 < u) :
    u < Real.sqrt (u * v) ↔ u < v := by
  constructor
  · intro h
    by_contra hvu
    push Not at hvu
    have hle : Real.sqrt (u * v) ≤ u := by
      calc
        Real.sqrt (u * v) ≤ Real.sqrt (u ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_left hvu hu.le
        _ = u := Real.sqrt_sq hu.le
    linarith
  · intro huv
    have hθ : 0 < u * v := mul_pos hu (hu.trans huv)
    rw [← sq_lt_iff_lt_sqrt hθ hu.le, sq]
    exact (mul_lt_mul_iff_right₀ hu).mpr huv

/-- Strict integer form of the binomial inequality via Euler's Gamma function: if
$1 \le a < b < c < d$ are integers with $a d = b c$, then
$\binom{a + d}{a}_\Gamma < \binom{b + c}{b}_\Gamma$. -/
theorem int_choose_add_gt_of_mul_eq_via_gamma {a b c d : ℤ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hmul : a * d = b * c) :
    Real.gammaChoose ((a + d : ℤ) : ℝ) (a : ℝ) <
      Real.gammaChoose ((b + c : ℤ) : ℝ) (b : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hab_r : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hbc_r : (b : ℝ) < (c : ℝ) := by exact_mod_cast hbc
  have hcd_r : (c : ℝ) < (d : ℝ) := by exact_mod_cast hcd
  have hmul_r : (a : ℝ) * (d : ℝ) = (b : ℝ) * (c : ℝ) := by exact_mod_cast hmul
  let θ : ℝ := (a : ℝ) * (d : ℝ)
  have hθ_pos : 0 < θ := mul_pos ha_pos hd_pos
  have hb_sqrt : (b : ℝ) ≤ Real.sqrt θ := by
    change (b : ℝ) ≤ Real.sqrt ((a : ℝ) * (d : ℝ))
    rw [hmul_r, le_sqrt_mul_iff_le hb_pos hc_pos.le]
    exact hbc_r.le
  have ha_sqrt : (a : ℝ) ≤ Real.sqrt θ := by
    change (a : ℝ) ≤ Real.sqrt ((a : ℝ) * (d : ℝ))
    rw [le_sqrt_mul_iff_le ha_pos hd_pos.le]
    exact (hab_r.trans (hbc_r.trans hcd_r)).le
  have hmono := strictMonoOn_gammaChoose_add_div_Ioc hθ_pos
    ⟨ha_pos, ha_sqrt⟩ ⟨hb_pos, hb_sqrt⟩ hab_r
  dsimp only at hmono
  have hdiv_a : (a : ℝ) + θ / (a : ℝ) = ((a + d : ℤ) : ℝ) := by
    dsimp only [θ]
    rw [mul_div_cancel_left₀ _ ha_pos.ne']
    push_cast
    rfl
  have hdiv_b : (b : ℝ) + θ / (b : ℝ) = ((b + c : ℤ) : ℝ) := by
    dsimp only [θ]
    rw [hmul_r, mul_div_cancel_left₀ _ hb_pos.ne']
    push_cast
    rfl
  rwa [hdiv_a, hdiv_b] at hmono

/-- Weak integer form of the binomial inequality via Euler's Gamma function: if
$1 \le a < b < c < d$ are integers with $a d = b c$, then
$\binom{a + d}{a}_\Gamma \le \binom{b + c}{b}_\Gamma$. -/
theorem int_choose_add_ge_of_mul_eq_via_gamma {a b c d : ℤ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hmul : a * d = b * c) :
    Real.gammaChoose ((a + d : ℤ) : ℝ) (a : ℝ) ≤
      Real.gammaChoose ((b + c : ℤ) : ℝ) (b : ℝ) :=
  (int_choose_add_gt_of_mul_eq_via_gamma ha hab hbc hcd hmul).le

/-- Strict natural-number binomial inequality deduced via Euler's Gamma function: if
$1 \le a < b < c < d$ with $a d = b c$, then $\binom{a + d}{a} < \binom{b + c}{b}$. -/
theorem choose_add_gt_of_mul_eq_via_gamma {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hmul : a * d = b * c) :
    (a + d).choose a < (b + c).choose b := by
  have h := int_choose_add_gt_of_mul_eq_via_gamma (a := (a : ℤ)) (b := (b : ℤ))
    (c := (c : ℤ)) (d := (d : ℤ)) (by exact_mod_cast ha) (by exact_mod_cast hab)
    (by exact_mod_cast hbc) (by exact_mod_cast hcd) (by exact_mod_cast hmul)
  have hcast : ((a + d).choose a : ℝ) < ((b + c).choose b : ℝ) := by
    rw [← Real.gammaChoose_natCast, ← Real.gammaChoose_natCast]
    push_cast at h ⊢
    exact h
  exact_mod_cast hcast

/-- Weak natural-number binomial inequality deduced via Euler's Gamma function: if
$1 \le a < b < c < d$ with $a d = b c$, then $\binom{a + d}{a} \le \binom{b + c}{b}$. -/
theorem choose_add_ge_of_mul_eq_via_gamma {a b c d : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hbc : b < c) (hcd : c < d) (hmul : a * d = b * c) :
    (a + d).choose a ≤ (b + c).choose b :=
  (choose_add_gt_of_mul_eq_via_gamma ha hab hbc hcd hmul).le

end Papers.arxiv_2607_04050
